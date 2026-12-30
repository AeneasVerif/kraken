/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedMulMasterLoop

/-!
# Shared 2-Core Multiplier Master Entrypoints (`P256.Verify4Bio.SharedMulMaster`)

Composes `SharedMulMasterLoop` and `SharedMulMasterRed` into:
- `masterCore_exec (isC0 : Bool) (mode : W32)`: shared body (`0x244..0x570` C0 / `0x33c..0x668` C2),
- `masterDisp_exec (isC0 : Bool) (mode : Int64)`: shared 13-word dispatch (`a[3..7] ++ b[0..7]`),
- `c2_fe_mul_2c_master_exec` (`0x300`) & `c2_fe_mul_2c_nodisp_master_exec` (`0x338`),
- `c0_fe_mul_2c_master_exec` (`0x1c8`, Mode 0 disp) & `c0_fe_mul_2c_nodisp_master_exec` (`0x200`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem
   imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside bv32_even_and_not1)
open Kraken.RISCV

@[expose] public section

def megaMiniNoX13 : MegaMiniOp → Bool
  | .nop => true
  | .bin _ rd rs1 rs2 => rd != .x13 && rs1 != .x13 && rs2 != .x13
  | .imm _ rd rs1 _ => rd != .x13 && rs1 != .x13
  | .lw rd base _ => rd != .x13 && base != .x13
  | .sw rs2 base _ => rs2 != .x13 && base != .x13
  | .lhu rd base _ => rd != .x13 && base != .x13
  | .sh rs2 base _ => rs2 != .x13 && base != .x13
  | .fifoPush _ rs => rs != .x13
  | .fifoPushZero _ => true
  | .fifoPop rd _ => rd != .x13
  | .fifoPopAdd rd rs1 _ => rd != .x13 && rs1 != .x13
  | .lwFifo _ base _ => base != .x13
  | .swFifo _ base _ => base != .x13
  | .evSet rs => rs != .x13
  | .evClr rs => rs != .x13

private theorem setSReg_x13_comm_reg (c : CSt) (r : Reg) (hr : r ≠ .x13) (v1 v2 : W32) :
    setSReg (setSReg c .x13 v1) r v2 = setSReg (setSReg c r v2) .x13 v1 := by
  cases c; cases r <;> first | exact absurd rfl hr | rfl

private theorem getSReg_setSReg_x13_ne (c : CSt) (r : Reg) (hr : r ≠ .x13) (v : W32) :
    getSReg (setSReg c .x13 v) r = getSReg c r :=
  getSReg_setSReg_ne c hr.symm v

private theorem execMegaMini_x13_comm (op : MegaMiniOp) (sz : Nat) (c : CSt) (im : Imem)
    (q : L32) (v : W32) (hno : megaMiniNoX13 op = true) :
    (∀ cid, MegaMiniPre cid op (setSReg c .x13 v) q ↔ MegaMiniPre cid op c q) ∧
    (execMegaMini op sz (setSReg c .x13 v) im q).1 = setSReg (execMegaMini op sz c im q).1 .x13 v ∧
    (execMegaMini op sz (setSReg c .x13 v) im q).2 = (execMegaMini op sz c im q).2 := by
  have hne : ∀ r : Reg, (r != .x13) = true → r ≠ .x13 := fun r h heq => by subst heq; cases h
  cases op with
  | nop | fifoPushZero _ =>
    refine ⟨fun _ => Iff.rfl, ?_, rfl⟩; cases c; rfl
  | bin b rd rs1 rs2 =>
    simp only [megaMiniNoX13, Bool.and_eq_true] at hno
    have h1 := getSReg_setSReg_x13_ne c rs1 (hne _ hno.1.2) v
    have h2 := getSReg_setSReg_x13_ne c rs2 (hne _ hno.2) v
    refine ⟨fun _ => Iff.rfl, ?_, rfl⟩
    simp only [execMegaMini, h1, h2, setSReg_pc]
    rw [setSReg_x13_comm_reg c rd (hne _ hno.1.1) v]
    cases (setSReg c rd _)
    rfl
  | imm i rd rs1 imm =>
    simp only [megaMiniNoX13, Bool.and_eq_true] at hno
    have h1 := getSReg_setSReg_x13_ne c rs1 (hne _ hno.2) v
    refine ⟨fun _ => Iff.rfl, ?_, rfl⟩
    simp only [execMegaMini, h1, setSReg_pc]
    rw [setSReg_x13_comm_reg c rd (hne _ hno.1) v]
    cases (setSReg c rd _)
    rfl
  | lw rd base ofs =>
    simp only [megaMiniNoX13, Bool.and_eq_true] at hno
    have h1 := getSReg_setSReg_x13_ne c base (hne _ hno.2) v
    refine ⟨fun _ => by simp only [MegaMiniPre, h1], ?_, rfl⟩
    simp only [execMegaMini, h1, setSReg_pc]
    rw [setSReg_x13_comm_reg c rd (hne _ hno.1) v]
    cases (setSReg c rd _)
    rfl
  | sw rs2 base ofs =>
    simp only [megaMiniNoX13, Bool.and_eq_true] at hno
    have h1 := getSReg_setSReg_x13_ne c rs2 (hne _ hno.1) v
    have h2 := getSReg_setSReg_x13_ne c base (hne _ hno.2) v
    refine ⟨fun _ => by simp only [MegaMiniPre, h2], ?_, by simp only [execMegaMini, h1, h2]⟩
    cases c
    rfl
  | lhu rd base ofs =>
    simp only [megaMiniNoX13, Bool.and_eq_true] at hno
    have h1 := getSReg_setSReg_x13_ne c base (hne _ hno.2) v
    refine ⟨fun _ => by simp only [MegaMiniPre, h1], ?_, rfl⟩
    simp only [execMegaMini, h1, setSReg_pc]
    rw [setSReg_x13_comm_reg c rd (hne _ hno.1) v]
    cases (setSReg c rd _)
    rfl
  | sh rs2 base ofs =>
    simp only [megaMiniNoX13, Bool.and_eq_true] at hno
    have h1 := getSReg_setSReg_x13_ne c rs2 (hne _ hno.1) v
    have h2 := getSReg_setSReg_x13_ne c base (hne _ hno.2) v
    refine ⟨fun _ => by simp only [MegaMiniPre, h2], ?_, by simp only [execMegaMini, h1, h2]⟩
    cases c
    rfl
  | fifoPush fid rs =>
    have h1 := getSReg_setSReg_x13_ne c rs (hne _ hno) v
    refine ⟨fun _ => Iff.rfl, ?_, by simp only [execMegaMini, h1]⟩
    cases c
    rfl
  | fifoPop rd fid =>
    refine ⟨fun _ => Iff.rfl, ?_, rfl⟩
    simp only [execMegaMini, setSReg_pc]
    rw [setSReg_x13_comm_reg c rd (hne _ hno) v]
    cases (setSReg c rd _)
    rfl
  | fifoPopAdd rd rs1 fid =>
    simp only [megaMiniNoX13, Bool.and_eq_true] at hno
    have h1 := getSReg_setSReg_x13_ne c rs1 (hne _ hno.2) v
    refine ⟨fun _ => Iff.rfl, ?_, rfl⟩
    simp only [execMegaMini, h1, setSReg_pc]
    rw [setSReg_x13_comm_reg c rd (hne _ hno.1) v]
    cases (setSReg c rd _)
    rfl
  | lwFifo fid base ofs =>
    have h1 := getSReg_setSReg_x13_ne c base (hne _ hno) v
    refine ⟨fun _ => by simp only [MegaMiniPre, h1], ?_, by simp only [execMegaMini, h1]⟩
    cases c
    rfl
  | swFifo fid base ofs =>
    have h1 := getSReg_setSReg_x13_ne c base (hne _ hno) v
    refine ⟨fun _ => by simp only [MegaMiniPre, h1], ?_, ?_⟩
    · cases q <;> (cases c; rfl)
    · cases q <;> simp only [execMegaMini, h1]
  | evSet rs | evClr rs =>
    have h1 := getSReg_setSReg_x13_ne c rs (hne _ hno) v
    refine ⟨fun _ => Iff.rfl, ?_, by simp only [execMegaMini, h1]⟩
    cases c
    rfl

private theorem evalMegaBlock_x13_comm (cid : CoreId) (ops : List (Nat × MegaMiniOp × Nat))
    (c : CSt) (im : Imem) (q : L32) (v : W32)
    (hno : ops.all (fun t => megaMiniNoX13 t.2.1) = true) :
    (MegaBlockPre cid ops (setSReg c .x13 v) im q ↔ MegaBlockPre cid ops c im q) ∧
    (evalMegaBlock ops (setSReg c .x13 v) im q).1 = setSReg (evalMegaBlock ops c im q).1 .x13 v ∧
    (evalMegaBlock ops (setSReg c .x13 v) im q).2 = (evalMegaBlock ops c im q).2 := by
  induction ops generalizing c im q with
  | nil => exact ⟨Iff.rfl, rfl, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨pc, op, sz⟩
    simp only [List.all_cons, Bool.and_eq_true] at hno
    have hm := execMegaMini_x13_comm op sz c im q v hno.1
    have h1 := hm.2.1
    have h2 := hm.2.2
    have him : (execMegaMini op sz (setSReg c .x13 v) im q).2.1 = (execMegaMini op sz c im q).2.1 :=
      congrArg Prod.fst h2
    have hq : (execMegaMini op sz (setSReg c .x13 v) im q).2.2.1 =
      (execMegaMini op sz c im q).2.2.1 :=
      congrArg (fun p => p.2.1) h2
    have hop : (execMegaMini op sz (setSReg c .x13 v) im q).2.2.2 =
      (execMegaMini op sz c im q).2.2.2 :=
      congrArg (fun p => p.2.2) h2
    have htl := ih (execMegaMini op sz c im q).1 (execMegaMini op sz c im q).2.1
      (execMegaMini op sz c im q).2.2.1 hno.2
    refine ⟨?_, ?_, ?_⟩
    · simp only [MegaBlockPre, hm.1 cid, h1, him, hq, htl.1]
    · simp only [evalMegaBlock, h1, him, hq, htl.2.1]
    · simp only [evalMegaBlock, h1, him, hq, hop, htl.2.2]

theorem coreIoExec_of_megaBlock_x13 (cid : CoreId) (n pc : Nat)
    (ops : List (Nat × MegaMiniOp × Nat)) (hdec : decodeMegaBlock cid pc n = some ops)
    (hno13 : ops.all (fun t => megaMiniNoX13 t.2.1) = true)
    (c0 : CSt) (im0 : Imem) (q : L32)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0) (hpre : MegaBlockPre cid ops c0 im0 q) :
    let r := evalMegaBlock ops c0 im0 q
    CoreIoExec cid r.2.2.2
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg r.1 .x13 v) ∧ im = r.2.1) := by
  dsimp only
  apply CoreIoExec.elim_x13
  intro v
  have hcomm := evalMegaBlock_x13_comm cid ops c0 im0 q v hno13
  have h1 := coreIoExec_of_megaBlock cid n pc ops hdec (setSReg c0 .x13 v) im0 q
    (by simp only [setSReg_pc, hpc]) (by simp only [setSReg_trapped, hnt])
    (by simp only [setSReg_pendingWb, hnp]) hld (hcomm.1.mpr hpre)
  dsimp only at h1
  have htr : (evalMegaBlock ops (setSReg c0 .x13 v) im0 q).2.2.2 =
    (evalMegaBlock ops c0 im0 q).2.2.2 :=
    congrArg (fun p => p.2.2) hcomm.2.2
  have him : (evalMegaBlock ops (setSReg c0 .x13 v) im0 q).2.1 = (evalMegaBlock ops c0 im0 q).2.1 :=
    congrArg Prod.fst hcomm.2.2
  rw [htr] at h1
  exact h1.conseq (fun _ _ h => h) (fun c im h => ⟨⟨v, h.1.trans hcomm.2.1⟩, him ▸ h.2.1⟩)

private theorem cert_c0DispJmp : checkJalAt 0 0x1fe .x0 70 2 = true := by decide
private theorem cert_c0Nodisp0 :
    decodeMegaBlock 0 0x200 1 = some [(0x200, .imm .addi .x5 .x0 0, 2)] := by decide
private theorem cert_c0Nodisp0Jmp : checkJalAt 0 0x202 .x0 66 2 = true := by decide
theorem cert_c0ModeDispA :
    decodeMegaBlock 0 0x570 4 =
      some [(0x570, .lw .x15 .x2 56, 2), (0x572, .imm .addi .x2 .x2 64, 2),
            (0x574, .imm .andi .x15 .x15 3, 2), (0x576, .imm .addi .x13 .x0 2, 2)] := by decide
theorem cert_c0ModeBr2 : checkBranchAt 0 0x578 0 .x15 .x13 16 4 = true := by decide
theorem cert_c0ModeAck :
    decodeMegaBlock 0 0x57c 2 =
      some [(0x57c, .imm .addi .x13 .x0 64, 4), (0x580, .evSet .x13, 2)] := by decide
theorem cert_c0ModeBr0 : checkBranchAt 0 0x582 0 .x15 .x0 (-1110) 4 = true := by decide
theorem cert_c0ModeJmp1 : checkJalAt 0 0x586 .x0 298 2 = true := by decide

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
private theorem gr_ne_last {c : CSt} {r1 r2 : Reg} {v v' : W32} {sz : Nat}
    (hne : r1 ≠ r2) (h : getSReg c r1 = v') : getSReg (stepC c r2 v sz) r1 = v' := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm hne) v, h]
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
private theorem pre_addi_val {cid pc sz rd rs1 imm rest c im v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v)
    (hrest : MegaBlockPre cid rest (stepC c rd v sz) im []) :
    MegaBlockPre cid ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im [] := by
  subst h1 hv
  unfold stepC at hrest
  exact ⟨trivial, hrest⟩
private theorem pre_lw {cid pc sz rd base ofs ofs32 rest c im bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : ∀ v, MegaBlockPre cid rest (stepC c rd v sz) im []) :
    MegaBlockPre cid ((pc, .lw rd base ofs, sz) :: rest) c im [] := by
  subst hb hofs
  have h := hrest (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
  unfold stepC at h
  exact ⟨hloc, h⟩
private theorem pre_sw {cid pc sz rs2 base ofs ofs32 rest c im bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackWordAddr cid (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre cid rest (stepPc c sz) im' []) :
    MegaBlockPre cid ((pc, .sw rs2 base ofs, sz) :: rest) c im [] := by
  subst hb hofs
  have h := hrest (im.writeWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    (getSReg c rs2))
  unfold stepPc at h
  exact ⟨hstk, h⟩
private theorem pre_lwFifo {cid pc sz fid base ofs ofs32 rest c im bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : MegaBlockPre cid rest (stepPc c sz) im []) :
    MegaBlockPre cid ((pc, .lwFifo fid base ofs, sz) :: rest) c im [] := by
  subst hb hofs
  unfold stepPc at hrest
  exact ⟨hloc, hrest⟩
private theorem pre_push {cid pc sz fid rs rest c im}
    (hrest : MegaBlockPre cid rest (stepPc c sz) im []) :
    MegaBlockPre cid ((pc, .fifoPush fid rs, sz) :: rest) c im [] := by
  unfold stepPc at hrest
  exact ⟨trivial, hrest⟩
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im imF : Imem)
    (cm : List BioIoOp) (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im [] = (cF, imF, [], trF) ∧ commProj trF = cm ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) :
    EvBlk [] c im im [] P := ⟨c, [], rfl, rfl, hp⟩
private theorem ev_imm {pc sz iop rd rs1 imm rest c im imF cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : evalMegaImmOp c.pc iop v1 imm = v)
    (hr : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .imm iop rd rs1 imm, sz) :: rest) c im imF cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_addi {pc sz rd rs1 imm rest c im imF cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im imF cm P := ev_imm h1 hv hr
private theorem ev_andi {pc sz rd rs1 imm rest c im imF cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : (v1 &&& imm.toBitVec.setWidth 32) = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .imm .andi rd rs1 imm, sz) :: rest) c im imF cm P := ev_imm h1 hv hr
private theorem ev_nop {pc sz rest c im imF cm P}
    (hr : EvBlk rest (stepPc c sz) im imF cm P) :
    EvBlk ((pc, .nop, sz) :: rest) c im imF cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im imF cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hr : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im imF cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hofs hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_sw {pc sz rs2 base ofs ofs32 rest c im imF cm P bv v}
    (hb : getSReg c base = bv) (hv : getSReg c rs2 = v)
    (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hr : EvBlk rest (stepPc c sz) (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) imF cm P) :
    EvBlk ((pc, .sw rs2 base ofs, sz) :: rest) c im imF cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hv hofs
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_push {pc sz fid rs rest c im imF cm P v}
    (h1 : getSReg c rs = v) (hr : EvBlk rest (stepPc c sz) im imF cm P) :
    EvBlk ((pc, .fifoPush fid rs, sz) :: rest) c im imF (.fifoPush fid v :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem ev_lwFifo {pc sz fid base ofs ofs32 rest c im imF cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hr : EvBlk rest (stepPc c sz) im imF cm P) :
    EvBlk ((pc, .lwFifo fid base ofs, sz) :: rest) c im imF (.fifoPush fid v :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hofs hv
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem ev_evSet {pc sz rs rest c im imF cm P v ev}
    (h1 : getSReg c rs = v) (hev : v.extractLsb' 0 24 = ev)
    (hr : EvBlk rest (stepPc c sz) im imF cm P) :
    EvBlk ((pc, .evSet rs, sz) :: rest) c im imF (.evSet ev :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hev
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem run_blk {cid n pc ops c im imF cm P}
    (hcert : decodeMegaBlock cid pc n = some ops) (hpc : c.pc = w32 pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hld : MegaImemLoaded cid im)
    (hpre : MegaBlockPre cid ops c im []) (hev : EvBlk ops c im imF cm P) :
    ∃ cF trF, commProj trF = cm ∧
      CoreIoExec cid trF (fun c' im' => c' = c ∧ im' = im)
        (fun c' im' => c' = cF ∧ im' = imF ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded cid im') ∧
      cF.pc = w32 pc + w32 (blockBytes ops) ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock cid n pc ops hcert c im [] hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c im []
  have htrF := (evalMegaBlock_trapped ops c im []).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c im []).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
  exact ⟨cF, trF, hcm, hblk, hpcF, htrF, hnpF, hp⟩
private theorem run_blk_x13 {cid n pc ops c im imF cm P}
    (hcert : decodeMegaBlock cid pc n = some ops)
    (hno13 : ops.all (fun t => megaMiniNoX13 t.2.1) = true) (hpc : c.pc = w32 pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hld : MegaImemLoaded cid im)
    (hpre : MegaBlockPre cid ops c im []) (hev : EvBlk ops c im imF cm P) :
    ∃ cF trF, commProj trF = cm ∧
      CoreIoExec cid trF (fun c' im' => (∃ v, c' = setSReg c .x13 v) ∧ im' = im)
        (fun c' im' => (∃ v, c' = setSReg cF .x13 v) ∧ im' = imF) ∧
      cF.pc = w32 pc + w32 (blockBytes ops) ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock_x13 cid n pc ops hcert hno13 c im [] hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c im []
  have htrF := (evalMegaBlock_trapped ops c im []).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c im []).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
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

/-! ## 1. Shared Master Dispatch (`a[3..7] ++ b[0..7]` → `F0`/`F1`) -/

theorem masterDisp_exec (isC0 : Bool) (pc : Nat) (mode : Int64)
    (hcertA : decodeMegaBlock (masterCid isC0) pc 8 = some (mDispOpsA pc (masterFid isC0)))
    (hcertB : decodeMegaBlock (masterCid isC0) (pc + 0x1c) 8 =
      some (mDispOpsB pc (masterFid isC0) mode))
    (c0 : CSt) (im0 : Imem) (aPtr bPtr : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs) :
    ∃ tr c1,
      commProj tr = (as.drop 3 ++ bs).map (.fifoPush (masterFid isC0)) ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (pc + 0x36) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x5 = mode.toBitVec.setWidth 32 ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x5 → getSReg c1 reg = getSReg c0 reg := by
  rcases haEq : as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [haEq] at haLen)
  rcases hbEq : bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [hbEq] at hbLen)
  subst haEq
  subst hbEq
  have haC : ∀ (k : Nat) (hk : k < 8),
      im0.readWord ((aPtr + w32 (4 * k)).extractLsb' 2 10) =
        [a0, a1, a2, a3, a4, a5, a6, a7][k]'hk := fun k hk => by
    rw [← readWords_getElem im0 aPtr 8 k hk haHi]
    simp only [haRead]
  have hbC : ∀ (k : Nat) (hk : k < 8),
      im0.readWord ((bPtr + w32 (4 * k)).extractLsb' 2 10) =
        [b0, b1, b2, b3, b4, b5, b6, b7][k]'hk := fun k hk => by
    rw [← readWords_getElem im0 bPtr 8 k hk hbHi]
    simp only [hbRead]
  have ha3v : im0.readWord ((aPtr + 12#32).extractLsb' 2 10) = a3 := haC 3 (by decide)
  have ha4v : im0.readWord ((aPtr + 16#32).extractLsb' 2 10) = a4 := haC 4 (by decide)
  have ha5v : im0.readWord ((aPtr + 20#32).extractLsb' 2 10) = a5 := haC 5 (by decide)
  have ha6v : im0.readWord ((aPtr + 24#32).extractLsb' 2 10) = a6 := haC 6 (by decide)
  have ha7v : im0.readWord ((aPtr + 28#32).extractLsb' 2 10) = a7 := haC 7 (by decide)
  have hb0v : im0.readWord ((bPtr + 0#32).extractLsb' 2 10) = b0 := hbC 0 (by decide)
  have hb1v : im0.readWord ((bPtr + 4#32).extractLsb' 2 10) = b1 := hbC 1 (by decide)
  have hb2v : im0.readWord ((bPtr + 8#32).extractLsb' 2 10) = b2 := hbC 2 (by decide)
  have hb3v : im0.readWord ((bPtr + 12#32).extractLsb' 2 10) = b3 := hbC 3 (by decide)
  have hb4v : im0.readWord ((bPtr + 16#32).extractLsb' 2 10) = b4 := hbC 4 (by decide)
  have hb5v : im0.readWord ((bPtr + 20#32).extractLsb' 2 10) = b5 := hbC 5 (by decide)
  have hb6v : im0.readWord ((bPtr + 24#32).extractLsb' 2 10) = b6 := hbC 6 (by decide)
  have hb7v : im0.readWord ((bPtr + 28#32).extractLsb' 2 10) = b7 := hbC 7 (by decide)
  have hlocA : ∀ o, o % 4 = 0 → o < 32 → isLocalWordAddr (aPtr + w32 o) := fun o h4 hlt =>
    addr_off_local aPtr o (by lia) ha4 h4
  have hlocB : ∀ o, o % 4 = 0 → o < 32 → isLocalWordAddr (bPtr + w32 o) := fun o h4 hlt =>
    addr_off_local bPtr o (by lia) hb4 h4
  have hw32add : ∀ a b : Nat, w32 a + w32 b = w32 (a + b) := fun a b => by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  obtain ⟨cA, trA, hcmA, hblkA, hpcA, htrA, hnpA, hfrA⟩ :=
    run_blk hcertA hpc hnt hnp hld (P := fun c => ∀ reg, reg ≠ .x13 → getSReg c reg =
      getSReg c0 reg)
      (pre_lwFifo ha1 (i64w 12 12#32) (hlocA 12 (by decide) (by decide)) <|
       pre_lwFifo (by sreg) (i64w 16 16#32) (hlocA 16 (by decide) (by decide)) <|
       pre_lw (by sreg) (i64w 20 20#32) (hlocA 20 (by decide) (by decide)) fun _ =>
       pre_push <|
       pre_lwFifo (by sreg) (i64w 24 24#32) (hlocA 24 (by decide) (by decide)) <|
       pre_lwFifo (by sreg) (i64w 28 28#32) (hlocA 28 (by decide) (by decide)) <|
       pre_lwFifo (by sreg) (i64w 0 0#32) (hlocB 0 (by decide) (by decide)) <|
       pre_lwFifo (by sreg) (i64w 4 4#32) (hlocB 4 (by decide) (by decide)) trivial)
      (ev_lwFifo ha1 (i64w 12 12#32) ha3v <| ev_lwFifo (by sreg) (i64w 16 16#32) ha4v <|
       ev_lw (by sreg) (i64w 20 20#32) ha5v <| ev_push (v := a5) (by sreg) <|
       ev_lwFifo (by sreg) (i64w 24 24#32) ha6v <| ev_lwFifo (by sreg) (i64w 28 28#32) ha7v <|
       ev_lwFifo (by sreg) (i64w 0 0#32) hb0v <| ev_lwFifo (by sreg) (i64w 4 4#32) hb1v <|
       ev_done fun reg h13 =>
         (gr_pc ..).trans <| (gr_pc ..).trans <| (gr_pc ..).trans <| (gr_pc ..).trans <|
         (gr_pc ..).trans <| gr_ne_last h13 <| (gr_pc ..).trans (gr_pc ..))
  have hpcA' : cA.pc = w32 (pc + 0x1c) :=
    hpcA.trans (by rw [show blockBytes (mDispOpsA pc (masterFid isC0)) = 0x1c from rfl, hw32add])
  have hA12 : getSReg cA .x12 = bPtr := (hfrA .x12 (by decide)).trans ha2
  obtain ⟨cB, trB, hcmB, hblkB, hpcB, htrB, hnpB, h5B, hfrB⟩ :=
    run_blk hcertB hpcA' htrA hnpA hld
      (P := fun c => getSReg c .x5 = mode.toBitVec.setWidth 32 ∧
        ∀ reg, reg ≠ .x13 → reg ≠ .x5 → getSReg c reg = getSReg cA reg)
      (pre_lwFifo hA12 (i64w 8 8#32) (hlocB 8 (by decide) (by decide)) <|
       pre_lwFifo (by sreg) (i64w 12 12#32) (hlocB 12 (by decide) (by decide)) <|
       pre_lwFifo (by sreg) (i64w 16 16#32) (hlocB 16 (by decide) (by decide)) <|
       pre_lw (by sreg) (i64w 20 20#32) (hlocB 20 (by decide) (by decide)) fun _ =>
       pre_push <|
       pre_lwFifo (by sreg) (i64w 24 24#32) (hlocB 24 (by decide) (by decide)) <|
       pre_lwFifo (by sreg) (i64w 28 28#32) (hlocB 28 (by decide) (by decide)) ⟨trivial, trivial⟩)
      (ev_lwFifo hA12 (i64w 8 8#32) hb2v <| ev_lwFifo (by sreg) (i64w 12 12#32) hb3v <|
       ev_lwFifo (by sreg) (i64w 16 16#32) hb4v <| ev_lw (by sreg) (i64w 20 20#32) hb5v <|
       ev_push (v := b5) (by sreg) <| ev_lwFifo (by sreg) (i64w 24 24#32) hb6v <|
       ev_lwFifo (by sreg) (i64w 28 28#32) hb7v <|
       ev_addi (v := mode.toBitVec.setWidth 32) (by sreg) (BitVec.zero_add _) <|
       ev_done ⟨by sreg, fun reg h13 h5 =>
         gr_ne_last h5 <| (gr_pc ..).trans <| (gr_pc ..).trans <| (gr_pc ..).trans <|
         gr_ne_last h13 <| (gr_pc ..).trans <| (gr_pc ..).trans (gr_pc ..)⟩)
  exact ⟨trA ++ trB, cB, by rw [commProj_append, hcmA, hcmB]; rfl, ct hblkA hblkB,
    hpcB.trans (by rw [show blockBytes (mDispOpsB pc (masterFid isC0) mode) = 0x1a from rfl,
      hw32add, Nat.add_assoc]),
    htrB, hnpB, h5B, fun reg h13 h5 => (hfrB reg h13 h5).trans (hfrA reg h13)⟩

/-! ## 2. Shared Master Core (`0x244..0x570` C0 / `0x33c..0x668` C2) -/

private theorem readWords_take3 {im : Imem} {ptr : W32} {ws : L32}
    (hHi : ptr.toNat + 32 ≤ 0x1000) (hRd : readWords im ptr 8 = ws) :
    readWords im ptr 3 = ws.take 3 := by
  have h := readWords_append im ptr 3 5 hHi
  rw [hRd] at h
  have h' := congrArg (List.take 3) h
  simpa [List.take_append_of_le_length, readWords_length] using h'.symm

private theorem masterCore_lo3_barrier_exec (isC0 : Bool) (cLE : CSt) (imF : Imem) (sp mode : W32)
    (hpcLE' : cLE.pc = w32 (masterBodyBase isC0 + 0x9c))
    (htrLE' : cLE.trapped = false) (hnpLE' : cLE.pendingWb = none)
    (hldF : MegaImemLoaded (masterCid isC0) imF)
    (hregLE' : getSReg cLE .x2 = sp ∧ getSReg cLE .x13 = mode &&& 4#32) :
    ∃ trW cW,
      commProj trW = (if (mode &&& 4#32) ≠ 0#32 then
        [.evWait ((masterWaitMask isC0).setWidth 32), .evClr (masterWaitMask isC0)] else []) ∧
      CoreIoExec (masterCid isC0) trW (fun c im => c = cLE ∧ im = imF)
        (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = imF) ∧
      cW.pc = w32 (masterRedBase isC0) ∧ cW.trapped = false ∧ cW.pendingWb = none ∧
      getSReg cW .x2 = sp := by
  let b := masterBodyBase isC0
  have hw27 : isWritableSReg .x27 = true := by decide
  have hbrW := coreIoExec_branch_tgt (masterCid isC0) (b + 0x9c) 0 .x13 .x0 16 4
    (w32 (masterRedBase isC0)) (w32 (b + 0xa0)) (cert_mWaitBr isC0)
    ((fun x : Bool => show w32 (masterBodyBase x + 0x9c) + 4#32 =
      w32 (masterBodyBase x + 0xa0) by cases x <;> decide) isC0)
    ((fun x : Bool => show w32 (masterBodyBase x + 0x9c) + (16 : Int64).toBitVec.setWidth 32 =
      w32 (masterRedBase x) by cases x <;> decide) isC0)
    ((fun x : Bool => show w32 (masterRedBase x) &&& ~~~1#32 =
      w32 (masterRedBase x) by cases x <;> decide) isC0)
    cLE imF hpcLE' htrLE' hnpLE' hldF
  have hself13 : ∀ c : CSt, c = setSReg c .x13 (getSReg c .x13) := fun c => by
    cases c with
    | mk regs pc tr pwb gm em =>
      simp only [setSReg, getSReg]
      congr 1
  have hpc13 : ∀ (c : CSt) (v p1 p2 : W32),
      { { setSReg c .x13 v with pc := p1 } with pc := p2 } = setSReg { c with pc := p2 } .x13 v :=
    fun c _ _ _ => by cases c; rfl
  by_cases hm4 : mode &&& 4#32 = 0#32
  · have hcond : branchCond 0 (getSReg cLE .x13) (getSReg cLE .x0) = true := by
      rw [hregLE'.2, hm4]
      rfl
    let cW := { cLE with pc := w32 (masterRedBase isC0) }
    have hbrW' : CoreIoExec (masterCid isC0) [(w32 (b + 0x9c), .pure)]
        (fun c im => c = cLE ∧ im = imF)
        (fun c im => c = cW ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) := by simpa [hcond, cW] using hbrW
    refine ⟨[(w32 (b + 0x9c), .pure)], cW,
      by simp [hm4, commProj, BioIoOp.isComm],
      hbrW'.conseq (fun _ _ h => h)
        (fun c im h => ⟨⟨getSReg cW .x13, h.1.trans (hself13 cW)⟩, h.2.1⟩),
      rfl, htrLE', hnpLE', by rw [getSReg_with_pc]; exact hregLE'.1⟩
  · have hcond : branchCond 0 (getSReg cLE .x13) (getSReg cLE .x0) = false := by
      rw [hregLE'.2]
      exact beq_false_of_ne hm4
    let cB1 := { cLE with pc := w32 (b + 0xa0) }
    have hbrW' : CoreIoExec (masterCid isC0) [(w32 (b + 0x9c), .pure)]
        (fun c im => c = cLE ∧ im = imF)
        (fun c im => c = cB1 ∧ im = imF ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) := by simpa [hcond, cB1] using hbrW
    let setOp : List (Nat × MegaMiniOp × Nat) :=
      [(b + 0xa0, .imm .addi .x27 .x0 (if isC0 then 128 else 512), 4)]
    have h2B1 : getSReg cB1 .x2 = sp := by
      rw [getSReg_with_pc]
      exact hregLE'.1
    obtain ⟨cS, trS, hcmS', hblkS', hpcS, htrS', hnpS', hmaskS', h2S'⟩ :=
      run_blk (cert_mWaitSet isC0) (c := cB1) rfl htrLE' hnpLE' hldF
        (P := fun c => c.eventMask = (masterWaitMask isC0).setWidth 32 ∧ getSReg c .x2 = sp)
        ⟨trivial, trivial⟩
        (ev_addi (v := (masterWaitMask isC0).setWidth 32) (by sreg) (by cases isC0 <;> decide) <|
         ev_done ⟨by change getSReg _ .x27 = _; sreg, by sreg⟩)
    have hpcS' : cS.pc = w32 (b + 0xa4) :=
      hpcS.trans (by cases isC0 <;> decide)
    have hwait := coreIoExec_evWait (masterCid isC0) (b + 0xa4) .x13 4 (w32 (b + 0xa8))
      (cert_mWaitOp isC0)
      ((fun x : Bool => show w32 (masterBodyBase x + 0xa4) + 4#32 =
        w32 (masterBodyBase x + 0xa8) by cases x <;> decide) isC0)
      cS imF hpcS' htrS' hnpS' hldF
      (by rw [hmaskS']; exact (fun x : Bool =>
        show (masterWaitMask x).setWidth 32 ≠ 0#32 by cases x <;> decide) isC0)
    have h27v : ∀ v : W32,
        (getSReg { setSReg cS .x13 v with pc := w32 (b + 0xa8) } .x27).extractLsb' 0 24 =
        masterWaitMask isC0 := fun v => by
      rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]
      change cS.eventMask.extractLsb' 0 24 = masterWaitMask isC0
      rw [hmaskS']
      exact (fun x : Bool => show ((masterWaitMask x).setWidth 32).extractLsb' 0 24 =
        masterWaitMask x by cases x <;> decide) isC0
    have hclr : CoreIoExec (masterCid isC0) [(w32 (b + 0xa8), .evClr (masterWaitMask isC0))]
        (fun c im => ∃ v : W32, c = { setSReg cS .x13 v with pc := w32 (b + 0xa8) } ∧ im = imF ∧
          c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded (masterCid isC0) im)
        (fun c im => (∃ v : W32, c = setSReg { cS with pc := w32 (masterRedBase isC0) } .x13 v) ∧
          im = imF) := by
      apply CoreIoExec.exists_elim
      intro v
      have hstep := coreIoExec_evClr (masterCid isC0) (b + 0xa8) .x27 4 (w32 (masterRedBase isC0))
        (cert_mWaitClr isC0)
        ((fun x : Bool => show w32 (masterBodyBase x + 0xa8) + 4#32 =
          w32 (masterRedBase x) by cases x <;> decide) isC0)
        { setSReg cS .x13 v with pc := w32 (b + 0xa8) } imF rfl htrS' hnpS' hldF
      rw [h27v v] at hstep
      exact hstep.conseq (fun c im h => ⟨h.1, h.2.1⟩)
        (fun c im h => ⟨⟨v, h.1.trans (hpc13 cS v _ _)⟩, h.2.1⟩)
    have htrW := ((hbrW'.trans (hblkS'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h =>
      h))).trans
      (hwait.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hclr
    refine ⟨_, { cS with pc := w32 (masterRedBase isC0) }, ?_, htrW, rfl, htrS', hnpS',
      by
        rw [getSReg_with_pc]
        exact h2S'⟩
    rw [commProj_append, commProj_append, commProj_append, hcmS', hmaskS', ite_eq_left hm4]
    simp only [commProj_cons_ite, commProj_nil, BioIoOp.isComm,
      ↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append]

theorem masterCore_lo3_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra mode : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = w32 (masterBodyBase isC0))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr)
    (ha2 : getSReg c0 .x12 = bPtr) (h5 : getSReg c0 .x5 = mode)
    (hspLo : megaImageBytes (masterCid isC0) + 64 ≤ sp0.toNat)
    (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 12 ≤ 0x1000)
    (haRead : readWords im0 aPtr 3 = as.take 3)
    (haDisj : aPtr.toNat + 12 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    let waitTr : List BioIoOp :=
      if (mode &&& 4#32) ≠ 0#32 then
        [.evWait ((masterWaitMask isC0).setWidth 32), .evClr (masterWaitMask isC0)]
      else []
    ∃ tr c1 im1 u0 u1 u2 u3 u4 u5 u6 u7 carry,
      commProj tr = waitTr ++ H.map (.fifoPop (masterFid isC0)) ∧
      CoreIoExec (masterCid isC0) tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + 0x280) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded (masterCid isC0) im1 ∧
      imemAgreeOutside im0 im1 ((sp0.toNat - 64) / 4) (sp0.toNat / 4) ∧
      im1.readWord (((sp0 - 64#32) + 56#32).extractLsb' 2 10) = mode ∧
      getSReg c1 .x2 = sp0 - 64#32 ∧ getSReg c1 .x1 = ra ∧ getSReg c1 .x10 = dstPtr ∧
      getSReg c1 .x8 = u0 ∧ getSReg c1 .x9 = u1 ∧ getSReg c1 .x3 = u2 ∧ getSReg c1 .x4 = u3 ∧
      getSReg c1 .x26 = u4 ∧ getSReg c1 .x27 = u5 ∧ getSReg c1 .x11 = u6 ∧ getSReg c1 .x12 = u7 ∧
      getSReg c1 .x14 = carry ∧ (carry = 0#32 ∨ carry = 1#32) ∧
      words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256 ∧
      (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256 =
        montMul (words32Nat as) (words32Nat bs) := by
  dsimp only
  rcases haEq : as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, aHi⟩⟩⟩ <;> try (simp [haEq] at haLen)
  have haHiLen : aHi.length = 5 := by lia
  subst haEq
  let b := masterBodyBase isC0
  let sp := sp0 - 64#32
  have hspNat : sp.toNat = sp0.toNat - 64 := by
    change (sp0 - 64#32).toNat = sp0.toNat - 64
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; lia)]
    simp [BitVec.toNat_ofNat]
  have hsp4' : sp.toNat % 4 = 0 := by lia
  have hstk : ∀ o, o % 4 = 0 → o < 64 → isMegaStackWordAddr (masterCid isC0) (sp + w32 o) :=
    fun o h4 hlt => addr_off_stack (masterCid isC0) sp o (by lia) (by lia) hsp4' h4
  have haC : ∀ (k : Nat) (hk : k < 3),
      im0.readWord ((aPtr + w32 (4 * k)).extractLsb' 2 10) = [a0, a1, a2][k]'hk := fun k hk => by
    have hg := readWords_getElem im0 aPtr 3 k hk haHi
    rw [← hg]; simp only [haRead]; match k, hk with | 0, _ | 1, _ | 2, _ => rfl
  have ha0v : im0.readWord ((aPtr + 0#32).extractLsb' 2 10) = a0 := haC 0 (by decide)
  have ha1v : im0.readWord ((aPtr + 4#32).extractLsb' 2 10) = a1 := haC 1 (by decide)
  have ha2v : im0.readWord ((aPtr + 8#32).extractLsb' 2 10) = a2 := haC 2 (by decide)
  -- 1. mBodyInitOpsA (7 ops, x13-preserving)
  let imIA := ((im0.writeWord ((sp + 56#32).extractLsb' 2 10) mode).writeWord
    ((sp + 44#32).extractLsb' 2 10) ra).writeWord ((sp + 48#32).extractLsb' 2 10) dstPtr
  have hagIA : imemAgreeOutside im0 imIA (sp.toNat / 4 + 11) (sp.toNat / 4 + 15) :=
    imemAgreeOutside_trans
      (imemAgreeOutside_trans
        (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 56 (by lia)]; lia)
          (by rw [w32_add_nat_eq sp 56 (by lia)]; lia)
            (by rw [w32_add_nat_eq sp 56 (by lia)]; lia))
        (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 44 (by lia)]; lia)
          (by rw [w32_add_nat_eq sp 44 (by lia)]; lia)
            (by rw [w32_add_nat_eq sp 44 (by lia)]; lia)))
      (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 48 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 48 (by lia)]; lia)
          (by rw [w32_add_nat_eq sp 48 (by lia)]; lia))
  have haIA : ∀ o : Nat, o < 12 → imIA.readWord ((aPtr + w32 o).extractLsb' 2 10) =
      im0.readWord ((aPtr + w32 o).extractLsb' 2 10) := fun o ho => by
    apply hagIA
    rw [w32_extract_eq_of_add aPtr o (by lia)]
    rcases haDisj with h1 | h2
    · exact Or.inl (by lia)
    · exact Or.inr (by lia)
  have hldIA : MegaImemLoaded (masterCid isC0) imIA :=
    megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack
        (megaImemLoaded_writeWord_stack hld (hstk 56 (by decide) (by decide)))
        (hstk 44 (by decide) (by decide))) (hstk 48 (by decide) (by decide))
  obtain ⟨cIA, trIA, hcmIA', hblkIA', hpcIA, htrIA', hnpIA', h2IA, h8IA, h9IA, h3IA, h12IA⟩ :=
    run_blk_x13 (cert_mBodyInitA isC0) (by cases isC0 <;> decide) hpc hnt hnp hld
      (P := fun c => getSReg c .x2 = sp ∧ getSReg c .x8 = a0 ∧ getSReg c .x9 = a1 ∧
        getSReg c .x3 = a2 ∧ getSReg c .x12 = bPtr)
      (pre_addi_val (v := sp) hsp (w32_add_neg64 sp0 (by lia)) <|
       pre_sw (by sreg) (i64w 56 56#32) (hstk 56 (by decide) (by decide)) fun _ =>
       pre_sw (by sreg) (i64w 44 44#32) (hstk 44 (by decide) (by decide)) fun _ =>
       pre_sw (by sreg) (i64w 48 48#32) (hstk 48 (by decide) (by decide)) fun _ =>
       pre_lw (by sreg) (i64w 0 0#32) (addr_off_local aPtr 0 (by lia) ha4 (by decide)) fun _ =>
       pre_lw (by sreg) (i64w 4 4#32) (addr_off_local aPtr 4 (by lia) ha4 (by decide)) fun _ =>
       pre_lw (by sreg) (i64w 8 8#32) (addr_off_local aPtr 8 (by lia) ha4 (by decide)) fun _ =>
       trivial)
      (ev_addi (v := sp) hsp (w32_add_neg64 sp0 (by lia)) <|
       ev_sw (by sreg) (by sreg) (i64w 56 56#32) <|
       ev_sw (by sreg) (by sreg) (i64w 44 44#32) <|
       ev_sw (by sreg) (by sreg) (i64w 48 48#32) <|
       ev_lw (v := a0) (by sreg) (i64w 0 0#32) ((haIA 0 (by decide)).trans ha0v) <|
       ev_lw (v := a1) (by sreg) (i64w 4 4#32) ((haIA 4 (by decide)).trans ha1v) <|
       ev_lw (v := a2) (by sreg) (i64w 8 8#32) ((haIA 8 (by decide)).trans ha2v) <|
       ev_done ⟨by sreg, by sreg, by sreg, by sreg, by sreg⟩)
  have hpcIA' : cIA.pc = w32 (b + 0x12) := hpcIA.trans (by cases isC0 <;> decide)
  -- 2. mBodyInitOpsB (6 ops, x13-preserving)
  obtain ⟨cIB, trIB, hcmIB, hblkIB, hpcIB0, htrIB, hnpIB,
      h2IB, h8IB, h9IB, h3IB, h6IB, h7IB, h5IB, h12IB, h4IB, h26IB⟩ :=
    run_blk_x13 (cert_mBodyInitB isC0) (by cases isC0 <;> decide) hpcIA' htrIA' hnpIA' hldIA
      (P := fun c => getSReg c .x2 = sp ∧ getSReg c .x8 = a0 ∧ getSReg c .x9 = a1 ∧
        getSReg c .x3 = a2 ∧ getSReg c .x6 = 0#32 ∧ getSReg c .x7 = 0#32 ∧
        getSReg c .x5 = 0#32 ∧ getSReg c .x12 = bPtr ∧ getSReg c .x4 = sp ∧
        getSReg c .x26 = 8#32)
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      (ev_addi (v := 0#32) (by sreg) (by decide) <|
       ev_addi (v := 0#32) (by sreg) (by decide) <|
       ev_addi (v := 0#32) (by sreg) (by decide) <|
       ev_addi (v := sp) (by sreg) (by rw [i64w 0 0#32, BitVec.add_zero]) <|
       ev_addi (v := 8#32) (by sreg) (by decide) <|
       ev_nop <|
       ev_done ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg,
         by sreg, by sreg⟩)
  have hpcIB : cIB.pc = w32 (b + 0x28) := hpcIB0.trans (by cases isC0 <;> decide)
  -- 3. 8-iter mul3x8 loop (eliminates x13!)
  have hbReadIA : readWords imIA bPtr 8 = bs := by
    rw [← hbRead]
    apply readWords_eq_of_agreeOutside hagIA hbHi hb4
    rcases hbDisj with h1 | h2
    · exact Or.inl (by lia)
    · exact Or.inr (by lia)
  have hlp := mul3x8_loop_x13_exec isC0 cIB imIA a0 a1 a2 bPtr sp bs 0#32 0#32 0#32
    (by lia) (by lia) hpcIB htrIB hnpIB hldIA h8IB h9IB h3IB h6IB h7IB h5IB h12IB h4IB
    (by rw [hbLen]; exact h26IB)
    hb4 (by lia) (by rw [hbLen]; exact hbReadIA) (by lia) hsp4' (by lia)
    (by rw [hbLen]; rcases hbDisj with h1 | h2; exact Or.inl (by lia); exact Or.inr (by lia))
  rcases hrM : mul3Run a0 a1 a2 bs (0#32, 0#32, 0#32) with ⟨lLo, ⟨l8, l9, l10⟩⟩
  rw [hrM] at hlp
  dsimp only at hlp
  obtain ⟨trL, cL, imL, hcmL, hexL, hpcL, hntL, hnpL, hldL, hagL, hlLoRead, hspL, h6L, h7L, h5L⟩ :=
    hlp
  rw [h2IB] at hspL
  rw [hbLen] at hagL hlLoRead
  -- 4. mLoopEndOps (5 ops: sw 32,36,40(sp); lw x13, 56(sp); andi x13, x13, 4)
  let imF := ((imL.writeWord ((sp + 32#32).extractLsb' 2 10) l8).writeWord
    ((sp + 36#32).extractLsb' 2 10) l9).writeWord ((sp + 40#32).extractLsb' 2 10) l10
  have hldF : MegaImemLoaded (masterCid isC0) imF :=
    megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack
        (megaImemLoaded_writeWord_stack hldL (hstk 32 (by decide) (by decide)))
        (hstk 36 (by decide) (by decide))) (hstk 40 (by decide) (by decide))
  have hagLE : imemAgreeOutside imL imF (sp.toNat / 4 + 8) (sp.toNat / 4 + 11) :=
    imemAgreeOutside_trans
      (imemAgreeOutside_trans
        (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 32 (by lia)]; lia)
          (by rw [w32_add_nat_eq sp 32 (by lia)]; lia)
            (by rw [w32_add_nat_eq sp 32 (by lia)]; lia))
        (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 36 (by lia)]; lia)
          (by rw [w32_add_nat_eq sp 36 (by lia)]; lia)
            (by rw [w32_add_nat_eq sp 36 (by lia)]; lia)))
      (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 40 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 40 (by lia)]; lia)
          (by rw [w32_add_nat_eq sp 40 (by lia)]; lia))
  have hagAll : imemAgreeOutside im0 imF ((sp0.toNat - 64) / 4) (sp0.toNat / 4) := by
    rw [← hspNat]
    exact imemAgreeOutside_trans
      (imemAgreeOutside_trans (imemAgreeOutside_mono hagIA (by lia) (by lia))
        (imemAgreeOutside_mono hagL (Nat.le_refl _) (by lia)))
      (imemAgreeOutside_mono hagLE (by lia) (by lia))
  have hmodeF : imF.readWord ((sp + 56#32).extractLsb' 2 10) = mode := by
    rw [hagLE _ (Or.inr (by rw [w32_extract_eq_of_add sp 56 (by lia)]; lia)),
      hagL _ (Or.inr (by rw [w32_extract_eq_of_add sp 56 (by lia)]; lia))]
    dsimp only [imIA]
    rw [readWord_writeWord_of_ne_addr _ _ _ dstPtr
      (by rw [w32_add_nat_eq sp 48 (by lia)]; lia) (by rw [w32_add_nat_eq sp 56 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 48 (by lia), w32_add_nat_eq sp 56 (by lia)]; lia),
      readWord_writeWord_of_ne_addr _ _ _ ra
      (by rw [w32_add_nat_eq sp 44 (by lia)]; lia) (by rw [w32_add_nat_eq sp 56 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 44 (by lia), w32_add_nat_eq sp 56 (by lia)]; lia)]
    exact WordMem.readWord_writeWord_same _ _ _
  have hraF : imF.readWord ((sp + 44#32).extractLsb' 2 10) = ra := by
    rw [hagLE _ (Or.inr (by rw [w32_extract_eq_of_add sp 44 (by lia)]; lia)),
      hagL _ (Or.inr (by rw [w32_extract_eq_of_add sp 44 (by lia)]; lia))]
    dsimp only [imIA]
    rw [readWord_writeWord_of_ne_addr _ _ _ dstPtr
      (by rw [w32_add_nat_eq sp 48 (by lia)]; lia) (by rw [w32_add_nat_eq sp 44 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 48 (by lia), w32_add_nat_eq sp 44 (by lia)]; lia)]
    exact WordMem.readWord_writeWord_same _ _ _
  have hdstF : imF.readWord ((sp + 48#32).extractLsb' 2 10) = dstPtr := by
    rw [hagLE _ (Or.inr (by rw [w32_extract_eq_of_add sp 48 (by lia)]; lia)),
      hagL _ (Or.inr (by rw [w32_extract_eq_of_add sp 48 (by lia)]; lia))]
    exact WordMem.readWord_writeWord_same _ _ _
  have hLreadF : readWords imF sp 11 = lLo ++ [l8, l9, l10] := by
    rw [readWords_append imF sp 8 3 (by lia)]
    have h8eq : readWords imF sp 8 = lLo := by
      rw [← hlLoRead]
      exact readWords_eq_of_agreeOutside hagLE (by lia) hsp4' (Or.inl (Nat.le_refl _))
    have h3eq : readWords imF (sp + 32#32) 3 = [l8, l9, l10] := by
      have h32 : (sp + 32#32).toNat = sp.toNat + 32 := w32_add_nat_eq sp 32 (by lia)
      have h36 : sp + 32#32 + 4#32 = sp + 36#32 := by bv_omega
      have h40 : sp + 36#32 + 4#32 = sp + 40#32 := by bv_omega
      rw [readWords_cons imF (sp + 32#32) 2 (by lia), h36,
        readWords_cons imF (sp + 36#32) 1 (by rw [w32_add_nat_eq sp 36 (by lia)]; lia), h40,
        readWords_cons imF (sp + 40#32) 0 (by rw [w32_add_nat_eq sp 40 (by lia)]; lia)]
      have hl8 : imF.readWord ((sp + 32#32).extractLsb' 2 10) = l8 := by
        dsimp only [imF]
        rw [readWord_writeWord_of_ne_addr _ _ _ l10
          (by rw [w32_add_nat_eq sp 40 (by lia)]; lia) (by rw [w32_add_nat_eq sp 32 (by lia)]; lia)
          (by rw [w32_add_nat_eq sp 40 (by lia), w32_add_nat_eq sp 32 (by lia)]; lia),
          readWord_writeWord_of_ne_addr _ _ _ l9
          (by rw [w32_add_nat_eq sp 36 (by lia)]; lia) (by rw [w32_add_nat_eq sp 32 (by lia)]; lia)
          (by rw [w32_add_nat_eq sp 36 (by lia), w32_add_nat_eq sp 32 (by lia)]; lia)]
        exact WordMem.readWord_writeWord_same _ _ _
      have hl9 : imF.readWord ((sp + 36#32).extractLsb' 2 10) = l9 := by
        dsimp only [imF]
        rw [readWord_writeWord_of_ne_addr _ _ _ l10
          (by rw [w32_add_nat_eq sp 40 (by lia)]; lia) (by rw [w32_add_nat_eq sp 36 (by lia)]; lia)
          (by rw [w32_add_nat_eq sp 40 (by lia), w32_add_nat_eq sp 36 (by lia)]; lia)]
        exact WordMem.readWord_writeWord_same _ _ _
      have hl10 : imF.readWord ((sp + 40#32).extractLsb' 2 10) = l10 :=
        WordMem.readWord_writeWord_same _ _ _
      simp only [readWords, hl8, hl9, hl10]
    rw [h8eq, h3eq]
  obtain ⟨cLE, trLE, hcmLE', hblkLE', hpcLE, htrLE', hnpLE', hregLE'⟩ :=
    run_blk (cert_mLoopEnd isC0) hpcL hntL hnpL hldL
      (P := fun c => getSReg c .x2 = sp ∧ getSReg c .x13 = mode &&& 4#32)
      (pre_sw hspL (i64w 32 32#32) (hstk 32 (by decide) (by decide)) fun _ =>
       pre_sw (by sreg) (i64w 36 36#32) (hstk 36 (by decide) (by decide)) fun _ =>
       pre_sw (by sreg) (i64w 40 40#32) (hstk 40 (by decide) (by decide)) fun _ =>
       pre_lw (by sreg) (i64w 56 56#32) (addr_off_local sp 56 (by lia) hsp4' (by decide)) fun _ =>
       ⟨trivial, trivial⟩)
      (ev_sw hspL h6L (i64w 32 32#32) <|
       ev_sw (by sreg) (by sreg) (i64w 36 36#32) <|
       ev_sw (by sreg) (by sreg) (i64w 40 40#32) <|
       ev_lw (v := mode) (by sreg) (i64w 56 56#32) hmodeF <|
       ev_andi (v := mode &&& 4#32) (by sreg) (by rw [i64w 4 4#32]) <|
       ev_done ⟨by sreg, by sreg⟩)
  have hpcLE' : cLE.pc = w32 (b + 0x9c) := hpcLE.trans (by cases isC0 <;> decide)
  -- 5. Conditional wait/clear barrier (0x9c..0xac -> masterRedBase isC0)
  obtain ⟨trW, cW, hcmW, hexW, hpcW, htrW, hnpW, hspW⟩ :=
    masterCore_lo3_barrier_exec isC0 cLE imF sp mode hpcLE' htrLE' hnpLE' hldF hregLE'
  -- 6. Apply montRed8_exec
  have hmul3 := mul3Run_exact a0 a1 a2 bs 0#32 0#32 0#32
  rw [hrM] at hmul3
  dsimp only at hmul3
  have hLlen : (lLo ++ [l8, l9, l10]).length = 11 := by simp [hmul3.1, hbLen]
  have hAB : words32Nat (lLo ++ [l8, l9, l10]) +
      2 ^ 96 * words32Nat (slaveProdWords aHi bs) =
      words32Nat (a0 :: a1 :: a2 :: aHi) * words32Nat bs := by
    rw [hmul3.2, words32Nat_slaveProdWords haHiLen hbLen]
    simp only [words32Nat, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat, Nat.zero_mod]
    have hpow : (2 ^ 32 : Nat) * (2 ^ 32 * (2 ^ 32 * words32Nat aHi)) = 2 ^ 96 * words32Nat aHi :=
      by
      have : (2 ^ 32 : Nat) * (2 ^ 32 * 2 ^ 32) = 2 ^ 96 := by decide
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, this]
    grind
  obtain ⟨trR, c1, u0, u1, u2, u3, u4, u5, u6, u7, carry, hcmR, hexR, hpc1, hnt1, hnp1,
    h2_1, h1_1, h10_1, h8_1, h9_1, h3_1, h4_1, h26_1, h27_1, h11_1, h12_1, h14_1,
    hc01, hlt2p, hmod⟩ :=
    montRed8_exec isC0 cW imF sp ra dstPtr (lLo ++ [l8, l9, l10]) (slaveProdWords aHi bs)
      (words32Nat (a0 :: a1 :: a2 :: aHi)) (words32Nat bs) hLlen (slaveProdWords_length aHi bs)
      haLt hbLt hAB hpcW htrW hnpW hldF hspW hsp4' (by lia) hLreadF hraF hdstF
  have hrun := (ct (ct ((hblkIA'.trans hblkIB).trans hexL) hblkLE') hexW).trans hexR
  refine ⟨_, c1, imF, u0, u1, u2, u3, u4, u5, u6, u7, carry, ?_, hrun, hpc1, hnt1, hnp1, hldF,
    hagAll, hmodeF, h2_1, h1_1, h10_1, h8_1, h9_1, h3_1, h4_1, h26_1, h27_1, h11_1, h12_1, h14_1,
    hc01, hlt2p, hmod⟩
  rw [commProj_append, commProj_append, commProj_append, commProj_append, commProj_append,
    hcmIA', hcmIB, hcmL, hcmLE', hcmW, hcmR]
  simp only [List.nil_append, List.drop_succ_cons, List.drop_zero]

theorem masterCore_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra mode : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = w32 (masterBodyBase isC0))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr)
    (ha2 : getSReg c0 .x12 = bPtr) (h5 : getSReg c0 .x5 = mode)
    (hspLo : megaImageBytes (masterCid isC0) + 64 ≤ sp0.toNat)
    (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (haDisj : aPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    let waitTr : List BioIoOp :=
      if (mode &&& 4#32) ≠ 0#32 then
        [.evWait ((masterWaitMask isC0).setWidth 32), .evClr (masterWaitMask isC0)]
      else []
    ∃ tr c1 im1 u0 u1 u2 u3 u4 u5 u6 u7 carry,
      commProj tr = waitTr ++ H.map (.fifoPop (masterFid isC0)) ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + 0x280) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded (masterCid isC0) im1 ∧
      imemAgreeOutside im0 im1 ((sp0.toNat - 64) / 4) (sp0.toNat / 4) ∧
      im1.readWord (((sp0 - 64#32) + 56#32).extractLsb' 2 10) = mode ∧
      getSReg c1 .x2 = sp0 - 64#32 ∧ getSReg c1 .x1 = ra ∧ getSReg c1 .x10 = dstPtr ∧
      getSReg c1 .x8 = u0 ∧ getSReg c1 .x9 = u1 ∧ getSReg c1 .x3 = u2 ∧ getSReg c1 .x4 = u3 ∧
      getSReg c1 .x26 = u4 ∧ getSReg c1 .x27 = u5 ∧ getSReg c1 .x11 = u6 ∧ getSReg c1 .x12 = u7 ∧
      getSReg c1 .x14 = carry ∧ (carry = 0#32 ∨ carry = 1#32) ∧
      words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256 ∧
      (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256 =
        montMul (words32Nat as) (words32Nat bs) := by
  obtain ⟨tr, c1, im1, u0, u1, u2, u3, u4, u5, u6, u7, carry, hcm, hex, hrest⟩ :=
    masterCore_lo3_exec isC0 c0 im0 dstPtr aPtr bPtr sp0 ra mode as bs haLen hbLen haLt hbLt
      hpc hnt hnp hld hsp hra ha0 ha1 ha2 h5 hspLo hsp4 hspHi ha4 (by lia)
      (readWords_take3 haHi haRead)
      (by rcases haDisj with h1 | h2; exact Or.inl (by lia); exact Or.inr h2)
      hb4 hbHi hbRead hbDisj
  exact ⟨tr, c1, im1, u0, u1, u2, u3, u4, u5, u6, u7, carry, hcm,
    hex.conseq (fun c im hc => ⟨⟨getSReg c0 .x13, by rw [hc.1]; cases c0; rfl⟩, hc.2⟩)
      (fun _ _ h => h), hrest⟩

/-! ## 3. Core 2 Master Entrypoints (`0x300` & `0x338`) -/

private theorem c2_master_tail_exec (c0 : CSt) (im0 : Imem)
    (dstPtr sp0 ra u0 u1 u2 u3 u4 u5 u6 u7 carry : W32)
    (hc01 : carry = 0#32 ∨ carry = 1#32)
    (hlt2p : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256)
    (hpc : c0.pc = w32 0x668) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0)
    (hsp : getSReg c0 .x2 = sp0 - 64#32) (hspLo : 64 ≤ sp0.toNat) (hspHi : sp0.toNat ≤ 0x1000)
    (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr)
    (h8 : getSReg c0 .x8 = u0) (h9 : getSReg c0 .x9 = u1) (h3 : getSReg c0 .x3 = u2)
    (h4 : getSReg c0 .x4 = u3) (h26 : getSReg c0 .x26 = u4) (h27 : getSReg c0 .x27 = u5)
    (h11 : getSReg c0 .x11 = u6) (h12 : getSReg c0 .x12 = u7) (h14 : getSReg c0 .x14 = carry)
    (hdLo : megaImageBytes 2 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    let val := (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256
    ∃ tr c1 im1,
      commProj tr = [.evSet 0x100#24] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8 val ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  have hspBack : (sp0 - 64#32) + 64#32 = sp0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; lia)]
    simp [BitVec.toNat_ofNat]
    lia
  obtain ⟨cE, trE, hcmE, hblkE, hpcE, htrE, hnpE, hregE⟩ :=
    run_blk cert_c2Epi hpc hnt hnp hld
      (P := fun c => getSReg c .x2 = sp0 ∧ getSReg c .x1 = ra ∧ getSReg c .x10 = dstPtr ∧
        getSReg c .x8 = u0 ∧ getSReg c .x9 = u1 ∧ getSReg c .x3 = u2 ∧
        getSReg c .x4 = u3 ∧ getSReg c .x26 = u4 ∧ getSReg c .x27 = u5 ∧
        getSReg c .x11 = u6 ∧ getSReg c .x12 = u7 ∧ getSReg c .x14 = carry)
      ⟨trivial, trivial, trivial, trivial⟩
      (ev_addi (v := sp0) hsp (by rw [i64w 64 64#32]; exact hspBack) <|
       ev_addi (v := 0x100#32) (by sreg) (by decide) <|
       ev_evSet (v := 0x100#32) (ev := 0x100#24) (by sreg) (by decide) <|
       ev_done ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg,
         by sreg, by sreg, by sreg, by sreg⟩)
  have hjmp := coreIoExec_jal_tgt 2 0x670 .x0 (-1164) 2 (w32 (csubBase false)) (w32 0x672)
    cert_c2EpiJmp (by decide) (by decide) (by decide) cE im0 (hpcE.trans (by decide)) htrE hnpE hld
  let cJ := { setSReg cE .x0 (w32 0x672) with pc := w32 (csubBase false) }
  have hgetJ : ∀ r, getSReg cJ r = getSReg cE r := fun r => by simp [cJ, setSReg, getSReg_with_pc]
  obtain ⟨trC, c1, im1, hcmC, hexC, hpc1, hnt1, hnp1, hld1, hagC, hrdC, h1_1, h2_1⟩ :=
    csubPReg_exec false cJ im0 dstPtr ra u0 u1 u2 u3 u4 u5 u6 u7 carry hc01 hlt2p
      rfl htrE hnpE hld ((hgetJ .x10).trans hregE.2.2.1) ((hgetJ .x1).trans hregE.2.1) hraEven
      ((hgetJ .x8).trans hregE.2.2.2.1) ((hgetJ .x9).trans hregE.2.2.2.2.1)
      ((hgetJ .x3).trans hregE.2.2.2.2.2.1) ((hgetJ .x4).trans hregE.2.2.2.2.2.2.1)
      ((hgetJ .x26).trans hregE.2.2.2.2.2.2.2.1) ((hgetJ .x27).trans hregE.2.2.2.2.2.2.2.2.1)
      ((hgetJ .x11).trans hregE.2.2.2.2.2.2.2.2.2.1)
        ((hgetJ .x12).trans hregE.2.2.2.2.2.2.2.2.2.2.1)
      ((hgetJ .x14).trans hregE.2.2.2.2.2.2.2.2.2.2.2) hdLo hd4 hdHi
  rw [(hgetJ .x2).trans hregE.1] at h2_1
  exact ⟨_, c1, im1,
    by rw [commProj_append, commProj_append, hcmE, hcmC,
      show commProj [(0x670#32, .pure)] = [] from rfl, List.append_nil, List.append_nil],
    ct (ct hblkE hjmp) hexC, hpc1, hnt1, hnp1, hld1, hagC, hrdC, h1_1, h2_1⟩

theorem c2_fe_mul_2c_master_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = w32 0x300) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 2 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 2 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (haDisj : aPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr =
        (as.drop 3 ++ bs).map (.fifoPush 1) ++
        [.evWait 0x200#32, .evClr 0x200#24] ++
        H.map (.fifoPop 1) ++ [.evSet 0x100#24] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8 (montMul (words32Nat as) (words32Nat bs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h5D, hfrD⟩ :=
    masterDisp_exec false 0x300 4 (cert_mDispA false) (cert_mDispB false) c0 im0 aPtr bPtr as bs
      haLen hbLen hpc hnt hnp hld ha1 ha2 ha4 haHi haRead hb4 hbHi hbRead
  have hjmp := coreIoExec_jal_tgt 2 0x336 .x0 6 2 (w32 (masterBodyBase false)) (w32 0x338)
    cert_c2DispJmp (by decide) (by decide) (by decide) cD im0 hpcD hntD hnpD hld
  let cJ := { setSReg cD .x0 (w32 0x338) with pc := w32 (masterBodyBase false) }
  have hgetJ : ∀ r, getSReg cJ r = getSReg cD r := fun r => by simp [cJ, setSReg, getSReg_with_pc]
  obtain ⟨trM, cM, imM, u0, u1, u2, u3, u4, u5, u6, u7, carry, hcmM, hexM, hpcM, hntM, hnpM,
    hldM, hagM, _, h2M, h1M, h10M, h8M, h9M, h3M, h4M, h26M, h27M, h11M, h12M, h14M,
    hc01, hlt2p, hmod⟩ :=
    masterCore_exec false cJ im0 dstPtr aPtr bPtr sp0 ra 4#32 as bs haLen hbLen haLt hbLt rfl hntD
      hnpD hld
      ((hgetJ .x2).trans ((hfrD .x2 (by decide) (by decide)).trans hsp))
      ((hgetJ .x1).trans ((hfrD .x1 (by decide) (by decide)).trans hra))
      ((hgetJ .x10).trans ((hfrD .x10 (by decide) (by decide)).trans ha0))
      ((hgetJ .x11).trans ((hfrD .x11 (by decide) (by decide)).trans ha1))
      ((hgetJ .x12).trans ((hfrD .x12 (by decide) (by decide)).trans ha2))
      ((hgetJ .x5).trans h5D) hspLo hsp4 hspHi ha4 haHi haRead haDisj hb4 hbHi hbRead hbDisj
  obtain ⟨trT, c1, im1, hcmT, hexT, hpc1, hnt1, hnp1, hld1, hagT, hrdT, h1_1, h2_1⟩ :=
    c2_master_tail_exec cM imM dstPtr sp0 ra u0 u1 u2 u3 u4 u5 u6 u7 carry hc01 hlt2p
      hpcM hntM hnpM hldM h2M (by lia) hspHi h1M hraEven h10M h8M h9M h3M h4M h26M h27M
      h11M h12M h14M hdLo hd4 hdHi
  rw [hmod] at hrdT
  refine ⟨_, c1, im1, ?_,
    ((hexD.trans (hjmp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, hld1, fun idx hspOut hdOut => (hagT idx hdOut).trans (hagM idx hspOut),
    hrdT, h1_1, h2_1⟩
  rw [commProj_append, commProj_append, commProj_append, hcmD, hcmM, hcmT,
    ite_eq_left (by decide : (4#32 &&& 4#32 : W32) ≠ 0#32)]
  simp only [commProj, BioIoOp.isComm, masterFid, masterWaitMask, Bool.false_eq_true, ↓reduceIte,
    show BitVec.setWidth 32 (0x200#24 : BitVec 24) = 0x200#32 from rfl,
    List.append_nil, List.append_assoc]

theorem c2_fe_mul_2c_nodisp_master_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = w32 0x338) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 2 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 2 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (haDisj : aPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr = [.evWait 0x200#32, .evClr 0x200#24] ++ H.map (.fifoPop 1) ++ [.evSet 0x100#24] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8 (montMul (words32Nat as) (words32Nat bs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  obtain ⟨c0', tr0, hcm0, hblk0, hpc0, htr0, hnp0, hreg0⟩ :=
    run_blk cert_c2NodispInit hpc hnt hnp hld
      (P := fun c => getSReg c .x2 = sp0 ∧ getSReg c .x1 = ra ∧ getSReg c .x10 = dstPtr ∧
        getSReg c .x11 = aPtr ∧ getSReg c .x12 = bPtr ∧ getSReg c .x5 = 4#32)
      ⟨trivial, trivial, trivial⟩
      (ev_addi (v := 4#32) (by sreg) (by decide) <| ev_nop <|
       ev_done ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg⟩)
  obtain ⟨trM, cM, imM, u0, u1, u2, u3, u4, u5, u6, u7, carry, hcmM, hexM, hpcM, hntM, hnpM,
    hldM, hagM, _, h2M, h1M, h10M, h8M, h9M, h3M, h4M, h26M, h27M, h11M, h12M, h14M,
    hc01, hlt2p, hmod⟩ :=
    masterCore_exec false c0' im0 dstPtr aPtr bPtr sp0 ra 4#32 as bs haLen hbLen haLt hbLt
      (hpc0.trans (by decide)) htr0 hnp0 hld hreg0.1 hreg0.2.1 hreg0.2.2.1 hreg0.2.2.2.1
      hreg0.2.2.2.2.1 hreg0.2.2.2.2.2 hspLo hsp4 hspHi ha4 haHi haRead haDisj hb4 hbHi hbRead hbDisj
  obtain ⟨trT, c1, im1, hcmT, hexT, hpc1, hnt1, hnp1, hld1, hagT, hrdT, h1_1, h2_1⟩ :=
    c2_master_tail_exec cM imM dstPtr sp0 ra u0 u1 u2 u3 u4 u5 u6 u7 carry hc01 hlt2p
      hpcM hntM hnpM hldM h2M (by lia) hspHi h1M hraEven h10M h8M h9M h3M h4M h26M h27M
      h11M h12M h14M hdLo hd4 hdHi
  rw [hmod] at hrdT
  refine ⟨_, c1, im1, ?_, ct (ct hblk0 hexM) hexT, hpc1, hnt1, hnp1, hld1,
    fun idx hspOut hdOut => (hagT idx hdOut).trans (hagM idx hspOut), hrdT, h1_1, h2_1⟩
  rw [commProj_append, commProj_append, hcm0, hcmM, hcmT,
    ite_eq_left (by decide : (4#32 &&& 4#32 : W32) ≠ 0#32)]
  simp only [masterFid, masterWaitMask, List.nil_append, List.append_assoc]
  rfl

/-! ## 4. Core 0 Master Mode-0 Entrypoints (`0x1c8` & `0x200`) -/

private theorem c0_master_mode0_tail_exec (c0 : CSt) (im0 : Imem)
    (dstPtr sp0 ra mode u0 u1 u2 u3 u4 u5 u6 u7 carry : W32)
    (hmode0 : mode &&& 3#32 = 0#32)
    (hc01 : carry = 0#32 ∨ carry = 1#32)
    (hlt2p : words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256 < 2 * p256)
    (hpc : c0.pc = w32 0x570) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0 - 64#32) (hspLo : 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat ≤ 0x1000)
    (hmodeVal : im0.readWord (((sp0 - 64#32) + 56#32).extractLsb' 2 10) = mode)
    (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr)
    (h8 : getSReg c0 .x8 = u0) (h9 : getSReg c0 .x9 = u1) (h3 : getSReg c0 .x3 = u2)
    (h4 : getSReg c0 .x4 = u3) (h26 : getSReg c0 .x26 = u4) (h27 : getSReg c0 .x27 = u5)
    (h11 : getSReg c0 .x11 = u6) (h12 : getSReg c0 .x12 = u7) (h14 : getSReg c0 .x14 = carry)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    let val := (words32Nat [u0, u1, u2, u3, u4, u5, u6, u7] + carry.toNat * 2 ^ 256) % p256
    ∃ tr c1 im1,
      commProj tr = [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = natToWords32 8 val ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  have hspNat : (sp0 - 64#32).toNat = sp0.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; lia)]
    simp [BitVec.toNat_ofNat]
  have hspBack : (sp0 - 64#32) + 64#32 = sp0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hspNat]
    simp [BitVec.toNat_ofNat]
    lia
  obtain ⟨cD, trD, hcmD, hblkD, hpcD, htrD, hnpD, hregD⟩ :=
    run_blk cert_c0ModeDispA hpc hnt hnp hld
      (P := fun c => getSReg c .x15 = 0#32 ∧ getSReg c .x13 = 2#32 ∧ getSReg c .x2 = sp0 ∧
        getSReg c .x1 = ra ∧ getSReg c .x10 = dstPtr ∧ getSReg c .x8 = u0 ∧
        getSReg c .x9 = u1 ∧ getSReg c .x3 = u2 ∧ getSReg c .x4 = u3 ∧
        getSReg c .x26 = u4 ∧ getSReg c .x27 = u5 ∧ getSReg c .x11 = u6 ∧
        getSReg c .x12 = u7 ∧ getSReg c .x14 = carry)
      (pre_lw hsp (i64w 56 56#32) (addr_off_local (sp0 - 64#32) 56 (by lia) (by lia) (by decide))
        fun _ => ⟨trivial, trivial, trivial, trivial⟩)
      (ev_lw (v := mode) hsp (i64w 56 56#32) hmodeVal <|
       ev_addi (v := sp0) (by sreg) (by rw [i64w 64 64#32]; exact hspBack) <|
       ev_andi (v := 0#32) (by sreg) (by rw [i64w 3 3#32]; exact hmode0) <|
       ev_addi (v := 2#32) (by sreg) (by decide) <|
       ev_done ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg,
         by sreg, by sreg, by sreg, by sreg, by sreg, by sreg⟩)
  have hbr2 := coreIoExec_branch_tgt 0 0x578 0 .x15 .x13 16 4 (w32 0x588) (w32 0x57c)
    cert_c0ModeBr2 (by decide) (by decide) (by decide) cD im0 (hpcD.trans (by decide)) htrD hnpD hld
  have hc2 : branchCond 0 (getSReg cD .x15) (getSReg cD .x13) = false := by
    rw [hregD.1, hregD.2.1]
    rfl
  let cA := { cD with pc := w32 0x57c }
  have hbr2' : CoreIoExec 0 [(w32 0x578, .pure)] (fun c im => c = cD ∧ im = im0)
      (fun c im => c = cA ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by simpa [hc2, cA] using hbr2
  obtain ⟨cA1, trA, hcmA, hblkA, hpcA, htrA, hnpA, hregA⟩ :=
    run_blk cert_c0ModeAck (c := cA) rfl htrD hnpD hld
      (P := fun c => getSReg c .x15 = 0#32 ∧ getSReg c .x2 = sp0 ∧ getSReg c .x1 = ra ∧
        getSReg c .x10 = dstPtr ∧ getSReg c .x8 = u0 ∧ getSReg c .x9 = u1 ∧
        getSReg c .x3 = u2 ∧ getSReg c .x4 = u3 ∧ getSReg c .x26 = u4 ∧
        getSReg c .x27 = u5 ∧ getSReg c .x11 = u6 ∧ getSReg c .x12 = u7 ∧
        getSReg c .x14 = carry)
      ⟨trivial, trivial, trivial⟩
      (ev_addi (v := 64#32) (by sreg) (by decide) <|
       ev_evSet (v := 64#32) (ev := 0x40#24) (by sreg) (by decide) <|
       ev_done ⟨by rw [gr_pc, gr_ne' _ rfl, getSReg_with_pc]; exact hregD.1,
         by
           rw [gr_pc, gr_ne' _ rfl, getSReg_with_pc]
           exact hregD.2.2.1,
         by
           rw [gr_pc, gr_ne' _ rfl, getSReg_with_pc]
           exact hregD.2.2.2.1,
         by
           rw [gr_pc, gr_ne' _ rfl, getSReg_with_pc]
           exact hregD.2.2.2.2.1,
         by
           rw [gr_pc, gr_ne' _ rfl, getSReg_with_pc]
           exact hregD.2.2.2.2.2.1,
         by
           rw [gr_pc, gr_ne' _ rfl, getSReg_with_pc]
           exact hregD.2.2.2.2.2.2.1,
         by
           rw [gr_pc, gr_ne' _ rfl, getSReg_with_pc]
           exact hregD.2.2.2.2.2.2.2.1,
         by
           rw [gr_pc, gr_ne' _ rfl, getSReg_with_pc]
           exact hregD.2.2.2.2.2.2.2.2.1,
         by
           rw [gr_pc, gr_ne' _ rfl, getSReg_with_pc]
           exact hregD.2.2.2.2.2.2.2.2.2.1,
         by
           rw [gr_pc, gr_ne' _ rfl, getSReg_with_pc]
           exact hregD.2.2.2.2.2.2.2.2.2.2.1,
         by
           rw [gr_pc, gr_ne' _ rfl, getSReg_with_pc]
           exact hregD.2.2.2.2.2.2.2.2.2.2.2.1,
         by
           rw [gr_pc, gr_ne' _ rfl, getSReg_with_pc]
           exact hregD.2.2.2.2.2.2.2.2.2.2.2.2.1,
         by
           rw [gr_pc, gr_ne' _ rfl, getSReg_with_pc]
           exact hregD.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
  have hbr0 := coreIoExec_branch_tgt 0 0x582 0 .x15 .x0 (-1110) 4 (w32 (csubBase true)) (w32 0x586)
    cert_c0ModeBr0 (by decide) (by decide) (by decide) cA1 im0 (hpcA.trans (by decide)) htrA hnpA
      hld
  have hc0 : branchCond 0 (getSReg cA1 .x15) (getSReg cA1 .x0) = true := by
    rw [hregA.1]
    rfl
  let cC := { cA1 with pc := w32 (csubBase true) }
  have hbr0' : CoreIoExec 0 [(w32 0x582, .pure)] (fun c im => c = cA1 ∧ im = im0)
      (fun c im => c = cC ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by simpa [hc0, cC] using hbr0
  obtain ⟨trC, c1, im1, hcmC, hexC, hpc1, hnt1, hnp1, hld1, hagC, hrdC, h1_1, h2_1⟩ :=
    csubPReg_exec true cC im0 dstPtr ra u0 u1 u2 u3 u4 u5 u6 u7 carry hc01 hlt2p
      rfl htrA hnpA hld (by rw [getSReg_with_pc]; exact hregA.2.2.2.1)
      (by rw [getSReg_with_pc]; exact hregA.2.2.1) hraEven
      (by rw [getSReg_with_pc]; exact hregA.2.2.2.2.1)
      (by rw [getSReg_with_pc]; exact hregA.2.2.2.2.2.1)
        (by rw [getSReg_with_pc]; exact hregA.2.2.2.2.2.2.1)
      (by rw [getSReg_with_pc]; exact hregA.2.2.2.2.2.2.2.1)
        (by rw [getSReg_with_pc]; exact hregA.2.2.2.2.2.2.2.2.1)
      (by rw [getSReg_with_pc]; exact hregA.2.2.2.2.2.2.2.2.2.1)
        (by rw [getSReg_with_pc]; exact hregA.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [getSReg_with_pc]; exact hregA.2.2.2.2.2.2.2.2.2.2.2.1)
        (by rw [getSReg_with_pc]; exact hregA.2.2.2.2.2.2.2.2.2.2.2.2)
      hdLo hd4 hdHi
  rw [show getSReg cC .x2 = sp0 from (getSReg_with_pc ..).trans hregA.2.1] at h2_1
  exact ⟨_, c1, im1,
    by rw [commProj_append, commProj_append, commProj_append, commProj_append, hcmD, hcmA, hcmC]
       simp only [commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte, List.nil_append,
         List.append_nil],
    ct (ct (ct (ct hblkD hbr2') hblkA) hbr0') hexC, hpc1, hnt1, hnp1, hld1, hagC, hrdC, h1_1, h2_1⟩

theorem c0_fe_mul_2c_master_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = w32 0x1c8) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 0 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (haDisj : aPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr =
        (as.drop 3 ++ bs).map (.fifoPush 0) ++
        [.evWait 0x80#32, .evClr 0x80#24] ++
        H.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8 (montMul (words32Nat as) (words32Nat bs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, h5D, hfrD⟩ :=
    masterDisp_exec true 0x1c8 4 (cert_mDispA true) (cert_mDispB true) c0 im0 aPtr bPtr as bs
      haLen hbLen hpc hnt hnp hld ha1 ha2 ha4 haHi haRead hb4 hbHi hbRead
  have hjmp := coreIoExec_jal_tgt 0 0x1fe .x0 70 2 (w32 (masterBodyBase true)) (w32 0x200)
    cert_c0DispJmp (by decide) (by decide) (by decide) cD im0 hpcD hntD hnpD hld
  let cJ := { setSReg cD .x0 (w32 0x200) with pc := w32 (masterBodyBase true) }
  have hgetJ : ∀ r, getSReg cJ r = getSReg cD r := fun r => by simp [cJ, setSReg, getSReg_with_pc]
  obtain ⟨trM, cM, imM, u0, u1, u2, u3, u4, u5, u6, u7, carry, hcmM, hexM, hpcM, hntM, hnpM,
    hldM, hagM, hmodeM, h2M, h1M, h10M, h8M, h9M, h3M, h4M, h26M, h27M, h11M, h12M, h14M,
    hc01, hlt2p, hmod⟩ :=
    masterCore_exec true cJ im0 dstPtr aPtr bPtr sp0 ra 4#32 as bs haLen hbLen haLt hbLt rfl hntD
      hnpD hld
      ((hgetJ .x2).trans ((hfrD .x2 (by decide) (by decide)).trans hsp))
      ((hgetJ .x1).trans ((hfrD .x1 (by decide) (by decide)).trans hra))
      ((hgetJ .x10).trans ((hfrD .x10 (by decide) (by decide)).trans ha0))
      ((hgetJ .x11).trans ((hfrD .x11 (by decide) (by decide)).trans ha1))
      ((hgetJ .x12).trans ((hfrD .x12 (by decide) (by decide)).trans ha2))
      ((hgetJ .x5).trans h5D) hspLo hsp4 hspHi ha4 haHi haRead haDisj hb4 hbHi hbRead hbDisj
  obtain ⟨trT, c1, im1, hcmT, hexT, hpc1, hnt1, hnp1, hld1, hagT, hrdT, h1_1, h2_1⟩ :=
    c0_master_mode0_tail_exec cM imM dstPtr sp0 ra 4#32 u0 u1 u2 u3 u4 u5 u6 u7 carry
      (by decide) hc01 hlt2p hpcM hntM hnpM hldM h2M (by lia) hsp4 hspHi hmodeM h1M hraEven h10M
      h8M h9M h3M h4M h26M h27M h11M h12M h14M hdLo hd4 hdHi
  rw [hmod] at hrdT
  refine ⟨_, c1, im1, ?_,
    ((hexD.trans (hjmp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, hld1, fun idx hspOut hdOut => (hagT idx hdOut).trans (hagM idx hspOut),
    hrdT, h1_1, h2_1⟩
  rw [commProj_append, commProj_append, commProj_append, hcmD, hcmM, hcmT,
    ite_eq_left (by decide : (4#32 &&& 4#32 : W32) ≠ 0#32)]
  simp only [commProj, BioIoOp.isComm, masterFid, masterWaitMask, Bool.false_eq_true, ↓reduceIte,
    show BitVec.setWidth 32 (0x80#24 : BitVec 24) = 0x80#32 from rfl,
    List.append_nil, List.append_assoc]

theorem c0_fe_mul_2c_nodisp_master_lo3_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = w32 0x200) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 0 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 12 ≤ 0x1000)
    (haRead : readWords im0 aPtr 3 = as.take 3)
    (haDisj : aPtr.toNat + 12 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr = H.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8 (montMul (words32Nat as) (words32Nat bs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  obtain ⟨c0', tr0, hcm0, hblk0, hpc0, htr0, hnp0, hreg0⟩ :=
    run_blk_x13 cert_c0Nodisp0 (by decide) hpc hnt hnp hld
      (P := fun c => getSReg c .x2 = sp0 ∧ getSReg c .x1 = ra ∧ getSReg c .x10 = dstPtr ∧
        getSReg c .x11 = aPtr ∧ getSReg c .x12 = bPtr ∧ getSReg c .x5 = 0#32)
      ⟨trivial, trivial⟩
      (ev_addi (v := 0#32) (by sreg) (by decide) <|
       ev_done ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg⟩)
  have hpc0' : c0'.pc = 0x202#32 := hpc0.trans (by decide)
  let cJ := { setSReg c0' .x0 (w32 0x204) with pc := w32 (masterBodyBase true) }
  have hjmp : CoreIoExec 0 [(0x202#32, .pure)]
      (fun c im => (∃ v, c = setSReg c0' .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cJ .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 0 0x202 .x0 66 2 (w32 (masterBodyBase true)) (w32 0x204)
      cert_c0Nodisp0Jmp (by decide) (by decide) (by decide) (setSReg c0' .x13 v) im0
      (by rw [setSReg_pc, hpc0']) (by rw [setSReg_trapped, htr0])
      (by rw [setSReg_pendingWb, hnp0]) hld
    exact h1.conseq (fun _ _ h => h)
      (fun _ _ h => ⟨⟨v, by rw [h.1]; dsimp only [cJ]; simp only [setSReg]⟩, h.2.1⟩)
  have hgetJ : ∀ r, getSReg cJ r = getSReg c0' r := fun r => by simp [cJ, setSReg, getSReg_with_pc]
  obtain ⟨trM, cM, imM, u0, u1, u2, u3, u4, u5, u6, u7, carry, hcmM, hexM, hpcM, hntM, hnpM,
    hldM, hagM, hmodeM, h2M, h1M, h10M, h8M, h9M, h3M, h4M, h26M, h27M, h11M, h12M, h14M,
    hc01, hlt2p, hmod⟩ :=
    masterCore_lo3_exec true cJ im0 dstPtr aPtr bPtr sp0 ra 0#32 as bs haLen hbLen haLt hbLt
      rfl htr0 hnp0 hld
      ((hgetJ .x2).trans hreg0.1) ((hgetJ .x1).trans hreg0.2.1) ((hgetJ .x10).trans hreg0.2.2.1)
      ((hgetJ .x11).trans hreg0.2.2.2.1) ((hgetJ .x12).trans hreg0.2.2.2.2.1)
      ((hgetJ .x5).trans hreg0.2.2.2.2.2) hspLo hsp4 hspHi ha4 haHi haRead haDisj hb4 hbHi hbRead
        hbDisj
  obtain ⟨trT, c1, im1, hcmT, hexT, hpc1, hnt1, hnp1, hld1, hagT, hrdT, h1_1, h2_1⟩ :=
    c0_master_mode0_tail_exec cM imM dstPtr sp0 ra 0#32 u0 u1 u2 u3 u4 u5 u6 u7 carry
      (by decide) hc01 hlt2p hpcM hntM hnpM hldM h2M (by lia) hsp4 hspHi hmodeM h1M hraEven h10M
      h8M h9M h3M h4M h26M h27M h11M h12M h14M hdLo hd4 hdHi
  rw [hmod] at hrdT
  refine ⟨_, c1, im1, ?_, ct ((hblk0.trans hjmp).trans hexM) hexT,
    hpc1, hnt1, hnp1, hld1, fun idx hspOut hdOut => (hagT idx hdOut).trans (hagM idx hspOut),
    hrdT, h1_1, h2_1⟩
  rw [commProj_append, commProj_append, commProj_append, hcm0, hcmM, hcmT,
    ite_eq_right (by decide : ¬ ((0#32 &&& 4#32 : W32) ≠ 0#32))]
  simp only [commProj, BioIoOp.isComm, masterFid, Bool.false_eq_true, ↓reduceIte,
    List.nil_append]

theorem c0_fe_mul_2c_nodisp_master_exec (c0 : CSt) (im0 : Imem)
    (dstPtr aPtr bPtr sp0 ra : W32) (as bs : L32)
    (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haLt : words32Nat as < p256) (hbLt : words32Nat bs < p256)
    (hpc : c0.pc = w32 0x200) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEven : ra &&& ~~~1#32 = ra)
    (ha0 : getSReg c0 .x10 = dstPtr) (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes 0 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 0 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 =
      0) (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRead : readWords im0 aPtr 8 =
      as)
    (haDisj : aPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRead : readWords im0 bPtr 8 =
      bs)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    let H := slaveProdWords (as.drop 3) bs
    ∃ tr c1 im1,
      commProj tr = H.map (.fifoPop 0) ++ [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = natToWords32 8 (montMul (words32Nat as) (words32Nat bs)) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  obtain ⟨tr, c1, im1, hcm, hex, hrest⟩ :=
    c0_fe_mul_2c_nodisp_master_lo3_exec c0 im0 dstPtr aPtr bPtr sp0 ra as bs haLen hbLen haLt hbLt
      hpc hnt hnp hld hsp hra hraEven ha0 ha1 ha2 hspLo hsp4 hspHi hdLo hd4 hdHi
      ha4 (by lia) (readWords_take3 haHi haRead)
      (by rcases haDisj with h1 | h2; exact Or.inl (by lia); exact Or.inr h2)
      hb4 hbHi hbRead hbDisj
  exact ⟨tr, c1, im1, hcm,
    hex.conseq (fun c im hc => ⟨⟨getSReg c0 .x13, by rw [hc.1]; cases c0; rfl⟩, hc.2⟩)
      (fun _ _ h => h), hrest⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
