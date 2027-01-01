/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedFieldSubrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SyncKit

/-!
# Shared Loop/FIFO/Event Subroutines Across All 4 Cores (`P256.Verify4Bio.CommonSubrs`)

Generic `CoreIoExec` proofs (with `c0`/`im0`-independent traces and `CoreIoExec.of_pointwise`)
covering all 24 identical helper subroutines across Cores 0, 1, 2, and 3:
1. `generic_copyW_exec` & `generic_copy8_exec` (`c0_copy8`, `c1_copy8`, `c2_copy8`, `c3_copy_w`),
2. `generic_pop8_loop_exec` (`c2_pop8_x17`, `c3_pop8_x17`),
3. `generic_push8_loop_exec` (`c2_push8_x17`, `c3_push8_x17`),
4. `generic_pop8_unrolled_exec` (`c0_pop8_x16`, `c0_pop8_x19`, `c1_pop8_x19`, `c1_pop8_x16`,
   `c2_pop8_x18`),
5. `generic_push8_unrolled_exec` (`c0_push8_x16`, `c0_push8_x18`, `c1_push8_x16`, `c2_push8_x19`),
6. `generic_waitEv_exec` (`c0_wait_c1`, `c1_wait_c0`, `c2_wait_c3`, `c3_wait_c2`),
7. `generic_ackEv_exec` (`c0_ack_c1`, `c1_ack_c0`, `c2_ack_c3`, `c3_ack_c2`).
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

/-! ## 1. `CoreIoExec` Pointwise Lifting & Compact Step Kit -/

theorem CoreIoExec.false_pre (cid : CoreId) (tr : IoTr) (Q : CSt → Imem → Prop) :
    CoreIoExec cid tr (fun _ _ => False) Q := by
  induction tr with
  | nil => exact .nil fun _ _ h => False.elim h
  | cons _ _ ih => exact .step (fun _ _ _ h => False.elim h) ih

theorem CoreIoExec.of_pointwise {cid : CoreId} {tr : IoTr} {P Q : CSt → Imem → Prop}
    (h : ∀ c0 im0, P c0 im0 → CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0) Q) :
    CoreIoExec cid tr P Q := by
  have h' : CoreIoExec cid tr
      (fun c im => ∃ p : CSt × Imem, P p.1 p.2 ∧ c = p.1 ∧ im = p.2) Q :=
    CoreIoExec.exists_elim fun p => by
      by_cases hp : P p.1 p.2
      · exact (h p.1 p.2 hp).conseq (fun _ _ h1 => h1.2) (fun _ _ hq => hq)
      · exact (CoreIoExec.false_pre cid tr Q).conseq (fun _ _ h1 => hp h1.1) (fun _ _ hq => hq)
  exact h'.conseq (fun c im hp => ⟨(c, im), hp, rfl, rfl⟩) (fun _ _ hq => hq)

theorem setSReg_with_pc (c : CSt) (r : Reg) (v npc : W32) :
    { setSReg c r v with pc := npc } = setSReg { c with pc := npc } r v := by
  cases c; cases r <;> rfl

theorem with_pc_with_pc (c : CSt) (p1 p2 : W32) :
    { { c with pc := p1 } with pc := p2 } = { c with pc := p2 } := by
  cases c
  rfl

theorem setSReg_setSReg_same_x13 (c : CSt) (v1 v2 : W32) :
    setSReg (setSReg c .x13 v1) .x13 v2 = setSReg c .x13 v2 := by
  cases c
  simp only [setSReg]
  congr 1

theorem CoreIoExec.elim_x13 {cid : CoreId} {tr : IoTr} {c0 : CSt} {im0 : Imem}
    {Q : CSt → Imem → Prop}
    (h : ∀ v : W32, CoreIoExec cid tr (fun c im => c = setSReg c0 .x13 v ∧ im = im0) Q) :
    CoreIoExec cid tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0) Q :=
  (CoreIoExec.exists_elim (P := fun v c im => c = setSReg c0 .x13 v ∧ im = im0) h).conseq
    (fun _ _ ⟨⟨v, hc⟩, hi⟩ => ⟨v, hc, hi⟩) (fun _ _ hq => hq)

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
private theorem evT_addi {pc sz rd rs1 imm rest c im imF pops cF trF v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v)
    (hr : evalMegaBlock rest (stepC c rd v sz) im pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im pops =
      (cF, imF, [], (w32 pc, .pure) :: trF) := by
  subst h1 hv
  unfold stepC at hr
  exact eval_cons rfl hr
private theorem evT_lw {pc sz rd base ofs ofs32 rest c im imF pops cF trF bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hr : evalMegaBlock rest (stepC c rd v sz) im pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .lw rd base ofs, sz) :: rest) c im pops =
      (cF, imF, [], (w32 pc, .pure) :: trF) := by
  subst hb hofs hv
  unfold stepC at hr
  exact eval_cons rfl hr
private theorem evT_sw {pc sz rs2 base ofs ofs32 rest c im imF pops cF trF bv v}
    (hb : getSReg c base = bv) (hv : getSReg c rs2 = v)
    (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hr : evalMegaBlock rest (stepPc c sz)
      (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .sw rs2 base ofs, sz) :: rest) c im pops =
      (cF, imF, [], (w32 pc, .pure) :: trF) := by
  subst hb hv hofs
  unfold stepPc at hr
  exact eval_cons rfl hr
private theorem evT_push {pc sz fid rs rest c im imF pops cF trF v}
    (h1 : getSReg c rs = v)
    (hr : evalMegaBlock rest (stepPc c sz) im pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .fifoPush fid rs, sz) :: rest) c im pops =
      (cF, imF, [], (w32 pc, .fifoPush fid v) :: trF) := by
  subst h1
  unfold stepPc at hr
  exact eval_cons rfl hr
private theorem evT_evSet {pc sz rs rest c im imF pops cF trF v m}
    (h1 : getSReg c rs = v) (hm : v.extractLsb' 0 24 = m)
    (hr : evalMegaBlock rest (stepPc c sz) im pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .evSet rs, sz) :: rest) c im pops =
      (cF, imF, [], (w32 pc, .evSet m) :: trF) := by
  subst h1 hm
  unfold stepPc at hr
  exact eval_cons rfl hr
private theorem evT_pop_x13 {pc sz fid rest c im imF w pops cF trF v}
    (hr : evalMegaBlock rest (stepC c .x13 w sz) im pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .fifoPop .x13 fid, sz) :: rest) (setSReg c .x13 v) im (w :: pops) =
      (cF, imF, [], (w32 pc, .fifoPop fid w) :: trF) := by
  have heq : { setSReg (setSReg c .x13 v) .x13 w with pc := (setSReg c .x13 v).pc + w32 sz } =
      stepC c .x13 w sz := by
        unfold stepC
        rw [setSReg_setSReg_same_x13, setSReg_pc]
  rw [← heq] at hr
  exact eval_cons rfl hr
private theorem evT_lw_x13 {pc sz base ofs ofs32 rest c im imF pops cF trF v0 bv w}
    (hb : getSReg (setSReg c .x13 v0) base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = w)
    (hr : evalMegaBlock rest (stepC c .x13 w sz) im pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .lw .x13 base ofs, sz) :: rest) (setSReg c .x13 v0) im pops =
      (cF, imF, [], (w32 pc, .pure) :: trF) := by
  subst hb hofs hv
  have heq : { setSReg (setSReg c .x13 v0) .x13
        (im.readWord ((getSReg (setSReg c .x13 v0) base +
          ofs.toBitVec.setWidth 32).extractLsb' 2 10))
        with pc := (setSReg c .x13 v0).pc + w32 sz } =
      stepC c .x13 (im.readWord ((getSReg (setSReg c .x13 v0) base +
        ofs.toBitVec.setWidth 32).extractLsb' 2 10)) sz := by
    unfold stepC
    rw [setSReg_setSReg_same_x13, setSReg_pc]
  rw [← heq] at hr
  exact eval_cons rfl hr
private theorem evT_addi_x13 {pc sz rs1 imm rest c im imF pops cF trF v0 v1 w}
    (h1 : getSReg (setSReg c .x13 v0) rs1 = v1) (hw : v1 + imm.toBitVec.setWidth 32 = w)
    (hr : evalMegaBlock rest (stepC c .x13 w sz) im pops = (cF, imF, [], trF)) :
    evalMegaBlock ((pc, .imm .addi .x13 rs1 imm, sz) :: rest) (setSReg c .x13 v0) im pops =
      (cF, imF, [], (w32 pc, .pure) :: trF) := by
  subst h1 hw
  have heq : { setSReg (setSReg c .x13 v0) .x13
        (getSReg (setSReg c .x13 v0) rs1 + imm.toBitVec.setWidth 32)
        with pc := (setSReg c .x13 v0).pc + w32 sz } =
      stepC c .x13 (getSReg (setSReg c .x13 v0) rs1 + imm.toBitVec.setWidth 32) sz := by
    unfold stepC
    rw [setSReg_setSReg_same_x13, setSReg_pc]
  rw [← heq] at hr
  exact eval_cons rfl hr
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
private theorem pre_swFifo {cid pc sz fid base ofs ofs32 rest c im v pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackWordAddr cid (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre cid rest (stepPc c sz) im' pops) :
    MegaBlockPre cid ((pc, .swFifo fid base ofs, sz) :: rest) c im (v :: pops) := by
  subst hb hofs
  have h := hrest (im.writeWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10) v)
  unfold stepPc at h
  exact ⟨⟨List.cons_ne_nil _ _, hstk⟩, h⟩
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
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im imF : Imem) (pops : L32)
    (cm : List BioIoOp) (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im pops = (cF, imF, [], trF) ∧ commProj trF = cm ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) :
    EvBlk [] c im im [] [] P := ⟨c, [], rfl, rfl, hp⟩
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im imF pops cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hofs hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_push {pc sz fid rs rest c im imF pops cm P v}
    (h1 : getSReg c rs = v) (hr : EvBlk rest (stepPc c sz) im imF pops cm P) :
    EvBlk ((pc, .fifoPush fid rs, sz) :: rest) c im imF pops (.fifoPush fid v :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem ev_lwFifo {pc sz fid base ofs ofs32 rest c im imF cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hr : EvBlk rest (stepPc c sz) im imF [] cm P) :
    EvBlk ((pc, .lwFifo fid base ofs, sz) :: rest) c im imF [] (.fifoPush fid v :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hofs hv
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem ev_swFifo {pc sz fid base ofs ofs32 rest c im imF v pops cm P bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hr : EvBlk rest (stepPc c sz) (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) imF pops cm P) :
    EvBlk ((pc, .swFifo fid base ofs, sz) :: rest) c im imF (v :: pops) (.fifoPop fid v :: cm) P :=
      by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hofs
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem run_blk {cid n pc ops c im pops imF cm P}
    (hcert : decodeMegaBlock cid pc n = some ops) (hpc : c.pc = w32 pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hld : MegaImemLoaded cid im)
    (hpre : MegaBlockPre cid ops c im pops) (hev : EvBlk ops c im imF pops cm P) :
    ∃ cF trF, commProj trF = cm ∧
      CoreIoExec cid trF (fun c' im' => c' = c ∧ im' = im)
        (fun c' im' => c' = cF ∧ im' = imF ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded cid im') ∧
      cF.pc = w32 pc + w32 (blockBytes ops) ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock cid n pc ops hcert c im pops hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c im pops
  have htrF := (evalMegaBlock_trapped ops c im pops).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c im pops).trans hnp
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
    | apply (gr_ne _ rfl _ _).trans
    | exact gr_same _ rfl _ _
    | assumption
    | rfl)

private theorem bne_sub1_cond {k : Nat} (hk1 : 1 ≤ k) (hkB : k ≤ 64) {v : W32}
    (hv : v = w32 (k - 1)) : branchCond 1 v 0#32 = decide (k ≠ 1) := by
  rw [hv]; change (w32 (k - 1) != 0#32) = decide (k ≠ 1)
  by_cases hk : k = 1
  · subst hk
    decide
  · have hne : w32 (k - 1) ≠ 0#32 := by
      intro h0
      have := congrArg BitVec.toNat h0
      simp [BitVec.toNat_ofNat] at this
      lia
    simp [bne, beq_false_of_ne hne, hk]

private theorem init_x11_8_x13 (cid : CoreId) (pc : Nat)
    (hinit : decodeMegaBlock cid pc 1 = some [(pc, .imm .addi .x11 .x0 8, 2)])
    (hpc0 : w32 pc + 2#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem) (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hld : MegaImemLoaded cid im0) :
    let c1 := stepC c0 .x11 8#32 2
    CoreIoExec cid [(w32 pc, .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0) ∧
    c1.pc = w32 (pc + 2) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
    getSReg c1 .x11 = 8#32 ∧ ∀ reg, reg ≠ .x11 → getSReg c1 reg = getSReg c0 reg := by
  have he1 : ∀ c : CSt, evalMegaBlock [(pc, .imm .addi .x11 .x0 8, 2)] c im0 [] =
      (stepC c .x11 8#32 2, im0, [], [(w32 pc, .pure)]) := fun c =>
    eval_cons (by unfold stepC; rfl) rfl
  have hex : CoreIoExec cid [(w32 pc, .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg (stepC c0 .x11 8#32 2) .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have hrunV := coreIoExec_of_megaBlock cid 1 pc [(pc, .imm .addi .x11 .x0 8, 2)] hinit
      (setSReg c0 .x13 v) im0 [] ((setSReg_pc ..).trans hpc) ((setSReg_trapped ..).trans hnt)
      ((setSReg_pendingWb ..).trans hnp) hld ⟨trivial, trivial⟩
    rw [he1] at hrunV
    have hcomm : stepC (setSReg c0 .x13 v) .x11 8#32 2 = setSReg (stepC c0 .x11 8#32 2) .x13 v := by
      unfold stepC
      cases c0
      simp only [setSReg]
      congr 1
    exact hrunV.conseq (fun _ _ h => h) (fun _ _ h => ⟨⟨v, hcomm ▸ h.1⟩, h.2.1⟩)
  exact ⟨hex, by unfold stepC; rw [hpc, hpc0], by unfold stepC; exact hnt,
    by unfold stepC; exact hnp, by sreg, fun r hr => gr_ne_last hr rfl⟩

/-! ## 2. Generic Word-Copy Loop (`c0_copy8`, `c1_copy8`, `c2_copy8`, `c3_copy_w`) -/

noncomputable def copyWLoopOps (pc : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x0, .lw .x13 .x11 0, 2),
   (pc + 0x2, .sw .x13 .x10 0, 2),
   (pc + 0x4, .imm .addi .x10 .x10 4, 2),
   (pc + 0x6, .imm .addi .x11 .x11 4, 2),
   (pc + 0x8, .imm .addi .x12 .x12 (-1), 2)]

noncomputable def copyWLoopTr (pc : Nat) : Nat → IoTr
  | 0 => []
  | k + 1 =>
    [(w32 (pc + 0x0), .pure), (w32 (pc + 0x2), .pure), (w32 (pc + 0x4), .pure),
     (w32 (pc + 0x6), .pure), (w32 (pc + 0x8), .pure), (w32 (pc + 0xa), .pure)] ++
    copyWLoopTr pc k

theorem commProj_copyWLoopTr (pc : Nat) (k : Nat) : commProj (copyWLoopTr pc k) = [] := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [copyWLoopTr, commProj_append, ih]
    rfl

private theorem copyW_step_exec (cid : CoreId) (pc : Nat)
    (hblk : decodeMegaBlock cid pc 5 = some (copyWLoopOps pc))
    (hbr : checkBranchAt cid (pc + 0xa) 1 .x12 .x0 (-10) 2 = true)
    (hpc1 : w32 pc + 10#32 = w32 (pc + 0xa))
    (hpc2 : w32 (pc + 0xa) + 2#32 = w32 (pc + 0xc))
    (hpcBack : w32 (pc + 0xa) + (-10 : Int64).toBitVec.setWidth 32 = w32 pc)
    (hpcEv : w32 pc &&& ~~~1#32 = w32 pc)
    (c0 : CSt) (im0 : Imem) (dstPtr srcPtr val : W32) (k : Nat) (hk1 : 1 ≤ k) (hkB : k ≤ 64)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (h12 : getSReg c0 .x12 = w32 k)
    (hsrcLoc : isLocalWordAddr srcPtr) (hsrcVal : im0.readWord (srcPtr.extractLsb' 2 10) = val)
    (hdstStk : isMegaStackWordAddr cid dstPtr) :
    let im1 := im0.writeWord (dstPtr.extractLsb' 2 10) val
    ∃ c1,
      CoreIoExec cid
        [(w32 (pc + 0x0), .pure), (w32 (pc + 0x2), .pure), (w32 (pc + 0x4), .pure),
         (w32 (pc + 0x6), .pure), (w32 (pc + 0x8), .pure), (w32 (pc + 0xa), .pure)]
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = w32 (if k = 1 then pc + 0xc else pc) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded cid im1 ∧
      getSReg c1 .x10 = dstPtr + 4#32 ∧ getSReg c1 .x11 = srcPtr + 4#32 ∧
      getSReg c1 .x12 = w32 (k - 1) ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        getSReg c1 reg = getSReg c0 reg := by
  dsimp only
  let im1 := im0.writeWord (dstPtr.extractLsb' 2 10) val
  have hpre : MegaBlockPre cid (copyWLoopOps pc) c0 im0 [] :=
    pre_lw h11 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hsrcLoc) fun _ =>
    pre_sw (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hdstStk) fun _ =>
    ⟨trivial, trivial, trivial, trivial⟩
  let cR := stepC (stepC (stepC (stepPc (stepC c0 .x13 val 2) 2) .x10 (dstPtr + 4#32) 2)
    .x11 (srcPtr + 4#32) 2) .x12 (w32 (k - 1)) 2
  have hev : evalMegaBlock (copyWLoopOps pc) c0 im0 [] =
      (cR, im1, [],
       [(w32 (pc + 0x0), .pure), (w32 (pc + 0x2), .pure), (w32 (pc + 0x4), .pure),
        (w32 (pc + 0x6), .pure), (w32 (pc + 0x8), .pure)]) :=
    evT_lw (v := val) h11 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hsrcVal) <|
    evT_sw (by sreg) (by sreg) (i64w 0 0#32) <| by
      rw [BitVec.add_zero]
      exact evT_addi (by sreg) (by rw [i64w 4 4#32]) <|
        evT_addi (by sreg) (by rw [i64w 4 4#32]) <|
        evT_addi (by sreg) (bv32_add_neg1 k hk1 (by lia)) rfl
  have hrun0 := coreIoExec_of_megaBlock cid 5 pc (copyWLoopOps pc) hblk c0 im0 [] hpc hnt hnp hld
    hpre
  have hpcR : cR.pc = w32 (pc + 0xa) := by
    have h := evalMegaBlock_pc (copyWLoopOps pc) c0 im0 []
    rw [hev, hpc] at h
    exact h.trans hpc1
  have htrR : cR.trapped = false := by
    have h := (evalMegaBlock_trapped (copyWLoopOps pc) c0 im0 []).trans hnt
    rw [hev] at h
    exact h
  have hnpR : cR.pendingWb = none := by
    have h := (evalMegaBlock_pendingWb (copyWLoopOps pc) c0 im0 []).trans hnp
    rw [hev] at h
    exact h
  rw [hev] at hrun0
  have hld1 : MegaImemLoaded cid im1 := megaImemLoaded_writeWord_stack hld hdstStk
  have h10R : getSReg cR .x10 = dstPtr + 4#32 := by
    dsimp only [cR]
    sreg
  have h11R : getSReg cR .x11 = srcPtr + 4#32 := by
    dsimp only [cR]
    sreg
  have h12R : getSReg cR .x12 = w32 (k - 1) := by
    dsimp only [cR]
    sreg
  have hbrStep := coreIoExec_branch_tgt cid (pc + 0xa) 1 .x12 .x0 (-10) 2 (w32 pc)
    (w32 (pc + 0xc)) hbr hpc2 hpcBack hpcEv cR im1 hpcR htrR hnpR hld1
  have hcond : branchCond 1 (getSReg cR .x12) (getSReg cR .x0) = decide (k ≠ 1) :=
    bne_sub1_cond hk1 hkB h12R
  let npc := if branchCond 1 (getSReg cR .x12) (getSReg cR .x0) then w32 pc else w32 (pc + 0xc)
  exact ⟨{ cR with pc := npc }, ct hrun0 hbrStep,
    by dsimp only [npc]; rw [hcond]; by_cases hk : k = 1 <;> simp [hk],
    htrR, hnpR, hld1, by rw [getSReg_with_pc]; exact h10R, by rw [getSReg_with_pc]; exact h11R,
    by
      rw [getSReg_with_pc]
      exact h12R,
    fun reg h10n h11n h12n h13n => by
      rw [getSReg_with_pc]
      dsimp only [cR]
      exact gr_ne_last h12n <| gr_ne_last h11n <| gr_ne_last h10n <| (gr_pc ..).trans <|
        gr_ne_last h13n rfl⟩

theorem generic_copyW_exec (cid : CoreId) (pc : Nat)
    (hblk : decodeMegaBlock cid pc 5 = some (copyWLoopOps pc))
    (hbr : checkBranchAt cid (pc + 0xa) 1 .x12 .x0 (-10) 2 = true)
    (hret : checkJalrAt cid (pc + 0xc) .x1 = true)
    (hpc1 : w32 pc + 10#32 = w32 (pc + 0xa))
    (hpc2 : w32 (pc + 0xa) + 2#32 = w32 (pc + 0xc))
    (hpcBack : w32 (pc + 0xa) + (-10 : Int64).toBitVec.setWidth 32 = w32 pc)
    (hpcEv : w32 pc &&& ~~~1#32 = w32 pc)
    (c0 : CSt) (im0 : Imem) (dstPtr srcPtr ra : W32) (ws : L32)
    (hws1 : 1 ≤ ws.length) (hws64 : ws.length ≤ 64)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (h12 : getSReg c0 .x12 = w32 ws.length)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 4 * ws.length ≤ 0x1000)
    (hsRead : readWords im0 srcPtr ws.length = ws)
    (hdLo : megaImageBytes cid ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 4 * ws.length ≤ 0x1000)
    (hdisj : dstPtr = srcPtr ∨ dstPtr.toNat + 4 * ws.length ≤ srcPtr.toNat ∨
      srcPtr.toNat + 4 * ws.length ≤ dstPtr.toNat) :
    ∃ c1 im1,
      CoreIoExec cid (copyWLoopTr pc ws.length ++ [(w32 (pc + 0xc), .pure)])
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded cid im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + ws.length) ∧
      readWords im1 dstPtr ws.length = ws ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        getSReg c1 reg = getSReg c0 reg := by
  have hloop : ∀ (bs : L32) (c : CSt) (im : Imem) (dp sp : W32),
      1 ≤ bs.length → bs.length ≤ 64 →
      c.pc = w32 pc → c.trapped = false → c.pendingWb = none → MegaImemLoaded cid im →
      getSReg c .x10 = dp → getSReg c .x11 = sp → getSReg c .x12 = w32 bs.length →
      sp.toNat % 4 = 0 → sp.toNat + 4 * bs.length ≤ 0x1000 → readWords im sp bs.length = bs →
      megaImageBytes cid ≤ dp.toNat → dp.toNat % 4 = 0 → dp.toNat + 4 * bs.length ≤ 0x1000 →
      (dp = sp ∨ dp.toNat + 4 * bs.length ≤ sp.toNat ∨ sp.toNat + 4 * bs.length ≤ dp.toNat) →
      ∃ c' im',
        CoreIoExec cid (copyWLoopTr pc bs.length) (fun c1 im1 => c1 = c ∧ im1 = im)
          (fun c1 im1 => c1 = c' ∧ im1 = im' ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
            MegaImemLoaded cid im1) ∧
        c'.pc = w32 (pc + 0xc) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        MegaImemLoaded cid im' ∧
        imemAgreeOutside im im' (dp.toNat / 4) (dp.toNat / 4 + bs.length) ∧
        readWords im' dp bs.length = bs ∧
        ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
          getSReg c' reg = getSReg c reg := by
    intro bs
    induction bs with
    | nil =>
      intro _ _ _ _ h1
      cases h1
    | cons w rest ih =>
      intro c im dp sp h1 h64 hpc' hnt' hnp' hld' h10' h11' h12' hs4' hsHi' hsR' hdLo' hd4' hdHi'
        hdJ'
      simp only [List.length_cons] at h1 h64 h12' hsHi' hsR' hdHi' hdJ'
      rw [readWords_cons im sp rest.length hsHi'] at hsR'
      injection hsR' with hwVal hrestR
      obtain ⟨c1, hex1, hpc1', hnt1, hnp1, hld1, h10_1, h11_1, h12_1, hfr1⟩ :=
        copyW_step_exec cid pc hblk hbr hpc1 hpc2 hpcBack hpcEv c im dp sp w (rest.length + 1)
          (by lia) h64 hpc' hnt' hnp' hld' h10' h11' h12' ⟨by lia, hs4'⟩ hwVal
          ⟨hdLo', by lia, hd4'⟩
      let im1 := im.writeWord (dp.extractLsb' 2 10) w
      have hag1 : imemAgreeOutside im im1 (dp.toNat / 4) (dp.toNat / 4 + 1) :=
        imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
      cases rest with
      | nil =>
        simp only [List.length_nil, ↓reduceIte] at hpc1' ⊢
        have hrd1 : readWords im1 dp 1 = [w] := by
          rw [readWords_cons im1 dp 0 (by lia)]
          simp [readWords, im1, WordMem.readWord_writeWord_same]
        exact ⟨c1, im1, by simpa [copyWLoopTr] using hex1, hpc1', hnt1, hnp1, hld1, hag1, hrd1,
          hfr1⟩
      | cons w2 rest2 =>
        simp only [List.length_cons] at hpc1' h12_1 h64 hsHi' hdHi' hrestR hdJ'
        have hne1 : rest2.length + 1 + 1 ≠ 1 := by lia
        simp only [hne1, ↓reduceIte] at hpc1'
        have hd4Nat : (dp + 4#32).toNat = dp.toNat + 4 := w32_add_nat_eq dp 4 (by lia)
        have hs4Nat : (sp + 4#32).toNat = sp.toNat + 4 := w32_add_nat_eq sp 4 (by lia)
        have hrestR1 : readWords im1 (sp + 4#32) (rest2.length + 1) = w2 :: rest2 := by
          rw [← hrestR]
          apply readWords_eq_of_agreeOutside hag1 (by lia) (by lia)
          rcases hdJ' with rfl | hlt | hgt
          · exact Or.inr (by lia)
          · exact Or.inr (by lia)
          · exact Or.inl (by lia)
        obtain ⟨c2, im2, hex2, hpc2', hnt2, hnp2, hld2, hag2, hrd2, hfr2⟩ :=
          ih c1 im1 (dp + 4#32) (sp + 4#32) (by simp) (by simp; lia) hpc1' hnt1 hnp1 hld1
            h10_1 h11_1 (by simpa [Nat.add_sub_cancel] using h12_1)
            (by lia) (by simp; lia) (by simpa using hrestR1)
            (by lia) (by lia) (by simp; lia)
            (by simp only [List.length_cons, hd4Nat, hs4Nat]
                rcases hdJ' with rfl | hlt | hgt
                · exact Or.inl rfl
                · exact Or.inr (Or.inl (by lia))
                · exact Or.inr (Or.inr (by lia)))
        have hag12 : imemAgreeOutside im im2 (dp.toNat / 4)
            (dp.toNat / 4 + (rest2.length + 1 + 1)) :=
          imemAgreeOutside_trans
            (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by lia))
            (imemAgreeOutside_mono hag2 (by lia) (by simp [hd4Nat]; lia))
        have hwEq : im2.readWord (dp.extractLsb' 2 10) = w := by
          have hi : (dp.extractLsb' 2 10).toNat < (dp + 4#32).toNat / 4 := by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hd4Nat]
            lia
          rw [hag2 _ (Or.inl hi)]
          exact WordMem.readWord_writeWord_same ..
        have hrd12 : readWords im2 dp (rest2.length + 1 + 1) = w :: w2 :: rest2 := by
          rw [readWords_cons im2 dp (rest2.length + 1) (by lia), hwEq]
          simpa using congrArg (w :: ·) hrd2
        exact ⟨c2, im2, ct hex1 hex2, hpc2', hnt2, hnp2, hld2, hag12, hrd12,
          fun reg h10n h11n h12n h13n =>
            (hfr2 reg h10n h11n h12n h13n).trans (hfr1 reg h10n h11n h12n h13n)⟩
  obtain ⟨cL, im1, hexL, hpcL, hntL, hnpL, hld1, hag1, hrd1, hfrL⟩ :=
    hloop ws c0 im0 dstPtr srcPtr hws1 hws64 hpc hnt hnp hld h10 h11 h12 hs4 hsHi hsRead
      hdLo hd4 hdHi hdisj
  have hraL : getSReg cL .x1 = ra :=
    (hfrL .x1 (by decide) (by decide) (by decide) (by decide)).trans hra
  have hretStep := coreIoExec_jalr cid (pc + 0xc) .x1 hret cL im1 hpcL hntL hnpL hld1
    (by rw [hraL]; exact hraEv)
  exact ⟨{ cL with pc := getSReg cL .x1 }, im1, ct hexL hretStep, hraL, hntL, hnpL, hld1,
    hag1, hrd1, fun reg h10n h11n h12n h13n => by
      rw [getSReg_with_pc]
      exact hfrL reg h10n h11n h12n h13n⟩

theorem generic_copy8_exec (cid : CoreId) (pc : Nat)
    (hinit : decodeMegaBlock cid pc 1 = some [(pc, .imm .addi .x12 .x0 8, 2)])
    (hblk : decodeMegaBlock cid (pc + 2) 5 = some (copyWLoopOps (pc + 2)))
    (hbr : checkBranchAt cid (pc + 0xc) 1 .x12 .x0 (-10) 2 = true)
    (hret : checkJalrAt cid (pc + 0xe) .x1 = true)
    (hpc0 : w32 pc + 2#32 = w32 (pc + 2))
    (hpc1 : w32 (pc + 2) + 10#32 = w32 (pc + 0xc))
    (hpc2 : w32 (pc + 0xc) + 2#32 = w32 (pc + 0xe))
    (hpcBack : w32 (pc + 0xc) + (-10 : Int64).toBitVec.setWidth 32 = w32 (pc + 2))
    (hpcEv : w32 (pc + 2) &&& ~~~1#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem) (dstPtr srcPtr ra : W32) (ws : L32) (hwsLen : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws)
    (hdLo : megaImageBytes cid ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdisj : dstPtr = srcPtr ∨ dstPtr.toNat + 32 ≤ srcPtr.toNat ∨
      srcPtr.toNat + 32 ≤ dstPtr.toNat) :
    ∃ c1 im1,
      CoreIoExec cid ((w32 pc, .pure) :: copyWLoopTr (pc + 2) 8 ++ [(w32 (pc + 0xe), .pure)])
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded cid im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        getSReg c1 reg = getSReg c0 reg := by
  have he : evalMegaBlock [(pc, .imm .addi .x12 .x0 8, 2)] c0 im0 [] =
      (stepC c0 .x12 8#32 2, im0, [], [(w32 pc, .pure)]) :=
    eval_cons (by unfold stepC; rfl) rfl
  let cS := stepC c0 .x12 8#32 2
  have hrun0 := coreIoExec_of_megaBlock cid 1 pc [(pc, .imm .addi .x12 .x0 8, 2)] hinit
    c0 im0 [] hpc hnt hnp hld ⟨trivial, trivial⟩
  rw [he] at hrun0
  have hfr0 : ∀ reg, reg ≠ .x12 → getSReg cS reg = getSReg c0 reg := fun _ hr => gr_ne_last hr rfl
  obtain ⟨c1, im1, hex1, hpc1', hnt1, hnp1, hld1, hag1, hrd1, hfr1⟩ :=
    generic_copyW_exec cid (pc + 2) hblk hbr hret hpc1 hpc2 hpcBack hpcEv cS im0
      dstPtr srcPtr ra ws (by lia) (by lia) (by unfold cS stepC; rw [hpc, hpc0])
      (by unfold cS stepC; exact hnt) (by unfold cS stepC; exact hnp) hld
      ((hfr0 .x1 (by decide)).trans hra) hraEv ((hfr0 .x10 (by decide)).trans h10)
      ((hfr0 .x11 (by decide)).trans h11) (by rw [hwsLen]; dsimp only [cS]; sreg)
      hs4 (by lia) (by rw [hwsLen]; exact hsRead) hdLo hd4 (by lia) (by rw [hwsLen]; exact hdisj)
  rw [hwsLen] at hex1 hag1 hrd1
  exact ⟨c1, im1, by rw [List.cons_append]; exact ct hrun0 hex1, hpc1', hnt1, hnp1, hld1, hag1,
    hrd1,
    fun reg h10n h11n h12n h13n => (hfr1 reg h10n h11n h12n h13n).trans (hfr0 reg h12n)⟩

/-! ## 3. Generic 8-Word Loop FIFO Pop/Push (`c2_pop8_x17`, `c2_push8_x17`, `c3_pop8_x17`,
`c3_push8_x17`) -/

noncomputable def pop8LoopOps (pc : Nat) (fid : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x0, .fifoPop .x13 fid, 2),
   (pc + 0x2, .sw .x13 .x10 0, 2),
   (pc + 0x4, .imm .addi .x10 .x10 4, 2),
   (pc + 0x6, .imm .addi .x11 .x11 (-1), 2)]

noncomputable def pop8LoopTr (pc : Nat) (fid : FifoId) : L32 → IoTr
  | [] => []
  | w :: rest =>
    [(w32 (pc + 0x0), .fifoPop fid w), (w32 (pc + 0x2), .pure),
     (w32 (pc + 0x4), .pure), (w32 (pc + 0x6), .pure), (w32 (pc + 0x8), .pure)] ++
    pop8LoopTr pc fid rest

theorem commProj_pop8LoopTr (pc : Nat) (fid : FifoId) (ws : L32) :
    commProj (pop8LoopTr pc fid ws) = ws.map (.fifoPop fid) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rw [pop8LoopTr, commProj_append, ih]
    rfl

theorem generic_pop8_loop_exec (cid : CoreId) (pc : Nat) (fid : FifoId)
    (hinit : decodeMegaBlock cid pc 1 = some [(pc, .imm .addi .x11 .x0 8, 2)])
    (hblk : decodeMegaBlock cid (pc + 2) 4 = some (pop8LoopOps (pc + 2) fid))
    (hbr : checkBranchAt cid (pc + 0xa) 1 .x11 .x0 (-8) 2 = true)
    (hret : checkJalrAt cid (pc + 0xc) .x1 = true)
    (hpc0 : w32 pc + 2#32 = w32 (pc + 2))
    (hpc1 : w32 (pc + 2) + 8#32 = w32 (pc + 0xa))
    (hpc2 : w32 (pc + 0xa) + 2#32 = w32 (pc + 0xc))
    (hpcBack : w32 (pc + 0xa) + (-8 : Int64).toBitVec.setWidth 32 = w32 (pc + 2))
    (hpcEv : w32 (pc + 2) &&& ~~~1#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem) (dstPtr ra : W32) (ws : L32) (hwsLen : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr)
    (hdLo : megaImageBytes cid ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ c1 im1,
      CoreIoExec cid ((w32 pc, .pure) :: pop8LoopTr (pc + 2) fid ws ++ [(w32 (pc + 0xc), .pure)])
        (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded cid im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  have hstep : ∀ (c : CSt) (im : Imem) (dp w : W32) (k : Nat), 1 ≤ k → k ≤ 8 →
      c.pc = w32 (pc + 2) → c.trapped = false → c.pendingWb = none → MegaImemLoaded cid im →
      getSReg c .x10 = dp → getSReg c .x11 = w32 k → isMegaStackWordAddr cid dp →
      let im1 := im.writeWord (dp.extractLsb' 2 10) w
      ∃ c1,
        CoreIoExec cid
          [(w32 (pc + 2 + 0x0), .fifoPop fid w), (w32 (pc + 2 + 0x2), .pure),
           (w32 (pc + 2 + 0x4), .pure), (w32 (pc + 2 + 0x6), .pure), (w32 (pc + 0xa), .pure)]
          (fun c' im' => (∃ v, c' = setSReg c .x13 v) ∧ im' = im)
          (fun c' im' => c' = c1 ∧ im' = im1 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
            MegaImemLoaded cid im') ∧
        c1.pc = w32 (if k = 1 then pc + 0xc else pc + 2) ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded cid im1 ∧
        getSReg c1 .x10 = dp + 4#32 ∧ getSReg c1 .x11 = w32 (k - 1) ∧
        ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c1 reg = getSReg c reg := by
    intro c im dp w k hk1 hk8 hpc' hnt' hnp' hld' h10' h11' hstk
    dsimp only
    let im1 := im.writeWord (dp.extractLsb' 2 10) w
    let cR := stepC (stepC (stepPc (stepC c .x13 w 2) 2) .x10 (dp + 4#32) 2) .x11 (w32 (k - 1)) 2
    have hevV : ∀ v, evalMegaBlock (pop8LoopOps (pc + 2) fid) (setSReg c .x13 v) im [w] =
        (cR, im1, [],
         [(w32 (pc + 2 + 0x0), .fifoPop fid w), (w32 (pc + 2 + 0x2), .pure),
          (w32 (pc + 2 + 0x4), .pure), (w32 (pc + 2 + 0x6), .pure)]) := fun v =>
      evT_pop_x13 <| evT_sw (by sreg) (by sreg) (i64w 0 0#32) <| by
        rw [BitVec.add_zero]
        exact evT_addi (by sreg) (by rw [i64w 4 4#32]) <|
          evT_addi (by sreg) (bv32_add_neg1 k hk1 (by lia)) rfl
    have hblkAny : CoreIoExec cid
        [(w32 (pc + 2 + 0x0), .fifoPop fid w), (w32 (pc + 2 + 0x2), .pure),
         (w32 (pc + 2 + 0x4), .pure), (w32 (pc + 2 + 0x6), .pure)]
        (fun c' im' => (∃ v, c' = setSReg c .x13 v) ∧ im' = im)
        (fun c' im' => c' = cR ∧ im' = im1 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded cid im') := by
      apply CoreIoExec.elim_x13
      intro v
      have h10V : getSReg (setSReg c .x13 v) .x10 = dp :=
        (getSReg_setSReg_ne c (by decide) v).trans h10'
      have hpreV : MegaBlockPre cid (pop8LoopOps (pc + 2) fid) (setSReg c .x13 v) im [w] := by
        refine ⟨List.cons_ne_nil _ _, ?_, trivial, trivial, trivial⟩
        change isMegaStackWordAddr cid (getSReg { setSReg (setSReg c .x13 v) .x13 w with pc :=
          _ } .x10 + _)
        rw [getSReg_with_pc, setSReg_setSReg_same_x13, getSReg_setSReg_ne c (by decide) w, h10',
          i64w 0 0#32, BitVec.add_zero]
        exact hstk
      have hrunV := coreIoExec_of_megaBlock cid 4 (pc + 2) (pop8LoopOps (pc + 2) fid) hblk
        (setSReg c .x13 v) im [w] ((setSReg_pc ..).trans hpc') ((setSReg_trapped ..).trans hnt')
        ((setSReg_pendingWb ..).trans hnp') hld' hpreV
      rw [hevV v] at hrunV
      exact hrunV
    have hpcR : cR.pc = w32 (pc + 0xa) := by
      have h := evalMegaBlock_pc (pop8LoopOps (pc + 2) fid) (setSReg c .x13 0#32) im [w]
      rw [hevV 0#32, setSReg_pc, hpc'] at h
      exact h.trans hpc1
    have htrR : cR.trapped = false := by
      have h := (evalMegaBlock_trapped (pop8LoopOps (pc +
        2) fid) (setSReg c .x13 0#32) im [w]).trans
        ((setSReg_trapped ..).trans hnt')
      rw [hevV 0#32] at h
      exact h
    have hnpR : cR.pendingWb = none := by
      have h := (evalMegaBlock_pendingWb (pop8LoopOps (pc +
        2) fid) (setSReg c .x13 0#32) im [w]).trans
        ((setSReg_pendingWb ..).trans hnp')
      rw [hevV 0#32] at h
      exact h
    have hld1 : MegaImemLoaded cid im1 := megaImemLoaded_writeWord_stack hld' hstk
    have h10R : getSReg cR .x10 = dp + 4#32 := by
      dsimp only [cR]
      sreg
    have h11R : getSReg cR .x11 = w32 (k - 1) := by
      dsimp only [cR]
      sreg
    have hbrStep := coreIoExec_branch_tgt cid (pc + 0xa) 1 .x11 .x0 (-8) 2 (w32 (pc + 2))
      (w32 (pc + 0xc)) hbr hpc2 hpcBack hpcEv cR im1 hpcR htrR hnpR hld1
    have hcond : branchCond 1 (getSReg cR .x11) (getSReg cR .x0) = decide (k ≠ 1) :=
      bne_sub1_cond hk1 (by lia) h11R
    let npc := if branchCond 1 (getSReg cR .x11) (getSReg cR .x0) then w32 (pc + 2) else w32 (pc +
      0xc)
    exact ⟨{ cR with pc := npc }, ct hblkAny hbrStep,
      by dsimp only [npc]; rw [hcond]; by_cases hk : k = 1 <;> simp [hk],
      htrR, hnpR, hld1, by rw [getSReg_with_pc]; exact h10R, by rw [getSReg_with_pc]; exact h11R,
      fun reg h10n h11n h13n => by
        rw [getSReg_with_pc]
        dsimp only [cR]
        exact gr_ne_last h11n <| gr_ne_last h10n <| (gr_pc ..).trans <| gr_ne_last h13n rfl⟩
  have hloop : ∀ (bs : L32) (c : CSt) (im : Imem) (dp : W32),
      1 ≤ bs.length → bs.length ≤ 8 →
      c.pc = w32 (pc + 2) → c.trapped = false → c.pendingWb = none → MegaImemLoaded cid im →
      getSReg c .x10 = dp → getSReg c .x11 = w32 bs.length →
      megaImageBytes cid ≤ dp.toNat → dp.toNat % 4 = 0 → dp.toNat + 4 * bs.length ≤ 0x1000 →
      ∃ c' im',
        CoreIoExec cid (pop8LoopTr (pc + 2) fid bs)
          (fun c1 im1 => (∃ v, c1 = setSReg c .x13 v) ∧ im1 = im)
          (fun c1 im1 => c1 = c' ∧ im1 = im' ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
            MegaImemLoaded cid im1) ∧
        c'.pc = w32 (pc + 0xc) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        MegaImemLoaded cid im' ∧
        imemAgreeOutside im im' (dp.toNat / 4) (dp.toNat / 4 + bs.length) ∧
        readWords im' dp bs.length = bs ∧
        ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c' reg = getSReg c reg := by
    intro bs
    induction bs with
    | nil =>
      intro _ _ _ h1
      cases h1
    | cons w rest ih =>
      intro c im dp h1 h8 hpc' hnt' hnp' hld' h10' h11' hdLo' hd4' hdHi'
      simp only [List.length_cons] at h1 h8 h11' hdHi'
      obtain ⟨c1, hex1, hpc1', hnt1, hnp1, hld1, h10_1, h11_1, hfr1⟩ :=
        hstep c im dp w (rest.length + 1) (by lia) h8 hpc' hnt' hnp' hld' h10' h11'
          ⟨hdLo', by lia, hd4'⟩
      let im1 := im.writeWord (dp.extractLsb' 2 10) w
      have hag1 : imemAgreeOutside im im1 (dp.toNat / 4) (dp.toNat / 4 + 1) :=
        imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
      cases rest with
      | nil =>
        simp only [List.length_nil, pop8LoopTr, List.append_nil, ↓reduceIte] at hpc1' ⊢
        have hrd1 : readWords im1 dp 1 = [w] := by
          rw [readWords_cons im1 dp 0 (by lia)]
          simp [readWords, im1, WordMem.readWord_writeWord_same]
        exact ⟨c1, im1, hex1, hpc1', hnt1, hnp1, hld1, hag1, hrd1, hfr1⟩
      | cons w2 rest2 =>
        simp only [List.length_cons] at hpc1' h11_1 h8 hdHi'
        have hne1 : rest2.length + 1 + 1 ≠ 1 := by lia
        simp only [hne1, ↓reduceIte] at hpc1'
        have hd4Nat : (dp + 4#32).toNat = dp.toNat + 4 := w32_add_nat_eq dp 4 (by lia)
        obtain ⟨c2, im2, hex2, hpc2', hnt2, hnp2, hld2, hag2, hrd2, hfr2⟩ :=
          ih c1 im1 (dp + 4#32) (by simp) (by simp; lia) hpc1' hnt1 hnp1 hld1
            h10_1 (by simpa [Nat.add_sub_cancel] using h11_1)
            (by lia) (by lia) (by simp; lia)
        have hag12 : imemAgreeOutside im im2 (dp.toNat / 4)
            (dp.toNat / 4 + (rest2.length + 1 + 1)) :=
          imemAgreeOutside_trans
            (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by lia))
            (imemAgreeOutside_mono hag2 (by lia) (by simp [hd4Nat]; lia))
        have hwEq : im2.readWord (dp.extractLsb' 2 10) = w := by
          have hi : (dp.extractLsb' 2 10).toNat < (dp + 4#32).toNat / 4 := by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hd4Nat]
            lia
          rw [hag2 _ (Or.inl hi)]
          exact WordMem.readWord_writeWord_same ..
        have hrd12 : readWords im2 dp (rest2.length + 1 + 1) = w :: w2 :: rest2 := by
          rw [readWords_cons im2 dp (rest2.length + 1) (by lia), hwEq]
          simpa using congrArg (w :: ·) hrd2
        exact ⟨c2, im2,
          hex1.trans (hex2.conseq (fun _ _ h => ⟨⟨getSReg c1 .x13, by rw [h.1]; cases c1; rfl⟩,
            h.2.1⟩) (fun _ _ h => h)),
          hpc2', hnt2, hnp2, hld2, hag12, hrd12,
          fun reg h10n h11n h13n => (hfr2 reg h10n h11n h13n).trans (hfr1 reg h10n h11n h13n)⟩
  obtain ⟨hinitAny, hpcI, htrI, hnpI, h11I, hfrI⟩ :=
    init_x11_8_x13 cid pc hinit hpc0 c0 im0 hpc hnt hnp hld
  obtain ⟨cL, im1, hexL, hpcL, hntL, hnpL, hld1, hag1, hrd1, hfrL⟩ :=
    hloop ws (stepC c0 .x11 8#32 2) im0 dstPtr (by lia) (by lia) hpcI htrI hnpI hld
      ((hfrI .x10 (by decide)).trans h10) (by rw [hwsLen]; exact h11I) hdLo hd4 (by lia)
  have hraL : getSReg cL .x1 = ra :=
    (hfrL .x1 (by decide) (by decide) (by decide)).trans ((hfrI .x1 (by decide)).trans hra)
  have hretStep := coreIoExec_jalr cid (pc + 0xc) .x1 hret cL im1 hpcL hntL hnpL hld1
    (by rw [hraL]; exact hraEv)
  rw [hwsLen] at hag1 hrd1
  exact ⟨{ cL with pc := getSReg cL .x1 }, im1, ct (hinitAny.trans hexL) hretStep,
    hraL, hntL, hnpL, hld1, hag1, hrd1,
    fun reg h10n h11n h13n => by
      rw [getSReg_with_pc]
      exact (hfrL reg h10n h11n h13n).trans (hfrI reg h11n)⟩

noncomputable def push8LoopOps (pc : Nat) (fid : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x0, .lw .x13 .x10 0, 2),
   (pc + 0x2, .fifoPush fid .x13, 2),
   (pc + 0x4, .imm .addi .x10 .x10 4, 2),
   (pc + 0x6, .imm .addi .x11 .x11 (-1), 2)]

noncomputable def push8LoopTr (pc : Nat) (fid : FifoId) : L32 → IoTr
  | [] => []
  | w :: rest =>
    [(w32 (pc + 0x0), .pure), (w32 (pc + 0x2), .fifoPush fid w),
     (w32 (pc + 0x4), .pure), (w32 (pc + 0x6), .pure), (w32 (pc + 0x8), .pure)] ++
    push8LoopTr pc fid rest

theorem commProj_push8LoopTr (pc : Nat) (fid : FifoId) (ws : L32) :
    commProj (push8LoopTr pc fid ws) = ws.map (.fifoPush fid) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rw [push8LoopTr, commProj_append, ih]
    rfl

theorem generic_push8_loop_exec (cid : CoreId) (pc : Nat) (fid : FifoId)
    (hinit : decodeMegaBlock cid pc 1 = some [(pc, .imm .addi .x11 .x0 8, 2)])
    (hblk : decodeMegaBlock cid (pc + 2) 4 = some (push8LoopOps (pc + 2) fid))
    (hbr : checkBranchAt cid (pc + 0xa) 1 .x11 .x0 (-8) 2 = true)
    (hret : checkJalrAt cid (pc + 0xc) .x1 = true)
    (hpc0 : w32 pc + 2#32 = w32 (pc + 2))
    (hpc1 : w32 (pc + 2) + 8#32 = w32 (pc + 0xa))
    (hpc2 : w32 (pc + 0xa) + 2#32 = w32 (pc + 0xc))
    (hpcBack : w32 (pc + 0xa) + (-8 : Int64).toBitVec.setWidth 32 = w32 (pc + 2))
    (hpcEv : w32 (pc + 2) &&& ~~~1#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem) (srcPtr ra : W32) (ws : L32) (hwsLen : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws) :
    ∃ c1,
      CoreIoExec cid ((w32 pc, .pure) :: push8LoopTr (pc + 2) fid ws ++ [(w32 (pc + 0xc), .pure)])
        (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  have hstep : ∀ (c : CSt) (sp w : W32) (k : Nat), 1 ≤ k → k ≤ 8 →
      c.pc = w32 (pc + 2) → c.trapped = false → c.pendingWb = none →
      getSReg c .x10 = sp → getSReg c .x11 = w32 k →
      isLocalWordAddr sp → im0.readWord (sp.extractLsb' 2 10) = w →
      ∃ c1,
        CoreIoExec cid
          [(w32 (pc + 2 + 0x0), .pure), (w32 (pc + 2 + 0x2), .fifoPush fid w),
           (w32 (pc + 2 + 0x4), .pure), (w32 (pc + 2 + 0x6), .pure), (w32 (pc + 0xa), .pure)]
          (fun c' im' => (∃ v, c' = setSReg c .x13 v) ∧ im' = im0)
          (fun c' im' => c' = c1 ∧ im' = im0 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
            MegaImemLoaded cid im') ∧
        c1.pc = w32 (if k = 1 then pc + 0xc else pc + 2) ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        getSReg c1 .x10 = sp + 4#32 ∧ getSReg c1 .x11 = w32 (k - 1) ∧
        ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c1 reg = getSReg c reg := by
    intro c sp w k hk1 hk8 hpc' hnt' hnp' h10' h11' hloc hwVal
    let cR := stepC (stepC (stepPc (stepC c .x13 w 2) 2) .x10 (sp + 4#32) 2) .x11 (w32 (k - 1)) 2
    have hevV : ∀ v, evalMegaBlock (push8LoopOps (pc + 2) fid) (setSReg c .x13 v) im0 [] =
        (cR, im0, [],
         [(w32 (pc + 2 + 0x0), .pure), (w32 (pc + 2 + 0x2), .fifoPush fid w),
          (w32 (pc + 2 + 0x4), .pure), (w32 (pc + 2 + 0x6), .pure)]) := fun v =>
      evT_lw_x13 (w := w) ((getSReg_setSReg_ne c (by decide) v).trans h10') (i64w 0 0#32)
        (by rw [BitVec.add_zero]; exact hwVal) <|
      evT_push (by sreg) <| evT_addi (by sreg) (by rw [i64w 4 4#32]) <|
        evT_addi (by sreg) (bv32_add_neg1 k hk1 (by lia)) rfl
    have hblkAny : CoreIoExec cid
        [(w32 (pc + 2 + 0x0), .pure), (w32 (pc + 2 + 0x2), .fifoPush fid w),
         (w32 (pc + 2 + 0x4), .pure), (w32 (pc + 2 + 0x6), .pure)]
        (fun c' im' => (∃ v, c' = setSReg c .x13 v) ∧ im' = im0)
        (fun c' im' => c' = cR ∧ im' = im0 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded cid im') := by
      apply CoreIoExec.elim_x13
      intro v
      have h10V : getSReg (setSReg c .x13 v) .x10 = sp :=
        (getSReg_setSReg_ne c (by decide) v).trans h10'
      have hpreV : MegaBlockPre cid (push8LoopOps (pc + 2) fid) (setSReg c .x13 v) im0 [] :=
        pre_lw h10V (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hloc) fun _ =>
        ⟨trivial, trivial, trivial, trivial⟩
      have hrunV := coreIoExec_of_megaBlock cid 4 (pc + 2) (push8LoopOps (pc + 2) fid) hblk
        (setSReg c .x13 v) im0 [] ((setSReg_pc ..).trans hpc') ((setSReg_trapped ..).trans hnt')
        ((setSReg_pendingWb ..).trans hnp') hld hpreV
      rw [hevV v] at hrunV
      exact hrunV
    have hpcR : cR.pc = w32 (pc + 0xa) := by
      have h := evalMegaBlock_pc (push8LoopOps (pc + 2) fid) (setSReg c .x13 0#32) im0 []
      rw [hevV 0#32, setSReg_pc, hpc'] at h
      exact h.trans hpc1
    have htrR : cR.trapped = false := by
      have h := (evalMegaBlock_trapped (push8LoopOps (pc +
        2) fid) (setSReg c .x13 0#32) im0 []).trans
        ((setSReg_trapped ..).trans hnt')
      rw [hevV 0#32] at h
      exact h
    have hnpR : cR.pendingWb = none := by
      have h := (evalMegaBlock_pendingWb (push8LoopOps (pc +
        2) fid) (setSReg c .x13 0#32) im0 []).trans
        ((setSReg_pendingWb ..).trans hnp')
      rw [hevV 0#32] at h
      exact h
    have h10R : getSReg cR .x10 = sp + 4#32 := by
      dsimp only [cR]
      sreg
    have h11R : getSReg cR .x11 = w32 (k - 1) := by
      dsimp only [cR]
      sreg
    have hbrStep := coreIoExec_branch_tgt cid (pc + 0xa) 1 .x11 .x0 (-8) 2 (w32 (pc + 2))
      (w32 (pc + 0xc)) hbr hpc2 hpcBack hpcEv cR im0 hpcR htrR hnpR hld
    have hcond : branchCond 1 (getSReg cR .x11) (getSReg cR .x0) = decide (k ≠ 1) :=
      bne_sub1_cond hk1 (by lia) h11R
    let npc := if branchCond 1 (getSReg cR .x11) (getSReg cR .x0) then w32 (pc + 2) else w32 (pc +
      0xc)
    exact ⟨{ cR with pc := npc }, ct hblkAny hbrStep,
      by dsimp only [npc]; rw [hcond]; by_cases hk : k = 1 <;> simp [hk],
      htrR, hnpR, by rw [getSReg_with_pc]; exact h10R, by rw [getSReg_with_pc]; exact h11R,
      fun reg h10n h11n h13n => by
        rw [getSReg_with_pc]
        dsimp only [cR]
        exact gr_ne_last h11n <| gr_ne_last h10n <| (gr_pc ..).trans <| gr_ne_last h13n rfl⟩
  have hloop : ∀ (bs : L32) (c : CSt) (sp : W32),
      1 ≤ bs.length → bs.length ≤ 8 →
      c.pc = w32 (pc + 2) → c.trapped = false → c.pendingWb = none →
      getSReg c .x10 = sp → getSReg c .x11 = w32 bs.length →
      sp.toNat % 4 = 0 → sp.toNat + 4 * bs.length ≤ 0x1000 → readWords im0 sp bs.length = bs →
      ∃ c',
        CoreIoExec cid (push8LoopTr (pc + 2) fid bs)
          (fun c1 im1 => (∃ v, c1 = setSReg c .x13 v) ∧ im1 = im0)
          (fun c1 im1 => c1 = c' ∧ im1 = im0 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
            MegaImemLoaded cid im1) ∧
        c'.pc = w32 (pc + 0xc) ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → getSReg c' reg = getSReg c reg := by
    intro bs
    induction bs with
    | nil =>
      intro _ _ h1
      cases h1
    | cons w rest ih =>
      intro c sp h1 h8 hpc' hnt' hnp' h10' h11' hs4' hsHi' hsR'
      simp only [List.length_cons] at h1 h8 h11' hsHi' hsR'
      rw [readWords_cons im0 sp rest.length hsHi'] at hsR'
      injection hsR' with hwVal hrestR
      obtain ⟨c1, hex1, hpc1', hnt1, hnp1, h10_1, h11_1, hfr1⟩ :=
        hstep c sp w (rest.length + 1) (by lia) h8 hpc' hnt' hnp' h10' h11'
          ⟨by lia, hs4'⟩ hwVal
      cases rest with
      | nil =>
        simp only [List.length_nil, push8LoopTr, List.append_nil, ↓reduceIte] at hpc1' ⊢
        exact ⟨c1, hex1, hpc1', hnt1, hnp1, hfr1⟩
      | cons w2 rest2 =>
        simp only [List.length_cons] at hpc1' h11_1 h8 hsHi' hrestR
        have hne1 : rest2.length + 1 + 1 ≠ 1 := by lia
        simp only [hne1, ↓reduceIte] at hpc1'
        have hs4Nat : (sp + 4#32).toNat = sp.toNat + 4 := w32_add_nat_eq sp 4 (by lia)
        obtain ⟨c2, hex2, hpc2', hnt2, hnp2, hfr2⟩ :=
          ih c1 (sp + 4#32) (by simp) (by simp; lia) hpc1' hnt1 hnp1
            h10_1 (by simpa [Nat.add_sub_cancel] using h11_1)
            (by lia) (by simp; lia) (by simpa using hrestR)
        exact ⟨c2,
          hex1.trans (hex2.conseq (fun _ _ h => ⟨⟨getSReg c1 .x13, by rw [h.1]; cases c1; rfl⟩,
            h.2.1⟩) (fun _ _ h => h)),
          hpc2', hnt2, hnp2,
          fun reg h10n h11n h13n => (hfr2 reg h10n h11n h13n).trans (hfr1 reg h10n h11n h13n)⟩
  obtain ⟨hinitAny, hpcI, htrI, hnpI, h11I, hfrI⟩ :=
    init_x11_8_x13 cid pc hinit hpc0 c0 im0 hpc hnt hnp hld
  obtain ⟨cL, hexL, hpcL, hntL, hnpL, hfrL⟩ :=
    hloop ws (stepC c0 .x11 8#32 2) srcPtr (by lia) (by lia) hpcI htrI hnpI
      ((hfrI .x10 (by decide)).trans h10) (by rw [hwsLen]; exact h11I)
      hs4 (by lia) (by rw [hwsLen]; exact hsRead)
  have hraL : getSReg cL .x1 = ra :=
    (hfrL .x1 (by decide) (by decide) (by decide)).trans ((hfrI .x1 (by decide)).trans hra)
  have hretStep := coreIoExec_jalr cid (pc + 0xc) .x1 hret cL im0 hpcL hntL hnpL hld
    (by rw [hraL]; exact hraEv)
  exact ⟨{ cL with pc := getSReg cL .x1 }, ct (hinitAny.trans hexL) hretStep, hraL, hntL, hnpL,
    fun reg h10n h11n h13n => by
      rw [getSReg_with_pc]
      exact (hfrL reg h10n h11n h13n).trans (hfrI reg h11n)⟩

/-! ## 4. Generic Unrolled `DIST_POP8` & `DIST_PUSH8` Subroutines -/

noncomputable def pop8UnrollAOps (pc : Nat) (fid : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .swFifo fid .x10 0, 4), (pc + 0x04, .swFifo fid .x10 4, 4),
   (pc + 0x08, .swFifo fid .x10 8, 4), (pc + 0x0c, .swFifo fid .x10 12, 4)]

noncomputable def pop8UnrollBOps (pc : Nat) (fid : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x10, .swFifo fid .x10 16, 4), (pc + 0x14, .swFifo fid .x10 20, 4),
   (pc + 0x18, .swFifo fid .x10 24, 4), (pc + 0x1c, .swFifo fid .x10 28, 4)]

noncomputable def push8UnrollAOps (pc : Nat) (fid : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .lwFifo fid .x10 0, 4), (pc + 0x04, .lwFifo fid .x10 4, 4),
   (pc + 0x08, .lwFifo fid .x10 8, 4), (pc + 0x0c, .lwFifo fid .x10 12, 4),
   (pc + 0x10, .lwFifo fid .x10 16, 4)]

noncomputable def push8UnrollBOps (pc : Nat) (fid : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x14, .lw .x13 .x10 20, 2), (pc + 0x16, .fifoPush fid .x13, 2),
   (pc + 0x18, .lwFifo fid .x10 24, 4), (pc + 0x1c, .lwFifo fid .x10 28, 4)]

theorem generic_pop8_unrolled_exec (cid : CoreId) (pc : Nat) (fid : FifoId)
    (hblkA : decodeMegaBlock cid pc 4 = some (pop8UnrollAOps pc fid))
    (hblkB : decodeMegaBlock cid (pc + 0x10) 4 = some (pop8UnrollBOps pc fid))
    (hret : checkJalrAt cid (pc + 0x20) .x1 = true)
    (hpc1 : w32 pc + 16#32 = w32 (pc + 0x10))
    (hpc2 : w32 (pc + 0x10) + 16#32 = w32 (pc + 0x20))
    (c0 : CSt) (im0 : Imem) (dstPtr ra : W32) (ws : L32) (hwsLen : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr)
    (hdLo : megaImageBytes cid ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop fid) ∧
      CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded cid im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, getSReg c1 reg = getSReg c0 reg := by
  rcases hws : ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [hws] at hwsLen)
  subst hws
  have hstk : ∀ o, o % 4 = 0 → o < 32 → isMegaStackWordAddr cid (dstPtr + w32 o) := fun o h4 hlt =>
    addr_off_stack cid dstPtr o hdLo (by lia) hd4 h4
  let imA := (((im0.writeWord ((dstPtr + 0#32).extractLsb' 2 10) w0).writeWord
    ((dstPtr + 4#32).extractLsb' 2 10) w1).writeWord
    ((dstPtr + 8#32).extractLsb' 2 10) w2).writeWord ((dstPtr + 12#32).extractLsb' 2 10) w3
  let imB := (((imA.writeWord ((dstPtr + 16#32).extractLsb' 2 10) w4).writeWord
    ((dstPtr + 20#32).extractLsb' 2 10) w5).writeWord
    ((dstPtr + 24#32).extractLsb' 2 10) w6).writeWord ((dstPtr + 28#32).extractLsb' 2 10) w7
  have hldA : MegaImemLoaded cid imA :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hld
        (hstk 0 (by decide) (by decide))) (hstk 4 (by decide) (by decide)))
      (hstk 8 (by decide) (by decide))) (hstk 12 (by decide) (by decide))
  have hldB : MegaImemLoaded cid imB :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hldA
        (hstk 16 (by decide) (by decide))) (hstk 20 (by decide) (by decide)))
      (hstk 24 (by decide) (by decide))) (hstk 28 (by decide) (by decide))
  obtain ⟨cA, trA, hcmA, hrunA, hpcA, htrA, hnpA, hfrA⟩ :=
    run_blk hblkA hpc hnt hnp hld (P := fun c => ∀ reg, getSReg c reg = getSReg c0 reg)
      (pre_swFifo h10 (i64w 0 0#32) (hstk 0 (by decide) (by decide)) fun _ =>
       pre_swFifo (by sreg) (i64w 4 4#32) (hstk 4 (by decide) (by decide)) fun _ =>
       pre_swFifo (by sreg) (i64w 8 8#32) (hstk 8 (by decide) (by decide)) fun _ =>
       pre_swFifo (by sreg) (i64w 12 12#32) (hstk 12 (by decide) (by decide)) fun _ => trivial)
      (ev_swFifo (v := w0) h10 (i64w 0 0#32) <| ev_swFifo (v := w1) (by sreg) (i64w 4 4#32) <|
       ev_swFifo (v := w2) (by sreg) (i64w 8 8#32) <| ev_swFifo (v :=
         w3) (by sreg) (i64w 12 12#32) <|
       ev_done fun r => (gr_pc ..).trans <| (gr_pc ..).trans <| (gr_pc ..).trans (gr_pc ..))
  have h10A : getSReg cA .x10 = dstPtr := (hfrA .x10).trans h10
  obtain ⟨cB, trB, hcmB, hrunB, hpcB, htrB, hnpB, hfrB⟩ :=
    run_blk hblkB (hpcA.trans hpc1) htrA hnpA hldA
      (P := fun c => ∀ reg, getSReg c reg = getSReg cA reg)
      (pre_swFifo h10A (i64w 16 16#32) (hstk 16 (by decide) (by decide)) fun _ =>
       pre_swFifo (by sreg) (i64w 20 20#32) (hstk 20 (by decide) (by decide)) fun _ =>
       pre_swFifo (by sreg) (i64w 24 24#32) (hstk 24 (by decide) (by decide)) fun _ =>
       pre_swFifo (by sreg) (i64w 28 28#32) (hstk 28 (by decide) (by decide)) fun _ => trivial)
      (ev_swFifo (v := w4) h10A (i64w 16 16#32) <| ev_swFifo (v := w5) (by sreg) (i64w 20 20#32) <|
       ev_swFifo (v := w6) (by sreg) (i64w 24 24#32) <|
         ev_swFifo (v := w7) (by sreg) (i64w 28 28#32) <|
       ev_done fun r => (gr_pc ..).trans <| (gr_pc ..).trans <| (gr_pc ..).trans (gr_pc ..))
  have hfrAll : ∀ reg, getSReg cB reg = getSReg c0 reg := fun r => (hfrB r).trans (hfrA r)
  obtain ⟨hrd8, hag8⟩ := readWords_write8 im0 dstPtr w0 w1 w2 w3 w4 w5 w6 w7 hd4 hdHi
  have hretStep := coreIoExec_jalr cid (pc + 0x20) .x1 hret cB imB (hpcB.trans hpc2) htrB hnpB hldB
    (by rw [(hfrAll .x1).trans hra]; exact hraEv)
  exact ⟨_, { cB with pc := getSReg cB .x1 }, imB,
    by
      rw [commProj_append, commProj_append, hcmA, hcmB]
      rfl,
    ct (ct hrunA hrunB) hretStep, (hfrAll .x1).trans hra, htrB, hnpB, hldB, hag8, hrd8,
    fun r => by rw [getSReg_with_pc]; exact hfrAll r⟩

theorem generic_push8_unrolled_exec (cid : CoreId) (pc : Nat) (fid : FifoId)
    (hblkA : decodeMegaBlock cid pc 5 = some (push8UnrollAOps pc fid))
    (hblkB : decodeMegaBlock cid (pc + 0x14) 4 = some (push8UnrollBOps pc fid))
    (hret : checkJalrAt cid (pc + 0x20) .x1 = true)
    (hpc1 : w32 pc + 20#32 = w32 (pc + 0x14))
    (hpc2 : w32 (pc + 0x14) + 12#32 = w32 (pc + 0x20))
    (c0 : CSt) (im0 : Imem) (srcPtr ra : W32) (ws : L32) (hwsLen : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = srcPtr)
    (hs4 : srcPtr.toNat % 4 = 0) (hsHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsRead : readWords im0 srcPtr 8 = ws) :
    ∃ tr c1,
      commProj tr = ws.map (.fifoPush fid) ∧
      CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  rcases hws : ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [hws] at hwsLen)
  subst hws
  have hloc : ∀ o, o % 4 = 0 → o < 32 → isLocalWordAddr (srcPtr + w32 o) := fun o h4 hlt =>
    addr_off_local srcPtr o (by lia) hs4 h4
  have hcell : ∀ (k : Nat) (hk : k < 8),
      im0.readWord ((srcPtr + w32 (4 * k)).extractLsb' 2 10) =
        [w0, w1, w2, w3, w4, w5, w6, w7][k]'hk := fun k hk => by
    rw [← readWords_getElem im0 srcPtr 8 k hk hsHi]
    simp only [hsRead]
  obtain ⟨cA, trA, hcmA, hrunA, hpcA, htrA, hnpA, hfrA⟩ :=
    run_blk hblkA hpc hnt hnp hld (P := fun c => ∀ reg, getSReg c reg = getSReg c0 reg)
      (pre_lwFifo h10 (i64w 0 0#32) (hloc 0 (by decide) (by decide)) <|
       pre_lwFifo (by sreg) (i64w 4 4#32) (hloc 4 (by decide) (by decide)) <|
       pre_lwFifo (by sreg) (i64w 8 8#32) (hloc 8 (by decide) (by decide)) <|
       pre_lwFifo (by sreg) (i64w 12 12#32) (hloc 12 (by decide) (by decide)) <|
       pre_lwFifo (by sreg) (i64w 16 16#32) (hloc 16 (by decide) (by decide)) trivial)
      (ev_lwFifo h10 (i64w 0 0#32) (hcell 0 (by decide)) <|
       ev_lwFifo (by sreg) (i64w 4 4#32) (hcell 1 (by decide)) <|
       ev_lwFifo (by sreg) (i64w 8 8#32) (hcell 2 (by decide)) <|
       ev_lwFifo (by sreg) (i64w 12 12#32) (hcell 3 (by decide)) <|
       ev_lwFifo (by sreg) (i64w 16 16#32) (hcell 4 (by decide)) <|
       ev_done fun r => (gr_pc ..).trans <| (gr_pc ..).trans <| (gr_pc ..).trans <|
         (gr_pc ..).trans (gr_pc ..))
  have h10A : getSReg cA .x10 = srcPtr := (hfrA .x10).trans h10
  obtain ⟨cB, trB, hcmB, hrunB, hpcB, htrB, hnpB, hfrB⟩ :=
    run_blk hblkB (hpcA.trans hpc1) htrA hnpA hld
      (P := fun c => ∀ reg, reg ≠ .x13 → getSReg c reg = getSReg cA reg)
      (pre_lw h10A (i64w 20 20#32) (hloc 20 (by decide) (by decide)) fun _ =>
       pre_push <|
       pre_lwFifo (by sreg) (i64w 24 24#32) (hloc 24 (by decide) (by decide)) <|
       pre_lwFifo (by sreg) (i64w 28 28#32) (hloc 28 (by decide) (by decide)) trivial)
      (ev_lw (v := w5) h10A (i64w 20 20#32) (hcell 5 (by decide)) <|
       ev_push (v := w5) (by sreg) <|
       ev_lwFifo (by sreg) (i64w 24 24#32) (hcell 6 (by decide)) <|
       ev_lwFifo (by sreg) (i64w 28 28#32) (hcell 7 (by decide)) <|
       ev_done fun r hr => (gr_pc ..).trans <| (gr_pc ..).trans <| (gr_pc ..).trans <|
         gr_ne_last hr rfl)
  have hfrAll : ∀ reg, reg ≠ .x13 → getSReg cB reg = getSReg c0 reg := fun r hr =>
    (hfrB r hr).trans (hfrA r)
  have hretStep := coreIoExec_jalr cid (pc + 0x20) .x1 hret cB im0 (hpcB.trans hpc2) htrB hnpB hld
    (by rw [(hfrAll .x1 (by decide)).trans hra]; exact hraEv)
  exact ⟨_, { cB with pc := getSReg cB .x1 },
    by
      rw [commProj_append, commProj_append, hcmA, hcmB]
      rfl,
    ct (ct hrunA hrunB) hretStep, (hfrAll .x1 (by decide)).trans hra, htrB, hnpB,
    fun r hr => by rw [getSReg_with_pc]; exact hfrAll r hr⟩

/-! ## 5. Generic Event Wait/Clear & Ack Subroutines (`*_wait_*`, `*_ack_*`) -/

theorem generic_waitEv_exec (cid : CoreId) (pc : Nat) (maskI : Int64) (mask24 : BitVec 24)
    (hmask : maskI.toBitVec.setWidth 32 = mask24.setWidth 32)
    (hmaskNz : mask24.setWidth 32 ≠ 0#32)
    (hmaskExt : (mask24.setWidth 32).extractLsb' 0 24 = mask24)
    (hset : decodeMegaBlock cid pc 1 = some [(pc, .imm .addi .x27 .x0 maskI, 4)])
    (hwait : checkEvWaitAt cid (pc + 4) .x13 2 = true)
    (hclr : checkEvClrAt cid (pc + 6) .x27 2 = true)
    (hret : checkJalrAt cid (pc + 8) .x1 = true)
    (hpc1 : w32 pc + 4#32 = w32 (pc + 4))
    (hpc2 : w32 (pc + 4) + 2#32 = w32 (pc + 6))
    (hpc3 : w32 (pc + 6) + 2#32 = w32 (pc + 8))
    (c0 : CSt) (im0 : Imem) (ra : W32)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ c1,
      CoreIoExec cid
        [(w32 pc, .pure), (w32 (pc + 4), .evWait (mask24.setWidth 32)),
         (w32 (pc + 6), .evClr mask24), (w32 (pc + 8), .pure)]
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x27 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  let cS := stepC c0 .x27 (mask24.setWidth 32) 4
  have he : evalMegaBlock [(pc, .imm .addi .x27 .x0 maskI, 4)] c0 im0 [] =
      (cS, im0, [], [(w32 pc, .pure)]) :=
    evT_addi (gr_x0 c0) (by rw [BitVec.zero_add, hmask]) rfl
  have hrunS := coreIoExec_of_megaBlock cid 1 pc [(pc, .imm .addi .x27 .x0 maskI, 4)] hset
    c0 im0 [] hpc hnt hnp hld ⟨trivial, trivial⟩
  rw [he] at hrunS
  have hpcS : cS.pc = w32 (pc + 4) := by
    unfold cS stepC
    rw [hpc, hpc1]
  have htrS : cS.trapped = false := by
    unfold cS stepC
    exact hnt
  have hnpS : cS.pendingWb = none := by
    unfold cS stepC
    exact hnp
  have hmaskS : cS.eventMask = mask24.setWidth 32 := by
    change getSReg cS .x27 = _
    dsimp only [cS]
    sreg
  have hfrS : ∀ reg, reg ≠ .x27 → getSReg cS reg = getSReg c0 reg := fun _ hr => gr_ne_last hr rfl
  have hwaitStep := coreIoExec_evWait cid (pc + 4) .x13 2 (w32 (pc + 6)) hwait hpc2
    cS im0 hpcS htrS hnpS hld (by rw [hmaskS]; exact hmaskNz)
  rw [hmaskS] at hwaitStep
  have hclrRet : CoreIoExec cid [(w32 (pc + 6), .evClr mask24), (w32 (pc + 8), .pure)]
      (fun c im => ∃ v, c = { setSReg cS .x13 v with pc := w32 (pc + 6) } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im)
      (fun c im => (∃ v, c = setSReg { cS with pc := ra } .x13 v) ∧ im = im0) := by
    apply CoreIoExec.exists_elim
    intro v
    have h27v : (getSReg { setSReg cS .x13 v with pc := w32 (pc + 6) } .x27).extractLsb' 0 24 =
      mask24 := by
      rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]
      change cS.eventMask.extractLsb' 0 24 = mask24; rw [hmaskS, hmaskExt]
    have hclrStep := coreIoExec_evClr cid (pc + 6) .x27 2 (w32 (pc + 8)) hclr hpc3
      { setSReg cS .x13 v with pc := w32 (pc + 6) } im0 rfl htrS hnpS hld
    rw [h27v] at hclrStep
    let c8 := { { setSReg cS .x13 v with pc := w32 (pc + 6) } with pc := w32 (pc + 8) }
    have hra8 : getSReg c8 .x1 = ra := by
      dsimp only [c8]
      rw [getSReg_with_pc, getSReg_with_pc, getSReg_setSReg_ne _ (by decide)]
      exact (hfrS .x1 (by decide)).trans hra
    have hretStep := coreIoExec_jalr cid (pc + 8) .x1 hret c8 im0 rfl htrS hnpS hld
      (by rw [hra8]; exact hraEv)
    have hfinEq : { c8 with pc := getSReg c8 .x1 } = setSReg { cS with pc := ra } .x13 v := by
      dsimp only [c8]
      rw [hra8, with_pc_with_pc, with_pc_with_pc, setSReg_with_pc]
    exact (hclrStep.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans
      (hretStep.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => ⟨⟨v, hfinEq ▸ h.1⟩, h.2.1⟩))
  exact ⟨{ cS with pc := ra }, (ct hrunS hwaitStep).trans hclrRet, rfl, htrS, hnpS,
    fun r h27n _ => by rw [getSReg_with_pc]; exact hfrS r h27n⟩

theorem generic_ackEv_exec (cid : CoreId) (pc : Nat) (maskI : Int64) (mask24 : BitVec 24)
    (hmask : (maskI.toBitVec.setWidth 32).extractLsb' 0 24 = mask24)
    (hblk : decodeMegaBlock cid pc 2 =
      some [(pc, .imm .addi .x13 .x0 maskI, 4), (pc + 4, .evSet .x13, 2)])
    (hret : checkJalrAt cid (pc + 6) .x1 = true)
    (hpc1 : w32 pc + 6#32 = w32 (pc + 6))
    (c0 : CSt) (im0 : Imem) (ra : W32)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ c1,
      CoreIoExec cid [(w32 pc, .pure), (w32 (pc + 4), .evSet mask24), (w32 (pc + 6), .pure)]
        (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded cid im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  let cA := stepPc (stepC c0 .x13 (maskI.toBitVec.setWidth 32) 4) 2
  have heV : ∀ v, evalMegaBlock [(pc, .imm .addi .x13 .x0 maskI, 4), (pc + 4, .evSet .x13, 2)]
      (setSReg c0 .x13 v) im0 [] =
      (cA, im0, [], [(w32 pc, .pure), (w32 (pc + 4), .evSet mask24)]) := fun v =>
    evT_addi_x13 (gr_x0 _) (BitVec.zero_add _) <| evT_evSet (by sreg) hmask rfl
  have hblkAny : CoreIoExec cid [(w32 pc, .pure), (w32 (pc + 4), .evSet mask24)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => c = cA ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded cid im) := by
    apply CoreIoExec.elim_x13
    intro v
    have hrunV := coreIoExec_of_megaBlock cid 2 pc
      [(pc, .imm .addi .x13 .x0 maskI, 4), (pc + 4, .evSet .x13, 2)] hblk
      (setSReg c0 .x13 v) im0 [] ((setSReg_pc ..).trans hpc) ((setSReg_trapped ..).trans hnt)
      ((setSReg_pendingWb ..).trans hnp) hld ⟨trivial, trivial, trivial⟩
    rw [heV v] at hrunV
    exact hrunV
  have hpcA : cA.pc = w32 (pc + 6) := by
    have h := evalMegaBlock_pc [(pc, .imm .addi .x13 .x0 maskI, 4), (pc + 4, .evSet .x13, 2)]
      (setSReg c0 .x13 0#32) im0 []
    rw [heV 0#32, setSReg_pc, hpc] at h
    exact h.trans hpc1
  have htrA : cA.trapped = false := by
    unfold cA stepPc stepC
    exact hnt
  have hnpA : cA.pendingWb = none := by
    unfold cA stepPc stepC
    exact hnp
  have hfrA : ∀ reg, reg ≠ .x13 → getSReg cA reg = getSReg c0 reg := fun _ hr =>
    (gr_pc ..).trans (gr_ne_last hr rfl)
  have hretStep := coreIoExec_jalr cid (pc + 6) .x1 hret cA im0 hpcA htrA hnpA hld
    (by rw [(hfrA .x1 (by decide)).trans hra]; exact hraEv)
  exact ⟨{ cA with pc := getSReg cA .x1 }, ct hblkAny hretStep,
    (hfrA .x1 (by decide)).trans hra, htrA, hnpA, fun r hr =>
      by rw [getSReg_with_pc]; exact hfrA r hr⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
