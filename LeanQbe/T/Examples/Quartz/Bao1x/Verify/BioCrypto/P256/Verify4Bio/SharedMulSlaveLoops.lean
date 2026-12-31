/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedMulSlave

/-!
# Shared 2-Core Distributed Multiplier Slave Loops (`P256.Verify4Bio.SharedMulSlaveLoops`)

Loop-level `CoreIoExec` proofs for `fe_mul_2c_slave` / `fe_mul_2c_nodisp_slave` across
Core 1 (`F0`, `0x0218`) and Core 3 (`F1`, `0x0008`):
- `p1a_loop_exec`: Pass 1a (`j = 0..3`, pushes `paLo[0..3]`),
- `p1b_loop_exec`: Pass 1b (`j = 4..7`, stores `paHi[0..3]` to `32..44(sp)`),
- `p2a_loop_exec`: Pass 2a (`j = 0..3`, row 7 + `paHi[0..3]`),
- `p2b_epilogue_exec`: Pass 2b (`j = 4..7`, row 7 + registers, final carry, `ret`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

theorem w32_add_nat_eq (a : W32) (k : Nat) (h : a.toNat + k < 2 ^ 32) :
    (a + w32 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : k < 2 ^ 32),
    Nat.mod_eq_of_lt h]

theorem addr_off_stack (cid : CoreId) (sp : W32) (off : Nat)
    (hlo : megaImageBytes cid ≤ sp.toNat) (hhi : sp.toNat + off < 0x1000)
    (hsp4 : sp.toNat % 4 = 0) (hoff4 : off % 4 = 0) :
    isMegaStackWordAddr cid (sp + w32 off) := by
  have hn := w32_add_nat_eq sp off (by lia)
  exact ⟨by lia, by lia, by lia⟩

theorem addr_off_local (base : W32) (off : Nat)
    (hhi : base.toNat + off < 0x1000) (hb4 : base.toNat % 4 = 0) (hoff4 : off % 4 = 0) :
    isLocalWordAddr (base + w32 off) := by
  have hn := w32_add_nat_eq base off (by lia)
  exact ⟨by lia, by lia⟩

theorem w32_extract_eq_of_add (a : W32) (off : Nat) (h : a.toNat + off < 0x1000) :
    ((a + w32 off).extractLsb' 2 10).toNat = (a.toNat + off) / 4 := by
  have hn := w32_add_nat_eq a off (by lia)
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hn]
  lia

theorem readWord_writeWord_of_ne_addr (im : Imem) (a1 a2 v : W32)
    (h1 : a1.toNat < 0x1000) (h2 : a2.toNat < 0x1000) (hne : a1.toNat / 4 ≠ a2.toNat / 4) :
    (im.writeWord (a1.extractLsb' 2 10) v).readWord (a2.extractLsb' 2 10) =
      im.readWord (a2.extractLsb' 2 10) := by
  apply WordMem.readWord_writeWord_ne
  intro heq
  apply hne
  have := congrArg BitVec.toNat heq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at this
  lia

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
private theorem pre_push {cid pc sz fid rs rest c im pops}
    (hrest : MegaBlockPre cid rest (stepPc c sz) im pops) :
    MegaBlockPre cid ((pc, .fifoPush fid rs, sz) :: rest) c im pops := by
  unfold stepPc at hrest
  exact ⟨trivial, hrest⟩
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im imF : Imem)
    (cm : List BioIoOp) (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im [] = (cF, imF, [], trF) ∧ commProj trF = cm ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) :
    EvBlk [] c im im [] P := ⟨c, [], rfl, rfl, hp⟩
private theorem ev_app {ops1 ops2 c im im1 im2 cm1 cm2 P}
    (h1 : EvBlk ops1 c im im1 cm1 (fun c1 => EvBlk ops2 c1 im1 im2 cm2 P)) :
    EvBlk (ops1 ++ ops2) c im im2 (cm1 ++ cm2) P := by
  obtain ⟨c1, tr1, he1, hcm1, c2, tr2, he2, hcm2, hp⟩ := h1
  refine ⟨c2, tr1 ++ tr2, ?_, by rw [commProj_append, hcm1, hcm2], hp⟩
  rw [evalMegaBlock_append, he1]
  dsimp only
  rw [he2]
private theorem ev_bin {pc sz bop rd rs1 rs2 rest c im imF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : evalMegaBinOp bop v1 v2 = v)
    (hrest : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im imF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 h2 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_add {pc sz rd rs1 rs2 rest c im imF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im imF cm P := ev_bin h1 h2 hv hrest
private theorem ev_mul {pc sz rd rs1 rs2 rest c im imF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 * v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .bin .mul rd rs1 rs2, sz) :: rest) c im imF cm P := ev_bin h1 h2 hv hrest
private theorem ev_mulhu {pc sz rd rs1 rs2 rest c im imF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : mulhu32 v1 v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .bin .mulhu rd rs1 rs2, sz) :: rest) c im imF cm P := ev_bin h1 h2 hv hrest
private theorem ev_sltu {pc sz rd rs1 rs2 rest c im imF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hv : (if v1.ult v2 then 1#32 else 0#32) = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .bin .sltu rd rs1 rs2, sz) :: rest) c im imF cm P := ev_bin h1 h2 hv hrest
private theorem ev_imm {pc sz iop rd rs1 imm rest c im imF cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : evalMegaImmOp c.pc iop v1 imm = v)
    (hrest : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .imm iop rd rs1 imm, sz) :: rest) c im imF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_addi {pc sz rd rs1 imm rest c im imF cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im imF cm P := ev_imm h1 hv hrest
private theorem ev_nop {pc sz rest c im imF cm P}
    (hrest : EvBlk rest (stepPc c sz) im imF cm P) :
    EvBlk ((pc, .nop, sz) :: rest) c im imF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  unfold stepPc at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im imF cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hrest : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im imF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hofs hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_sw {pc sz rs2 base ofs ofs32 rest c im imF cm P bv v}
    (hb : getSReg c base = bv) (hv : getSReg c rs2 = v)
    (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hrest : EvBlk rest (stepPc c sz) (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) imF cm P) :
    EvBlk ((pc, .sw rs2 base ofs, sz) :: rest) c im imF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hv hofs
  unfold stepPc at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ _ []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_push {pc sz fid rs rest c im imF cm P v}
    (h1 : getSReg c rs = v) (hrest : EvBlk rest (stepPc c sz) im imF cm P) :
    EvBlk ((pc, .fifoPush fid rs, sz) :: rest) c im imF (.fifoPush fid v :: cm) P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1
  unfold stepPc at hr
  refine ⟨cF, (w32 pc, .fifoPush fid (getSReg c rs)) :: trF, ?_, by rw [← hcm]; rfl, hp⟩
  change (let r := evalMegaBlock rest _ im []
    (r.1, r.2.1, r.2.2.1, (w32 pc, .fifoPush fid (getSReg c rs)) :: r.2.2.2)) = _
  rw [hr]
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
  have hpcF : cF.pc = w32 pc + w32 (blockBytes ops) := by
    have h := evalMegaBlock_pc ops c im []
    rw [hr, hpc] at h
    exact h
  have htrF : cF.trapped = false := by
    have h := evalMegaBlock_trapped ops c im []
    rw [hr, hnt] at h
    exact h
  have hnpF : cF.pendingWb = none := by
    have h := evalMegaBlock_pendingWb ops c im []
    rw [hr, hnp] at h
    exact h
  rw [hr] at hblk
  exact ⟨cF, trF, hcm, hblk, hpcF, htrF, hnpF, hp⟩
private theorem ct {cid tr1 tr2 P Q'} {cM : CSt} {imM : Imem} {R : CSt → Imem → Prop}
    (h1 : CoreIoExec cid tr1 P (fun c im => c = cM ∧ im = imM ∧ R c im))
    (h2 : CoreIoExec cid tr2 (fun c im => c = cM ∧ im = imM) Q') :
    CoreIoExec cid (tr1 ++ tr2) P Q' :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))

private theorem branchCond_bne_sub1 {c : CSt} {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (h27 : getSReg c .x27 = w32 (k - 1)) :
    branchCond 1 (getSReg c .x27) (getSReg c .x0) = decide (k ≠ 1) := by
  rw [h27]
  change (w32 (k - 1) != 0#32) = decide (k ≠ 1)
  by_cases hk : k = 1
  · subst hk
    decide
  · have hne : w32 (k - 1) ≠ 0#32 := by
      intro h0
      have := congrArg BitVec.toNat h0
      simp [BitVec.toNat_ofNat] at this
      lia
    simp [bne, beq_false_of_ne hne, hk]

local macro "sreg" : tactic =>
  `(tactic| (
    repeat first
      | apply (gr_pc _ _ _).trans
      | apply (gr_ne' _ rfl _ _).trans
    first | exact gr_x0 _ | exact gr_same _ rfl _ _ | assumption | rfl))

/-! ## 1. Pass 1a Loop (`j = 0..3`, 4 Iterations) -/

private theorem p1a_step_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a3 a4 a5 a6 bj t1 t2 x26 t0 bPtr : W32) (k : Nat) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x60))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a3) (hs1 : getSReg c0 .x9 = a4)
    (hgp : getSReg c0 .x3 = a5) (htp : getSReg c0 .x4 = a6)
    (ht1 : getSReg c0 .x6 = t1) (ht2 : getSReg c0 .x7 = t2)
    (hx26 : getSReg c0 .x26 = x26) (ht0 : getSReg c0 .x5 = t0)
    (ha2 : getSReg c0 .x12 = bPtr) (hx27 : getSReg c0 .x27 = w32 k)
    (hbLoc : isLocalWordAddr bPtr) (hbVal : im0.readWord (bPtr.extractLsb' 2 10) = bj) :
    let (o0, t1', t2', x26', t0') := p1Step a3 a4 a5 a6 bj t1 t2 x26 t0
    ∃ tr c1,
      commProj tr = [.fifoPush (slaveFid isC1) o0] ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = w32 (slaveBase isC1 + (if k = 1 then 0xd0 else 0x60)) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x8 = a3 ∧ getSReg c1 .x9 = a4 ∧
      getSReg c1 .x3 = a5 ∧ getSReg c1 .x4 = a6 ∧
      getSReg c1 .x6 = t1' ∧ getSReg c1 .x7 = t2' ∧
      getSReg c1 .x26 = x26' ∧ getSReg c1 .x5 = t0' ∧
      getSReg c1 .x12 = bPtr + 4#32 ∧ getSReg c1 .x27 = w32 (k - 1) := by
  dsimp only [p1Step]
  obtain ⟨hpre, hpcM, himM, hcmM, h2, h8, h9, h3, h4, h6, h7, h26, h5, h12, h27⟩ :=
    eval_p1a_body isC1 c0 im0 a3 a4 a5 a6 bj t1 t2 x26 t0 bPtr k hk1 hk4
      hpc hs0 hs1 hgp htp ht1 ht2 hx26 ht0 ha2 hx27 hbLoc hbVal
  let r := evalMegaBlock (p1aBodyOps isC1) c0 im0 []
  have htrR : r.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpR : r.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hblk := coreIoExec_of_megaBlock (slaveCid isC1) 37 (slaveBase isC1 + 0x60)
    (p1aBodyOps isC1) (cert_p1aBody isC1) c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  have hbr := coreIoExec_branch_tgt (slaveCid isC1) (slaveBase isC1 + 0xcc) 1 .x27 .x0 (-108) 4
    (w32 (slaveBase isC1 + 0x60)) (w32 (slaveBase isC1 + 0xd0)) (cert_p1aBr isC1)
    (by cases isC1 <;> decide) (by cases isC1 <;> decide)
    (slave_pc_even isC1 0x60 (by decide) (by decide)) r.1 r.2.1 hpcM htrR hnpR (himM ▸ hld)
  have hrun := hblk.trans (hbr.conseq (fun c im h => ⟨h.1, h.2.1⟩)
    (Q' := fun c im => c = _ ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im)
    (fun c im h => ⟨h.1, himM ▸ h.2.1, h.2.2⟩))
  have hcond := branchCond_bne_sub1 hk1 hk4 h27
  refine ⟨r.2.2.2 ++ [(w32 (slaveBase isC1 + 0xcc), .pure)],
    { r.1 with pc := if branchCond 1 (getSReg r.1 .x27) (getSReg r.1 .x0)
        then w32 (slaveBase isC1 + 0x60) else w32 (slaveBase isC1 + 0xd0) },
    by
      rw [commProj_append, hcmM]
      rfl, hrun,
    by rw [hcond]; by_cases hk : k = 1 <;> simp [hk], htrR, hnpR,
    by rw [getSReg_with_pc]; exact h2, by rw [getSReg_with_pc]; exact h8,
    by rw [getSReg_with_pc]; exact h9, by rw [getSReg_with_pc]; exact h3,
    by rw [getSReg_with_pc]; exact h4, by rw [getSReg_with_pc]; exact h6,
    by rw [getSReg_with_pc]; exact h7, by rw [getSReg_with_pc]; exact h26,
    by rw [getSReg_with_pc]; exact h5, by rw [getSReg_with_pc]; exact h12,
    by
      rw [getSReg_with_pc]
      exact h27⟩

theorem p1a_loop_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a3 a4 a5 a6 : W32) (bPtr : W32) (bs : L32) (t1 t2 x26 t0 : W32)
    (hbs1 : 1 ≤ bs.length) (hbs4 : bs.length ≤ 4)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x60))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a3) (hs1 : getSReg c0 .x9 = a4)
    (hgp : getSReg c0 .x3 = a5) (htp : getSReg c0 .x4 = a6)
    (ht1 : getSReg c0 .x6 = t1) (ht2 : getSReg c0 .x7 = t2)
    (hx26 : getSReg c0 .x26 = x26) (ht0 : getSReg c0 .x5 = t0)
    (ha2 : getSReg c0 .x12 = bPtr) (hx27 : getSReg c0 .x27 = w32 bs.length)
    (hbAlign : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 4 * bs.length ≤ 0x1000)
    (hbRead : readWords im0 bPtr bs.length = bs) :
    let (os, (t1', t2', x26', t0')) := p1Run a3 a4 a5 a6 bs (t1, t2, x26, t0)
    ∃ tr c1,
      commProj tr = os.map (.fifoPush (slaveFid isC1)) ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = w32 (slaveBase isC1 + 0xd0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x8 = a3 ∧ getSReg c1 .x9 = a4 ∧
      getSReg c1 .x3 = a5 ∧ getSReg c1 .x4 = a6 ∧
      getSReg c1 .x6 = t1' ∧ getSReg c1 .x7 = t2' ∧
      getSReg c1 .x26 = x26' ∧ getSReg c1 .x5 = t0' ∧
      getSReg c1 .x12 = bPtr + w32 (4 * bs.length) := by
  induction bs generalizing c0 bPtr t1 t2 x26 t0 with
  | nil => cases hbs1
  | cons bj rest ih =>
    simp only [List.length_cons] at hbs1 hbs4 hx27 hbHi hbRead
    rw [readWords_cons im0 bPtr rest.length hbHi] at hbRead
    injection hbRead with hbjVal hrestRead
    have hbLoc : isLocalWordAddr bPtr := ⟨by lia, hbAlign⟩
    obtain ⟨tr1, c1, hcm1, hex1, hpc1, hnt1, hnp1, h2_1, h8_1, h9_1, h3_1, h4_1, h6_1, h7_1,
      h26_1, h5_1, h12_1, h27_1⟩ :=
      p1a_step_exec isC1 c0 im0 a3 a4 a5 a6 bj t1 t2 x26 t0 bPtr (rest.length + 1)
        (by lia) hbs4 hpc hnt hnp hld hs0 hs1 hgp htp ht1 ht2 hx26 ht0 ha2 hx27 hbLoc hbjVal
    cases rest with
    | nil =>
      simp only [p1Run, List.length_nil] at hpc1 h27_1 ⊢
      refine ⟨tr1, c1, hcm1, hex1, hpc1, hnt1, hnp1, h2_1, h8_1, h9_1, h3_1, h4_1, h6_1, h7_1,
        h26_1, h5_1, by simpa using h12_1⟩
    | cons b2 rest2 =>
      simp only [List.length_cons] at hpc1 h27_1 hbs4 hbHi hrestRead
      have hne1 : rest2.length + 1 + 1 ≠ 1 := by lia
      simp only [hne1, ↓reduceIte] at hpc1
      have hb4Nat : (bPtr + 4#32).toNat = bPtr.toNat + 4 := w32_add_nat_eq bPtr 4 (by lia)
      have hih := ih c1 (bPtr + 4#32) _ _ _ _ (by simp) (by simp; lia)
        hpc1 hnt1 hnp1 h8_1 h9_1 h3_1 h4_1 h6_1 h7_1 h26_1 h5_1 h12_1
        (by simpa [Nat.add_sub_cancel] using h27_1)
        (by lia) (by simp; lia) (by simpa using hrestRead)
      rcases hRun : p1Run a3 a4 a5 a6 (b2 :: rest2) _ with ⟨os2, ⟨f1, f2, f3, f4⟩⟩
      rw [hRun] at hih
      dsimp only at hih
      rw [show p1Run a3 a4 a5 a6 (bj :: b2 :: rest2) (t1, t2, x26, t0) =
          ((a3 * bj + t1) :: os2, (f1, f2, f3, f4)) by
        unfold p1Run
        dsimp only [p1Step]
        rw [hRun]]
      dsimp only [List.length_cons]
      obtain ⟨tr2, c2, hcm2, hex2, hpc2, hnt2, hnp2, h2_2, h8_2, h9_2, h3_2, h4_2, h6_2, h7_2,
        h26_2, h5_2, h12_2⟩ := hih
      have hptr : bPtr + 4#32 + w32 (4 * (rest2.length + 1)) =
          bPtr + w32 (4 * (rest2.length + 1 + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      refine ⟨tr1 ++ tr2, c2, by rw [commProj_append, hcm1, hcm2]; rfl,
        hex1.trans (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpc2, hnt2, hnp2, h2_2.trans h2_1, h8_2, h9_2, h3_2, h4_2, h6_2, h7_2, h26_2, h5_2,
        by
          rw [h12_2]
          simpa using hptr⟩

/-! ## 2. Pass 1b Loop (`j = 4..7`, Stores `paHi[0..3]` at `32..44(sp)`) -/

private theorem p1b_step_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a3 a4 a5 a6 bj t1 t2 x26 t0 bPtr dstPtr : W32) (k : Nat) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0xd8))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a3) (hs1 : getSReg c0 .x9 = a4)
    (hgp : getSReg c0 .x3 = a5) (htp : getSReg c0 .x4 = a6)
    (ht1 : getSReg c0 .x6 = t1) (ht2 : getSReg c0 .x7 = t2)
    (hx26 : getSReg c0 .x26 = x26) (ht0 : getSReg c0 .x5 = t0)
    (ha2 : getSReg c0 .x12 = bPtr) (ha1 : getSReg c0 .x11 = dstPtr)
    (hx27 : getSReg c0 .x27 = w32 k)
    (hbLoc : isLocalWordAddr bPtr) (hbVal : im0.readWord (bPtr.extractLsb' 2 10) = bj)
    (hdStk : isMegaStackWordAddr (slaveCid isC1) dstPtr) :
    let (o0, t1', t2', x26', t0') := p1Step a3 a4 a5 a6 bj t1 t2 x26 t0
    let im1 := im0.writeWord (dstPtr.extractLsb' 2 10) o0
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = w32 (slaveBase isC1 + (if k = 1 then 0x14c else 0xd8)) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im1 ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x8 = a3 ∧ getSReg c1 .x9 = a4 ∧
      getSReg c1 .x3 = a5 ∧ getSReg c1 .x4 = a6 ∧
      getSReg c1 .x6 = t1' ∧ getSReg c1 .x7 = t2' ∧
      getSReg c1 .x26 = x26' ∧ getSReg c1 .x5 = t0' ∧
      getSReg c1 .x12 = bPtr + 4#32 ∧ getSReg c1 .x11 = dstPtr + 4#32 ∧
      getSReg c1 .x27 = w32 (k - 1) := by
  dsimp only [p1Step]
  let b := slaveBase isC1
  let head : List (Nat × MegaMiniOp × Nat) :=
    [(b + 0xd8, .lw .x10 .x12 0, 4), (b + 0xdc, .bin .mul .x13 .x8 .x10, 4),
     (b + 0xe0, .bin .mulhu .x1 .x8 .x10, 4), (b + 0xe4, .bin .add .x13 .x13 .x6, 2),
     (b + 0xe6, .sw .x13 .x11 0, 2), (b + 0xe8, .bin .sltu .x15 .x13 .x6, 4),
     (b + 0xec, .bin .add .x1 .x1 .x15, 4)]
  let mid : List (Nat × MegaMiniOp × Nat) :=
    dwmacA0Ops (b + 0xf0) .x9 .x7 .x1 .x14 ++
    dwmacA0Ops (b + 0xf0 + 24) .x3 .x26 .x14 .x1 ++
    dwmacA0Ops (b + 0xf0 + 48) .x4 .x5 .x1 .x14
  let tail : List (Nat × MegaMiniOp × Nat) :=
    [(b + 0x138, .bin .add .x6 .x0 .x7, 2), (b + 0x138 + 2, .bin .add .x7 .x0 .x26, 2),
     (b + 0x138 + 4, .bin .add .x26 .x0 .x5, 2), (b + 0x138 + 6, .bin .add .x5 .x0 .x14, 2),
     (b + 0x138 + 8, .imm .addi .x12 .x12 4, 2), (b + 0x138 + 10, .imm .addi .x11 .x11 4, 2),
     (b + 0x138 + 12, .imm .addi .x27 .x27 (-1), 2), (b + 0x138 + 14, .nop, 2)]
  have hsplit : p1bBodyOps isC1 = (head ++ mid) ++ tail := by
    simp only [p1bBodyOps, head, mid, tail, b, List.append_assoc]
  have hpreH : MegaBlockPre (slaveCid isC1) head c0 im0 [] :=
    pre_lw ha2 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hbLoc) fun _ =>
    pre_bin_skip fun _ => pre_bin_skip fun _ => pre_bin_skip fun _ =>
    pre_sw (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hdStk) fun _ =>
    pre_bin_skip fun _ => pre_bin_skip fun _ => trivial
  let im1 := im0.writeWord (dstPtr.extractLsb' 2 10) (a3 * bj + t1)
  have hEvH : EvBlk head c0 im0 im1 [] (fun cH =>
      getSReg cH .x9 = a4 ∧ getSReg cH .x3 = a5 ∧ getSReg cH .x4 = a6 ∧
      getSReg cH .x10 = bj ∧ getSReg cH .x7 = t2 ∧ getSReg cH .x26 = x26 ∧
      getSReg cH .x5 = t0 ∧ getSReg cH .x8 = a3 ∧ getSReg cH .x2 = getSReg c0 .x2 ∧
      getSReg cH .x12 = bPtr ∧ getSReg cH .x11 = dstPtr ∧ getSReg cH .x27 = w32 k ∧
      getSReg cH .x1 = mulhu32 a3 bj + if (a3 * bj + t1).ult t1 then 1#32 else 0#32) :=
    ev_lw (v := bj) ha2 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hbVal) <|
    ev_mul (by sreg) (by sreg) rfl <|
    ev_mulhu (by sreg) (by sreg) rfl <|
    ev_add (by sreg) (by sreg) rfl <|
    ev_sw (by sreg) (by sreg) (i64w 0 0#32) <|
    ev_sltu (by sreg) (by sreg) rfl <|
    ev_add (by sreg) (by sreg) rfl <|
    by
      rw [BitVec.add_zero]
      exact ev_done ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg,
        by sreg, by sreg, by sreg, by sreg, by sreg⟩
  obtain ⟨cH, trH, heH, hcmH, h9H, h3H, h4H, h10H, h7H, h26H, h5H, h8H, h2H, h12H, h11H,
    h27H, h1H⟩ := hEvH
  have hpcH : cH.pc = w32 (b + 0xf0) := by
    have h := evalMegaBlock_pc head c0 im0 []
    rw [heH, hpc] at h
    exact h.trans (by cases isC1 <;> decide)
  obtain ⟨hpreM, hpcM, himM, hpopsM, hcmM, hw7M, hw26M, hw5M, hw14M, hfrM⟩ :=
    eval_p1Dwmac3 (slaveCid isC1) (b + 0xf0) cH im1 [] a4 a5 a6 bj t2 x26 t0
      (mulhu32 a3 bj + if (a3 * bj + t1).ult t1 then 1#32 else 0#32)
      hpcH h9H h3H h4H h10H h7H h26H h5H h1H
  have hfr2 : getSReg (evalMegaBlock mid cH im1 []).1 .x2 = getSReg c0 .x2 :=
    (hfrM .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h2H
  have hfr8 : getSReg (evalMegaBlock mid cH im1 []).1 .x8 = a3 :=
    (hfrM .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h8H
  have hfr9 : getSReg (evalMegaBlock mid cH im1 []).1 .x9 = a4 :=
    (hfrM .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h9H
  have hfr3 : getSReg (evalMegaBlock mid cH im1 []).1 .x3 = a5 :=
    (hfrM .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h3H
  have hfr4 : getSReg (evalMegaBlock mid cH im1 []).1 .x4 = a6 :=
    (hfrM .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h4H
  have hfr12 : getSReg (evalMegaBlock mid cH im1 []).1 .x12 = bPtr :=
    (hfrM .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h12H
  have hfr11 : getSReg (evalMegaBlock mid cH im1 []).1 .x11 = dstPtr :=
    (hfrM .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h11H
  have hfr27 : getSReg (evalMegaBlock mid cH im1 []).1 .x27 = w32 k :=
    (hfrM .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h27H
  obtain ⟨cM, trM, heM, hcmM', h7M, h26M, h5M, h14M, h2M, h8M, h9M, h3M, h4M,
    h12M, h11M, h27M⟩ :
      ∃ cM trM, evalMegaBlock mid cH im1 [] = (cM, im1, [], trM) ∧ commProj trM = [] ∧
      getSReg cM .x7 = _ ∧ getSReg cM .x26 = _ ∧ getSReg cM .x5 = _ ∧ getSReg cM .x14 = _ ∧
      getSReg cM .x2 = getSReg c0 .x2 ∧ getSReg cM .x8 = a3 ∧ getSReg cM .x9 = a4 ∧
      getSReg cM .x3 = a5 ∧ getSReg cM .x4 = a6 ∧ getSReg cM .x12 = bPtr ∧
      getSReg cM .x11 = dstPtr ∧ getSReg cM .x27 = w32 k :=
    ⟨(evalMegaBlock mid cH im1 []).1, (evalMegaBlock mid cH im1 []).2.2.2,
      by
        rw [← himM, ← hpopsM]
        rfl, hcmM,
      hw7M, hw26M, hw5M, hw14M, hfr2, hfr8, hfr9, hfr3, hfr4, hfr12, hfr11, hfr27⟩
  have hpreAll : MegaBlockPre (slaveCid isC1) (p1bBodyOps isC1) c0 im0 [] := by
    rw [hsplit, megaBlockPre_append, megaBlockPre_append]
    refine ⟨⟨hpreH, by rw [heH]; exact hpreM⟩, ?_⟩
    rw [evalMegaBlock_append, heH, heM]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  let P : CSt → Prop := fun cT =>
    getSReg cT .x2 = getSReg c0 .x2 ∧ getSReg cT .x8 = a3 ∧ getSReg cT .x9 = a4 ∧
    getSReg cT .x3 = a5 ∧ getSReg cT .x4 = a6 ∧
    getSReg cT .x6 = (p1Step a3 a4 a5 a6 bj t1 t2 x26 t0).2.1 ∧
    getSReg cT .x7 = (p1Step a3 a4 a5 a6 bj t1 t2 x26 t0).2.2.1 ∧
    getSReg cT .x26 = (p1Step a3 a4 a5 a6 bj t1 t2 x26 t0).2.2.2.1 ∧
    getSReg cT .x5 = (p1Step a3 a4 a5 a6 bj t1 t2 x26 t0).2.2.2.2 ∧
    getSReg cT .x12 = bPtr + 4#32 ∧ getSReg cT .x11 = dstPtr + 4#32 ∧
    getSReg cT .x27 = w32 (k - 1)
  have hEvT : EvBlk tail cM im1 im1 [] P :=
    ev_add (by sreg) h7M (BitVec.zero_add _) <|
    ev_add (by sreg) (by sreg) (BitVec.zero_add _) <|
    ev_add (by sreg) (by sreg) (BitVec.zero_add _) <|
    ev_add (by sreg) (by sreg) (BitVec.zero_add _) <|
    ev_addi (v := bPtr + 4#32) (by sreg) (by rw [i64w 4 4#32]) <|
    ev_addi (v := dstPtr + 4#32) (by sreg) (by rw [i64w 4 4#32]) <|
    ev_addi (v := w32 (k - 1)) (by sreg) (bv32_add_neg1 k hk1 (by lia)) <|
    ev_nop <|
    ev_done ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg,
      by sreg, by sreg, by sreg⟩
  have hEvAll : EvBlk (p1bBodyOps isC1) c0 im0 im1 [] P := by
    rw [hsplit]
    exact ev_app (ev_app ⟨cH, trH, heH, hcmH, ⟨cM, trM, heM, hcmM', hEvT⟩⟩)
  obtain ⟨cB, trB, hcmB, hblk, hpcB, htrB, hnpB, h2, h8, h9, h3, h4, h6, h7, h26, h5,
    h12, h11, h27⟩ := run_blk (cert_p1bBody isC1) hpc hnt hnp hld hpreAll hEvAll
  have hpcB' : cB.pc = w32 (b + 0x148) := hpcB.trans (by cases isC1 <;> decide)
  have hld1 : MegaImemLoaded (slaveCid isC1) im1 := megaImemLoaded_writeWord_stack hld hdStk
  have hbr := coreIoExec_branch_tgt (slaveCid isC1) (b + 0x148) 1 .x27 .x0 (-112) 4
    (w32 (b + 0xd8)) (w32 (b + 0x14c)) (cert_p1bBr isC1)
    (by cases isC1 <;> decide) (by cases isC1 <;> decide)
    (slave_pc_even isC1 0xd8 (by decide) (by decide)) cB im1 hpcB' htrB hnpB hld1
  have hcond := branchCond_bne_sub1 hk1 hk4 h27
  refine ⟨trB ++ [(w32 (b + 0x148), .pure)],
    { cB with pc := if branchCond 1 (getSReg cB .x27) (getSReg cB .x0)
        then w32 (b + 0xd8) else w32 (b + 0x14c) },
    by
      rw [commProj_append, hcmB]
      rfl, ct hblk hbr,
    by rw [hcond]; by_cases hk : k = 1 <;> simp [hk, b], htrB, hnpB, hld1,
    by rw [getSReg_with_pc]; exact h2, by rw [getSReg_with_pc]; exact h8,
    by rw [getSReg_with_pc]; exact h9, by rw [getSReg_with_pc]; exact h3,
    by rw [getSReg_with_pc]; exact h4, by rw [getSReg_with_pc]; exact h6,
    by rw [getSReg_with_pc]; exact h7, by rw [getSReg_with_pc]; exact h26,
    by rw [getSReg_with_pc]; exact h5, by rw [getSReg_with_pc]; exact h12,
    by rw [getSReg_with_pc]; exact h11, by rw [getSReg_with_pc]; exact h27⟩

theorem p1b_loop_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a3 a4 a5 a6 : W32) (bPtr dstPtr : W32) (bs : L32) (t1 t2 x26 t0 : W32)
    (hbs1 : 1 ≤ bs.length) (hbs4 : bs.length ≤ 4)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0xd8))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a3) (hs1 : getSReg c0 .x9 = a4)
    (hgp : getSReg c0 .x3 = a5) (htp : getSReg c0 .x4 = a6)
    (ht1 : getSReg c0 .x6 = t1) (ht2 : getSReg c0 .x7 = t2)
    (hx26 : getSReg c0 .x26 = x26) (ht0 : getSReg c0 .x5 = t0)
    (ha2 : getSReg c0 .x12 = bPtr) (ha1 : getSReg c0 .x11 = dstPtr)
    (hx27 : getSReg c0 .x27 = w32 bs.length)
    (hbAlign : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 4 * bs.length ≤ 0x1000)
    (hbRead : readWords im0 bPtr bs.length = bs)
    (hdLo : megaImageBytes (slaveCid isC1) ≤ dstPtr.toNat)
    (hdAlign : dstPtr.toNat % 4 = 0) (hdHi : dstPtr.toNat + 4 * bs.length ≤ 0x1000)
    (hdisj : bPtr.toNat + 4 * bs.length ≤ dstPtr.toNat ∨
      dstPtr.toNat + 4 * bs.length ≤ bPtr.toNat) :
    let (os, (t1', t2', x26', t0')) := p1Run a3 a4 a5 a6 bs (t1, t2, x26, t0)
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = w32 (slaveBase isC1 + 0x14c) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + bs.length) ∧
      readWords im1 dstPtr bs.length = os ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x6 = t1' ∧ getSReg c1 .x7 = t2' ∧
      getSReg c1 .x26 = x26' ∧ getSReg c1 .x5 = t0' := by
  induction bs generalizing c0 im0 bPtr dstPtr t1 t2 x26 t0 with
  | nil => cases hbs1
  | cons bj rest ih =>
    simp only [List.length_cons] at hbs1 hbs4 hx27 hbHi hbRead hdHi hdisj
    rw [readWords_cons im0 bPtr rest.length hbHi] at hbRead
    injection hbRead with hbjVal hrestRead
    have hbLoc : isLocalWordAddr bPtr := ⟨by lia, hbAlign⟩
    have hdStk : isMegaStackWordAddr (slaveCid isC1) dstPtr := ⟨hdLo, by lia, hdAlign⟩
    obtain ⟨tr1, c1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, h2_1, h8_1, h9_1, h3_1, h4_1, h6_1,
      h7_1, h26_1, h5_1, h12_1, h11_1, h27_1⟩ :=
      p1b_step_exec isC1 c0 im0 a3 a4 a5 a6 bj t1 t2 x26 t0 bPtr dstPtr (rest.length + 1)
        (by lia) hbs4 hpc hnt hnp hld hs0 hs1 hgp htp ht1 ht2 hx26 ht0 ha2 ha1 hx27
        hbLoc hbjVal hdStk
    let o0 := a3 * bj + t1
    let im1 := im0.writeWord (dstPtr.extractLsb' 2 10) o0
    have hag1 : imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by lia) (by lia) (by lia)
    cases rest with
    | nil =>
      simp only [p1Run, p1Step, List.length_nil] at hpc1 ⊢
      have hrd1 : readWords im1 dstPtr 1 = [o0] := by
        rw [readWords_cons im1 dstPtr 0 (by lia)]
        simp [readWords, im1, WordMem.readWord_writeWord_same]
      refine ⟨tr1, c1, im1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hag1, hrd1,
        h2_1, h6_1, h7_1, h26_1, h5_1⟩
    | cons b2 rest2 =>
      simp only [List.length_cons] at hpc1 h27_1 hbs4 hbHi hdHi hrestRead hdisj
      have hne1 : rest2.length + 1 + 1 ≠ 1 := by lia
      simp only [hne1, ↓reduceIte] at hpc1
      have hb4Nat : (bPtr + 4#32).toNat = bPtr.toNat + 4 := w32_add_nat_eq bPtr 4 (by lia)
      have hd4Nat : (dstPtr + 4#32).toNat = dstPtr.toNat + 4 := w32_add_nat_eq dstPtr 4 (by lia)
      have hrestRead1 : readWords im1 (bPtr + 4#32) (rest2.length + 1) = b2 :: rest2 := by
        rw [← hrestRead]
        apply readWords_eq_of_agreeOutside hag1 (by lia) (by lia)
        rcases hdisj with h1 | h2
        · exact Or.inl (by lia)
        · exact Or.inr (by lia)
      have hih := ih c1 im1 (bPtr + 4#32) (dstPtr + 4#32) _ _ _ _
        (by simp) (by simp; lia) hpc1 hnt1 hnp1 hld1 h8_1 h9_1 h3_1 h4_1 h6_1 h7_1 h26_1 h5_1
        h12_1 h11_1 (by simpa [Nat.add_sub_cancel] using h27_1)
        (by lia) (by simp; lia) (by simpa using hrestRead1)
        (by lia) (by lia) (by simp; lia)
        (by simp only [List.length_cons, hb4Nat, hd4Nat]; lia)
      rcases hRun : p1Run a3 a4 a5 a6 (b2 :: rest2) _ with ⟨os2, ⟨f1, f2, f3, f4⟩⟩
      rw [hRun] at hih
      dsimp only at hih
      rw [show p1Run a3 a4 a5 a6 (bj :: b2 :: rest2) (t1, t2, x26, t0) =
          (o0 :: os2, (f1, f2, f3, f4)) by
        unfold p1Run
        dsimp only [p1Step, o0]
        rw [hRun]]
      dsimp only [List.length_cons]
      obtain ⟨tr2, c2, im2, hcm2, hex2, hpc2, hnt2, hnp2, hld2, hag2, hrd2, h2_2, h6_2, h7_2,
        h26_2, h5_2⟩ := hih
      have hag12 : imemAgreeOutside im0 im2 (dstPtr.toNat / 4)
          (dstPtr.toNat / 4 + (rest2.length + 1 + 1)) :=
        imemAgreeOutside_trans
          (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by lia))
          (imemAgreeOutside_mono hag2 (by lia) (by simp [hd4Nat]; lia))
      have ho0Eq : im2.readWord (dstPtr.extractLsb' 2 10) = o0 := by
        have hidx : (dstPtr.extractLsb' 2 10).toNat < (dstPtr + 4#32).toNat / 4 := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hd4Nat]
          lia
        rw [hag2 _ (Or.inl hidx)]
        exact WordMem.readWord_writeWord_same _ _ _
      have hrd12 : readWords im2 dstPtr (rest2.length + 1 + 1) = o0 :: os2 := by
        rw [readWords_cons im2 dstPtr (rest2.length + 1) (by lia), ho0Eq]
        simpa using congrArg (o0 :: ·) hrd2
      refine ⟨tr1 ++ tr2, c2, im2, by rw [commProj_append, hcm1, hcm2]; rfl,
        hex1.trans (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpc2, hnt2, hnp2, hld2, hag12, hrd12, h2_2.trans h2_1, h6_2, h7_2, h26_2, h5_2⟩

/-! ## 3. Pass 2a Loop (`j = 0..3`, Row 7 + `paHi[0..3]`) -/

private theorem p2a_step_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a7 bj pa cin bPtr paPtr : W32) (k : Nat) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x158))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a7) (ha2 : getSReg c0 .x12 = bPtr)
    (hgp : getSReg c0 .x3 = paPtr) (hra : getSReg c0 .x1 = cin)
    (hx27 : getSReg c0 .x27 = w32 k)
    (hbLoc : isLocalWordAddr bPtr) (hbVal : im0.readWord (bPtr.extractLsb' 2 10) = bj)
    (hpLoc : isLocalWordAddr paPtr) (hpVal : im0.readWord (paPtr.extractLsb' 2 10) = pa) :
    let (lo, cout) := p2Step a7 bj pa cin
    ∃ tr c1,
      commProj tr = [.fifoPush (slaveFid isC1) lo] ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = w32 (slaveBase isC1 + (if k = 1 then 0x188 else 0x158)) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x8 = a7 ∧ getSReg c1 .x12 = bPtr + 4#32 ∧
      getSReg c1 .x3 = paPtr + 4#32 ∧ getSReg c1 .x1 = cout ∧
      getSReg c1 .x27 = w32 (k - 1) ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x6 = getSReg c0 .x6 ∧ getSReg c1 .x7 = getSReg c0 .x7 ∧
      getSReg c1 .x26 = getSReg c0 .x26 ∧ getSReg c1 .x5 = getSReg c0 .x5 := by
  dsimp only [p2Step]
  have hpre : MegaBlockPre (slaveCid isC1) (p2aBodyOps isC1) c0 im0 [] :=
    pre_lw ha2 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hbLoc) fun _ =>
    pre_imm_skip fun _ =>
    pre_lw (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hpLoc) fun _ =>
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial⟩
  have hev : EvBlk (p2aBodyOps isC1) c0 im0 im0
      [.fifoPush (slaveFid isC1) (a7 * bj + pa + cin)] (fun cB =>
      getSReg cB .x8 = a7 ∧ getSReg cB .x12 = bPtr + 4#32 ∧
      getSReg cB .x3 = paPtr + 4#32 ∧
      getSReg cB .x1 = mulhu32 a7 bj + (if (a7 * bj + pa).ult pa then 1#32 else 0#32) +
        (if (a7 * bj + pa + cin).ult cin then 1#32 else 0#32) ∧
      getSReg cB .x27 = w32 (k - 1) ∧ getSReg cB .x2 = getSReg c0 .x2 ∧
      getSReg cB .x6 = getSReg c0 .x6 ∧ getSReg cB .x7 = getSReg c0 .x7 ∧
      getSReg cB .x26 = getSReg c0 .x26 ∧ getSReg cB .x5 = getSReg c0 .x5) :=
    ev_lw (v := bj) ha2 (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hbVal) <|
    ev_addi (v := bPtr + 4#32) (by sreg) (by rw [i64w 4 4#32]) <|
    ev_lw (v := pa) (by sreg) (i64w 0 0#32) (by rw [BitVec.add_zero]; exact hpVal) <|
    ev_mul (by sreg) (by sreg) rfl <|
    ev_mulhu (by sreg) (by sreg) rfl <|
    ev_add (by sreg) (by sreg) rfl <|
    ev_sltu (by sreg) (by sreg) rfl <|
    ev_add (by sreg) (by sreg) rfl <|
    ev_sltu (by sreg) (by sreg) rfl <|
    ev_push (by sreg) <|
    ev_add (by sreg) (by sreg) rfl <|
    ev_add (by sreg) (by sreg) rfl <|
    ev_addi (v := paPtr + 4#32) (by sreg) (by rw [i64w 4 4#32]) <|
    ev_addi (v := w32 (k - 1)) (by sreg) (bv32_add_neg1 k hk1 (by lia)) <|
    ev_done ⟨by sreg, by sreg, by sreg, by sreg, by sreg,
      by sreg, by sreg, by sreg, by sreg, by sreg⟩
  obtain ⟨cB, trB, hcmB, hblk, hpcB, htrB, hnpB, h8, h12, h3, h1, h27,
    h2, h6, h7, h26, h5⟩ := run_blk (cert_p2aBody isC1) hpc hnt hnp hld hpre hev
  have hpcB' : cB.pc = w32 (slaveBase isC1 + 0x184) := hpcB.trans (by cases isC1 <;> decide)
  have hbr := coreIoExec_branch_tgt (slaveCid isC1) (slaveBase isC1 + 0x184) 1 .x27 .x0 (-44) 4
    (w32 (slaveBase isC1 + 0x158)) (w32 (slaveBase isC1 + 0x188)) (cert_p2aBr isC1)
    (by cases isC1 <;> decide) (by cases isC1 <;> decide)
    (slave_pc_even isC1 0x158 (by decide) (by decide)) cB im0 hpcB' htrB hnpB hld
  have hcond := branchCond_bne_sub1 hk1 hk4 h27
  refine ⟨trB ++ [(w32 (slaveBase isC1 + 0x184), .pure)],
    { cB with pc := if branchCond 1 (getSReg cB .x27) (getSReg cB .x0)
        then w32 (slaveBase isC1 + 0x158) else w32 (slaveBase isC1 + 0x188) },
    by
      rw [commProj_append, hcmB]
      rfl, ct hblk hbr,
    by rw [hcond]; by_cases hk : k = 1 <;> simp [hk], htrB, hnpB,
    by rw [getSReg_with_pc]; exact h8, by rw [getSReg_with_pc]; exact h12,
    by rw [getSReg_with_pc]; exact h3, by rw [getSReg_with_pc]; exact h1,
    by rw [getSReg_with_pc]; exact h27, by rw [getSReg_with_pc]; exact h2,
    by rw [getSReg_with_pc]; exact h6, by rw [getSReg_with_pc]; exact h7,
    by rw [getSReg_with_pc]; exact h26, by rw [getSReg_with_pc]; exact h5⟩

theorem p2a_loop_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a7 : W32) (bPtr paPtr : W32) (bs pas : L32) (cin : W32)
    (hl : bs.length = pas.length) (hbs1 : 1 ≤ bs.length) (hbs4 : bs.length ≤ 4)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x158))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a7) (ha2 : getSReg c0 .x12 = bPtr)
    (hgp : getSReg c0 .x3 = paPtr) (hra : getSReg c0 .x1 = cin)
    (hx27 : getSReg c0 .x27 = w32 bs.length)
    (hbAlign : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 4 * bs.length ≤ 0x1000)
    (hbRead : readWords im0 bPtr bs.length = bs)
    (hpAlign : paPtr.toNat % 4 = 0) (hpHi : paPtr.toNat + 4 * bs.length ≤ 0x1000)
    (hpRead : readWords im0 paPtr bs.length = pas) :
    let (los, cfin) := p2Run a7 bs pas cin
    ∃ tr c1,
      commProj tr = los.map (.fifoPush (slaveFid isC1)) ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = w32 (slaveBase isC1 + 0x188) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x8 = a7 ∧ getSReg c1 .x12 = bPtr + w32 (4 * bs.length) ∧
      getSReg c1 .x1 = cfin ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x6 = getSReg c0 .x6 ∧ getSReg c1 .x7 = getSReg c0 .x7 ∧
      getSReg c1 .x26 = getSReg c0 .x26 ∧ getSReg c1 .x5 = getSReg c0 .x5 := by
  induction bs generalizing c0 bPtr paPtr pas cin with
  | nil => cases hbs1
  | cons bj rest ih =>
    cases pas with
    | nil => cases hl
    | cons pa past =>
      simp only [List.length_cons] at hl hbs1 hbs4 hx27 hbHi hbRead hpHi hpRead
      rw [readWords_cons im0 bPtr rest.length hbHi] at hbRead
      rw [readWords_cons im0 paPtr rest.length hpHi] at hpRead
      injection hbRead with hbjVal hrestRead
      injection hpRead with hpaVal hpastRead
      obtain ⟨tr1, c1, hcm1, hex1, hpc1, hnt1, hnp1, h8_1, h12_1, h3_1, h1_1, h27_1,
        h2_1, h6_1, h7_1, h26_1, h5_1⟩ :=
        p2a_step_exec isC1 c0 im0 a7 bj pa cin bPtr paPtr (rest.length + 1) (by lia) hbs4
          hpc hnt hnp hld hs0 ha2 hgp hra hx27 ⟨by lia, hbAlign⟩ hbjVal ⟨by lia, hpAlign⟩ hpaVal
      cases rest with
      | nil =>
        cases past with
        | cons _ _ => cases hl
        | nil =>
          simp only [p2Run, p2Step, List.length_nil] at hpc1 ⊢
          refine ⟨tr1, c1, hcm1, hex1, hpc1, hnt1, hnp1, h8_1, by simpa using h12_1,
            h1_1, h2_1, h6_1, h7_1, h26_1, h5_1⟩
      | cons b2 rest2 =>
        cases past with
        | nil => cases hl
        | cons pa2 past2 =>
          simp only [List.length_cons] at hl hpc1 h27_1 hbs4 hbHi hpHi hrestRead hpastRead
          have hne1 : rest2.length + 1 + 1 ≠ 1 := by lia
          simp only [hne1, ↓reduceIte] at hpc1
          have hb4Nat : (bPtr + 4#32).toNat = bPtr.toNat + 4 := w32_add_nat_eq bPtr 4 (by lia)
          have hp4Nat : (paPtr + 4#32).toNat = paPtr.toNat + 4 := w32_add_nat_eq paPtr 4 (by lia)
          have hih := ih c1 (bPtr + 4#32) (paPtr + 4#32) (pa2 :: past2) _
            (by simp; lia) (by simp) (by simp; lia) hpc1 hnt1 hnp1 h8_1 h12_1 h3_1 h1_1
            (by simpa [Nat.add_sub_cancel] using h27_1)
            (by lia) (by simp; lia) (by simpa using hrestRead)
            (by lia) (by simp; lia) (by simpa using hpastRead)
          rcases hRun : p2Run a7 (b2 :: rest2) (pa2 :: past2) _ with ⟨los2, cfin⟩
          rw [hRun] at hih
          dsimp only at hih
          rw [show p2Run a7 (bj :: b2 :: rest2) (pa :: pa2 :: past2) cin =
              ((a7 * bj + pa + cin) :: los2, cfin) by
            unfold p2Run
            dsimp only [p2Step]
            rw [hRun]]
          dsimp only [List.length_cons]
          obtain ⟨tr2, c2, hcm2, hex2, hpc2, hnt2, hnp2, h8_2, h12_2, h1_2,
            h2_2, h6_2, h7_2, h26_2, h5_2⟩ := hih
          have hptr : bPtr + 4#32 + w32 (4 * (rest2.length + 1)) =
              bPtr + w32 (4 * (rest2.length + 1 + 1)) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_ofNat]
            lia
          refine ⟨tr1 ++ tr2, c2, by rw [commProj_append, hcm1, hcm2]; rfl,
            hex1.trans (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
            hpc2, hnt2, hnp2, h8_2, by rw [h12_2]; simpa using hptr, h1_2,
            h2_2.trans h2_1, h6_2.trans h6_1, h7_2.trans h7_1, h26_2.trans h26_1, h5_2.trans h5_1⟩

/-! ## 4. Pass 2b Epilogue (`j = 4..7` + Push Final Carry + `ret`) -/

private theorem cert_row7 (isC1 : Bool) (i : Fin 4) :
    let (off, bOfs, paReg) := match i.1 with
      | 0 => (0x188, (0 : Int64), Reg.x6) | 1 => (0x1ac, (4 : Int64), Reg.x7)
      | 2 => (0x1d0, (8 : Int64), Reg.x26) | _ => (0x1f4, (12 : Int64), Reg.x5)
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + off) 10 =
      some (row7RegOps (slaveBase isC1 + off) (slaveFid isC1) bOfs paReg) := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => dsimp only; cases isC1 <;> decide
private theorem cert_p2bTail (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + 0x218) 3 =
      some [(slaveBase isC1 + 0x218, .fifoPush (slaveFid isC1) .x1, 2),
            (slaveBase isC1 + 0x21a, .lw .x1 .x2 52, 2),
            (slaveBase isC1 + 0x21c, .imm .addi .x2 .x2 64, 2)] := by
  cases isC1 <;> decide

private theorem row7Reg_exec (isC1 : Bool) (pc : Nat) (bOfs : Int64) (paReg : Reg)
    (hcert : decodeMegaBlock (slaveCid isC1) pc 10 =
      some (row7RegOps pc (slaveFid isC1) bOfs paReg))
    (c0 : CSt) (im0 : Imem) (a7 bj pa cin bPtr : W32)
    (hpa : paReg ≠ .x10 ∧ paReg ≠ .x13 ∧ paReg ≠ .x14 ∧ paReg ≠ .x15 ∧ paReg ≠ .x1)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a7) (ha2 : getSReg c0 .x12 = bPtr)
    (hpaV : getSReg c0 paReg = pa) (hra : getSReg c0 .x1 = cin)
    (hloc : isLocalWordAddr (bPtr + bOfs.toBitVec.setWidth 32))
    (hbj : im0.readWord ((bPtr + bOfs.toBitVec.setWidth 32).extractLsb' 2 10) = bj) :
    let (lo, cout) := p2Step a7 bj pa cin
    ∃ tr c1,
      commProj tr = [.fifoPush (slaveFid isC1) lo] ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = w32 (pc + 36) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = cout ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x1 →
        getSReg c1 reg = getSReg c0 reg := by
  dsimp only [p2Step]
  obtain ⟨hpre, hpc1, him1, _, hcm1, hc1, hfr1⟩ :=
    eval_row7Reg (slaveCid isC1) pc (slaveFid isC1) bOfs paReg c0 im0 [] a7 bj pa cin bPtr
      hpa hpc hs0 ha2 hpaV hra hloc hbj
  let r := evalMegaBlock (row7RegOps pc (slaveFid isC1) bOfs paReg) c0 im0 []
  have hblk := coreIoExec_of_megaBlock (slaveCid isC1) 10 pc
    (row7RegOps pc (slaveFid isC1) bOfs paReg) hcert c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  exact ⟨r.2.2.2, r.1, hcm1, hblk.conseq (fun _ _ h => h) (fun c im h => ⟨h.1, him1 ▸ h.2.1,
    h.2.2⟩),
    hpc1, (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, hc1, hfr1⟩

theorem p2b_epilogue_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a7 b4 b5 b6 b7 t1 t2 x26 t0 cMid bHiPtr sp ra : W32)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x188))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a7) (ha2 : getSReg c0 .x12 = bHiPtr)
    (hsp : getSReg c0 .x2 = sp) (hra : getSReg c0 .x1 = cMid)
    (ht1 : getSReg c0 .x6 = t1) (ht2 : getSReg c0 .x7 = t2)
    (hx26 : getSReg c0 .x26 = x26) (ht0 : getSReg c0 .x5 = t0)
    (hbAlign : bHiPtr.toNat % 4 = 0) (hbHi : bHiPtr.toNat + 16 ≤ 0x1000)
    (hbRead : readWords im0 bHiPtr 4 = [b4, b5, b6, b7])
    (hspAlign : sp.toNat % 4 = 0) (hspHi : sp.toNat + 64 ≤ 0x1000)
    (hraVal : im0.readWord ((sp + 52#32).extractLsb' 2 10) = ra)
    (hraEven : ra &&& ~~~1#32 = ra) :
    let (p2Hi, cFin) := p2Run a7 [b4, b5, b6, b7] [t1, t2, x26, t0] cMid
    ∃ tr c1,
      commProj tr = (p2Hi ++ [cFin]).map (.fifoPush (slaveFid isC1)) ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp + 64#32 := by
  let b := slaveBase isC1
  let f := slaveFid isC1
  have hb4v : im0.readWord ((bHiPtr + (0 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) = b4 ∧
      im0.readWord ((bHiPtr + (4 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) = b5 ∧
      im0.readWord ((bHiPtr + (8 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) = b6 ∧
      im0.readWord ((bHiPtr + (12 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) = b7 := by
    rw [readWords_cons im0 bHiPtr 3 (by lia)] at hbRead
    injection hbRead with h4 hr1
    rw [readWords_cons im0 (bHiPtr + 4#32) 2 (by rw [w32_add_nat_eq bHiPtr 4 (by lia)]; lia)]
      at hr1
    injection hr1 with h5 hr2
    have h8e : bHiPtr + 4#32 + 4#32 = bHiPtr + 8#32 := by bv_omega
    have h12e : bHiPtr + 8#32 + 4#32 = bHiPtr + 12#32 := by bv_omega
    rw [h8e, readWords_cons im0 (bHiPtr +
      8#32) 1 (by rw [w32_add_nat_eq bHiPtr 8 (by lia)]; lia)] at hr2
    injection hr2 with h6 hr3
    rw [h12e, readWords_cons im0 (bHiPtr +
      12#32) 0 (by rw [w32_add_nat_eq bHiPtr 12 (by lia)]; lia)] at hr3
    injection hr3 with h7 _
    exact ⟨by simpa [i64w (0 : Int64) 0#32] using h4, by simpa [i64w (4 : Int64) 4#32] using h5,
      by simpa [i64w (8 : Int64) 8#32] using h6, by simpa [i64w (12 : Int64) 12#32] using h7⟩
  have hloc0 : isLocalWordAddr (bHiPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simpa [i64w (0 : Int64) 0#32] using addr_off_local bHiPtr 0 (by lia) hbAlign (by decide)
  have hloc4 : isLocalWordAddr (bHiPtr + (4 : Int64).toBitVec.setWidth 32) := by
    simpa [i64w (4 : Int64) 4#32] using addr_off_local bHiPtr 4 (by lia) hbAlign (by decide)
  have hloc8 : isLocalWordAddr (bHiPtr + (8 : Int64).toBitVec.setWidth 32) := by
    simpa [i64w (8 : Int64) 8#32] using addr_off_local bHiPtr 8 (by lia) hbAlign (by decide)
  have hloc12 : isLocalWordAddr (bHiPtr + (12 : Int64).toBitVec.setWidth 32) := by
    simpa [i64w (12 : Int64) 12#32] using addr_off_local bHiPtr 12 (by lia) hbAlign (by decide)
  obtain ⟨o4, c4, hs0e⟩ : ∃ o c, p2Step a7 b4 t1 cMid = (o, c) := ⟨_, _, rfl⟩
  have h0 := row7Reg_exec isC1 (b + 0x188) 0 .x6 (cert_row7 isC1 0) c0 im0 a7 b4 t1 cMid bHiPtr
    (by decide) hpc hnt hnp hld hs0 ha2 ht1 hra hloc0 hb4v.1
  rw [hs0e] at h0
  dsimp only at h0
  obtain ⟨tr0, s0, hcm0, hex0, hpc0, hnt0, hnp0, hc0, hfr0⟩ := h0
  have h0_8 := (hfr0 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs0
  have h0_12 := (hfr0 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha2
  have h0_7 := (hfr0 .x7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht2
  have h0_26 := (hfr0 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx26
  have h0_5 := (hfr0 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht0
  have h0_2 := (hfr0 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp
  obtain ⟨o5, c5, hs1e⟩ : ∃ o c, p2Step a7 b5 t2 c4 = (o, c) := ⟨_, _, rfl⟩
  have h1 := row7Reg_exec isC1 (b + 0x1ac) 4 .x7 (cert_row7 isC1 1) s0 im0 a7 b5 t2 c4 bHiPtr
    (by decide) (by rw [show b + 0x188 + 36 = b + 0x1ac by lia] at hpc0; exact hpc0)
    hnt0 hnp0 hld h0_8 h0_12 h0_7 hc0 hloc4 hb4v.2.1
  rw [hs1e] at h1
  dsimp only at h1
  obtain ⟨tr1, s1, hcm1, hex1, hpc1, hnt1, hnp1, hc1, hfr1⟩ := h1
  have h1_8 := (hfr1 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0_8
  have h1_12 := (hfr1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0_12
  have h1_26 := (hfr1 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0_26
  have h1_5 := (hfr1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0_5
  have h1_2 := (hfr1 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0_2
  obtain ⟨o6, c6, hs2e⟩ : ∃ o c, p2Step a7 b6 x26 c5 = (o, c) := ⟨_, _, rfl⟩
  have h2 := row7Reg_exec isC1 (b + 0x1d0) 8 .x26 (cert_row7 isC1 2) s1 im0 a7 b6 x26 c5 bHiPtr
    (by decide) (by rw [show b + 0x1ac + 36 = b + 0x1d0 by lia] at hpc1; exact hpc1)
    hnt1 hnp1 hld h1_8 h1_12 h1_26 hc1 hloc8 hb4v.2.2.1
  rw [hs2e] at h2
  dsimp only at h2
  obtain ⟨tr2, s2, hcm2, hex2, hpc2, hnt2, hnp2, hc2, hfr2⟩ := h2
  have h2_8 := (hfr2 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1_8
  have h2_12 := (hfr2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1_12
  have h2_5 := (hfr2 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1_5
  have h2_2 := (hfr2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1_2
  obtain ⟨o7, cFin, hs3e⟩ : ∃ o c, p2Step a7 b7 t0 c6 = (o, c) := ⟨_, _, rfl⟩
  have h3 := row7Reg_exec isC1 (b + 0x1f4) 12 .x5 (cert_row7 isC1 3) s2 im0 a7 b7 t0 c6 bHiPtr
    (by decide) (by rw [show b + 0x1d0 + 36 = b + 0x1f4 by lia] at hpc2; exact hpc2)
    hnt2 hnp2 hld h2_8 h2_12 h2_5 hc2 hloc12 hb4v.2.2.2
  rw [hs3e] at h3
  dsimp only at h3
  obtain ⟨tr3, s3, hcm3, hex3, hpc3, hnt3, hnp3, hc3, hfr3⟩ := h3
  have h3_2 := (hfr3 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2_2
  have hpc3' : s3.pc = w32 (b + 0x218) := by
    rw [show b + 0x1f4 + 36 = b + 0x218 by lia] at hpc3; exact hpc3
  let tail : List (Nat × MegaMiniOp × Nat) :=
    [(b + 0x218, .fifoPush f .x1, 2), (b + 0x21a, .lw .x1 .x2 52, 2),
     (b + 0x21c, .imm .addi .x2 .x2 64, 2)]
  have hpreT : MegaBlockPre (slaveCid isC1) tail s3 im0 [] :=
    pre_push <| pre_lw (by sreg) (i64w 52 52#32)
      (addr_off_local sp 52 (by lia) hspAlign (by decide)) fun _ => ⟨trivial, trivial⟩
  have hevT : EvBlk tail s3 im0 im0 [.fifoPush f cFin] (fun cT =>
      getSReg cT .x1 = ra ∧ getSReg cT .x2 = sp + 64#32) :=
    ev_push hc3 <|
    ev_lw (v := ra) (by sreg) (i64w 52 52#32) hraVal <|
    ev_addi (v := sp + 64#32) (by sreg) (by rw [i64w 64 64#32]) <|
    ev_done ⟨by sreg, by sreg⟩
  obtain ⟨cT, trT, hcmT, hblkT, hpcT, htrT, hnpT, h1T, h2T⟩ :=
    run_blk (cert_p2bTail isC1) hpc3' hnt3 hnp3 hld hpreT hevT
  have hpcT' : cT.pc = w32 (b + 0x21e) := hpcT.trans (by cases isC1 <;> decide)
  have hret := coreIoExec_jalr (slaveCid isC1) (b + 0x21e) .x1 (cert_ret isC1)
    cT im0 hpcT' htrT hnpT hld (by rw [h1T]; exact hraEven)
  have hrun := ct (ct (ct (ct (ct hex0 hex1) hex2) hex3) hblkT) hret
  simp only [p2Run, hs0e, hs1e, hs2e, hs3e]
  refine ⟨((((tr0 ++ tr1) ++ tr2) ++ tr3) ++ trT) ++ [(w32 (b + 0x21e), .pure)],
    { cT with pc := getSReg cT .x1 },
    by
      rw [commProj_append, commProj_append, commProj_append, commProj_append, commProj_append,
        hcm0, hcm1, hcm2, hcm3, hcmT]
      rfl,
    hrun, h1T, htrT, hnpT, by rw [getSReg_with_pc]; exact h1T,
    by
      rw [getSReg_with_pc]
      exact h2T⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
