/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.StepKitBase
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Soundness of `XyzzFastOp` vs `BioIsa.stepCoreCleanOp` (`P256.XyzzEcdsa1Bio.StepKitCore`)

Proves the complete 31-op 1-step simulation theorem `xyzzStepCoreClean_sound` directly against
`BioIsa.stepCoreCleanOp 0`, yielding `.stepped`, `XyzzFastRel`, `XyzzImemLoaded`,
`XyzzNonFifoFrame`, `SharedCommStateEq`, and read/write non-blocking for `ExactCycleStepPrecond`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Low-Level `BioIsa` Register, FIFO, & Local-SRAM Helpers -/

private theorem bv32_even_mask {x : BitVec 32} (h : x.getLsbD 0 = false) :
    x &&& ~~~1#32 = x := by wnf_omega

private theorem bv32_mask_even (x : BitVec 32) : (x &&& ~~~1#32).getLsbD 0 = false := by wnf_omega

private theorem int64_add_setWidth32 (pc32 : BitVec 32) (ofs : Int64) :
    (Int64.ofBitVec (pc32.zeroExtend 64) + ofs).toBitVec.setWidth 32 =
      pc32 + ofs.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  change (pc32.zeroExtend 64 + ofs.toBitVec).toNat % 2 ^ 32 = _
  simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hpc := pc32.isLt
  rw [Nat.mod_eq_of_lt (by omega : pc32.toNat < 2 ^ 64),
    show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 from rfl, Nat.mod_mul_left_mod, Nat.add_mod,
    Nat.mod_eq_of_lt hpc]

private theorem int64_zeroExtend_setWidth32 (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by wnf_omega

private theorem nextPcMask_eq (pc : BitVec 32) (sz : Nat) :
    (Int64.ofBitVec (((pc + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
      &&& ~~~1#32 = (pc + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
  rw [int64_zeroExtend_setWidth32]
  wnf_omega

private theorem tgtMask_eq (pc : BitVec 32) (ofs : Int64) :
    (Int64.ofBitVec ((((Int64.ofBitVec (pc.zeroExtend 64) + ofs).toBitVec.setWidth 32)
      &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
    (pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 := by
  rw [int64_zeroExtend_setWidth32, int64_add_setWidth32]
  wnf_omega

private theorem sreg_ofReg_eq {r : Reg} {sr : SReg} (h : SReg.ofReg? r = some sr) :
    sr.toReg = r := by
  cases r <;> simp [SReg.ofReg?] at h <;> subst h <;> rfl

private theorem regToFifo_eq {r : Reg} {fid : FifoId} (h : xyzzRegToFifo? r = some fid) :
    (r = .x16 ∧ fid = ⟨0, by decide⟩) ∨
    (r = .x17 ∧ fid = ⟨1, by decide⟩) ∨
    (r = .x18 ∧ fid = ⟨2, by decide⟩) ∨
    (r = .x19 ∧ fid = ⟨3, by decide⟩) := by
  cases r <;> simp [xyzzRegToFifo?] at h <;> subst h <;> simp

private theorem regToFifo_ne_x0 {r : Reg} {fid : FifoId} (h : xyzzRegToFifo? r = some fid) :
    r ≠ .x0 := by
  rcases regToFifo_eq h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

private theorem evalRegs_get_lt16 (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (op : Operation) (r : Reg) (hr : r.toNat < 16) :
    (archEvalRegs 0 c sh env op).get r = c.regs.get r := by
  unfold archEvalRegs
  rcases opSrcRegs op with ⟨s1, s2⟩
  have h1 : (match s1 with
    | some x => if x.toNat ≥ 16 then c.regs.toRegFile.set x (readBioReg 0 c sh env x)
                else c.regs.toRegFile
    | none => c.regs.toRegFile).get r = c.regs.get r := by
    cases s1 with
    | none => exact BioRegs.toRegFile_get_lt16 _ hr
    | some r1 =>
      dsimp only
      split
      · rw [RegFile.get_set_of_ne _ (fun | rfl => by omega), BioRegs.toRegFile_get_lt16 _ hr]
      · exact BioRegs.toRegFile_get_lt16 _ hr
  cases s2 with
  | none => exact h1
  | some r2 =>
    dsimp only
    split
    · rw [RegFile.get_set_of_ne _ (fun | rfl => by omega)]
      exact h1
    · exact h1

private theorem evalRegs_get_hi (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (op : Operation) (r : Reg) (hge : r.toNat ≥ 16) (hne0 : r ≠ .x0)
    (hsrc : (opSrcRegs op).1 = some r ∨ (opSrcRegs op).2 = some r) :
    (archEvalRegs 0 c sh env op).get r = readBioReg 0 c sh env r := by
  unfold archEvalRegs
  rcases hops : opSrcRegs op with ⟨s1, s2⟩
  rw [hops] at hsrc
  dsimp only at hsrc ⊢
  rcases hsrc with rfl | rfl
  · cases s2 with
    | none =>
      dsimp only
      simp only [hge, ↓reduceIte]
      exact RegFile.get_set_same _ hne0 _
    | some r2 =>
      dsimp only
      by_cases hx : r2 = r
      · subst hx
        simp only [hge, ↓reduceIte]
        exact RegFile.get_set_same _ hne0 _
      · split
        · rw [RegFile.get_set_of_ne _ hx]
          exact RegFile.get_set_same _ hne0 _
        · exact RegFile.get_set_same _ hne0 _
  · dsimp only
    simp only [hge, ↓reduceIte]
    exact RegFile.get_set_same _ hne0 _

private theorem evalRegs_get_sreg (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (fs : XyzzFastState) (hrel : XyzzFastRel c sh fs)
    (op : Operation) (sr : SReg)
    (hsrc : (opSrcRegs op).1 = some sr.toReg ∨ (opSrcRegs op).2 = some sr.toReg) :
    (archEvalRegs 0 c sh env op).get sr.toReg = fs.getR sr := by
  cases sr with
  | x26 =>
    exact (evalRegs_get_hi c sh env op .x26 (by decide) (by decide) hsrc).trans hrel.x26Eq
  | x27 =>
    exact (evalRegs_get_hi c sh env op .x27 (by decide) (by decide) hsrc).trans hrel.x27Eq
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7
  | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    dsimp only [XyzzFastState.getR]
    rw [evalRegs_get_lt16 c sh env op _ (by decide), hrel.regsEq]

private theorem applyDeviceWrite_sreg (c : BioCoreState) (sh : BioSharedState)
    (fs : XyzzFastState) (hrel : XyzzFastRel c sh fs) (rd : SReg) (v : BitVec 32)
    (nextPc : BitVec 32) (heven : nextPc.getLsbD 0 = false) :
    let (c1, sh1) := applyDeviceWrite c sh rd.toReg v
    sh1 = sh ∧ XyzzFastRel { c1 with pc := nextPc } sh1 { fs.setR rd v with pc := nextPc } := by
  cases rd with
  | x0 =>
    exact ⟨rfl, ⟨hrel.notTrapped, hrel.noPending, heven, rfl, hrel.regsEq,
      hrel.x26Eq, hrel.x27Eq, hrel.memEq, hrel.fifosEq⟩⟩
  | x26 =>
    exact ⟨rfl, ⟨hrel.notTrapped, hrel.noPending, heven, rfl, hrel.regsEq,
      rfl, hrel.x27Eq, hrel.memEq, hrel.fifosEq⟩⟩
  | x27 =>
    exact ⟨rfl, ⟨hrel.notTrapped, hrel.noPending, heven, rfl, hrel.regsEq,
      hrel.x26Eq, rfl, hrel.memEq, hrel.fifosEq⟩⟩
  | x1 | x2 | x3 | x4 | x5 | x6 | x7
  | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    refine ⟨rfl, ⟨hrel.notTrapped, hrel.noPending, heven, rfl, ?_,
      hrel.x26Eq, hrel.x27Eq, hrel.memEq, hrel.fifosEq⟩⟩
    dsimp only [applyDeviceWrite, XyzzFastState.setR]
    rw [hrel.regsEq]

private theorem checkWriteBlock_sreg (sh : BioSharedState) (env : BioCoreEnv) (rd : SReg) :
    checkWriteBlock sh env rd.toReg = none := by cases rd <;> rfl

private theorem reg_beq_x31_false {r : Reg} (h : r ≠ .x31) : (r == .x31) = false := by
  cases r <;> first | exact absurd rfl h | rfl

private theorem sreg_beq_x0_false {r : SReg} (h : r ≠ .x0) : (r == .x0) = false := by
  cases r <;> first | exact absurd rfl h | rfl

private theorem sreg_some_ne_x30 (r : SReg) : (some r.toReg == some Reg.x30) = false := by
  cases r <;> rfl

private theorem fifoMaskOfReg_sreg (r : SReg) : fifoMaskOfReg r.toReg = 0#4 := by cases r <;> rfl

private theorem popMaskedFifos_zero (sh : BioSharedState) : popMaskedFifos sh 0#4 = sh := rfl

private theorem sreg_src2_noblock (c : BioCoreState) (sh : BioSharedState)
    (op : Operation) (s1 s2 : SReg) (h : opSrcRegs op = (some s1.toReg, some s2.toReg)) :
    archFifoRdMask op = 0#4 ∧ checkArchReadBlock c sh op = none := by
  have hm : archFifoRdMask op = 0#4 := by
    unfold archFifoRdMask
    rw [h]
    dsimp only
    rw [fifoMaskOfReg_sreg, fifoMaskOfReg_sreg]
    rfl
  have hev : archEventRd op = false := by
    unfold archEventRd
    rw [h]
    dsimp only
    rw [sreg_some_ne_x30, sreg_some_ne_x30]
    rfl
  refine ⟨hm, ?_⟩
  unfold checkArchReadBlock
  rw [hm, hev]
  rfl

private theorem sreg_src1_noblock (c : BioCoreState) (sh : BioSharedState)
    (op : Operation) (s1 : SReg) (h : opSrcRegs op = (some s1.toReg, none)) :
    archFifoRdMask op = 0#4 ∧ checkArchReadBlock c sh op = none := by
  have hm : archFifoRdMask op = 0#4 := by
    unfold archFifoRdMask
    rw [h]
    dsimp only
    rw [fifoMaskOfReg_sreg]
    rfl
  have hev : archEventRd op = false := by
    unfold archEventRd
    rw [h]
    dsimp only
    rw [sreg_some_ne_x30]
    rfl
  refine ⟨hm, ?_⟩
  unfold checkArchReadBlock
  rw [hm, hev]
  rfl

private theorem sreg_get_set_cases (rf : RegFile 32) (sd : SReg) (v : BitVec 32)
    (pc : BitVec 32) (sh : BioSharedState) :
    some (pc, (if sd == .x0 then none else some sd.toReg).map (fun r =>
      (rf.set sd.toReg v).get r), sh) =
    some (pc, if sd == .x0 then none else some v, sh) := by
  cases sd with
  | x0 => rfl
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15
  | x26 | x27 =>
    change some (pc, some ((rf.set _ v).get _), sh) = some (pc, some v, sh)
    rw [RegFile.get_set_same _ (by decide)]

private theorem fifo_get_eq (sh : BioSharedState) (fs : XyzzFastState)
    (hf : sh.fifos = ⟨fs.f0, fs.f1, fs.f2, fs.f3⟩) (fid : FifoId) :
    sh.fifos.get fid = fs.getFifo fid := by
  rw [hf]
  rcases fid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem setFifo_fields (fs : XyzzFastState) (fid : FifoId) (f : BioFifo) :
    (fs.setFifo fid f).pc = fs.pc ∧
    (fs.setFifo fid f).regs = fs.regs ∧
    (fs.setFifo fid f).x26 = fs.x26 ∧
    (fs.setFifo fid f).x27 = fs.x27 ∧
    (fs.setFifo fid f).mem = fs.mem := by
  rcases fid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem fastRel_setFifo {c sh fs} (hrel : XyzzFastRel c sh fs)
    (fid : FifoId) (f : BioFifo) :
    XyzzFastRel c { sh with fifos := sh.fifos.set fid f } (fs.setFifo fid f) := by
  have ⟨hfp, hfr, hfx6, hfx7, hfm⟩ := setFifo_fields fs fid f
  refine ⟨hrel.notTrapped, hrel.noPending, hfp ▸ hrel.pcEven, hfp ▸ hrel.pcEq,
    hfr ▸ hrel.regsEq, hfx6 ▸ hrel.x26Eq, hfx7 ▸ hrel.x27Eq, fun a => hfm ▸ hrel.memEq a, ?_⟩
  rw [hrel.fifosEq]
  rcases fid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private noncomputable def fifoBit4 : FifoId → BitVec 4
  | ⟨0, _⟩ => 1#4 | ⟨1, _⟩ => 2#4 | ⟨2, _⟩ => 4#4 | ⟨3, _⟩ => 8#4

private theorem popMaskedFifos_single (sh : BioSharedState) (fid : FifoId) :
    popMaskedFifos sh (fifoBit4 fid ||| 0#4) =
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } := by
  rcases fid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp [popMaskedFifos, fifoBit4]

private theorem firstEmptyFifo_single (sh : BioSharedState) (fid : FifoId)
    (hr : (sh.fifos.get fid).readable = true) :
    firstEmptyFifo sh (fifoBit4 fid ||| 0#4) = none := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    unfold firstEmptyFifo fifoBit4
    simpa [hr] using hr

private theorem fifo_checkWriteBlock_none (sh : BioSharedState) (env : BioCoreEnv)
    (r : Reg) (fid : FifoId) (hfid : xyzzRegToFifo? r = some fid)
    (hw : (sh.fifos.get fid).writable = true) :
    checkWriteBlock sh env r = none := by
  rcases regToFifo_eq hfid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    unfold checkWriteBlock
    dsimp only
    rw [hw]
    rfl

private theorem applyDeviceWrite_fifo (c : BioCoreState) (sh : BioSharedState)
    (rd : Reg) (fid : FifoId) (hfid : xyzzRegToFifo? rd = some fid) (v : BitVec 32) :
    applyDeviceWrite c sh rd v =
      (c, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }) := by
  rcases regToFifo_eq hfid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem mergeWordMask_allOnes (old v : BitVec 32) :
    mergeWordMask old v 0b1111#4 = v := by
  unfold mergeWordMask
  simp only [show (0b1111#4).getLsbD 0 = true from rfl,
    show (0b1111#4).getLsbD 1 = true from rfl,
    show (0b1111#4).getLsbD 2 = true from rfl,
    show (0b1111#4).getLsbD 3 = true from rfl, ↓reduceIte]
  wnf_omega

private theorem mem_loadInt_empty_4 (a : BitVec 32) : Mem.loadInt (∅ : Mem 32) a 4 = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp [List.range, List.range.loop, Std.ExtHashMap.get?_eq_getElem?]

theorem bioReadWord32_local_lt (sh : BioSharedState) (a : BitVec 32) (hlt : a.toNat < 0x1000) :
    bioReadWord32 0 sh a = (sh.imems.get 0).readWord (a.extractLsb' 2 10) := by
  unfold bioReadWord32
  rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt]

private theorem bioWriteWord32_readWord (sh : BioSharedState) (a v : BitVec 32)
    (hlt : a.toNat < 0x1000) (w : BitVec 10) :
    ((bioWriteWord32 0 sh a v).imems.get 0).readWord w =
      if w == a.extractLsb' 2 10 then v else (sh.imems.get 0).readWord w := by
  unfold bioWriteWord32 bioWriteMasked
  rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt]
  dsimp only [WordMem.writeMasked]
  rw [Vec4.get_set_same, show (15#4 == 0#4) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, mergeWordMask_allOnes]
  by_cases h : w = a.extractLsb' 2 10
  · subst h
    simp [WordMem.readWord_writeWord_same]
  · simp [beq_false_of_ne h, WordMem.readWord_writeWord_ne _ (Ne.symm h)]

private theorem bioWriteWord32_imemLoaded {sh : BioSharedState}
    (him : XyzzImemLoaded (sh.imems.get 0)) {a v : BitVec 32}
    (hlo : 0x0edc ≤ a.toNat) (hhi : a.toNat < 0x1000) :
    XyzzImemLoaded ((bioWriteWord32 0 sh a v).imems.get 0) := by
  unfold bioWriteWord32 bioWriteMasked
  rw [routeAddr_localRam_of_lt_0x1000 _ _ hhi]
  dsimp only [WordMem.writeMasked]
  rw [Vec4.get_set_same, show (15#4 == 0#4) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, mergeWordMask_allOnes]
  refine xyzzImemLoaded_writeWord_stack him ?_ v
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem bioWriteWord32_frame (sh : BioSharedState) (a v : BitVec 32)
    (hlt : a.toNat < 0x1000) :
    XyzzFullFrame sh (bioWriteWord32 0 sh a v) := by
  unfold bioWriteWord32 bioWriteMasked
  rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => Vec4.get_set_of_ne _ hj.symm _⟩

private theorem bioWriteWord32_commEq (sh : BioSharedState) (a v : BitVec 32)
    (hlt : a.toNat < 0x1000) :
    SharedCommStateEq (bioWriteWord32 0 sh a v) sh := by
  unfold bioWriteWord32 bioWriteMasked
  rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt]
  exact sharedCommStateEq_refl sh

/-! ## 2. Unified `stepCoreCleanOp` Reduction Templates -/

/-- Unified postcondition asserted by `xyzzStepCoreClean_sound`. -/
abbrev XyzzCleanPost (c : BioCoreState) (sh : BioSharedState) (clk : BitVec 30)
    (fs : XyzzFastState) (op : Operation) (fop : XyzzFastOp) (sz : Nat) : Prop :=
  let env : BioCoreEnv := { quantum := false, clkCount := clk }
  let (c', sh', st) := stepCoreCleanOp 0 c sh env op sz
  st = .stepped ∧
  XyzzFastRel c' sh' (execXyzzOp clk fop sz fs) ∧
  XyzzImemLoaded (sh'.imems.get 0) ∧
  XyzzNonFifoFrame sh sh' ∧
  SharedCommStateEq sh' (applyBioIoOps sh (fastOpIoOps clk fop fs)) ∧
  checkArchReadBlock c sh op = none ∧
  (∀ r, opArchRd op = some r →
    checkWriteBlock (popMaskedFifos sh (archFifoRdMask op)) env r = none)

private theorem cleanOp_sreg_gen (c : BioCoreState) (sh sh1 : BioSharedState)
    (clk : BitVec 30) (fs fs1 : XyzzFastState) (hrel : XyzzFastRel c sh fs)
    (hrel1 : XyzzFastRel c sh1 fs1) (hfr1 : XyzzNonFifoFrame sh sh1)
    (op : Operation) (sz : Nat) (rd : SReg) (val nextPc : BitVec 32)
    (heven : nextPc.getLsbD 0 = false)
    (hrd : opArchRd op = if rd == .x0 then none else some rd.toReg)
    (hrb : checkArchReadBlock c sh op = none)
    (hpop : popMaskedFifos sh (archFifoRdMask op) = sh1)
    (hdp : execBioDatapathOp 0 sh1 (archEvalRegs 0 c sh { quantum := false, clkCount := clk } op)
      fs.pc op sz (if rd == .x0 then none else some rd.toReg) =
      some (nextPc, if rd == .x0 then none else some val, sh1)) :
    let (c', sh', st) := stepCoreCleanOp 0 c sh { quantum := false, clkCount := clk } op sz
    st = .stepped ∧
    XyzzFastRel c' sh' { fs1.setR rd val with pc := nextPc } ∧
    XyzzNonFifoFrame sh sh' ∧
    sh' = sh1 ∧
    (∀ r, opArchRd op = some r →
      checkWriteBlock (popMaskedFifos sh (archFifoRdMask op))
        { quantum := false, clkCount := clk } r = none) := by
  unfold stepCoreCleanOp
  dsimp only
  rw [hrel.pcEq, bv32_even_mask hrel.pcEven, hrb, hpop, hrd, hdp]
  by_cases h0 : rd = .x0
  · subst h0
    simp only [show (SReg.x0 == SReg.x0) = true from rfl, ↓reduceIte]
    exact ⟨trivial, ⟨hrel1.notTrapped, hrel1.noPending, heven, rfl,
      hrel1.regsEq, hrel1.x26Eq, hrel1.x27Eq, hrel1.memEq, hrel1.fifosEq⟩,
      hfr1, trivial, fun r hr => by cases hr⟩
  · simp only [sreg_beq_x0_false h0, Bool.false_eq_true, ↓reduceIte]
    rw [checkWriteBlock_sreg]
    dsimp only
    have hdev := applyDeviceWrite_sreg c sh1 fs1 hrel1 rd val nextPc heven
    rcases hap : applyDeviceWrite c sh1 rd.toReg val with ⟨c1, sh2⟩
    rw [hap] at hdev
    obtain ⟨rfl, hfr⟩ := hdev
    exact ⟨rfl, hfr, hfr1, rfl, fun r hr => by
      cases hr
      exact checkWriteBlock_sreg _ _ rd⟩

private theorem cleanOp_sreg_alu (c : BioCoreState) (sh : BioSharedState)
    (clk : BitVec 30) (fs : XyzzFastState) (hrel : XyzzFastRel c sh fs)
    (him : XyzzImemLoaded (sh.imems.get 0))
    (op : Operation) (fop : XyzzFastOp) (sz : Nat) (rd : SReg) (val : BitVec 32)
    (hex : execXyzzOp clk fop sz fs =
      { fs.setR rd val with pc := (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 })
    (hio : fastOpIoOps clk fop fs = [] ∨
      fastOpIoOps clk fop fs = [.clkRead ((0#2 : BitVec 2) ++ clk)])
    (hrd : opArchRd op = if rd == .x0 then none else some rd.toReg)
    (hrb : checkArchReadBlock c sh op = none)
    (hmask : archFifoRdMask op = 0#4)
    (hdp : execBioDatapathOp 0 sh (archEvalRegs 0 c sh { quantum := false, clkCount := clk } op)
      fs.pc op sz (if rd == .x0 then none else some rd.toReg) =
      some ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32,
        if rd == .x0 then none else some val, sh)) :
    XyzzCleanPost c sh clk fs op fop sz := by
  have hgen := cleanOp_sreg_gen c sh sh clk fs fs hrel hrel (XyzzNonFifoFrame.refl sh) op sz rd
    val ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32) (bv32_mask_even _) hrd hrb
    (hmask ▸ popMaskedFifos_zero sh) hdp
  unfold XyzzCleanPost
  dsimp only
  rcases hst : stepCoreCleanOp 0 c sh { quantum := false, clkCount := clk } op sz with
    ⟨c', sh', st⟩
  rw [hst] at hgen
  obtain ⟨h1, h2, h3, hsh, h5⟩ := hgen
  have hcm : SharedCommStateEq sh (applyBioIoOps sh (fastOpIoOps clk fop fs)) := by
    rcases hio with h0 | h1'
    · rw [h0]
      exact sharedCommStateEq_refl sh
    · rw [h1']
      exact sharedCommStateEq_refl sh
  exact ⟨h1, hex ▸ h2, hsh ▸ him, h3, hsh ▸ hcm, hrb, h5⟩

private theorem cleanOp_branch (c : BioCoreState) (sh : BioSharedState)
    (clk : BitVec 30) (fs : XyzzFastState) (hrel : XyzzFastRel c sh fs)
    (him : XyzzImemLoaded (sh.imems.get 0))
    (op : Operation) (fop : XyzzFastOp) (sz : Nat) (cond : Prop) [Decidable cond] (ofs : Int64)
    (hex : execXyzzOp clk fop sz fs =
      { fs with pc := if cond then (fs.pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32
                      else (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 })
    (hio : fastOpIoOps clk fop fs = [])
    (hrd : opArchRd op = none) (hrb : checkArchReadBlock c sh op = none)
    (hmask : archFifoRdMask op = 0#4)
    (hdp : ∀ b : Bool, (cond ↔ b = true) →
      execBioDatapathOp 0 sh (archEvalRegs 0 c sh { quantum := false, clkCount := clk } op)
        fs.pc op sz none =
        some (if b then (fs.pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32
              else (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32, none, sh)) :
    XyzzCleanPost c sh clk fs op fop sz := by
  unfold XyzzCleanPost stepCoreCleanOp
  dsimp only
  rw [hrel.pcEq, bv32_even_mask hrel.pcEven, hrb, hmask, popMaskedFifos_zero, hrd, hex, hio]
  by_cases hc : cond
  · rw [hdp true (by simp [hc])]
    simp only [hc, ↓reduceIte]
    exact ⟨trivial, ⟨hrel.notTrapped, hrel.noPending, bv32_mask_even _, rfl,
      hrel.regsEq, hrel.x26Eq, hrel.x27Eq, hrel.memEq, hrel.fifosEq⟩,
      him, XyzzNonFifoFrame.refl sh, sharedCommStateEq_refl sh, trivial, fun _ hr => by cases hr⟩
  · rw [hdp false (by simp [hc])]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, ⟨hrel.notTrapped, hrel.noPending, bv32_mask_even _, rfl,
      hrel.regsEq, hrel.x26Eq, hrel.x27Eq, hrel.memEq, hrel.fifosEq⟩,
      him, XyzzNonFifoFrame.refl sh, sharedCommStateEq_refl sh, trivial, fun _ hr => by cases hr⟩

private theorem cleanOp_fifoPush (c : BioCoreState) (sh : BioSharedState)
    (clk : BitVec 30) (fs : XyzzFastState) (hrel : XyzzFastRel c sh fs)
    (him : XyzzImemLoaded (sh.imems.get 0))
    (op : Operation) (sz : Nat) (rd : Reg) (fid : FifoId) (rs : SReg)
    (hfid : xyzzRegToFifo? rd = some fid) (hw : (fs.getFifo fid).writable = true)
    (hrd : opArchRd op = some rd) (hrb : checkArchReadBlock c sh op = none)
    (hmask : archFifoRdMask op = 0#4)
    (hdp : execBioDatapathOp 0 sh (archEvalRegs 0 c sh { quantum := false, clkCount := clk } op)
      fs.pc op sz (some rd) =
      some ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32, some (fs.getR rs), sh)) :
    XyzzCleanPost c sh clk fs op (.fifoPush fid rs) sz := by
  have hgetF : sh.fifos.get fid = fs.getFifo fid := fifo_get_eq sh fs hrel.fifosEq fid
  have hcw := fifo_checkWriteBlock_none sh { quantum := false, clkCount := clk } rd fid hfid
    (hgetF ▸ hw)
  unfold XyzzCleanPost stepCoreCleanOp
  dsimp only
  rw [hrel.pcEq, bv32_even_mask hrel.pcEven, hrb, hmask, popMaskedFifos_zero, hrd, hdp]
  dsimp only
  rw [hcw]
  dsimp only
  rw [applyDeviceWrite_fifo c sh rd fid hfid (fs.getR rs)]
  have hrel1 := fastRel_setFifo hrel fid ((fs.getFifo fid).push (fs.getR rs))
  rw [hgetF]
  refine ⟨rfl, ⟨hrel1.notTrapped, hrel1.noPending, bv32_mask_even _, rfl,
    hrel1.regsEq, hrel1.x26Eq, hrel1.x27Eq, hrel1.memEq, hrel1.fifosEq⟩,
    him, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, ?_, rfl, fun r hr => ?_⟩
  · simp only [fastOpIoOps, applyBioIoOps, List.foldl_cons, List.foldl_nil, applyBioIoOp, hgetF]
    exact sharedCommStateEq_refl _
  · cases hr
    exact hcw

private theorem fifo_add_pop_helpers (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (sd s1 : SReg) (r2 : Reg) (fid : FifoId)
    (hfid : xyzzRegToFifo? r2 = some fid) (hr : (sh.fifos.get fid).readable = true) :
    checkArchReadBlock c sh (.ADD sd.toReg s1.toReg r2) = none ∧
    popMaskedFifos sh (archFifoRdMask (.ADD sd.toReg s1.toReg r2)) =
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } ∧
    (archEvalRegs 0 c sh env (.ADD sd.toReg s1.toReg r2)).get r2 = (sh.fifos.get fid).pop.1 := by
  have hpopPeek : ∀ f : BioFifo, f.peek = f.pop.1 := fun ⟨es, _⟩ => by cases es <;> rfl
  have hfe := firstEmptyFifo_single sh fid hr
  have hpm := popMaskedFifos_single sh fid
  have hs1m : fifoMaskOfReg s1.toReg = 0#4 := fifoMaskOfReg_sreg s1
  have hs1e : (some s1.toReg == some Reg.x30) = false := sreg_some_ne_x30 s1
  rcases regToFifo_eq hfid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · unfold checkArchReadBlock
      dsimp only [archFifoRdMask, archEventRd, opSrcRegs, fifoBit4] at hfe ⊢
      rw [hs1m]
      dsimp only [fifoMaskOfReg]
      rw [BitVec.or_comm 0#4, hfe]
      simp only [hs1e]
      rfl
    · dsimp only [archFifoRdMask, opSrcRegs, fifoBit4] at hpm ⊢
      rw [hs1m]
      dsimp only [fifoMaskOfReg]
      rw [BitVec.or_comm 0#4]
      exact hpm
    · exact (evalRegs_get_hi c sh env _ _ (by decide) (by decide) (Or.inr rfl)).trans (hpopPeek _)

private theorem fifo_addi_pop_helpers (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (sd : SReg) (r1 : Reg) (fid : FifoId)
    (hfid : xyzzRegToFifo? r1 = some fid) (hr : (sh.fifos.get fid).readable = true) :
    checkArchReadBlock c sh (.ADDI sd.toReg r1 (.int64 0)) = none ∧
    popMaskedFifos sh (archFifoRdMask (.ADDI sd.toReg r1 (.int64 0))) =
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } ∧
    (archEvalRegs 0 c sh env (.ADDI sd.toReg r1 (.int64 0))).get r1 = (sh.fifos.get fid).pop.1 := by
  have hpopPeek : ∀ f : BioFifo, f.peek = f.pop.1 := fun ⟨es, _⟩ => by cases es <;> rfl
  have hfe := firstEmptyFifo_single sh fid hr
  have hpm := popMaskedFifos_single sh fid
  rcases regToFifo_eq hfid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    refine ⟨?_, hpm,
      (evalRegs_get_hi c sh env _ _ (by decide) (by decide) (Or.inl rfl)).trans (hpopPeek _)⟩
    unfold checkArchReadBlock
    dsimp only [archFifoRdMask, archEventRd, opSrcRegs, fifoMaskOfReg, fifoBit4] at hfe ⊢
    rw [hfe]
    rfl

private theorem cleanOp_fifoPop (c : BioCoreState) (sh : BioSharedState)
    (clk : BitVec 30) (fs : XyzzFastState) (hrel : XyzzFastRel c sh fs)
    (him : XyzzImemLoaded (sh.imems.get 0))
    (op : Operation) (fop : XyzzFastOp) (sz : Nat) (rd : SReg) (fid : FifoId) (val : BitVec 32)
    (hex : execXyzzOp clk fop sz fs =
      { (fs.setFifo fid (fs.getFifo fid).pop.2).setR rd val with
        pc := (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 })
    (hio : fastOpIoOps clk fop fs = [.fifoPop fid (fs.getFifo fid).pop.1])
    (hrd : opArchRd op = if rd == .x0 then none else some rd.toReg)
    (hrb : checkArchReadBlock c sh op = none)
    (hpop : popMaskedFifos sh (archFifoRdMask op) =
      { sh with fifos := sh.fifos.set fid (fs.getFifo fid).pop.2 })
    (hdp : execBioDatapathOp 0 { sh with fifos := sh.fifos.set fid (fs.getFifo fid).pop.2 }
      (archEvalRegs 0 c sh { quantum := false, clkCount := clk } op) fs.pc op sz
      (if rd == .x0 then none else some rd.toReg) =
      some ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32, if rd == .x0 then none else some val,
        { sh with fifos := sh.fifos.set fid (fs.getFifo fid).pop.2 })) :
    XyzzCleanPost c sh clk fs op fop sz := by
  have hgetF : sh.fifos.get fid = fs.getFifo fid := fifo_get_eq sh fs hrel.fifosEq fid
  have hrel1 := fastRel_setFifo hrel fid (fs.getFifo fid).pop.2
  have hgen := cleanOp_sreg_gen c sh _ clk fs (fs.setFifo fid (fs.getFifo fid).pop.2)
    hrel hrel1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    op sz rd val ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32) (bv32_mask_even _) hrd hrb hpop hdp
  unfold XyzzCleanPost
  dsimp only
  rcases hst : stepCoreCleanOp 0 c sh { quantum := false, clkCount := clk } op sz with
    ⟨c', sh', st⟩
  rw [hst] at hgen
  obtain ⟨h1, h2, h3, hsh, h5⟩ := hgen
  refine ⟨h1, hex ▸ h2, hsh ▸ him, h3, ?_, hrb, h5⟩
  rw [hsh, hio]
  simp only [applyBioIoOps, List.foldl_cons, List.foldl_nil, applyBioIoOp, hgetF]
  exact sharedCommStateEq_refl _

private theorem checkArchReadBlock_zero (c : BioCoreState) (sh : BioSharedState) (op : Operation)
    (h1 : archFifoRdMask op = 0#4) (h2 : archEventRd op = false) :
    checkArchReadBlock c sh op = none := by
  unfold checkArchReadBlock
  rw [h1, h2]
  rfl

/-! ## 3. Modular Per-Category Soundness Lemmas -/

private theorem clean_add_family (c : BioCoreState) (sh : BioSharedState) (clk : BitVec 30)
    (fs : XyzzFastState) (rd r1 r2 : Reg) (fop : XyzzFastOp) (sz : Nat)
    (hrel : XyzzFastRel c sh fs) (him : XyzzImemLoaded (sh.imems.get 0))
    (htr : opToXyzzFastOp (.ADD rd r1 r2) = some fop) (hrdy : fastOpReady fop fs) :
    XyzzCleanPost c sh clk fs (.ADD rd r1 r2) fop sz := by
  have hNextMask := nextPcMask_eq fs.pc sz
  have hgetF : ∀ fid, sh.fifos.get fid = fs.getFifo fid := fifo_get_eq sh fs hrel.fifosEq
  dsimp only [opToXyzzFastOp] at htr
  cases hrd : SReg.ofReg? rd with
  | some sd =>
    have hd := sreg_ofReg_eq hrd
    subst hd
    cases hr1 : SReg.ofReg? r1 with
    | some s1 =>
      have h1 := sreg_ofReg_eq hr1
      subst h1
      have hrd' : opArchRd (.ADD sd.toReg s1.toReg r2) =
          if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
      cases hr2 : SReg.ofReg? r2 with
      | some s2 =>
        have h2 := sreg_ofReg_eq hr2
        subst h2
        rw [hrd, hr1, hr2] at htr
        cases htr
        obtain ⟨hm, hrb⟩ := sreg_src2_noblock c sh (.ADD sd.toReg s1.toReg s2.toReg) s1 s2 rfl
        refine cleanOp_sreg_alu c sh clk fs hrel him _ _ sz sd _ rfl (Or.inl rfl) hrd' hrb hm ?_
        unfold execBioDatapathOp
        dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, isFenceOp]
        rw [hNextMask, evalRegs_get_sreg c sh _ fs hrel _ s1 (Or.inl rfl),
          evalRegs_get_sreg c sh _ fs hrel _ s2 (Or.inr rfl)]
        exact sreg_get_set_cases _ sd _ _ sh
      | none =>
        rw [hrd, hr1, hr2] at htr
        by_cases hx0 : s1 = .x0
        · subst hx0
          dsimp only at htr
          have hr1v : (archEvalRegs 0 c sh { quantum := false, clkCount := clk }
              (.ADD sd.toReg .x0 r2)).get .x0 = 0#32 :=
            (evalRegs_get_lt16 c sh _ _ .x0 (by decide)).trans rfl
          by_cases hx31 : r2 = .x31
          · subst hx31
            simp only [show (Reg.x31 == Reg.x31) = true from rfl, ↓reduceIte,
              Option.some.injEq] at htr
            cases htr
            have hr2v : (archEvalRegs 0 c sh { quantum := false, clkCount := clk }
                (.ADD sd.toReg .x0 .x31)).get .x31 = (0#2 : BitVec 2) ++ clk :=
              evalRegs_get_hi c sh _ _ .x31 (by decide) (by decide) (Or.inr rfl)
            refine cleanOp_sreg_alu c sh clk fs hrel him _ _ sz sd _ rfl (Or.inr rfl) hrd'
              (checkArchReadBlock_zero c sh _ rfl rfl) rfl ?_
            unfold execBioDatapathOp
            dsimp only [Operation.interp, MachineData.setReg, evalBioEffects]
            simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
            rw [show SReg.x0.toReg = .x0 from rfl, hNextMask, hr1v, hr2v, BitVec.zero_add]
            exact sreg_get_set_cases _ sd _ _ sh
          · simp only [reg_beq_x31_false hx31, Bool.false_eq_true, ↓reduceIte,
              Option.map_eq_some_iff] at htr
            obtain ⟨fid, hfid, rfl⟩ := htr
            have hpop := fifo_add_pop_helpers c sh { quantum := false, clkCount := clk }
              sd .x0 r2 fid hfid (hgetF fid ▸ hrdy)
            refine cleanOp_fifoPop c sh clk fs hrel him _ _ sz sd fid (fs.getFifo fid).pop.1
              rfl rfl hrd' hpop.1 (hgetF fid ▸ hpop.2.1) ?_
            unfold execBioDatapathOp
            dsimp only [Operation.interp, MachineData.setReg, evalBioEffects]
            simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
            have hr2v : (archEvalRegs 0 c sh { quantum := false, clkCount := clk }
                (.ADD sd.toReg .x0 r2)).get r2 = (fs.getFifo fid).pop.1 :=
              hpop.2.2.trans (hgetF fid ▸ rfl)
            rw [show SReg.x0.toReg = .x0 from rfl, hNextMask, hr1v, hr2v, BitVec.zero_add]
            exact sreg_get_set_cases _ sd _ _ _
        · have hmap : Option.map (fun fid => XyzzFastOp.addFifoPop sd s1 fid)
              (xyzzRegToFifo? r2) = some fop := by
            cases s1 with
            | x0 => exact absurd rfl hx0
            | _ => exact htr
          simp only [Option.map_eq_some_iff] at hmap
          obtain ⟨fid, hfid, rfl⟩ := hmap
          have hpop := fifo_add_pop_helpers c sh { quantum := false, clkCount := clk }
            sd s1 r2 fid hfid (hgetF fid ▸ hrdy)
          refine cleanOp_fifoPop c sh clk fs hrel him _ _ sz sd fid
            (fs.getR s1 + (fs.getFifo fid).pop.1) rfl rfl hrd' hpop.1 (hgetF fid ▸ hpop.2.1) ?_
          unfold execBioDatapathOp
          dsimp only [Operation.interp, MachineData.setReg, evalBioEffects]
          simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
          rw [hNextMask, evalRegs_get_sreg c sh _ fs hrel _ s1 (Or.inl rfl),
            hpop.2.2, hgetF fid]
          exact sreg_get_set_cases _ sd _ _ _
    | none =>
      rw [hrd, hr1] at htr
      cases htr
  | none =>
    cases hr1 : SReg.ofReg? r1 with
    | some s1 =>
      cases s1 with
      | x0 =>
        have h1 := sreg_ofReg_eq hr1
        subst h1
        cases hr2 : SReg.ofReg? r2 with
        | some s2 =>
          have h2 := sreg_ofReg_eq hr2
          subst h2
          rw [hrd, hr1, hr2] at htr
          simp only [Option.map_eq_some_iff] at htr
          obtain ⟨fid, hfid, rfl⟩ := htr
          obtain ⟨hm, hrb⟩ := sreg_src2_noblock c sh (.ADD rd .x0 s2.toReg) .x0 s2 rfl
          have hne0 := regToFifo_ne_x0 hfid
          have hrd' : opArchRd (.ADD rd .x0 s2.toReg) = some rd := by
            rcases regToFifo_eq hfid with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
          have hr1v : (archEvalRegs 0 c sh { quantum := false, clkCount := clk }
              (.ADD rd .x0 s2.toReg)).get .x0 = 0#32 :=
            (evalRegs_get_lt16 c sh _ _ .x0 (by decide)).trans rfl
          refine cleanOp_fifoPush c sh clk fs hrel him _ sz rd fid s2 hfid hrdy hrd' hrb hm ?_
          unfold execBioDatapathOp
          dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, Option.map]
          simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
          rw [show SReg.x0.toReg = .x0 from rfl, hNextMask, hr1v,
            evalRegs_get_sreg c sh _ fs hrel (.ADD rd .x0 s2.toReg) s2 (Or.inr rfl),
            BitVec.zero_add, RegFile.get_set_same _ hne0]
        | none =>
          rw [hrd, hr1, hr2] at htr
          cases htr
      | _ =>
        rw [hrd, hr1] at htr
        cases htr
    | none =>
      rw [hrd, hr1] at htr
      cases htr

private theorem clean_addi_family (c : BioCoreState) (sh : BioSharedState) (clk : BitVec 30)
    (fs : XyzzFastState) (rd r1 : Reg) (i : Int64) (fop : XyzzFastOp) (sz : Nat)
    (hrel : XyzzFastRel c sh fs) (him : XyzzImemLoaded (sh.imems.get 0))
    (htr : opToXyzzFastOp (.ADDI rd r1 (.int64 i)) = some fop) (hrdy : fastOpReady fop fs) :
    XyzzCleanPost c sh clk fs (.ADDI rd r1 (.int64 i)) fop sz := by
  have hNextMask := nextPcMask_eq fs.pc sz
  have hgetF : ∀ fid, sh.fifos.get fid = fs.getFifo fid := fifo_get_eq sh fs hrel.fifosEq
  dsimp only [opToXyzzFastOp] at htr
  by_cases hi0 : i = 0
  · subst hi0
    simp only [beq_self_eq_true, ↓reduceIte] at htr
    cases hrd : SReg.ofReg? rd with
    | some sd =>
      have hd := sreg_ofReg_eq hrd
      subst hd
      have hrd' : opArchRd (.ADDI sd.toReg r1 (.int64 0)) =
          if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
      cases hr1 : SReg.ofReg? r1 with
      | some s1 =>
        have h1 := sreg_ofReg_eq hr1
        subst h1
        rw [hrd, hr1] at htr
        cases htr
        obtain ⟨hm, hrb⟩ := sreg_src1_noblock c sh (.ADDI sd.toReg s1.toReg (.int64 0)) s1 rfl
        refine cleanOp_sreg_alu c sh clk fs hrel him _ _ sz sd _ rfl (Or.inl rfl) hrd' hrb hm ?_
        unfold execBioDatapathOp
        dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
          isFenceOp]
        rw [hNextMask, evalRegs_get_sreg c sh _ fs hrel _ s1 (Or.inl rfl)]
        exact sreg_get_set_cases _ sd _ _ sh
      | none =>
        rw [hrd, hr1] at htr
        by_cases hx31 : r1 = .x31
        · subst hx31
          simp only [show (Reg.x31 == Reg.x31) = true from rfl, ↓reduceIte,
            Option.some.injEq] at htr
          cases htr
          have hr1v : (archEvalRegs 0 c sh { quantum := false, clkCount := clk }
              (.ADDI sd.toReg .x31 (.int64 0))).get .x31 = (0#2 : BitVec 2) ++ clk :=
            evalRegs_get_hi c sh _ _ .x31 (by decide) (by decide) (Or.inl rfl)
          refine cleanOp_sreg_alu c sh clk fs hrel him _ _ sz sd _ rfl (Or.inr rfl) hrd'
            (checkArchReadBlock_zero c sh _ rfl rfl) rfl ?_
          unfold execBioDatapathOp
          dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
            isFenceOp]
          rw [hNextMask, hr1v, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
            BitVec.add_zero]
          exact sreg_get_set_cases _ sd _ _ sh
        · simp only [reg_beq_x31_false hx31, Bool.false_eq_true, ↓reduceIte,
            Option.map_eq_some_iff] at htr
          obtain ⟨fid, hfid, rfl⟩ := htr
          have hpop := fifo_addi_pop_helpers c sh { quantum := false, clkCount := clk }
            sd r1 fid hfid (hgetF fid ▸ hrdy)
          refine cleanOp_fifoPop c sh clk fs hrel him _ _ sz sd fid (fs.getFifo fid).pop.1
            rfl rfl hrd' hpop.1 (hgetF fid ▸ hpop.2.1) ?_
          unfold execBioDatapathOp
          dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg,
            evalBioEffects, isFenceOp]
          rw [hNextMask, hpop.2.2, hgetF fid,
            show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
          exact sreg_get_set_cases _ sd _ _ _
    | none =>
      cases hr1 : SReg.ofReg? r1 with
      | some s1 =>
        have h1 := sreg_ofReg_eq hr1
        subst h1
        rw [hrd, hr1] at htr
        simp only [Option.map_eq_some_iff] at htr
        obtain ⟨fid, hfid, rfl⟩ := htr
        obtain ⟨hm, hrb⟩ := sreg_src1_noblock c sh (.ADDI rd s1.toReg (.int64 0)) s1 rfl
        have hne0 := regToFifo_ne_x0 hfid
        have hrd' : opArchRd (.ADDI rd s1.toReg (.int64 0)) = some rd := by
          rcases regToFifo_eq hfid with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
        refine cleanOp_fifoPush c sh clk fs hrel him _ sz rd fid s1 hfid hrdy hrd' hrb hm ?_
        unfold execBioDatapathOp
        dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
          isFenceOp, Option.map]
        rw [hNextMask, evalRegs_get_sreg c sh _ fs hrel _ s1 (Or.inl rfl),
          show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
          RegFile.get_set_same _ hne0]
        rfl
      | none =>
        rw [hrd, hr1] at htr
        cases htr
  · have hne : (i == 0) = false := beq_false_of_ne hi0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at htr
    obtain ⟨sd, hrd, s1, hr1, rfl⟩ := htr
    have hd := sreg_ofReg_eq hrd
    have h1 := sreg_ofReg_eq hr1
    subst hd h1
    obtain ⟨hm, hrb⟩ := sreg_src1_noblock c sh (.ADDI sd.toReg s1.toReg (.int64 i)) s1 rfl
    have hrd' : opArchRd (.ADDI sd.toReg s1.toReg (.int64 i)) =
        if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
    refine cleanOp_sreg_alu c sh clk fs hrel him _ _ sz sd _ rfl (Or.inl rfl) hrd' hrb hm ?_
    unfold execBioDatapathOp
    dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects, isFenceOp]
    rw [hNextMask, evalRegs_get_sreg c sh _ fs hrel _ s1 (Or.inl rfl)]
    exact sreg_get_set_cases _ sd _ _ sh

private theorem clean_alu_rr (c : BioCoreState) (sh : BioSharedState) (clk : BitVec 30)
    (fs : XyzzFastState) (op : Operation) (fop : XyzzFastOp) (sz : Nat)
    (hrel : XyzzFastRel c sh fs) (him : XyzzImemLoaded (sh.imems.get 0))
    (hreg : match op with
      | .SUB .. | .AND .. | .OR .. | .XOR .. | .SLTU .. | .SRL ..
      | .MUL .. | .MULH .. | .MULHSU .. | .MULHU .. => True
      | _ => False)
    (htr : opToXyzzFastOp op = some fop) :
    XyzzCleanPost c sh clk fs op fop sz := by
  let env : BioCoreEnv := { quantum := false, clkCount := clk }
  have hNextMask := nextPcMask_eq fs.pc sz
  have hult : ∀ a b : BitVec 32, a.ult b = decide (a < b) := fun a b => by
    simp [BitVec.ult, BitVec.lt_def]
  cases op <;> try exact False.elim hreg
  all_goals
    rename_i rd r1 r2
    unfold opToXyzzFastOp at htr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at htr
    obtain ⟨sd, hsd, s1, hs1, s2, hs2, rfl⟩ := htr
    have hd := sreg_ofReg_eq hsd
    have h1 := sreg_ofReg_eq hs1
    have h2 := sreg_ofReg_eq hs2
    subst hd h1 h2
    refine cleanOp_sreg_alu c sh clk fs hrel him _ _ sz sd _ rfl (Or.inl rfl)
      (by cases sd <;> rfl) (sreg_src2_noblock c sh _ s1 s2 rfl).2
      (sreg_src2_noblock c sh _ s1 s2 rfl).1 ?_
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects]
    simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
    rw [hNextMask, evalRegs_get_sreg c sh env fs hrel _ s1 (Or.inl rfl),
      evalRegs_get_sreg c sh env fs hrel _ s2 (Or.inr rfl)]
    try simp only [hult, decide_eq_true_eq]
    exact sreg_get_set_cases _ sd _ _ sh

private theorem clean_branch_family (c : BioCoreState) (sh : BioSharedState) (clk : BitVec 30)
    (fs : XyzzFastState) (op : Operation) (fop : XyzzFastOp) (sz : Nat)
    (hrel : XyzzFastRel c sh fs) (him : XyzzImemLoaded (sh.imems.get 0))
    (hbr : match op with
      | .BEQ .. | .BNE .. | .BLT .. | .BGE .. => True
      | _ => False)
    (htr : opToXyzzFastOp op = some fop) :
    XyzzCleanPost c sh clk fs op fop sz := by
  let env : BioCoreEnv := { quantum := false, clkCount := clk }
  have hNextMask := nextPcMask_eq fs.pc sz
  have hTgtMask := tgtMask_eq fs.pc
  cases op <;> try exact False.elim hbr
  all_goals
    rename_i r1 r2 imm
    cases imm <;> try solve | simp [opToXyzzFastOp] at htr
    case int64 i =>
      unfold opToXyzzFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨s1, hs1, s2, hs2, rfl⟩ := htr
      have h1 := sreg_ofReg_eq hs1
      have h2 := sreg_ofReg_eq hs2
      subst h1 h2
      refine cleanOp_branch c sh clk fs hrel him _ _ sz _ i rfl rfl rfl
        (sreg_src2_noblock c sh _ s1 s2 rfl).2 (sreg_src2_noblock c sh _ s1 s2 rfl).1
        fun b hb => ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
      rw [evalRegs_get_sreg c sh env fs hrel _ s1 (Or.inl rfl),
        evalRegs_get_sreg c sh env fs hrel _ s2 (Or.inr rfl)]
      cases b with
      | true =>
        simp only [hb.mpr rfl, ↓reduceIte, evalBioEffects]
        rw [hTgtMask i]
        rfl
      | false =>
        have hbf : ¬ _ := fun h => by
          have hcontra := hb.mp h
          cases hcontra
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, evalBioEffects]
        rw [hNextMask]
        rfl

set_option maxHeartbeats 400000 in
/-- **Master 31-Op 1-Step Soundness (`xyzzStepCoreClean_sound`):**
Every instruction `op` translating via `opToXyzzFastOp` to `fop` with `fastOpReady fop fs`
steps cleanly under `stepCoreCleanOp 0`, matching `execXyzzOp clk fop sz fs`. -/
theorem xyzzStepCoreClean_sound (c : BioCoreState) (sh : BioSharedState)
    (clk : BitVec 30) (fs : XyzzFastState) (op : Operation) (fop : XyzzFastOp) (sz : Nat)
    (hrel : XyzzFastRel c sh fs) (him : XyzzImemLoaded (sh.imems.get 0))
    (htr : opToXyzzFastOp op = some fop) (hrdy : fastOpReady fop fs) :
    XyzzCleanPost c sh clk fs op fop sz := by
  let env : BioCoreEnv := { quantum := false, clkCount := clk }
  have hNextMask := nextPcMask_eq fs.pc sz
  have hTgtMask := tgtMask_eq fs.pc
  have hult : ∀ a b : BitVec 32, a.ult b = decide (a < b) := fun a b => by
    simp [BitVec.ult, BitVec.lt_def]
  cases op <;> try solve | simp [opToXyzzFastOp] at htr
  case ADD rd r1 r2 =>
    exact clean_add_family c sh clk fs rd r1 r2 fop sz hrel him htr hrdy
  case ADDI rd r1 imm =>
    cases imm with
    | int64 i => exact clean_addi_family c sh clk fs rd r1 i fop sz hrel him htr hrdy
    | _ => simp [opToXyzzFastOp] at htr
  case SUB | AND | OR | XOR | SLTU | SRL | MUL | MULH | MULHSU | MULHU =>
    exact clean_alu_rr c sh clk fs _ fop sz hrel him trivial htr
  case BEQ | BNE | BLT | BGE =>
    exact clean_branch_family c sh clk fs _ fop sz hrel him trivial htr
  case ANDI rd r1 imm | XORI rd r1 imm | SLTIU rd r1 imm =>
    cases imm <;> try solve | simp [opToXyzzFastOp] at htr
    case int64 i =>
      unfold opToXyzzFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, s1, hs1, rfl⟩ := htr
      have hd := sreg_ofReg_eq hsd
      have h1 := sreg_ofReg_eq hs1
      subst hd h1
      refine cleanOp_sreg_alu c sh clk fs hrel him _ _ sz sd _ rfl (Or.inl rfl)
        (by cases sd <;> rfl) (sreg_src1_noblock c sh _ s1 rfl).2
        (sreg_src1_noblock c sh _ s1 rfl).1 ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects]
      simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
      rw [hNextMask, evalRegs_get_sreg c sh env fs hrel _ s1 (Or.inl rfl)]
      try simp only [hult, decide_eq_true_eq]
      exact sreg_get_set_cases _ sd _ _ sh
  case SLLI rd r1 shamt | SRLI rd r1 shamt | SRAI rd r1 shamt =>
    unfold opToXyzzFastOp at htr
    by_cases hsh : shamt < 32
    · simp only [hsh, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, s1, hs1, rfl⟩ := htr
      have hd := sreg_ofReg_eq hsd
      have h1 := sreg_ofReg_eq hs1
      subst hd h1
      refine cleanOp_sreg_alu c sh clk fs hrel him _ _ sz sd _ rfl (Or.inl rfl)
        (by cases sd <;> rfl) (sreg_src1_noblock c sh _ s1 rfl).2
        (sreg_src1_noblock c sh _ s1 rfl).1 ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg]
      rw [decide_eq_true hsh]
      dsimp only [evalBioEffects]
      simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
      rw [hNextMask, evalRegs_get_sreg c sh env fs hrel _ s1 (Or.inl rfl)]
      exact sreg_get_set_cases _ sd _ _ sh
    · simp [hsh] at htr
  case LUI rd imm =>
    cases imm <;> try solve | simp [opToXyzzFastOp] at htr
    case int64 i =>
      unfold opToXyzzFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, rfl⟩ := htr
      have hd := sreg_ofReg_eq hsd
      subst hd
      have hrd : opArchRd (.LUI sd.toReg (.int64 i)) = if sd == .x0 then none else some sd.toReg :=
        by cases sd <;> rfl
      refine cleanOp_sreg_alu c sh clk fs hrel him _ _ sz sd _ rfl (Or.inl rfl) hrd
        (checkArchReadBlock_zero c sh _ rfl rfl) rfl ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
        Config.bits, Xlen.bits]
      simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte, BitVec.signExtend_eq, hNextMask]
      exact sreg_get_set_cases _ sd _ _ sh
  case LW rd ma =>
    rcases ma with ⟨r1, imm⟩
    cases imm <;> try solve | simp [opToXyzzFastOp] at htr
    case int64 i =>
      unfold opToXyzzFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, s1, hs1, rfl⟩ := htr
      have hd := sreg_ofReg_eq hsd
      have h1 := sreg_ofReg_eq hs1
      subst hd h1
      rcases hrdy with ⟨hlt, hal⟩
      obtain ⟨hm, hrb⟩ := sreg_src1_noblock c sh (.LW sd.toReg ⟨s1.toReg, .int64 i⟩) s1 rfl
      have hrd : opArchRd (.LW sd.toReg ⟨s1.toReg, .int64 i⟩) =
          if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
      have halB : isAligned .W32 (fs.getR s1 + i.toBitVec.setWidth 32) = true := beq_iff_eq.mpr hal
      refine cleanOp_sreg_alu c sh clk fs hrel him _ _ sz sd _ rfl (Or.inl rfl) hrd hrb hm ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.load, MemWidth.bytes, MemWidth.bits,
        Config.bits, Xlen.bits]
      simp only [MemExpr.eval, ConstExpr.interp!,
        evalRegs_get_sreg c sh { quantum := false, clkCount := clk } fs hrel
          (.LW sd.toReg ⟨s1.toReg, .int64 i⟩) s1 (Or.inl rfl),
        halB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [mem_loadInt_empty_4]
      dsimp only [Kraken.require_access, evalBioEffects, MachineData.setReg]
      have hnoWrap :
          ↑(fs.getR s1 + i.toBitVec.setWidth 32).toFin.castSucc + (4#32).toNat ≤ 2 ^ 32 := by
        simp only [Fin.val_castSucc, BitVec.val_toFin, BitVec.toNat_ofNat]
        omega
      simp only [hnoWrap, ↓reduceDIte]
      dsimp only [evalBioEffects]
      simp only [isFenceOp, show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq, BitVec.signExtend_eq]
      rw [hNextMask, bioReadWord32_local_lt sh _ hlt, hrel.memEq]
      exact sreg_get_set_cases _ sd _ _ sh
  case SW r2 ma =>
    rcases ma with ⟨r1, imm⟩
    cases imm <;> try solve | simp [opToXyzzFastOp] at htr
    case int64 i =>
      unfold opToXyzzFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨s2, hs2, s1, hs1, rfl⟩ := htr
      have h2 := sreg_ofReg_eq hs2
      have h1 := sreg_ofReg_eq hs1
      subst h2 h1
      rcases hrdy with ⟨hlo, hhi, hal⟩
      obtain ⟨hm, hrb⟩ := sreg_src2_noblock c sh (.SW s2.toReg ⟨s1.toReg, .int64 i⟩) s1 s2 rfl
      have halB : isAligned .W32 (fs.getR s1 + i.toBitVec.setWidth 32) = true := beq_iff_eq.mpr hal
      have hdp : execBioDatapathOp 0 sh
          (archEvalRegs 0 c sh env (.SW s2.toReg ⟨s1.toReg, .int64 i⟩))
          fs.pc (.SW s2.toReg ⟨s1.toReg, .int64 i⟩) sz none =
          some ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32, none,
            bioWriteWord32 0 sh (fs.getR s1 + i.toBitVec.setWidth 32) (fs.getR s2)) := by
        unfold execBioDatapathOp
        dsimp only [Operation.interp, MachineData.store, MemWidth.bytes, MemWidth.bits,
          Config.bits, Xlen.bits]
        simp only [MemExpr.eval, ConstExpr.interp!,
          evalRegs_get_sreg c sh env fs hrel (.SW s2.toReg ⟨s1.toReg, .int64 i⟩) s1 (Or.inl rfl),
          evalRegs_get_sreg c sh env fs hrel (.SW s2.toReg ⟨s1.toReg, .int64 i⟩) s2 (Or.inr rfl),
          halB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [mem_loadInt_empty_4]
        dsimp only [Kraken.require_access, evalBioEffects]
        have hnoWrap :
            ↑(fs.getR s1 + i.toBitVec.setWidth 32).toFin.castSucc + (4#32).toNat ≤ 2 ^ 32 := by
          simp only [Fin.val_castSucc, BitVec.val_toFin, BitVec.toNat_ofNat]
          omega
        simp only [hnoWrap, ↓reduceDIte]
        dsimp only [evalBioEffects]
        rw [hNextMask]
        simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq]
        rfl
      unfold XyzzCleanPost stepCoreCleanOp
      dsimp only
      rw [hrel.pcEq, bv32_even_mask hrel.pcEven, hrb, hm, popMaskedFifos_zero]
      rw [show opArchRd (.SW s2.toReg ⟨s1.toReg, .int64 i⟩) = none from rfl]
      dsimp only
      rw [hdp]
      dsimp only [execXyzzOp, XyzzFastState.writeMem]
      have hfr := bioWriteWord32_frame sh (fs.getR s1 + i.toBitVec.setWidth 32) (fs.getR s2) hhi
      refine ⟨rfl, ⟨hrel.notTrapped, hrel.noPending, bv32_mask_even _, rfl,
        hrel.regsEq, hrel.x26Eq, hrel.x27Eq, fun a => ?_, hfr.1.trans hrel.fifosEq⟩,
        bioWriteWord32_imemLoaded him hlo hhi, hfr.2,
        bioWriteWord32_commEq sh _ _ hhi, rfl, fun _ hr => by cases hr⟩
      rw [bioWriteWord32_readWord sh _ _ hhi a, hrel.memEq]
  case JAL rd imm =>
    cases imm <;> try solve | simp [opToXyzzFastOp] at htr
    case int64 i =>
      unfold opToXyzzFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, rfl⟩ := htr
      have hd := sreg_ofReg_eq hsd
      subst hd
      have hrd : opArchRd (.JAL sd.toReg (.int64 i)) = if sd == .x0 then none else some sd.toReg :=
        by cases sd <;> rfl
      have hgen := cleanOp_sreg_gen c sh sh clk fs fs hrel hrel (XyzzNonFifoFrame.refl sh) _ sz sd
        ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32) ((fs.pc + i.toBitVec.setWidth 32) &&& ~~~1#32)
        (bv32_mask_even _) hrd (checkArchReadBlock_zero c sh _ rfl rfl) (popMaskedFifos_zero sh) (by
          unfold execBioDatapathOp
          dsimp only [Operation.interp, ConstExpr.evalBranchTarget, MachineData.setReg,
            evalBioEffects]
          simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
          rw [hTgtMask i, int64_zeroExtend_setWidth32]
          exact sreg_get_set_cases _ sd _ _ sh)
      unfold XyzzCleanPost
      dsimp only
      rcases hst : stepCoreCleanOp 0 c sh { quantum := false, clkCount := clk }
        (.JAL sd.toReg (.int64 i)) sz with ⟨c', sh', st⟩
      rw [hst] at hgen
      obtain ⟨h1', h2', h3', hsh, h5'⟩ := hgen
      exact ⟨h1', h2', hsh ▸ him, h3', hsh ▸ sharedCommStateEq_refl sh,
        checkArchReadBlock_zero c sh _ rfl rfl, h5'⟩
  case JALR rd r1 imm =>
    cases imm <;> try solve | simp [opToXyzzFastOp] at htr
    case int64 i =>
      unfold opToXyzzFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, s1, hs1, rfl⟩ := htr
      have hd := sreg_ofReg_eq hsd
      have h1 := sreg_ofReg_eq hs1
      subst hd h1
      obtain ⟨hm, hrb⟩ := sreg_src1_noblock c sh (.JALR sd.toReg s1.toReg (.int64 i)) s1 rfl
      have hrd : opArchRd (.JALR sd.toReg s1.toReg (.int64 i)) =
          if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
      have hgen := cleanOp_sreg_gen c sh sh clk fs fs hrel hrel (XyzzNonFifoFrame.refl sh) _ sz sd
        ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32)
        ((fs.getR s1 + i.toBitVec.setWidth 32) &&& ~~~1#32)
        (bv32_mask_even _) hrd hrb (hm ▸ popMaskedFifos_zero sh) (by
          unfold execBioDatapathOp
          dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
            Config.bits, Xlen.bits]
          simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
          have hjt : ∀ x : BitVec 32, (x &&& ~~~1#32) &&& ~~~1#32 = x &&& ~~~1#32 := fun _ => by
            wnf_omega
          simp only [evalRegs_get_sreg c sh { quantum := false, clkCount := clk } fs hrel
            (.JALR sd.toReg s1.toReg (.int64 i)) s1 (Or.inl rfl),
            int64_zeroExtend_setWidth32, hjt]
          exact sreg_get_set_cases _ sd _ _ sh)
      unfold XyzzCleanPost
      dsimp only
      rcases hst : stepCoreCleanOp 0 c sh { quantum := false, clkCount := clk }
        (.JALR sd.toReg s1.toReg (.int64 i)) sz with ⟨c', sh', st⟩
      rw [hst] at hgen
      obtain ⟨h1', h2', h3', hsh, h5'⟩ := hgen
      exact ⟨h1', h2', hsh ▸ him, h3', hsh ▸ sharedCommStateEq_refl sh, hrb, h5'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
