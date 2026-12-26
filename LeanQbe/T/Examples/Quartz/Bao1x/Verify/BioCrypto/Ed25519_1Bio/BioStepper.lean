/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.BioStepperBase
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Pure `BioIsa.stepCore` Symbolic Stepper & Hardware Lift Engine (`Ed25519_1Bio.BioStepper`)

Zero-Kraken-TCB, zero-simp-bomb execution engine directly over `BioIsa.stepCore` for linked
Baochip-1x BIO RV32IMC + Zmmul + `{x16..x19, x26, x27, x31}` firmware binaries:
1. **`BioCoreExec`**: pure multi-step `BioIsa.stepCore` execution relation recording the exact
   step count, exact PC trace (`pcs`, yielding uniform-PC / fixed-step-count CT), arbitrary
   per-step environments (`envs`), and `StepPrecondStream` at every step.
2. **Direct lifts (ZERO Kraken in theorem types):**
   - `BioCoreExecPure.to_bioCoreSteps` & `BioCoreExec.to_bioCoreRunEnvs`,
   - `BioCoreExec.to_bioSystemSteps` (`BioIsa.System.BioSystemSteps`),
   - `qPicoRv32_of_bioCoreExec_family` (`CoreRefines.qPicoRv32_refines_bioCoreSteps_stream`).
3. **Compact `FastOp` / `FastState` abstraction**: handles all RV32IMC + Zmmul ALU/shift/branch/
   jump/word-SRAM/FIFO/clock/trap instructions in `ed25519_1core` and `ed25519_4core_scalar_s`
   with a single sound 1-step reduction (`bioCoreExec_step_of_fastOp`) and straight-line block
   executor (`bioCoreExecPure_of_fastBlock`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

@[expose] public section

private theorem bv32_even_mask {x : BitVec 32} (h : x.getLsbD 0 = false) :
    x &&& ~~~1#32 = x := by wnf_omega

private theorem bv32_mask_even (x : BitVec 32) : (x &&& ~~~1#32).getLsbD 0 = false := by wnf_omega

private theorem int64_add_setWidth32 (pc32 : BitVec 32) (ofs : Int64) :
    (Int64.ofBitVec (pc32.zeroExtend 64) + ofs).toBitVec.setWidth 32 =
      pc32 + ofs.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (Int64.ofBitVec (pc32.zeroExtend 64) + ofs).toBitVec =
      pc32.zeroExtend 64 + ofs.toBitVec := rfl
  rw [h1]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.zeroExtend]
  have hpc : pc32.toNat < 2 ^ 32 := pc32.isLt
  have h2 : pc32.toNat % 2 ^ 64 = pc32.toNat := Nat.mod_eq_of_lt (by omega)
  rw [h2, show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by rfl, Nat.mod_mul_left_mod]
  simp only [Nat.add_mod, Nat.mod_eq_of_lt hpc, Nat.mod_mod]

private theorem int64_zeroExtend_setWidth32 (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
  wnf_omega

private theorem sreg_ofReg_eq {r : Reg} {sr : SReg} (h : SReg.ofReg? r = some sr) :
    sr.toReg = r := by
  cases r <;> simp [SReg.ofReg?] at h <;> subst h <;> rfl

private theorem regToFifo_eq {r : Reg} {fid : FifoId} (h : regToFifo? r = some fid) :
    (r = .x16 ∧ fid = ⟨0, by decide⟩) ∨
    (r = .x17 ∧ fid = ⟨1, by decide⟩) ∨
    (r = .x18 ∧ fid = ⟨2, by decide⟩) ∨
    (r = .x19 ∧ fid = ⟨3, by decide⟩) := by
  cases r <;> simp [regToFifo?] at h <;> subst h <;> simp

private theorem evalRegs_get_lt16 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (op : Operation) (r : Reg) (hr : r.toNat < 16) :
    (archEvalRegs cid c sh env op).get r = c.regs.get r := by
  unfold archEvalRegs
  rcases opSrcRegs op with ⟨s1, s2⟩
  dsimp only
  have h1 : (match s1 with
    | some x => if x.toNat ≥ 16 then c.regs.toRegFile.set x (readBioReg cid c sh env x)
                else c.regs.toRegFile
    | none => c.regs.toRegFile).get r = c.regs.get r := by
    cases s1 with
    | none => exact BioRegs.toRegFile_get_lt16 _ hr
    | some r1 =>
      dsimp only
      split
      · rename_i hge
        have hne : r1 ≠ r := fun he => by subst he; omega
        rw [RegFile.get_set_of_ne _ hne, BioRegs.toRegFile_get_lt16 _ hr]
      · exact BioRegs.toRegFile_get_lt16 _ hr
  cases s2 with
  | none => exact h1
  | some r2 =>
    dsimp only
    split
    · rename_i hge
      have hne : r2 ≠ r := fun he => by subst he; omega
      rw [RegFile.get_set_of_ne _ hne]; exact h1
    · exact h1

private theorem evalRegs_get_sreg (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (fs : FastState) (hrel : FastRel cid c sh fs)
    (op : Operation) (sr : SReg)
    (hsrc : (opSrcRegs op).1 = some sr.toReg ∨ (opSrcRegs op).2 = some sr.toReg) :
    (archEvalRegs cid c sh env op).get sr.toReg = fs.getR sr := by
  cases sr with
  | x26 =>
    unfold archEvalRegs; dsimp only [SReg.toReg, FastState.getR] at hsrc ⊢
    rcases hops : opSrcRegs op with ⟨s1, s2⟩
    rw [hops] at hsrc; dsimp only at hsrc ⊢
    rcases hsrc with rfl | rfl
    · cases s2 with
      | none =>
        dsimp only
        simp only [show Reg.x26.toNat ≥ 16 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]; exact hrel.x26Eq
      | some r2 =>
        dsimp only
        by_cases hx : r2 = .x26
        · subst hx
          simp only [show Reg.x26.toNat ≥ 16 by decide, ↓reduceIte]
          rw [RegFile.get_set_same _ (by decide)]; exact hrel.x26Eq
        · split
          · rw [RegFile.get_set_of_ne _ hx]
            simp only [show Reg.x26.toNat ≥ 16 by decide, ↓reduceIte]
            rw [RegFile.get_set_same _ (by decide)]; exact hrel.x26Eq
          · simp only [show Reg.x26.toNat ≥ 16 by decide, ↓reduceIte]
            rw [RegFile.get_set_same _ (by decide)]; exact hrel.x26Eq
    · dsimp only
      simp only [show Reg.x26.toNat ≥ 16 by decide, ↓reduceIte]
      rw [RegFile.get_set_same _ (by decide)]; exact hrel.x26Eq
  | x27 =>
    unfold archEvalRegs; dsimp only [SReg.toReg, FastState.getR] at hsrc ⊢
    rcases hops : opSrcRegs op with ⟨s1, s2⟩
    rw [hops] at hsrc; dsimp only at hsrc ⊢
    rcases hsrc with rfl | rfl
    · cases s2 with
      | none =>
        dsimp only
        simp only [show Reg.x27.toNat ≥ 16 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]; exact hrel.x27Eq
      | some r2 =>
        dsimp only
        by_cases hx : r2 = .x27
        · subst hx
          simp only [show Reg.x27.toNat ≥ 16 by decide, ↓reduceIte]
          rw [RegFile.get_set_same _ (by decide)]; exact hrel.x27Eq
        · split
          · rw [RegFile.get_set_of_ne _ hx]
            simp only [show Reg.x27.toNat ≥ 16 by decide, ↓reduceIte]
            rw [RegFile.get_set_same _ (by decide)]; exact hrel.x27Eq
          · simp only [show Reg.x27.toNat ≥ 16 by decide, ↓reduceIte]
            rw [RegFile.get_set_same _ (by decide)]; exact hrel.x27Eq
    · dsimp only
      simp only [show Reg.x27.toNat ≥ 16 by decide, ↓reduceIte]
      rw [RegFile.get_set_same _ (by decide)]; exact hrel.x27Eq
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7
  | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    dsimp only [FastState.getR]
    rw [evalRegs_get_lt16 cid c sh env op _ (by decide), hrel.regsEq]

private theorem buildKrakenEvalRegs_get_lt16 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (d : DecodedBioInstr) (r : Reg) (hr : r.toNat < 16) :
    (buildKrakenEvalRegs cid c sh env d).get r = c.regs.get r := by
  unfold buildKrakenEvalRegs
  dsimp only
  have h1 : (if d.raddr1.toNat ≥ 16 then
      c.regs.toRegFile.set d.raddr1 (readBioReg cid c sh env d.raddr1)
      else c.regs.toRegFile).get r = c.regs.get r := by
    split
    · rename_i hge
      have hne : d.raddr1 ≠ r := fun he => by subst he; omega
      rw [RegFile.get_set_of_ne _ hne, BioRegs.toRegFile_get_lt16 _ hr]
    · exact BioRegs.toRegFile_get_lt16 _ hr
  split
  · rename_i hge
    have hne : d.raddr2 ≠ r := fun he => by subst he; omega
    rw [RegFile.get_set_of_ne _ hne]; exact h1
  · exact h1

private theorem buildKrakenEvalRegs_get_sreg (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (fs : FastState) (hrel : FastRel cid c sh fs)
    (d : DecodedBioInstr) (sr : SReg) (hr1 : d.raddr1 = sr.toReg) :
    (buildKrakenEvalRegs cid c sh env d).get sr.toReg = fs.getR sr := by
  cases sr with
  | x26 =>
    unfold buildKrakenEvalRegs; dsimp only [SReg.toReg, FastState.getR] at hr1 ⊢
    rw [hr1]
    by_cases hx : d.raddr2 = .x26
    · rw [hx]
      simp only [show Reg.x26.toNat ≥ 16 by decide, ↓reduceIte]
      rw [RegFile.get_set_same _ (by decide)]; exact hrel.x26Eq
    · split
      · rw [RegFile.get_set_of_ne _ hx]
        simp only [show Reg.x26.toNat ≥ 16 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]; exact hrel.x26Eq
      · simp only [show Reg.x26.toNat ≥ 16 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]; exact hrel.x26Eq
  | x27 =>
    unfold buildKrakenEvalRegs; dsimp only [SReg.toReg, FastState.getR] at hr1 ⊢
    rw [hr1]
    by_cases hx : d.raddr2 = .x27
    · rw [hx]
      simp only [show Reg.x27.toNat ≥ 16 by decide, ↓reduceIte]
      rw [RegFile.get_set_same _ (by decide)]; exact hrel.x27Eq
    · split
      · rw [RegFile.get_set_of_ne _ hx]
        simp only [show Reg.x27.toNat ≥ 16 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]; exact hrel.x27Eq
      · simp only [show Reg.x27.toNat ≥ 16 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]; exact hrel.x27Eq
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7
  | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    dsimp only [FastState.getR]
    rw [buildKrakenEvalRegs_get_lt16 cid c sh env d _ (by decide), hrel.regsEq]

private theorem applyDeviceWrite_sreg {cid : CoreId} (c : BioCoreState) (sh : BioSharedState)
    (fs : FastState) (hrel : FastRel cid c sh fs) (rd : SReg) (v : BitVec 32)
    (nextPc : BitVec 32) (heven : nextPc.getLsbD 0 = false) :
    let (c1, sh1) := applyDeviceWrite c sh rd.toReg v
    sh1 = sh ∧ FastRel cid { c1 with pc := nextPc } sh1 { fs.setR rd v with pc := nextPc } := by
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
    dsimp only [applyDeviceWrite, FastState.setR]; rw [hrel.regsEq]

private theorem checkWriteBlock_sreg (sh : BioSharedState) (env : BioCoreEnv) (rd : SReg) :
    checkWriteBlock sh env rd.toReg = none := by cases rd <;> rfl

private theorem sreg_ne_x30 (r : SReg) : (r.toReg == .x30) = false := by cases r <;> rfl

private theorem fifoMaskOfReg_sreg (r : SReg) : fifoMaskOfReg r.toReg = 0#4 := by cases r <;> rfl

private theorem popMaskedFifos_zero (sh : BioSharedState) : popMaskedFifos sh 0#4 = sh := rfl

private theorem mem_loadInt_empty_4 (a : BitVec 32) :
    Mem.loadInt (∅ : Mem 32) a 4 = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp [List.range, List.range.loop, Std.ExtHashMap.get?_eq_getElem?]

private theorem bioReadWord32_of_fastRel (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (fs : FastState) (hrel : FastRel cid c sh fs) (a : BitVec 32) (hlt : a.toNat < 0x1000) :
    bioReadWord32 cid sh a = fs.mem (a.extractLsb' 2 10) := by
  rw [bioReadWord32_local_of_lt cid sh a hlt, hrel.memEq]

private theorem mergeWordMask_allOnes (old v : BitVec 32) :
    mergeWordMask old v 0b1111#4 = v := by
  unfold mergeWordMask
  simp only [show (0b1111#4).getLsbD 0 = true from rfl,
    show (0b1111#4).getLsbD 1 = true from rfl,
    show (0b1111#4).getLsbD 2 = true from rfl,
    show (0b1111#4).getLsbD 3 = true from rfl, ↓reduceIte]
  wnf_omega

private theorem bioWriteWord32_readWord (cid : CoreId) (sh : BioSharedState)
    (a : BitVec 32) (v : BitVec 32) (hlt : a.toNat < 0x1000) (w : BitVec 10) :
    ((bioWriteWord32 cid sh a v).imems.get cid).readWord w =
      if w == a.extractLsb' 2 10 then v else (sh.imems.get cid).readWord w := by
  unfold bioWriteWord32 bioWriteMasked
  rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt]
  dsimp only [WordMem.writeMasked]
  rw [Vec4.get_set_same, show (15#4 == 0#4) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, mergeWordMask_allOnes]
  by_cases h : w = a.extractLsb' 2 10
  · subst h; simp [WordMem.readWord_writeWord_same]
  · simp [beq_false_of_ne h, WordMem.readWord_writeWord_ne _ (Ne.symm h)]

private theorem bioWriteWord32_readWord32_ne (cid : CoreId) (sh : BioSharedState)
    (a b v : BitVec 32) (ha : a.toNat < 0x1000) (hb : b.toNat < 0x1000)
    (hne : b.extractLsb' 2 10 ≠ a.extractLsb' 2 10) :
    bioReadWord32 cid (bioWriteWord32 cid sh a v) b = bioReadWord32 cid sh b := by
  rw [bioReadWord32_local_of_lt cid _ b hb, bioReadWord32_local_of_lt cid _ b hb,
      bioWriteWord32_readWord cid sh a v ha, beq_false_of_ne hne]
  rfl

/-- Shared frame preservation invariant across every non-trapping `FastOp` step. -/
def BioSharedFrame (cid : CoreId) (sh₀ sh₁ : BioSharedState) : Prop :=
  sh₁.gpio = sh₀.gpio ∧
  sh₁.eventBits = sh₀.eventBits ∧
  sh₁.fifoEvents = sh₀.fifoEvents ∧
  sh₁.extMem = sh₀.extMem ∧
  sh₁.filter = sh₀.filter ∧
  sh₁.irqCfg = sh₀.irqCfg ∧
  (∀ j : CoreId, j ≠ cid → sh₁.imems.get j = sh₀.imems.get j)

theorem BioSharedFrame.refl (cid : CoreId) (sh : BioSharedState) : BioSharedFrame cid sh sh :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem BioSharedFrame.trans {cid sh₀ sh₁ sh₂}
    (h1 : BioSharedFrame cid sh₀ sh₁) (h2 : BioSharedFrame cid sh₁ sh₂) :
    BioSharedFrame cid sh₀ sh₂ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   fun j hj => (h2.2.2.2.2.2.2 j hj).trans (h1.2.2.2.2.2.2 j hj)⟩

private theorem bioWriteWord32_frame (cid : CoreId) (sh : BioSharedState)
    (a v : BitVec 32) (hlt : a.toNat < 0x1000) :
    BioSharedFrame cid sh (bioWriteWord32 cid sh a v) := by
  unfold bioWriteWord32 bioWriteMasked
  rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => Vec4.get_set_of_ne _ hj.symm _⟩

private theorem sreg_beq_x0_false {r : SReg} (h : r ≠ .x0) : (r == .x0) = false := by
  cases r <;> first | exact absurd rfl h | rfl

private theorem stepCoreCleanOp_sreg_gen (cid : CoreId) (c : BioCoreState) (sh sh1 : BioSharedState)
    (env : BioCoreEnv) (fs fs1 : FastState) (hrel : FastRel cid c sh fs)
    (hrel1 : FastRel cid c sh1 fs1) (hfr1 : BioSharedFrame cid sh sh1)
    (op : Operation) (sz : Nat) (rd : SReg) (val nextPc : BitVec 32)
    (heven : nextPc.getLsbD 0 = false)
    (hrd : opArchRd op = if rd == .x0 then none else some rd.toReg)
    (hrb : checkArchReadBlock c sh op = none)
    (hpop : popMaskedFifos sh (archFifoRdMask op) = sh1)
    (hdp : execBioDatapathOp cid sh1 (archEvalRegs cid c sh env op) fs.pc op sz
      (if rd == .x0 then none else some rd.toReg) =
      some (nextPc, if rd == .x0 then none else some val, sh1)) :
    let (c', sh', st) := stepCoreCleanOp cid c sh env op sz
    st = .stepped ∧
    FastRel cid c' sh' { fs1.setR rd val with pc := nextPc } ∧
    BioSharedFrame cid sh sh' := by
  unfold stepCoreCleanOp
  dsimp only
  rw [hrel.pcEq, bv32_even_mask hrel.pcEven, hrb, hpop, hrd, hdp]
  by_cases h0 : rd = .x0
  · subst h0
    simp only [show (SReg.x0 == SReg.x0) = true from rfl, ↓reduceIte]
    exact ⟨trivial, ⟨hrel1.notTrapped, hrel1.noPending, heven, rfl,
      hrel1.regsEq, hrel1.x26Eq, hrel1.x27Eq, hrel1.memEq, hrel1.fifosEq⟩, hfr1⟩
  · simp only [sreg_beq_x0_false h0, Bool.false_eq_true, ↓reduceIte]
    rw [checkWriteBlock_sreg]
    dsimp only
    have hdev := applyDeviceWrite_sreg c sh1 fs1 hrel1 rd val nextPc heven
    rcases hap : applyDeviceWrite c sh1 rd.toReg val with ⟨c1, sh2⟩
    rw [hap] at hdev
    obtain ⟨rfl, hfr⟩ := hdev
    exact ⟨rfl, hfr, hfr1⟩

private theorem stepCoreCleanOp_sreg_alu (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (fs : FastState) (hrel : FastRel cid c sh fs)
    (op : Operation) (sz : Nat) (rd : SReg) (val : BitVec 32)
    (hrd : opArchRd op = if rd == .x0 then none else some rd.toReg)
    (hrb : checkArchReadBlock c sh op = none)
    (hmask : archFifoRdMask op = 0#4)
    (hdp : execBioDatapathOp cid sh (archEvalRegs cid c sh env op) fs.pc op sz
      (if rd == .x0 then none else some rd.toReg) =
      some ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32,
        if rd == .x0 then none else some val, sh)) :
    let (c', sh', st) := stepCoreCleanOp cid c sh env op sz
    st = .stepped ∧
    FastRel cid c' sh' { fs.setR rd val with pc := (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 } ∧
    BioSharedFrame cid sh sh' :=
  stepCoreCleanOp_sreg_gen cid c sh sh env fs fs hrel hrel (BioSharedFrame.refl cid sh) op sz rd
    val ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32) (bv32_mask_even _) hrd hrb
    (hmask ▸ popMaskedFifos_zero sh) hdp

private theorem sreg_some_ne_x30 (r : SReg) : (some r.toReg == some Reg.x30) = false := by
  cases r <;> rfl

private theorem sreg_src2_noblock (c : BioCoreState) (sh : BioSharedState)
    (op : Operation) (s1 s2 : SReg) (h : opSrcRegs op = (some s1.toReg, some s2.toReg)) :
    archFifoRdMask op = 0#4 ∧ checkArchReadBlock c sh op = none := by
  have hm : archFifoRdMask op = 0#4 := by
    unfold archFifoRdMask; rw [h]; dsimp only; rw [fifoMaskOfReg_sreg, fifoMaskOfReg_sreg]; rfl
  refine ⟨hm, ?_⟩
  have hev : archEventRd op = false := by
    unfold archEventRd; rw [h]; dsimp only
    rw [sreg_some_ne_x30, sreg_some_ne_x30]; rfl
  unfold checkArchReadBlock
  rw [hm, hev]; rfl

private theorem sreg_src1_noblock (c : BioCoreState) (sh : BioSharedState)
    (op : Operation) (s1 : SReg) (h : opSrcRegs op = (some s1.toReg, none)) :
    archFifoRdMask op = 0#4 ∧ checkArchReadBlock c sh op = none := by
  have hm : archFifoRdMask op = 0#4 := by
    unfold archFifoRdMask; rw [h]; dsimp only; rw [fifoMaskOfReg_sreg]; rfl
  refine ⟨hm, ?_⟩
  have hev : archEventRd op = false := by
    unfold archEventRd; rw [h]; dsimp only
    rw [sreg_some_ne_x30]; rfl
  unfold checkArchReadBlock
  rw [hm, hev]; rfl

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

private theorem setFifo_fields (fs : FastState) (fid : FifoId) (f : BioFifo) :
    (fs.setFifo fid f).pc = fs.pc ∧
    (fs.setFifo fid f).regs = fs.regs ∧
    (fs.setFifo fid f).x26 = fs.x26 ∧
    (fs.setFifo fid f).x27 = fs.x27 ∧
    (fs.setFifo fid f).mem = fs.mem := by
  rcases fid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def fifoBit4 : FifoId → BitVec 4
  | ⟨0, _⟩ => 1#4 | ⟨1, _⟩ => 2#4 | ⟨2, _⟩ => 4#4 | ⟨3, _⟩ => 8#4

private theorem popMaskedFifos_single (sh : BioSharedState) (fid : FifoId) :
    popMaskedFifos sh (fifoBit4 fid ||| 0#4) =
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    unfold popMaskedFifos fifoBit4
    simp only [show (1#4 ||| 0#4) = 1#4 from rfl, show (2#4 ||| 0#4) = 2#4 from rfl,
      show (4#4 ||| 0#4) = 4#4 from rfl, show (8#4 ||| 0#4) = 8#4 from rfl,
      show (1#4).getLsbD 0 = true from rfl, show (1#4).getLsbD 1 = false from rfl,
      show (1#4).getLsbD 2 = false from rfl, show (1#4).getLsbD 3 = false from rfl,
      show (2#4).getLsbD 0 = false from rfl, show (2#4).getLsbD 1 = true from rfl,
      show (2#4).getLsbD 2 = false from rfl, show (2#4).getLsbD 3 = false from rfl,
      show (4#4).getLsbD 0 = false from rfl, show (4#4).getLsbD 1 = false from rfl,
      show (4#4).getLsbD 2 = true from rfl, show (4#4).getLsbD 3 = false from rfl,
      show (8#4).getLsbD 0 = false from rfl, show (8#4).getLsbD 1 = false from rfl,
      show (8#4).getLsbD 2 = false from rfl, show (8#4).getLsbD 3 = true from rfl,
      Bool.false_eq_true, ↓reduceIte]

private theorem firstEmptyFifo_single (sh : BioSharedState) (fid : FifoId)
    (hr : (sh.fifos.get fid).readable = true) :
    firstEmptyFifo sh (fifoBit4 fid ||| 0#4) = none := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    unfold firstEmptyFifo fifoBit4
    simp only [show (1#4 ||| 0#4) = 1#4 from rfl, show (2#4 ||| 0#4) = 2#4 from rfl,
      show (4#4 ||| 0#4) = 4#4 from rfl, show (8#4 ||| 0#4) = 8#4 from rfl,
      show (1#4).getLsbD 0 = true from rfl, show (1#4).getLsbD 1 = false from rfl,
      show (1#4).getLsbD 2 = false from rfl, show (1#4).getLsbD 3 = false from rfl,
      show (2#4).getLsbD 0 = false from rfl, show (2#4).getLsbD 1 = true from rfl,
      show (2#4).getLsbD 2 = false from rfl, show (2#4).getLsbD 3 = false from rfl,
      show (4#4).getLsbD 0 = false from rfl, show (4#4).getLsbD 1 = false from rfl,
      show (4#4).getLsbD 2 = true from rfl, show (4#4).getLsbD 3 = false from rfl,
      show (8#4).getLsbD 0 = false from rfl, show (8#4).getLsbD 1 = false from rfl,
      show (8#4).getLsbD 2 = false from rfl, show (8#4).getLsbD 3 = true from rfl,
      hr, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem stepCoreCleanOp_branch (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (fs : FastState) (hrel : FastRel cid c sh fs)
    (op : Operation) (sz : Nat) (cond : Bool) (ofs : Int64)
    (hrd : opArchRd op = none)
    (hrb : checkArchReadBlock c sh op = none)
    (hmask : archFifoRdMask op = 0#4)
    (hdp : execBioDatapathOp cid sh (archEvalRegs cid c sh env op) fs.pc op sz none =
      some (if cond then (fs.pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32
            else (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32, none, sh)) :
    let (c', sh', st) := stepCoreCleanOp cid c sh env op sz
    st = .stepped ∧
    FastRel cid c' sh' { fs with pc := if cond then (fs.pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32
      else (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 } ∧
    BioSharedFrame cid sh sh' := by
  unfold stepCoreCleanOp
  dsimp only
  rw [hrel.pcEq, bv32_even_mask hrel.pcEven, hrb, hmask, popMaskedFifos_zero, hrd, hdp]
  have hev : (if cond then (fs.pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32
      else (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32).getLsbD 0 = false := by
    cases cond <;> exact bv32_mask_even _
  exact ⟨rfl, ⟨hrel.notTrapped, hrel.noPending, hev, rfl,
    hrel.regsEq, hrel.x26Eq, hrel.x27Eq, hrel.memEq, hrel.fifosEq⟩, BioSharedFrame.refl _ _⟩

private theorem fifo_get_eq (sh : BioSharedState) (fs : FastState)
    (hf : sh.fifos = ⟨fs.f0, fs.f1, fs.f2, fs.f3⟩) (fid : FifoId) :
    sh.fifos.get fid = fs.getFifo fid := by
  rw [hf]; rcases fid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem fifo_checkWriteBlock_none (sh : BioSharedState) (env : BioCoreEnv)
    (r : Reg) (fid : FifoId) (hfid : regToFifo? r = some fid)
    (hw : (sh.fifos.get fid).writable = true) :
    checkWriteBlock sh env r = none := by
  rcases regToFifo_eq hfid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (unfold checkWriteBlock; dsimp only; rw [hw]; rfl)

private theorem fifo_pop_helpers (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (sd : SReg) (r : Reg) (fid : FifoId) (hfid : regToFifo? r = some fid)
    (hr : (sh.fifos.get fid).readable = true) :
    checkArchReadBlock c sh (.ADDI sd.toReg r (.int64 0)) = none ∧
    popMaskedFifos sh (archFifoRdMask (.ADDI sd.toReg r (.int64 0))) =
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } ∧
    (archEvalRegs cid c sh env (.ADDI sd.toReg r (.int64 0))).get r = (sh.fifos.get fid).pop.1 := by
  have hpopPeek : ∀ f : BioFifo, f.peek = f.pop.1 := fun ⟨es, _⟩ => by cases es <;> rfl
  rcases regToFifo_eq hfid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · unfold checkArchReadBlock; have hfe := firstEmptyFifo_single sh ⟨0, by decide⟩ hr
      dsimp only [archFifoRdMask, archEventRd, opSrcRegs, fifoMaskOfReg, fifoBit4] at hfe ⊢
      rw [hfe]; rfl
    · have hp := popMaskedFifos_single sh ⟨0, by decide⟩
      dsimp only [archFifoRdMask, opSrcRegs, fifoMaskOfReg, fifoBit4] at hp ⊢
      exact hp
    · unfold archEvalRegs; dsimp only [opSrcRegs]
      simp only [show Reg.x16.toNat ≥ 16 by decide, ↓reduceIte]
      exact (RegFile.get_set_same c.regs.toRegFile (by decide : Reg.x16 ≠ .x0) _).trans (hpopPeek _)
  · refine ⟨?_, ?_, ?_⟩
    · unfold checkArchReadBlock; have hfe := firstEmptyFifo_single sh ⟨1, by decide⟩ hr
      dsimp only [archFifoRdMask, archEventRd, opSrcRegs, fifoMaskOfReg, fifoBit4] at hfe ⊢
      rw [hfe]; rfl
    · have hp := popMaskedFifos_single sh ⟨1, by decide⟩
      dsimp only [archFifoRdMask, opSrcRegs, fifoMaskOfReg, fifoBit4] at hp ⊢
      exact hp
    · unfold archEvalRegs; dsimp only [opSrcRegs]
      simp only [show Reg.x17.toNat ≥ 16 by decide, ↓reduceIte]
      exact (RegFile.get_set_same c.regs.toRegFile (by decide : Reg.x17 ≠ .x0) _).trans (hpopPeek _)
  · refine ⟨?_, ?_, ?_⟩
    · unfold checkArchReadBlock; have hfe := firstEmptyFifo_single sh ⟨2, by decide⟩ hr
      dsimp only [archFifoRdMask, archEventRd, opSrcRegs, fifoMaskOfReg, fifoBit4] at hfe ⊢
      rw [hfe]; rfl
    · have hp := popMaskedFifos_single sh ⟨2, by decide⟩
      dsimp only [archFifoRdMask, opSrcRegs, fifoMaskOfReg, fifoBit4] at hp ⊢
      exact hp
    · unfold archEvalRegs; dsimp only [opSrcRegs]
      simp only [show Reg.x18.toNat ≥ 16 by decide, ↓reduceIte]
      exact (RegFile.get_set_same c.regs.toRegFile (by decide : Reg.x18 ≠ .x0) _).trans (hpopPeek _)
  · refine ⟨?_, ?_, ?_⟩
    · unfold checkArchReadBlock; have hfe := firstEmptyFifo_single sh ⟨3, by decide⟩ hr
      dsimp only [archFifoRdMask, archEventRd, opSrcRegs, fifoMaskOfReg, fifoBit4] at hfe ⊢
      rw [hfe]; rfl
    · have hp := popMaskedFifos_single sh ⟨3, by decide⟩
      dsimp only [archFifoRdMask, opSrcRegs, fifoMaskOfReg, fifoBit4] at hp ⊢
      exact hp
    · unfold archEvalRegs; dsimp only [opSrcRegs]
      simp only [show Reg.x19.toNat ≥ 16 by decide, ↓reduceIte]
      exact (RegFile.get_set_same c.regs.toRegFile (by decide : Reg.x19 ≠ .x0) _).trans (hpopPeek _)

private theorem fifo_pop_helpers_add (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (sd : SReg) (r : Reg) (fid : FifoId) (hfid : regToFifo? r = some fid)
    (hr : (sh.fifos.get fid).readable = true) :
    checkArchReadBlock c sh (.ADD sd.toReg .x0 r) = none ∧
    popMaskedFifos sh (archFifoRdMask (.ADD sd.toReg .x0 r)) =
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } ∧
    (archEvalRegs cid c sh env (.ADD sd.toReg .x0 r)).get .x0 = 0#32 ∧
    (archEvalRegs cid c sh env (.ADD sd.toReg .x0 r)).get r = (sh.fifos.get fid).pop.1 := by
  have hpopPeek : ∀ f : BioFifo, f.peek = f.pop.1 := fun ⟨es, _⟩ => by cases es <;> rfl
  have hzero : c.regs.get .x0 = 0#32 := rfl
  rcases regToFifo_eq hfid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold checkArchReadBlock; have hfe := firstEmptyFifo_single sh ⟨0, by decide⟩ hr
      dsimp only [archFifoRdMask, archEventRd, opSrcRegs, fifoMaskOfReg, fifoBit4] at hfe ⊢
      rw [show (0#4 ||| 1#4) = (1#4 ||| 0#4) from rfl, hfe]; rfl
    · have hp := popMaskedFifos_single sh ⟨0, by decide⟩
      dsimp only [archFifoRdMask, opSrcRegs, fifoMaskOfReg, fifoBit4] at hp ⊢
      rw [show (0#4 ||| 1#4) = (1#4 ||| 0#4) from rfl]; exact hp
    · rw [evalRegs_get_lt16 cid c sh env _ .x0 (by decide)]; exact hzero
    · unfold archEvalRegs; dsimp only [opSrcRegs]
      simp only [show ¬(Reg.x0.toNat ≥ 16) by decide, show Reg.x16.toNat ≥ 16 by decide, ↓reduceIte]
      exact (RegFile.get_set_same c.regs.toRegFile (by decide : Reg.x16 ≠ .x0) _).trans (hpopPeek _)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold checkArchReadBlock; have hfe := firstEmptyFifo_single sh ⟨1, by decide⟩ hr
      dsimp only [archFifoRdMask, archEventRd, opSrcRegs, fifoMaskOfReg, fifoBit4] at hfe ⊢
      rw [show (0#4 ||| 2#4) = (2#4 ||| 0#4) from rfl, hfe]; rfl
    · have hp := popMaskedFifos_single sh ⟨1, by decide⟩
      dsimp only [archFifoRdMask, opSrcRegs, fifoMaskOfReg, fifoBit4] at hp ⊢
      rw [show (0#4 ||| 2#4) = (2#4 ||| 0#4) from rfl]; exact hp
    · rw [evalRegs_get_lt16 cid c sh env _ .x0 (by decide)]; exact hzero
    · unfold archEvalRegs; dsimp only [opSrcRegs]
      simp only [show ¬(Reg.x0.toNat ≥ 16) by decide, show Reg.x17.toNat ≥ 16 by decide, ↓reduceIte]
      exact (RegFile.get_set_same c.regs.toRegFile (by decide : Reg.x17 ≠ .x0) _).trans (hpopPeek _)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold checkArchReadBlock; have hfe := firstEmptyFifo_single sh ⟨2, by decide⟩ hr
      dsimp only [archFifoRdMask, archEventRd, opSrcRegs, fifoMaskOfReg, fifoBit4] at hfe ⊢
      rw [show (0#4 ||| 4#4) = (4#4 ||| 0#4) from rfl, hfe]; rfl
    · have hp := popMaskedFifos_single sh ⟨2, by decide⟩
      dsimp only [archFifoRdMask, opSrcRegs, fifoMaskOfReg, fifoBit4] at hp ⊢
      rw [show (0#4 ||| 4#4) = (4#4 ||| 0#4) from rfl]; exact hp
    · rw [evalRegs_get_lt16 cid c sh env _ .x0 (by decide)]; exact hzero
    · unfold archEvalRegs; dsimp only [opSrcRegs]
      simp only [show ¬(Reg.x0.toNat ≥ 16) by decide, show Reg.x18.toNat ≥ 16 by decide, ↓reduceIte]
      exact (RegFile.get_set_same c.regs.toRegFile (by decide : Reg.x18 ≠ .x0) _).trans (hpopPeek _)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold checkArchReadBlock; have hfe := firstEmptyFifo_single sh ⟨3, by decide⟩ hr
      dsimp only [archFifoRdMask, archEventRd, opSrcRegs, fifoMaskOfReg, fifoBit4] at hfe ⊢
      rw [show (0#4 ||| 8#4) = (8#4 ||| 0#4) from rfl, hfe]; rfl
    · have hp := popMaskedFifos_single sh ⟨3, by decide⟩
      dsimp only [archFifoRdMask, opSrcRegs, fifoMaskOfReg, fifoBit4] at hp ⊢
      rw [show (0#4 ||| 8#4) = (8#4 ||| 0#4) from rfl]; exact hp
    · rw [evalRegs_get_lt16 cid c sh env _ .x0 (by decide)]; exact hzero
    · unfold archEvalRegs; dsimp only [opSrcRegs]
      simp only [show ¬(Reg.x0.toNat ≥ 16) by decide, show Reg.x19.toNat ≥ 16 by decide, ↓reduceIte]
      exact (RegFile.get_set_same c.regs.toRegFile (by decide : Reg.x19 ≠ .x0) _).trans (hpopPeek _)

private theorem stepCoreCleanOp_of_fastOp_add (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (fs : FastState) (hrel : FastRel cid c sh fs)
    (rd r1 r2 : Reg) (fop : FastOp) (sz stackLo : Nat)
    (htr : opToFastOp (.ADD rd r1 r2) = some fop) (hready : fastOpReady stackLo fop fs) :
    let (c', sh', st) := stepCoreCleanOp cid c sh env (.ADD rd r1 r2) sz
    st = .stepped ∧
    FastRel cid c' sh' (execFastOp cid env fop sz fs) ∧
    BioSharedFrame cid sh sh' := by
  have hpcMask : c.pc &&& ~~~1#32 = fs.pc := by rw [hrel.pcEq, bv32_even_mask hrel.pcEven]
  have hNextMask :
      (Int64.ofBitVec (((fs.pc +
        BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
        &&& ~~~1#32 = (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    rw [int64_zeroExtend_setWidth32]; wnf_omega
  dsimp only [opToFastOp] at htr
  cases hsd : SReg.ofReg? rd with
  | some sd =>
    have hd := sreg_ofReg_eq hsd; subst hd
    cases hs1 : SReg.ofReg? r1 with
    | some s1 =>
      have h1 := sreg_ofReg_eq hs1; subst h1
      cases hs2 : SReg.ofReg? r2 with
      | some s2 =>
        have h2 := sreg_ofReg_eq hs2; subst h2
        rw [hsd, hs1, hs2] at htr; cases htr
        have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.ADD sd.toReg s1.toReg s2.toReg) s1 s2 rfl
        have hrd : opArchRd (.ADD sd.toReg s1.toReg s2.toReg) =
          if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
        refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
        unfold execBioDatapathOp
        dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, isFenceOp]
        rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl),
            evalRegs_get_sreg cid c sh env fs hrel _ s2 (Or.inr rfl)]
        exact sreg_get_set_cases _ sd _ _ sh
      | none =>
        rw [hsd, hs1, hs2] at htr
        cases s1 with
        | x0 =>
          dsimp only at htr
          by_cases h31 : r2 = .x31
          · subst h31
            simp only [show (Reg.x31 == Reg.x31) = true from rfl, ↓reduceIte,
              Option.some.injEq] at htr
            cases htr
            have hrd : opArchRd (.ADD sd.toReg .x0 .x31) =
              if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
            have hget0 : (archEvalRegs cid c sh env (.ADD sd.toReg .x0 .x31)).get .x0 = 0#32 :=
              (evalRegs_get_lt16 cid c sh env _ .x0 (by decide)).trans rfl
            have hget31 : (archEvalRegs cid c sh env (.ADD sd.toReg .x0 .x31)).get .x31 =
                (BitVec.ofNat 2 cid.val) ++ env.clkCount := by
              unfold archEvalRegs; dsimp only [opSrcRegs]
              simp only [show ¬(Reg.x0.toNat ≥ 16) by decide, show Reg.x31.toNat ≥ 16 by decide,
                ↓reduceIte]
              exact RegFile.get_set_same c.regs.toRegFile (by decide : Reg.x31 ≠ .x0) _
            refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd
              (by unfold checkArchReadBlock; dsimp only [archFifoRdMask, archEventRd, opSrcRegs,
                fifoMaskOfReg]; rfl) rfl ?_
            unfold execBioDatapathOp
            dsimp only [Operation.interp, MachineData.setReg, evalBioEffects]
            simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
            rw [show SReg.x0.toReg = .x0 from rfl, hNextMask, hget0, hget31, BitVec.zero_add]
            exact sreg_get_set_cases _ sd _ _ sh
          · have h31b : (r2 == Reg.x31) = false := by
              cases r2 <;> first | exact absurd rfl h31 | rfl
            simp only [h31b, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at htr
            obtain ⟨fid, hfid, rfl⟩ := htr
            dsimp only [fastOpReady] at hready
            have hrf : (sh.fifos.get fid).readable = true := by
              rw [fifo_get_eq sh fs hrel.fifosEq fid]; exact hready
            have ⟨hrb, hpop, hget0, hread⟩ := fifo_pop_helpers_add cid c sh env sd r2 fid hfid hrf
            let sh1 : BioSharedState :=
              { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
            have hgetF : sh.fifos.get fid = fs.getFifo fid := fifo_get_eq sh fs hrel.fifosEq fid
            have hsetF : sh1.fifos =
                ⟨(fs.setFifo fid (fs.getFifo fid).pop.2).f0,
                 (fs.setFifo fid (fs.getFifo fid).pop.2).f1,
                 (fs.setFifo fid (fs.getFifo fid).pop.2).f2,
                 (fs.setFifo fid (fs.getFifo fid).pop.2).f3⟩ := by
              dsimp only [sh1]; rw [hgetF, hrel.fifosEq]; rcases fid with ⟨n, hn⟩
              match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
            have ⟨hfp, hfr, hfx6, hfx7, hfm⟩ := setFifo_fields fs fid (fs.getFifo fid).pop.2
            have hrel1 : FastRel cid c sh1 (fs.setFifo fid (fs.getFifo fid).pop.2) :=
              ⟨hrel.notTrapped, hrel.noPending, hfp ▸ hrel.pcEven, hfp ▸ hrel.pcEq,
               hfr ▸ hrel.regsEq, hfx6 ▸ hrel.x26Eq, hfx7 ▸ hrel.x27Eq,
               fun a => hfm ▸ hrel.memEq a, hsetF⟩
            have hrd : opArchRd (.ADD sd.toReg .x0 r2) =
              if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
            refine stepCoreCleanOp_sreg_gen cid c sh sh1 env fs
              (fs.setFifo fid (fs.getFifo fid).pop.2)
              hrel hrel1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ _ sz sd
              (fs.getFifo fid).pop.1 ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32) (bv32_mask_even _)
              hrd hrb hpop ?_
            unfold execBioDatapathOp
            dsimp only [Operation.interp, MachineData.setReg, evalBioEffects]
            simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
            rw [show SReg.x0.toReg = .x0 from rfl, hNextMask, hget0, hread, hgetF, BitVec.zero_add]
            exact sreg_get_set_cases _ sd _ _ sh1
        | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 | x26 |
            x27 =>
          cases htr
    | none => rw [hsd, hs1] at htr; cases htr
  | none =>
    cases hs1 : SReg.ofReg? r1 with
    | some s1 =>
      cases s1 with
      | x0 =>
        have h1 := sreg_ofReg_eq hs1; subst h1
        cases hs2 : SReg.ofReg? r2 with
        | some s2 =>
          have h2 := sreg_ofReg_eq hs2; subst h2
          rw [hsd, hs1, hs2] at htr; simp only [Option.map_eq_some_iff] at htr
          obtain ⟨fid, hfid, rfl⟩ := htr
          dsimp only [fastOpReady] at hready
          have hwf : (sh.fifos.get fid).writable = true := by
            rw [fifo_get_eq sh fs hrel.fifosEq fid]; exact hready
          have hcw := fifo_checkWriteBlock_none sh env rd fid hfid hwf
          have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.ADD rd .x0 s2.toReg) .x0 s2 rfl
          have hstepPush : ∀ (hap : applyDeviceWrite c sh rd (fs.getR s2) =
              (c, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (fs.getR s2)) }))
              (hrd : opArchRd (.ADD rd .x0 s2.toReg) = some rd) (hr0 : rd ≠ .x0),
              let (c', sh', st) := stepCoreCleanOp cid c sh env (.ADD rd .x0 s2.toReg) sz
              st = .stepped ∧ FastRel cid c' sh' (execFastOp cid env (.fifoPush fid s2) sz fs) ∧
              BioSharedFrame cid sh sh' := by
            intro hap hrd hr0
            unfold stepCoreCleanOp; dsimp only; rw [hpcMask, hrb, hmask, popMaskedFifos_zero, hrd]
            have hdp : execBioDatapathOp cid sh (archEvalRegs cid c sh env (.ADD rd .x0 s2.toReg))
                fs.pc (.ADD rd .x0 s2.toReg) sz (some rd) =
                some ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32, some (fs.getR s2), sh) := by
              unfold execBioDatapathOp
              dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, Option.map]
              simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
              have hget0 : (archEvalRegs cid c sh env (.ADD rd .x0 s2.toReg)).get .x0 = 0#32 :=
                (evalRegs_get_lt16 cid c sh env _ .x0 (by decide)).trans rfl
              rw [hNextMask, hget0,
                  evalRegs_get_sreg cid c sh env fs hrel (.ADD rd .x0 s2.toReg) s2 (Or.inr rfl),
                  BitVec.zero_add, RegFile.get_set_same _ hr0]
            dsimp only
            rw [hdp]
            dsimp only
            rw [hcw]
            dsimp only
            rw [hap]
            dsimp only [execFastOp]
            have hgetF : sh.fifos.get fid = fs.getFifo fid := fifo_get_eq sh fs hrel.fifosEq fid
            have hsetF : sh.fifos.set fid ((sh.fifos.get fid).push (fs.getR s2)) =
                ⟨(fs.setFifo fid ((fs.getFifo fid).push (fs.getR s2))).f0,
                 (fs.setFifo fid ((fs.getFifo fid).push (fs.getR s2))).f1,
                 (fs.setFifo fid ((fs.getFifo fid).push (fs.getR s2))).f2,
                 (fs.setFifo fid ((fs.getFifo fid).push (fs.getR s2))).f3⟩ := by
              rw [hgetF, hrel.fifosEq]; rcases fid with ⟨n, hn⟩
              match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
            have ⟨_, hfr, hfx6, hfx7, hfm⟩ :=
              setFifo_fields fs fid ((fs.getFifo fid).push (fs.getR s2))
            exact ⟨rfl, ⟨hrel.notTrapped, hrel.noPending, bv32_mask_even _, rfl,
              hfr ▸ hrel.regsEq, hfx6 ▸ hrel.x26Eq, hfx7 ▸ hrel.x27Eq,
              fun a => hfm ▸ hrel.memEq a, hsetF⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
          rcases regToFifo_eq hfid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact hstepPush rfl rfl (by decide)
        | none =>
          rw [hsd, hs1, hs2] at htr
          by_cases h31 : r2 = .x31
          · subst h31
            simp only [show (Reg.x31 == Reg.x31) = true from rfl, ↓reduceIte,
              Option.map_eq_some_iff] at htr
            obtain ⟨fid, hfid, rfl⟩ := htr
            dsimp only [fastOpReady] at hready
            have hwf : (sh.fifos.get fid).writable = true := by
              rw [fifo_get_eq sh fs hrel.fifosEq fid]; exact hready
            have hcw := fifo_checkWriteBlock_none sh env rd fid hfid hwf
            have hget0 : (archEvalRegs cid c sh env (.ADD rd .x0 .x31)).get .x0 = 0#32 :=
              (evalRegs_get_lt16 cid c sh env _ .x0 (by decide)).trans rfl
            have hget31 : (archEvalRegs cid c sh env (.ADD rd .x0 .x31)).get .x31 =
                (BitVec.ofNat 2 cid.val) ++ env.clkCount := by
              unfold archEvalRegs; dsimp only [opSrcRegs]
              simp only [show ¬(Reg.x0.toNat ≥ 16) by decide, show Reg.x31.toNat ≥ 16 by decide,
                ↓reduceIte]
              exact RegFile.get_set_same c.regs.toRegFile (by decide : Reg.x31 ≠ .x0) _
            have hstepPushClk : ∀ (hap : applyDeviceWrite c sh rd ((BitVec.ofNat 2 cid.val) ++
              env.clkCount) =
                (c, { sh with fifos :=
                  sh.fifos.set fid ((sh.fifos.get fid).push ((BitVec.ofNat 2 cid.val) ++
                  env.clkCount)) }))
                (hrd : opArchRd (.ADD rd .x0 .x31) = some rd) (hr0 : rd ≠ .x0),
                let (c', sh', st) := stepCoreCleanOp cid c sh env (.ADD rd .x0 .x31) sz
                st = .stepped ∧ FastRel cid c' sh' (execFastOp cid env (.pushClk fid) sz fs) ∧
                BioSharedFrame cid sh sh' := by
              intro hap hrd hr0
              unfold stepCoreCleanOp; dsimp only
              rw [hpcMask, show checkArchReadBlock c sh (.ADD rd .x0 .x31) = none from
                    by unfold checkArchReadBlock; dsimp only [archFifoRdMask, archEventRd,
                      opSrcRegs, fifoMaskOfReg]; rfl,
                  show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl, popMaskedFifos_zero, hrd]
              have hdp : execBioDatapathOp cid sh (archEvalRegs cid c sh env (.ADD rd .x0 .x31))
                  fs.pc (.ADD rd .x0 .x31) sz (some rd) =
                  some ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32,
                    some ((BitVec.ofNat 2 cid.val) ++ env.clkCount), sh) := by
                unfold execBioDatapathOp
                dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, Option.map]
                simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
                rw [hNextMask, hget0, hget31, BitVec.zero_add, RegFile.get_set_same _ hr0]
              dsimp only
              rw [hdp]
              dsimp only
              rw [hcw]
              dsimp only
              rw [hap]
              dsimp only [execFastOp]
              have hgetF : sh.fifos.get fid = fs.getFifo fid := fifo_get_eq sh fs hrel.fifosEq fid
              have hsetF : sh.fifos.set fid ((sh.fifos.get fid).push ((BitVec.ofNat 2 cid.val) ++
                env.clkCount)) =
                  ⟨(fs.setFifo fid ((fs.getFifo fid).push ((BitVec.ofNat 2 cid.val) ++
                    env.clkCount))).f0,
                   (fs.setFifo fid ((fs.getFifo fid).push ((BitVec.ofNat 2 cid.val) ++
                     env.clkCount))).f1,
                   (fs.setFifo fid ((fs.getFifo fid).push ((BitVec.ofNat 2 cid.val) ++
                     env.clkCount))).f2,
                   (fs.setFifo fid ((fs.getFifo fid).push ((BitVec.ofNat 2 cid.val) ++
                     env.clkCount))).f3⟩ := by
                rw [hgetF, hrel.fifosEq]; rcases fid with ⟨n, hn⟩
                match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
              have ⟨_, hfr, hfx6, hfx7, hfm⟩ :=
                setFifo_fields fs fid ((fs.getFifo fid).push ((BitVec.ofNat 2 cid.val) ++
                  env.clkCount))
              exact ⟨rfl, ⟨hrel.notTrapped, hrel.noPending, bv32_mask_even _, rfl,
                hfr ▸ hrel.regsEq, hfx6 ▸ hrel.x26Eq, hfx7 ▸ hrel.x27Eq,
                fun a => hfm ▸ hrel.memEq a, hsetF⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
            rcases regToFifo_eq hfid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              exact hstepPushClk rfl rfl (by decide)
          · have h31b : (r2 == Reg.x31) = false := by
              cases r2 <;> first | exact absurd rfl h31 | rfl
            simp only [h31b, Bool.false_eq_true, ↓reduceIte] at htr; cases htr
      | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 | x26 |
          x27 =>
        rw [hsd, hs1] at htr; cases htr
    | none => rw [hsd, hs1] at htr; cases htr

private theorem stepCoreCleanOp_of_fastOp_addi (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (fs : FastState) (hrel : FastRel cid c sh fs)
    (rd r1 : Reg) (imm : ConstExpr) (fop : FastOp) (sz stackLo : Nat)
    (htr : opToFastOp (.ADDI rd r1 imm) = some fop) (hready : fastOpReady stackLo fop fs) :
    let (c', sh', st) := stepCoreCleanOp cid c sh env (.ADDI rd r1 imm) sz
    st = .stepped ∧
    FastRel cid c' sh' (execFastOp cid env fop sz fs) ∧
    BioSharedFrame cid sh sh' := by
  have hpcMask : c.pc &&& ~~~1#32 = fs.pc := by rw [hrel.pcEq, bv32_even_mask hrel.pcEven]
  have hNextMask :
      (Int64.ofBitVec (((fs.pc +
        BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
        &&& ~~~1#32 = (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    rw [int64_zeroExtend_setWidth32]; wnf_omega
  cases imm <;> try (simp [opToFastOp] at htr; done)
  case int64 i =>
    unfold opToFastOp at htr
    by_cases hi0 : i = 0
    · subst hi0; simp only [beq_self_eq_true, ↓reduceIte] at htr
      cases hsd : SReg.ofReg? rd with
      | some sd =>
        have hd := sreg_ofReg_eq hsd; subst hd
        cases hs1 : SReg.ofReg? r1 with
        | some s1 =>
          have h1 := sreg_ofReg_eq hs1; subst h1
          rw [hsd, hs1] at htr; cases htr
          have ⟨hmask, hrb⟩ := sreg_src1_noblock c sh (.ADDI sd.toReg s1.toReg (.int64 0)) s1 rfl
          have hrd : opArchRd (.ADDI sd.toReg s1.toReg (.int64 0)) =
              if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
          refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
          unfold execBioDatapathOp
          dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
            isFenceOp]
          rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl)]
          exact sreg_get_set_cases _ sd _ _ sh
        | none =>
          rw [hsd, hs1] at htr
          by_cases h31 : r1 = .x31
          · subst h31
            simp only [show (Reg.x31 == Reg.x31) = true from rfl, ↓reduceIte,
              Option.some.injEq] at htr
            cases htr
            have hrd : opArchRd (.ADDI sd.toReg .x31 (.int64 0)) =
                if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
            have hget31 : (archEvalRegs cid c sh env (.ADDI sd.toReg .x31 (.int64 0))).get .x31 =
                (BitVec.ofNat 2 cid.val) ++ env.clkCount := by
              unfold archEvalRegs; dsimp only [opSrcRegs]
              simp only [show Reg.x31.toNat ≥ 16 by decide, ↓reduceIte]
              rw [RegFile.get_set_same _ (by decide)]; rfl
            refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd
              (by unfold checkArchReadBlock; dsimp only [archFifoRdMask, archEventRd, opSrcRegs,
                fifoMaskOfReg]; rfl) rfl ?_
            unfold execBioDatapathOp
            dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
              isFenceOp]
            rw [hNextMask, hget31, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
                BitVec.add_zero]
            exact sreg_get_set_cases _ sd _ _ sh
          · have h31b : (r1 == Reg.x31) = false := by
              cases r1 <;> first | exact absurd rfl h31 | rfl
            simp only [h31b, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at htr
            obtain ⟨fid, hfid, rfl⟩ := htr
            dsimp only [fastOpReady] at hready
            have hstepPop : ∀ (hr : (sh.fifos.get fid).readable = true)
                (hrb : checkArchReadBlock c sh (.ADDI sd.toReg r1 (.int64 0)) = none)
                (hpop : popMaskedFifos sh (archFifoRdMask (.ADDI sd.toReg r1 (.int64 0))) =
                  { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 })
                (hread : (archEvalRegs cid c sh env (.ADDI sd.toReg r1 (.int64 0))).get r1 =
                  (sh.fifos.get fid).pop.1),
                let (c', sh', st) := stepCoreCleanOp cid c sh env (.ADDI sd.toReg r1 (.int64 0)) sz
                st = .stepped ∧
                FastRel cid c' sh' (execFastOp cid env (.fifoPop sd fid) sz fs) ∧
                BioSharedFrame cid sh sh' := by
              intro hr hrb hpop hread
              let sh1 : BioSharedState :=
                { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
              have hgetF : sh.fifos.get fid = fs.getFifo fid := by
                rw [hrel.fifosEq]; rcases fid with ⟨n, hn⟩
                match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
              have hsetF : sh1.fifos =
                  ⟨(fs.setFifo fid (fs.getFifo fid).pop.2).f0,
                   (fs.setFifo fid (fs.getFifo fid).pop.2).f1,
                   (fs.setFifo fid (fs.getFifo fid).pop.2).f2,
                   (fs.setFifo fid (fs.getFifo fid).pop.2).f3⟩ := by
                dsimp only [sh1]; rw [hgetF, hrel.fifosEq]; rcases fid with ⟨n, hn⟩
                match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
              have ⟨hfp, hfr, hfx6, hfx7, hfm⟩ := setFifo_fields fs fid (fs.getFifo fid).pop.2
              have hrel1 : FastRel cid c sh1 (fs.setFifo fid (fs.getFifo fid).pop.2) :=
                ⟨hrel.notTrapped, hrel.noPending, hfp ▸ hrel.pcEven, hfp ▸ hrel.pcEq,
                 hfr ▸ hrel.regsEq, hfx6 ▸ hrel.x26Eq, hfx7 ▸ hrel.x27Eq,
                 fun a => hfm ▸ hrel.memEq a, hsetF⟩
              have hrd : opArchRd (.ADDI sd.toReg r1 (.int64 0)) =
                  if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
              refine stepCoreCleanOp_sreg_gen cid c sh sh1 env fs
                (fs.setFifo fid (fs.getFifo fid).pop.2)
                hrel hrel1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ _ sz sd
                (fs.getFifo fid).pop.1 ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32) (bv32_mask_even _)
                hrd hrb hpop ?_
              unfold execBioDatapathOp
              dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg,
                evalBioEffects, isFenceOp]
              rw [hNextMask, hread, hgetF, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
                  BitVec.add_zero]
              exact sreg_get_set_cases _ sd _ _ sh1
            have hrf : (sh.fifos.get fid).readable = true := by
              rw [fifo_get_eq sh fs hrel.fifosEq fid]; exact hready
            have ⟨hrb, hpop, hread⟩ := fifo_pop_helpers cid c sh env sd r1 fid hfid hrf
            exact hstepPop hrf hrb hpop hread
      | none =>
        cases hs1 : SReg.ofReg? r1 with
        | some s1 =>
          have h1 := sreg_ofReg_eq hs1; subst h1
          rw [hsd, hs1] at htr; simp only [Option.map_eq_some_iff] at htr
          obtain ⟨fid, hfid, rfl⟩ := htr
          dsimp only [fastOpReady] at hready
          have hstepPush : ∀ (hw : (sh.fifos.get fid).writable = true)
              (hcw : checkWriteBlock sh env rd = none)
              (hap : applyDeviceWrite c sh rd (fs.getR s1) =
                (c, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (fs.getR s1)) }))
              (hrd : opArchRd (.ADDI rd s1.toReg (.int64 0)) = some rd)
              (hr0 : rd ≠ .x0),
              let (c', sh', st) := stepCoreCleanOp cid c sh env (.ADDI rd s1.toReg (.int64 0)) sz
              st = .stepped ∧
              FastRel cid c' sh' (execFastOp cid env (.fifoPush fid s1) sz fs) ∧
              BioSharedFrame cid sh sh' := by
            intro hw hcw hap hrd hr0
            have ⟨hmask, hrb⟩ := sreg_src1_noblock c sh (.ADDI rd s1.toReg (.int64 0)) s1 rfl
            unfold stepCoreCleanOp
            dsimp only
            rw [hpcMask, hrb, hmask, popMaskedFifos_zero, hrd]
            have hdp : execBioDatapathOp cid sh
                (archEvalRegs cid c sh env (.ADDI rd s1.toReg (.int64 0)))
                fs.pc (.ADDI rd s1.toReg (.int64 0)) sz (some rd) =
                some ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32, some (fs.getR s1), sh) := by
              unfold execBioDatapathOp
              dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
                isFenceOp, Option.map]
              rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl),
                  show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
                  RegFile.get_set_same _ hr0]
              rfl
            dsimp only
            rw [hdp]; dsimp only
            have hcw' : checkWriteBlock sh env rd = none := hcw
            rw [hcw']; dsimp only; rw [hap]; dsimp only [execFastOp]
            have hgetF : sh.fifos.get fid = fs.getFifo fid := by
              rw [hrel.fifosEq]; rcases fid with ⟨n, hn⟩
              match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
            have hsetF : sh.fifos.set fid ((sh.fifos.get fid).push (fs.getR s1)) =
                ⟨(fs.setFifo fid ((fs.getFifo fid).push (fs.getR s1))).f0,
                 (fs.setFifo fid ((fs.getFifo fid).push (fs.getR s1))).f1,
                 (fs.setFifo fid ((fs.getFifo fid).push (fs.getR s1))).f2,
                 (fs.setFifo fid ((fs.getFifo fid).push (fs.getR s1))).f3⟩ := by
              rw [hgetF, hrel.fifosEq]; rcases fid with ⟨n, hn⟩
              match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
            have ⟨_, hfr, hfx6, hfx7, hfm⟩ :=
              setFifo_fields fs fid ((fs.getFifo fid).push (fs.getR s1))
            exact ⟨rfl, ⟨hrel.notTrapped, hrel.noPending, bv32_mask_even _, rfl,
              hfr ▸ hrel.regsEq, hfx6 ▸ hrel.x26Eq, hfx7 ▸ hrel.x27Eq,
              fun a => hfm ▸ hrel.memEq a, hsetF⟩,
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
          have hwf : (sh.fifos.get fid).writable = true := by
            rw [fifo_get_eq sh fs hrel.fifosEq fid]; exact hready
          have hcw := fifo_checkWriteBlock_none sh env rd fid hfid hwf
          rcases regToFifo_eq hfid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact hstepPush hwf hcw rfl rfl (by decide)
        | none =>
          rw [hsd, hs1] at htr
          by_cases h31 : r1 = .x31
          · subst h31
            simp only [show (Reg.x31 == Reg.x31) = true from rfl, ↓reduceIte,
              Option.map_eq_some_iff] at htr
            obtain ⟨fid, hfid, rfl⟩ := htr
            dsimp only [fastOpReady] at hready
            have hstepPushClk : ∀ (hw : (sh.fifos.get fid).writable = true)
                (hcw : checkWriteBlock sh env rd = none)
                (hap : applyDeviceWrite c sh rd ((BitVec.ofNat 2 cid.val) ++ env.clkCount) =
                  (c, { sh with fifos :=
                    sh.fifos.set fid ((sh.fifos.get fid).push ((BitVec.ofNat 2 cid.val) ++
                    env.clkCount)) }))
                (hrd : opArchRd (.ADDI rd .x31 (.int64 0)) = some rd)
                (hr0 : rd ≠ .x0),
                let (c', sh', st) := stepCoreCleanOp cid c sh env (.ADDI rd .x31 (.int64 0)) sz
                st = .stepped ∧
                FastRel cid c' sh' (execFastOp cid env (.pushClk fid) sz fs) ∧
                BioSharedFrame cid sh sh' := by
              intro hw hcw hap hrd hr0
              have hget31 : (archEvalRegs cid c sh env (.ADDI rd .x31 (.int64 0))).get .x31 =
                  (BitVec.ofNat 2 cid.val) ++ env.clkCount := by
                unfold archEvalRegs; dsimp only [opSrcRegs]
                simp only [show Reg.x31.toNat ≥ 16 by decide, ↓reduceIte]
                rw [RegFile.get_set_same _ (by decide)]; rfl
              unfold stepCoreCleanOp
              dsimp only
              rw [hpcMask, show checkArchReadBlock c sh (.ADDI rd .x31 (.int64 0)) = none from
                    by unfold checkArchReadBlock; dsimp only [archFifoRdMask, archEventRd,
                      opSrcRegs, fifoMaskOfReg]; rfl,
                  show archFifoRdMask (.ADDI rd .x31 (.int64 0)) = 0#4 from rfl,
                  popMaskedFifos_zero, hrd]
              have hdp : execBioDatapathOp cid sh
                  (archEvalRegs cid c sh env (.ADDI rd .x31 (.int64 0)))
                  fs.pc (.ADDI rd .x31 (.int64 0)) sz (some rd) =
                  some ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32,
                    some ((BitVec.ofNat 2 cid.val) ++ env.clkCount), sh) := by
                unfold execBioDatapathOp
                dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
                  isFenceOp, Option.map]
                rw [hNextMask, hget31, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
                    BitVec.add_zero, RegFile.get_set_same _ hr0]
                rfl
              dsimp only
              rw [hdp]; dsimp only; rw [hcw]; dsimp only; rw [hap]; dsimp only [execFastOp]
              have hgetF : sh.fifos.get fid = fs.getFifo fid := by
                rw [hrel.fifosEq]; rcases fid with ⟨n, hn⟩
                match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
              have hsetF : sh.fifos.set fid
                    ((sh.fifos.get fid).push ((BitVec.ofNat 2 cid.val) ++ env.clkCount)) =
                  ⟨(fs.setFifo fid ((fs.getFifo fid).push ((BitVec.ofNat 2 cid.val) ++
                    env.clkCount))).f0,
                   (fs.setFifo fid ((fs.getFifo fid).push ((BitVec.ofNat 2 cid.val) ++
                     env.clkCount))).f1,
                   (fs.setFifo fid ((fs.getFifo fid).push ((BitVec.ofNat 2 cid.val) ++
                     env.clkCount))).f2,
                   (fs.setFifo fid ((fs.getFifo fid).push ((BitVec.ofNat 2 cid.val) ++
                     env.clkCount))).f3⟩ := by
                rw [hgetF, hrel.fifosEq]; rcases fid with ⟨n, hn⟩
                match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
              have ⟨_, hfr, hfx6, hfx7, hfm⟩ :=
                setFifo_fields fs fid ((fs.getFifo fid).push ((BitVec.ofNat 2 cid.val) ++
                  env.clkCount))
              exact ⟨rfl, ⟨hrel.notTrapped, hrel.noPending, bv32_mask_even _, rfl,
                hfr ▸ hrel.regsEq, hfx6 ▸ hrel.x26Eq, hfx7 ▸ hrel.x27Eq,
                fun a => hfm ▸ hrel.memEq a, hsetF⟩,
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
            have hwf : (sh.fifos.get fid).writable = true := by
              rw [fifo_get_eq sh fs hrel.fifosEq fid]; exact hready
            have hcw := fifo_checkWriteBlock_none sh env rd fid hfid hwf
            rcases regToFifo_eq hfid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              exact hstepPushClk hwf hcw rfl rfl (by decide)
          · have h31b : (r1 == Reg.x31) = false := by
              cases r1 <;> first | exact absurd rfl h31 | rfl
            simp only [h31b, Bool.false_eq_true, ↓reduceIte] at htr; cases htr
    · simp only [beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at htr
      obtain ⟨sd, hsd, s1, hs1, rfl⟩ := htr
      have hd := sreg_ofReg_eq hsd; have h1 := sreg_ofReg_eq hs1; subst hd h1
      have ⟨hmask, hrb⟩ := sreg_src1_noblock c sh (.ADDI sd.toReg s1.toReg (.int64 i)) s1 rfl
      have hrd : opArchRd (.ADDI sd.toReg s1.toReg (.int64 i)) =
        if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
      refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
        isFenceOp]
      rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl)]
      exact sreg_get_set_cases _ sd _ _ sh

private theorem stepCoreCleanOp_of_fastOp_reg (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (fs : FastState) (hrel : FastRel cid c sh fs)
    (op : Operation) (fop : FastOp) (sz : Nat)
    (htr : opToFastOp op = some fop)
    (hreg : match op with
      | .SUB .. | .AND .. | .OR .. | .XOR .. | .SLTU .. | .MUL .. | .MULH .. | .MULHSU ..
      | .MULHU .. => True | _ => False) :
    let (c', sh', st) := stepCoreCleanOp cid c sh env op sz
    st = .stepped ∧
    FastRel cid c' sh' (execFastOp cid env fop sz fs) ∧
    BioSharedFrame cid sh sh' := by
  have hNextMask :
      (Int64.ofBitVec (((fs.pc +
        BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
        &&& ~~~1#32 = (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    rw [int64_zeroExtend_setWidth32]; wnf_omega
  have hult : ∀ a b : BitVec 32, a.ult b = decide (a < b) := fun a b => by
    simp [BitVec.ult, BitVec.lt_def]
  cases op <;> try (exact False.elim hreg)
  case SUB rd r1 r2 =>
    unfold opToFastOp at htr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at htr
    obtain ⟨sd, hsd, s1, hs1, s2, hs2, rfl⟩ := htr
    have hd := sreg_ofReg_eq hsd
    have h1 := sreg_ofReg_eq hs1
    have h2 := sreg_ofReg_eq hs2
    subst hd h1 h2
    have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.SUB sd.toReg s1.toReg s2.toReg) s1 s2 rfl
    have hrd : opArchRd (.SUB sd.toReg s1.toReg s2.toReg) =
      if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
    refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, isFenceOp]
    rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl),
        evalRegs_get_sreg cid c sh env fs hrel _ s2 (Or.inr rfl)]
    exact sreg_get_set_cases _ sd _ _ sh
  case AND rd r1 r2 =>
    unfold opToFastOp at htr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at htr
    obtain ⟨sd, hsd, s1, hs1, s2, hs2, rfl⟩ := htr
    have hd := sreg_ofReg_eq hsd
    have h1 := sreg_ofReg_eq hs1
    have h2 := sreg_ofReg_eq hs2
    subst hd h1 h2
    have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.AND sd.toReg s1.toReg s2.toReg) s1 s2 rfl
    have hrd : opArchRd (.AND sd.toReg s1.toReg s2.toReg) =
      if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
    refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, isFenceOp]
    rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl),
        evalRegs_get_sreg cid c sh env fs hrel _ s2 (Or.inr rfl)]
    exact sreg_get_set_cases _ sd _ _ sh
  case OR rd r1 r2 =>
    unfold opToFastOp at htr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at htr
    obtain ⟨sd, hsd, s1, hs1, s2, hs2, rfl⟩ := htr
    have hd := sreg_ofReg_eq hsd
    have h1 := sreg_ofReg_eq hs1
    have h2 := sreg_ofReg_eq hs2
    subst hd h1 h2
    have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.OR sd.toReg s1.toReg s2.toReg) s1 s2 rfl
    have hrd : opArchRd (.OR sd.toReg s1.toReg s2.toReg) =
      if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
    refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, isFenceOp]
    rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl),
        evalRegs_get_sreg cid c sh env fs hrel _ s2 (Or.inr rfl)]
    exact sreg_get_set_cases _ sd _ _ sh
  case XOR rd r1 r2 =>
    unfold opToFastOp at htr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at htr
    obtain ⟨sd, hsd, s1, hs1, s2, hs2, rfl⟩ := htr
    have hd := sreg_ofReg_eq hsd
    have h1 := sreg_ofReg_eq hs1
    have h2 := sreg_ofReg_eq hs2
    subst hd h1 h2
    have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.XOR sd.toReg s1.toReg s2.toReg) s1 s2 rfl
    have hrd : opArchRd (.XOR sd.toReg s1.toReg s2.toReg) =
      if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
    refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, isFenceOp]
    rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl),
        evalRegs_get_sreg cid c sh env fs hrel _ s2 (Or.inr rfl)]
    exact sreg_get_set_cases _ sd _ _ sh
  case SLTU rd r1 r2 =>
    unfold opToFastOp at htr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at htr
    obtain ⟨sd, hsd, s1, hs1, s2, hs2, rfl⟩ := htr
    have hd := sreg_ofReg_eq hsd
    have h1 := sreg_ofReg_eq hs1
    have h2 := sreg_ofReg_eq hs2
    subst hd h1 h2
    have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.SLTU sd.toReg s1.toReg s2.toReg) s1 s2 rfl
    have hrd : opArchRd (.SLTU sd.toReg s1.toReg s2.toReg) =
      if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
    refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
    unfold execBioDatapathOp; dsimp only [Operation.interp, MachineData.setReg, evalBioEffects]
    simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
    rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl),
        evalRegs_get_sreg cid c sh env fs hrel _ s2 (Or.inr rfl), hult]
    simp only [decide_eq_true_eq]
    exact sreg_get_set_cases _ sd _ _ sh
  case MUL rd r1 r2 =>
    unfold opToFastOp at htr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at htr
    obtain ⟨sd, hsd, s1, hs1, s2, hs2, rfl⟩ := htr
    have hd := sreg_ofReg_eq hsd
    have h1 := sreg_ofReg_eq hs1
    have h2 := sreg_ofReg_eq hs2
    subst hd h1 h2
    have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.MUL sd.toReg s1.toReg s2.toReg) s1 s2 rfl
    have hrd : opArchRd (.MUL sd.toReg s1.toReg s2.toReg) =
      if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
    refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, isFenceOp]
    rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl),
        evalRegs_get_sreg cid c sh env fs hrel _ s2 (Or.inr rfl)]
    exact sreg_get_set_cases _ sd _ _ sh
  case MULH rd r1 r2 =>
    unfold opToFastOp at htr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at htr
    obtain ⟨sd, hsd, s1, hs1, s2, hs2, rfl⟩ := htr
    have hd := sreg_ofReg_eq hsd
    have h1 := sreg_ofReg_eq hs1
    have h2 := sreg_ofReg_eq hs2
    subst hd h1 h2
    have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.MULH sd.toReg s1.toReg s2.toReg) s1 s2 rfl
    have hrd : opArchRd (.MULH sd.toReg s1.toReg s2.toReg) =
      if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
    refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, isFenceOp]
    rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl),
        evalRegs_get_sreg cid c sh env fs hrel _ s2 (Or.inr rfl)]
    exact sreg_get_set_cases _ sd _ _ sh
  case MULHSU rd r1 r2 =>
    unfold opToFastOp at htr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at htr
    obtain ⟨sd, hsd, s1, hs1, s2, hs2, rfl⟩ := htr
    have hd := sreg_ofReg_eq hsd
    have h1 := sreg_ofReg_eq hs1
    have h2 := sreg_ofReg_eq hs2
    subst hd h1 h2
    have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.MULHSU sd.toReg s1.toReg s2.toReg) s1 s2 rfl
    have hrd : opArchRd (.MULHSU sd.toReg s1.toReg s2.toReg) =
      if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
    refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, isFenceOp]
    rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl),
        evalRegs_get_sreg cid c sh env fs hrel _ s2 (Or.inr rfl)]
    exact sreg_get_set_cases _ sd _ _ sh
  case MULHU rd r1 r2 =>
    unfold opToFastOp at htr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at htr
    obtain ⟨sd, hsd, s1, hs1, s2, hs2, rfl⟩ := htr
    have hd := sreg_ofReg_eq hsd
    have h1 := sreg_ofReg_eq hs1
    have h2 := sreg_ofReg_eq hs2
    subst hd h1 h2
    have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.MULHU sd.toReg s1.toReg s2.toReg) s1 s2 rfl
    have hrd : opArchRd (.MULHU sd.toReg s1.toReg s2.toReg) =
      if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
    refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, isFenceOp]
    rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl),
        evalRegs_get_sreg cid c sh env fs hrel _ s2 (Or.inr rfl)]
    exact sreg_get_set_cases _ sd _ _ sh

set_option maxHeartbeats 400000 in
/-- Helper: `stepCoreCleanOp` soundness for ALL 30 `FastOp` constructors (bomb-free: uses only
`dsimp only [Operation.interp, ...]`, ZERO `simp` on `Operation.interp`!). -/
theorem stepCoreCleanOp_of_fastOp (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (fs : FastState) (hrel : FastRel cid c sh fs)
    (op : Operation) (fop : FastOp) (sz : Nat) (stackLo : Nat)
    (htr : opToFastOp op = some fop) (hready : fastOpReady stackLo fop fs) :
    let (c', sh', st) := stepCoreCleanOp cid c sh env op sz
    st = .stepped ∧
    FastRel cid c' sh' (execFastOp cid env fop sz fs) ∧
    BioSharedFrame cid sh sh' := by
  have hpcMask : c.pc &&& ~~~1#32 = fs.pc := by rw [hrel.pcEq, bv32_even_mask hrel.pcEven]
  have hNextMask :
      (Int64.ofBitVec (((fs.pc +
        BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
        &&& ~~~1#32 = (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    rw [int64_zeroExtend_setWidth32]; wnf_omega
  have hTgtMask : ∀ ofs : Int64,
      (Int64.ofBitVec ((((Int64.ofBitVec (fs.pc.zeroExtend 64) + ofs).toBitVec.setWidth 32)
        &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      (fs.pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 := fun ofs => by
    rw [int64_zeroExtend_setWidth32, int64_add_setWidth32]; wnf_omega
  have hult : ∀ a b : BitVec 32, a.ult b = decide (a < b) := fun a b => by
    simp [BitVec.ult, BitVec.lt_def]
  cases op <;> try (simp [opToFastOp] at htr; done)
  case ADD rd r1 r2 =>
    exact stepCoreCleanOp_of_fastOp_add cid c sh env fs hrel rd r1 r2 fop sz stackLo htr hready
  case SUB rd r1 r2 => exact stepCoreCleanOp_of_fastOp_reg cid c sh env fs hrel _ fop sz htr trivial
  case AND rd r1 r2 => exact stepCoreCleanOp_of_fastOp_reg cid c sh env fs hrel _ fop sz htr trivial
  case OR rd r1 r2 => exact stepCoreCleanOp_of_fastOp_reg cid c sh env fs hrel _ fop sz htr trivial
  case XOR rd r1 r2 => exact stepCoreCleanOp_of_fastOp_reg cid c sh env fs hrel _ fop sz htr trivial
  case SLTU rd r1 r2 =>
    exact stepCoreCleanOp_of_fastOp_reg cid c sh env fs hrel _ fop sz htr trivial
  case MUL rd r1 r2 => exact stepCoreCleanOp_of_fastOp_reg cid c sh env fs hrel _ fop sz htr trivial
  case MULH rd r1 r2 =>
    exact stepCoreCleanOp_of_fastOp_reg cid c sh env fs hrel _ fop sz htr trivial
  case MULHSU rd r1 r2 =>
    exact stepCoreCleanOp_of_fastOp_reg cid c sh env fs hrel _ fop sz htr trivial
  case MULHU rd r1 r2 =>
    exact stepCoreCleanOp_of_fastOp_reg cid c sh env fs hrel _ fop sz htr trivial
  case ADDI rd r1 imm =>
    exact stepCoreCleanOp_of_fastOp_addi cid c sh env fs hrel rd r1 imm fop sz stackLo htr hready
  case ANDI rd r1 imm =>
    cases imm <;> try (simp [opToFastOp] at htr; done)
    case int64 i =>
      unfold opToFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, s1, hs1, rfl⟩ := htr
      have hd := sreg_ofReg_eq hsd; have h1 := sreg_ofReg_eq hs1; subst hd h1
      have ⟨hmask, hrb⟩ := sreg_src1_noblock c sh (.ANDI sd.toReg s1.toReg (.int64 i)) s1 rfl
      have hrd : opArchRd (.ANDI sd.toReg s1.toReg (.int64 i)) =
        if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
      refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
        isFenceOp]
      rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl)]
      exact sreg_get_set_cases _ sd _ _ sh
  case XORI rd r1 imm =>
    cases imm <;> try (simp [opToFastOp] at htr; done)
    case int64 i =>
      unfold opToFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, s1, hs1, rfl⟩ := htr
      have hd := sreg_ofReg_eq hsd; have h1 := sreg_ofReg_eq hs1; subst hd h1
      have ⟨hmask, hrb⟩ := sreg_src1_noblock c sh (.XORI sd.toReg s1.toReg (.int64 i)) s1 rfl
      have hrd : opArchRd (.XORI sd.toReg s1.toReg (.int64 i)) =
        if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
      refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
        isFenceOp]
      rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl)]
      exact sreg_get_set_cases _ sd _ _ sh
  case SLTIU rd r1 imm =>
    cases imm <;> try (simp [opToFastOp] at htr; done)
    case int64 i =>
      unfold opToFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, s1, hs1, rfl⟩ := htr
      have hd := sreg_ofReg_eq hsd; have h1 := sreg_ofReg_eq hs1; subst hd h1
      have ⟨hmask, hrb⟩ := sreg_src1_noblock c sh (.SLTIU sd.toReg s1.toReg (.int64 i)) s1 rfl
      have hrd : opArchRd (.SLTIU sd.toReg s1.toReg (.int64 i)) =
        if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
      refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects]
      simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte, hNextMask,
        evalRegs_get_sreg cid c sh env fs hrel (.SLTIU sd.toReg s1.toReg (.int64 i)) s1
          (Or.inl rfl),
        hult, decide_eq_true_eq]
      exact sreg_get_set_cases _ sd _ _ sh
  case SLLI rd r1 shamt =>
    unfold opToFastOp at htr
    by_cases hsh : shamt < 32
    · simp only [hsh, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, s1, hs1, rfl⟩ := htr
      have hd := sreg_ofReg_eq hsd; have h1 := sreg_ofReg_eq hs1; subst hd h1
      have ⟨hmask, hrb⟩ := sreg_src1_noblock c sh (.SLLI sd.toReg s1.toReg shamt) s1 rfl
      have hrd : opArchRd (.SLLI sd.toReg s1.toReg shamt) =
        if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
      refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg]
      rw [decide_eq_true hsh]
      dsimp only [evalBioEffects]
      simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
      rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl)]
      exact sreg_get_set_cases _ sd _ _ sh
    · simp [hsh] at htr
  case SRLI rd r1 shamt =>
    unfold opToFastOp at htr
    by_cases hsh : shamt < 32
    · simp only [hsh, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, s1, hs1, rfl⟩ := htr
      have hd := sreg_ofReg_eq hsd; have h1 := sreg_ofReg_eq hs1; subst hd h1
      have ⟨hmask, hrb⟩ := sreg_src1_noblock c sh (.SRLI sd.toReg s1.toReg shamt) s1 rfl
      have hrd : opArchRd (.SRLI sd.toReg s1.toReg shamt) =
        if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
      refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg]
      rw [decide_eq_true hsh]
      dsimp only [evalBioEffects]
      simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
      rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl)]
      exact sreg_get_set_cases _ sd _ _ sh
    · simp [hsh] at htr
  case SRAI rd r1 shamt =>
    unfold opToFastOp at htr
    by_cases hsh : shamt < 32
    · simp only [hsh, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, s1, hs1, rfl⟩ := htr
      have hd := sreg_ofReg_eq hsd; have h1 := sreg_ofReg_eq hs1; subst hd h1
      have ⟨hmask, hrb⟩ := sreg_src1_noblock c sh (.SRAI sd.toReg s1.toReg shamt) s1 rfl
      have hrd : opArchRd (.SRAI sd.toReg s1.toReg shamt) =
        if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
      refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg]
      rw [decide_eq_true hsh]
      dsimp only [evalBioEffects]
      simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
      rw [hNextMask, evalRegs_get_sreg cid c sh env fs hrel _ s1 (Or.inl rfl)]
      exact sreg_get_set_cases _ sd _ _ sh
    · simp [hsh] at htr
  case LUI rd imm =>
    cases imm <;> try (simp [opToFastOp] at htr; done)
    case int64 i =>
      unfold opToFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, rfl⟩ := htr; have hd := sreg_ofReg_eq hsd; subst hd
      have hrd : opArchRd (.LUI sd.toReg (.int64 i)) = if sd == .x0 then none else some sd.toReg :=
        by cases sd <;> rfl
      refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd
        (by unfold checkArchReadBlock; dsimp only [archFifoRdMask, archEventRd,
          opSrcRegs]; rfl) rfl ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
        Config.bits, Xlen.bits]
      simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte, BitVec.signExtend_eq]
      rw [hNextMask]; exact sreg_get_set_cases _ sd _ _ sh
  case LW rd src =>
    rcases src with ⟨r1, imm⟩
    cases imm <;> try (simp [opToFastOp] at htr; done)
    case int64 i =>
      unfold opToFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, s1, hs1, rfl⟩ := htr
      have hd := sreg_ofReg_eq hsd; have h1 := sreg_ofReg_eq hs1; subst hd h1
      dsimp only [fastOpReady] at hready; have ⟨hlt, hal⟩ := hready
      have ⟨hmask, hrb⟩ := sreg_src1_noblock c sh (.LW sd.toReg ⟨s1.toReg, .int64 i⟩) s1 rfl
      have hrd : opArchRd (.LW sd.toReg ⟨s1.toReg,
        .int64 i⟩) = if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
      have halB : isAligned .W32 (fs.getR s1 + i.toBitVec.setWidth 32) = true := by
        unfold isAligned; exact beq_iff_eq.mpr hal
      refine stepCoreCleanOp_sreg_alu cid c sh env fs hrel _ sz sd _ hrd hrb hmask ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.load, MemWidth.bytes, MemWidth.bits,
        Config.bits, Xlen.bits]
      simp only [MemExpr.eval, ConstExpr.interp!,
        evalRegs_get_sreg cid c sh env fs hrel (.LW sd.toReg ⟨s1.toReg, .int64 i⟩) s1 (Or.inl rfl),
        halB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [mem_loadInt_empty_4]
      dsimp only [Kraken.require_access, evalBioEffects, MachineData.setReg]
      have hnoWrap :
          ↑(fs.getR s1 + i.toBitVec.setWidth 32).toFin.castSucc + (4#32).toNat ≤ 2 ^ 32 := by
        simp only [Fin.val_castSucc, BitVec.val_toFin, BitVec.toNat_ofNat]; omega
      simp only [hnoWrap, ↓reduceDIte]
      dsimp only [evalBioEffects]
      simp only [isFenceOp, show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq, BitVec.signExtend_eq]
      rw [hNextMask, bioReadWord32_of_fastRel cid c sh fs hrel _ hlt]
      exact sreg_get_set_cases _ sd _ _ sh
  case SW r2 dst =>
    rcases dst with ⟨r1, imm⟩
    cases imm <;> try (simp [opToFastOp] at htr; done)
    case int64 i =>
      unfold opToFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨s2, hs2, s1, hs1, rfl⟩ := htr
      have h2 := sreg_ofReg_eq hs2; have h1 := sreg_ofReg_eq hs1; subst h2 h1
      dsimp only [fastOpReady] at hready; have ⟨_, hlt, hal⟩ := hready
      have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.SW s2.toReg ⟨s1.toReg, .int64 i⟩) s1 s2 rfl
      have halB : isAligned .W32 (fs.getR s1 + i.toBitVec.setWidth 32) = true := by
        unfold isAligned; exact beq_iff_eq.mpr hal
      unfold stepCoreCleanOp; dsimp only; rw [hpcMask, hrb, hmask, popMaskedFifos_zero]
      have hdp : execBioDatapathOp cid sh
          (archEvalRegs cid c sh env (.SW s2.toReg ⟨s1.toReg, .int64 i⟩))
          fs.pc (.SW s2.toReg ⟨s1.toReg, .int64 i⟩) sz none =
          some ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32, none,
            bioWriteWord32 cid sh (fs.getR s1 + i.toBitVec.setWidth 32) (fs.getR s2)) := by
        unfold execBioDatapathOp
        dsimp only [Operation.interp, MachineData.store, MemWidth.bytes, MemWidth.bits,
          Config.bits, Xlen.bits]
        simp only [MemExpr.eval, ConstExpr.interp!,
          evalRegs_get_sreg cid c sh env fs hrel (.SW s2.toReg ⟨s1.toReg,
            .int64 i⟩) s1 (Or.inl rfl),
          evalRegs_get_sreg cid c sh env fs hrel (.SW s2.toReg ⟨s1.toReg,
            .int64 i⟩) s2 (Or.inr rfl),
          halB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [mem_loadInt_empty_4]
        dsimp only [Kraken.require_access, evalBioEffects]
        have hnoWrap :
            ↑(fs.getR s1 + i.toBitVec.setWidth 32).toFin.castSucc + (4#32).toNat ≤ 2 ^ 32 := by
          simp only [Fin.val_castSucc, BitVec.val_toFin, BitVec.toNat_ofNat]; omega
        simp only [hnoWrap, ↓reduceDIte]
        dsimp only [evalBioEffects]; rw [hNextMask]
        simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq]
        rfl
      rw [show opArchRd (.SW s2.toReg ⟨s1.toReg, .int64 i⟩) = none from rfl]; dsimp only; rw [hdp]
      dsimp only [execFastOp, FastState.writeMem]
      refine ⟨rfl, ⟨hrel.notTrapped, hrel.noPending, bv32_mask_even _, rfl,
        hrel.regsEq, hrel.x26Eq, hrel.x27Eq, ?_, ?_⟩, bioWriteWord32_frame cid sh _ _ hlt⟩
      · intro w; rw [bioWriteWord32_readWord cid sh _ _ hlt w, hrel.memEq]
      · unfold bioWriteWord32 bioWriteMasked
        rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt]
        exact hrel.fifosEq
  case JAL rd tgt =>
    cases tgt <;> try (simp [opToFastOp] at htr; done)
    case int64 i =>
      unfold opToFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, rfl⟩ := htr; have hd := sreg_ofReg_eq hsd; subst hd
      have hrd : opArchRd (.JAL sd.toReg (.int64 i)) = if sd == .x0 then none else some sd.toReg :=
        by cases sd <;> rfl
      refine stepCoreCleanOp_sreg_gen cid c sh sh env fs fs hrel hrel
        (BioSharedFrame.refl cid sh) _ sz sd
        ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32) ((fs.pc + i.toBitVec.setWidth 32) &&& ~~~1#32)
        (bv32_mask_even _) hrd
        (by unfold checkArchReadBlock; dsimp only [archFifoRdMask, archEventRd, opSrcRegs]; rfl)
        (popMaskedFifos_zero sh) ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.evalBranchTarget, MachineData.setReg, evalBioEffects]
      simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
      rw [hTgtMask i, int64_zeroExtend_setWidth32]; exact sreg_get_set_cases _ sd _ _ sh
  case JALR rd r1 ofs =>
    cases ofs <;> try (simp [opToFastOp] at htr; done)
    case int64 i =>
      unfold opToFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨sd, hsd, s1, hs1, rfl⟩ := htr
      have hd := sreg_ofReg_eq hsd; have h1 := sreg_ofReg_eq hs1; subst hd h1
      have ⟨hmask, hrb⟩ := sreg_src1_noblock c sh (.JALR sd.toReg s1.toReg (.int64 i)) s1 rfl
      have hrd : opArchRd (.JALR sd.toReg s1.toReg (.int64 i)) =
        if sd == .x0 then none else some sd.toReg := by cases sd <;> rfl
      refine stepCoreCleanOp_sreg_gen cid c sh sh env fs fs hrel hrel
        (BioSharedFrame.refl cid sh) _ sz sd
        ((fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32) ((fs.getR s1 +
          i.toBitVec.setWidth 32) &&& ~~~1#32)
        (bv32_mask_even _) hrd hrb (hmask ▸ popMaskedFifos_zero sh) ?_
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
        Config.bits, Xlen.bits]
      simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
      rw [evalRegs_get_sreg cid c sh env fs hrel (.JALR sd.toReg s1.toReg (.int64 i)) s1
        (Or.inl rfl),
          int64_zeroExtend_setWidth32]
      have hjt : (Int64.ofBitVec (((fs.getR s1 +
        i.toBitVec.setWidth 32) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
          (fs.getR s1 + i.toBitVec.setWidth 32) &&& ~~~1#32 := by
        rw [int64_zeroExtend_setWidth32]; wnf_omega
      have hmask2 : ((fs.getR s1 + i.toBitVec.setWidth 32) &&& ~~~1#32) &&& ~~~1#32 =
          (fs.getR s1 + i.toBitVec.setWidth 32) &&& ~~~1#32 := by wnf_omega
      rw [hjt, hmask2, int64_zeroExtend_setWidth32]; exact sreg_get_set_cases _ sd _ _ sh
  case BEQ r1 r2 tgt =>
    cases tgt <;> try (simp [opToFastOp] at htr; done)
    case int64 i =>
      unfold opToFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨s1, hs1, s2, hs2, rfl⟩ := htr
      have h1 := sreg_ofReg_eq hs1
      have h2 := sreg_ofReg_eq hs2
      subst h1 h2
      have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.BEQ s1.toReg s2.toReg (.int64 i)) s1 s2 rfl
      refine stepCoreCleanOp_branch cid c sh env fs hrel _ sz
        (fs.getR s1 == fs.getR s2) i rfl hrb hmask ?_
      unfold execBioDatapathOp; dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
      simp only
        [evalRegs_get_sreg cid c sh env fs hrel (.BEQ s1.toReg s2.toReg (.int64 i)) s1 (Or.inl rfl),
        evalRegs_get_sreg cid c sh env fs hrel (.BEQ s1.toReg s2.toReg (.int64 i)) s2 (Or.inr rfl)]
      cases (fs.getR s1 == fs.getR s2) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [evalBioEffects, Option.map]
      · rw [hNextMask]
      · rw [hTgtMask i]
  case BNE r1 r2 tgt =>
    cases tgt <;> try (simp [opToFastOp] at htr; done)
    case int64 i =>
      unfold opToFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨s1, hs1, s2, hs2, rfl⟩ := htr
      have h1 := sreg_ofReg_eq hs1
      have h2 := sreg_ofReg_eq hs2
      subst h1 h2
      have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.BNE s1.toReg s2.toReg (.int64 i)) s1 s2 rfl
      refine stepCoreCleanOp_branch cid c sh env fs hrel _ sz
        (fs.getR s1 != fs.getR s2) i rfl hrb hmask ?_
      unfold execBioDatapathOp; dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
      simp only
        [evalRegs_get_sreg cid c sh env fs hrel (.BNE s1.toReg s2.toReg (.int64 i)) s1 (Or.inl rfl),
        evalRegs_get_sreg cid c sh env fs hrel (.BNE s1.toReg s2.toReg (.int64 i)) s2 (Or.inr rfl)]
      cases (fs.getR s1 != fs.getR s2) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [evalBioEffects, Option.map]
      · rw [hNextMask]
      · rw [hTgtMask i]
  case BGE r1 r2 tgt =>
    cases tgt <;> try (simp [opToFastOp] at htr; done)
    case int64 i =>
      unfold opToFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨s1, hs1, s2, hs2, rfl⟩ := htr
      have h1 := sreg_ofReg_eq hs1
      have h2 := sreg_ofReg_eq hs2
      subst h1 h2
      have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.BGE s1.toReg s2.toReg (.int64 i)) s1 s2 rfl
      refine stepCoreCleanOp_branch cid c sh env fs hrel _ sz
        (!(fs.getR s1).slt (fs.getR s2)) i rfl hrb hmask ?_
      unfold execBioDatapathOp; dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
      simp only
        [evalRegs_get_sreg cid c sh env fs hrel (.BGE s1.toReg s2.toReg (.int64 i)) s1 (Or.inl rfl),
        evalRegs_get_sreg cid c sh env fs hrel (.BGE s1.toReg s2.toReg (.int64 i)) s2 (Or.inr rfl)]
      cases (!(fs.getR s1).slt (fs.getR s2)) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [evalBioEffects, Option.map]
      · rw [hNextMask]
      · rw [hTgtMask i]
  case BLTU r1 r2 tgt =>
    cases tgt <;> try (simp [opToFastOp] at htr; done)
    case int64 i =>
      unfold opToFastOp at htr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at htr
      obtain ⟨s1, hs1, s2, hs2, rfl⟩ := htr
      have h1 := sreg_ofReg_eq hs1
      have h2 := sreg_ofReg_eq hs2
      subst h1 h2
      have ⟨hmask, hrb⟩ := sreg_src2_noblock c sh (.BLTU s1.toReg s2.toReg (.int64 i)) s1 s2 rfl
      have hbr := stepCoreCleanOp_branch cid c sh env fs hrel (.BLTU s1.toReg s2.toReg (.int64 i))
        sz (decide (fs.getR s1 < fs.getR s2)) i rfl hrb hmask (by
          unfold execBioDatapathOp; dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
          simp only
            [evalRegs_get_sreg cid c sh env fs hrel (.BLTU s1.toReg s2.toReg (.int64 i)) s1
            (Or.inl rfl),
            evalRegs_get_sreg cid c sh env fs hrel (.BLTU s1.toReg s2.toReg (.int64 i)) s2
              (Or.inr rfl), hult]
          cases decide (fs.getR s1 < fs.getR s2) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [evalBioEffects, Option.map]
          · rw [hNextMask]
          · rw [hTgtMask i])
      simpa only [execFastOp, decide_eq_true_eq] using hbr

/-! ## 5. Single-Step & Straight-Line Block `BioCoreExec` Combinators -/

/-- Decidable static check that `img` at even byte offset `off` decodes to well-formed `FastOp`
`fop` of size `sz`, with `NoQuantaRd` on `off + sz` (and branch targets if `fop` is a branch). -/
noncomputable def checkFastStepAt (img : BioCryptoImage) (off : Nat) (fop : FastOp)
    (sz : Nat) : Bool :=
  let ws := bioImgWords img
  let noQ (a : Nat) : Bool :=
    let dec := decodeStage1Eval (imgLatchedAt ws a)
    (dec.decoded_rs1 != 20#5) && (dec.decoded_rs2 != 20#5)
  let noQHi (a : Nat) : Bool :=
    let w := ws.getD (a / 4) 0#32
    let dec := decodeStage1Eval (0#16 ++ w.extractLsb' 16 16)
    (dec.decoded_rs1 != 20#5) && (dec.decoded_rs2 != 20#5)
  (off % 2 == 0) &&
  (img.imageBytes % 4 == 0) &&
  (off + sz + 6 < img.imageBytes) &&
  (img.imageBytes <= 0x1000) &&
  (match bioDecode (imgHalfAt ws off) (imgWord32At ws off) with
   | some d =>
       bioWellFormedInstr d &&
       (d.size == sz) &&
       decide (opToFastOp d.instr.op = some fop) &&
       noQ (off + sz) &&
       (match fop with
        | .sw _ r1 _ => decide (d.raddr1 = r1.toReg)
        | .beq _ _ ofs | .bne _ _ ofs | .bge _ _ ofs | .bltu _ _ ofs =>
            let tgt := ((BitVec.ofNat 32 off + ofs) &&& ~~~1#32).toNat
            (tgt + 4 ≤ img.imageBytes) && noQ tgt &&
            (if (tgt / 2) % 2 == 1 then noQHi (off + sz) else true)
        | _ => true)
   | none => false)

/-- Decidable static check that `img` at even byte offset `off` is a `0x0000` BIO halt trap
satisfying `StepPrecond`'s illegal-instruction operand safety check (`E16`). -/
noncomputable def checkTrapAt (img : BioCryptoImage) (off : Nat) : Bool :=
  let ws := bioImgWords img
  let dec := decodeStage1Eval (imgLatchedAt ws off)
  let r1 := dec.decoded_rs1
  let r2 := dec.decoded_rs2
  (off % 2 == 0) &&
  (img.imageBytes % 4 == 0) &&
  (off + 4 ≤ img.imageBytes) &&
  (img.imageBytes <= 0x1000) &&
  (bioDecode (imgHalfAt ws off) (imgWord32At ws off)).isNone &&
  (r1 != 20#5) && (r2 != 20#5) &&
  (r1 != 30#5) && (r2 != 30#5) &&
  (r1 != 16#5) && (r1 != 17#5) && (r1 != 18#5) && (r1 != 19#5) &&
  (r2 != 16#5) && (r2 != 17#5) && (r2 != 18#5) && (r2 != 19#5)

private theorem picoDecodeAll_rs1_eq (m : BitVec 32) :
    (picoDecodeAll m).decoded_rs1 = (decodeStage1Eval m).decoded_rs1 :=
  congrArg PicoDecState.decoded_rs1 (picoDecodeAll_eq_direct m)

private theorem picoDecodeAll_rs2_eq (m : BitVec 32) :
    (picoDecodeAll m).decoded_rs2 = (decodeStage1Eval m).decoded_rs2 :=
  congrArg PicoDecState.decoded_rs2 (picoDecodeAll_eq_direct m)

private theorem noQ_sound (cid : CoreId) (sh : BioSharedState) (img : BioCryptoImage)
    (hload : BioImageLoaded cid sh img) (a : Nat)
    (hlt1 : a / 4 < img.imageBytes / 4) (hlt2 : (a + 2) / 4 < img.imageBytes / 4)
    (h4k : img.imageBytes ≤ 0x1000)
    (hchk : ((decodeStage1Eval (imgLatchedAt (bioImgWords img) a)).decoded_rs1 != 20#5) = true ∧
            ((decodeStage1Eval (imgLatchedAt (bioImgWords img) a)).decoded_rs2 != 20#5) = true) :
    NoQuantaRdAt cid sh (BitVec.ofNat 32 a) := by
  unfold NoQuantaRdAt
  dsimp only
  rw [picoLatchedWord_img cid sh img hload a hlt1 hlt2 h4k,
      picoDecodeAll_rs1_eq, picoDecodeAll_rs2_eq]
  exact ⟨bne_iff_ne.mp hchk.1, bne_iff_ne.mp hchk.2⟩

private theorem setR_mem (fs : FastState) (r : SReg) (v : BitVec 32) :
    (fs.setR r v).mem = fs.mem := by
  cases r <;> rfl

private theorem execFastOp_mem_of_ne_sw (cid : CoreId) (env : BioCoreEnv) (fop : FastOp)
    (sz : Nat) (fs : FastState) (hne : ∀ s2 s1 off, fop ≠ .sw s2 s1 off) :
    (execFastOp cid env fop sz fs).mem = fs.mem := by
  cases fop with
  | sw s2 s1 off => exact absurd rfl (hne s2 s1 off)
  | fifoPop rd fid =>
    dsimp only [execFastOp]
    rw [setR_mem, (setFifo_fields fs fid _).2.2.2.2]
  | fifoPush fid rs | pushClk fid =>
    dsimp only [execFastOp]
    exact (setFifo_fields fs fid _).2.2.2.2
  | beq _ _ _ | bne _ _ _ | bge _ _ _ | bltu _ _ _ => rfl
  | add _ _ _ | sub _ _ _ | and_ _ _ _ | or_ _ _ _ | xor_ _ _ _ | sltu _ _ _
  | mul _ _ _ | mulh _ _ _ | mulhsu _ _ _ | mulhu _ _ _
  | addi _ _ _ | andi _ _ _ | xori _ _ _ | sltiu _ _ _
  | slli _ _ _ | srli _ _ _ | srai _ _ _ | lui _ _ | lw _ _ _
  | jal _ _ | jalr _ _ _ | readClk _ =>
    dsimp only [execFastOp]; exact setR_mem _ _ _

/-- **Master 1-Step Soundness Theorem (`bioCoreExec_step_of_fastOp`):**
From a statically checked `checkFastStepAt img off fop sz = true` and `fastOpReady img.imageBytes
fop fs`,
produces `StepPrecondStream` (for ALL `e`), exact `stepCore`, updated `FastRel`, preserved
`BioImageLoaded`, and `BioSharedFrame`. -/
theorem bioCoreExec_step_of_fastOp (cid : CoreId) (img : BioCryptoImage)
    (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv) (fs : FastState)
    (off : Nat) (fop : FastOp) (sz : Nat)
    (hrel : FastRel cid c sh fs)
    (hload : BioImageLoaded cid sh img)
    (hpc : fs.pc = BitVec.ofNat 32 off)
    (hchk : checkFastStepAt img off fop sz = true)
    (hready : fastOpReady img.imageBytes fop fs) :
    (∀ e : BioCoreEnv, StepPrecondStream cid c sh e) ∧
    let (c', sh', st) := stepCore cid c sh env
    st = .stepped ∧
    FastRel cid c' sh' (execFastOp cid env fop sz fs) ∧
    BioImageLoaded cid sh' img ∧
    BioSharedFrame cid sh sh' := by
  unfold checkFastStepAt at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨heven, hmod4⟩, hbound⟩, h4k⟩, hdecChk⟩ := hchk
  cases hdec : bioDecode (imgHalfAt (bioImgWords img) off) (imgWord32At (bioImgWords img) off) with
  | none => rw [hdec] at hdecChk; cases hdecChk
  | some d =>
    rw [hdec] at hdecChk
    simp only [Bool.and_eq_true] at hdecChk
    obtain ⟨⟨⟨⟨hwf, hszB⟩, htrB⟩, hnoQnext⟩, hbrChk⟩ := hdecChk
    have hsz : d.size = sz := beq_iff_eq.mp hszB
    have htr : opToFastOp d.instr.op = some fop := of_decide_eq_true htrB
    subst hsz
    have hpc32 : c.pc &&& ~~~1#32 = BitVec.ofNat 32 off := by
      rw [hrel.pcEq, bv32_even_mask hrel.pcEven, hpc]
    have hlt1 : off / 4 < img.imageBytes / 4 := by omega
    have hlt2 : (off + 2) / 4 < img.imageBytes / 4 := by omega
    have hfetchH : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = imgHalfAt (bioImgWords img) off := by
      rw [hpc32]; exact bioFetchHalf_img cid sh img hload off hlt1 h4k
    have hfetchW : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) = imgWord32At (bioImgWords img) off :=
      by
      rw [hpc32]; exact bioFetchWord32_img cid sh img hload off hlt1 hlt2 h4k
    have hdecReal : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
      rw [hfetchH, hfetchW, hdec]
    have hclean : stepCore cid c sh env = stepCoreCleanOp cid c sh env d.instr.op d.size :=
      stepCore_eq_clean_of_wellFormed cid c sh env hrel.notTrapped hrel.noPending hdecReal hwf
    have hstep := stepCoreCleanOp_of_fastOp cid c sh env fs hrel d.instr.op fop d.size
      img.imageBytes htr hready
    have hnextPcEq : BitVec.ofNat 32 off + BitVec.ofNat 32 d.size =
        BitVec.ofNat 32 (off + d.size) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : d.size < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : off + d.size < 2 ^ 32)]
    have hnoQNext : NoQuantaRdAt cid sh (BitVec.ofNat 32 (off + d.size)) :=
      noQ_sound cid sh img hload (off + d.size) (by omega) (by omega) h4k hnoQnext
    have hpre : ∀ e : BioCoreEnv, StepPrecondStream cid c sh e := fun e => by
      unfold StepPrecondStream StepPrecond
      rw [hrel.notTrapped, hrel.noPending]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hdecReal, hpc32]
      dsimp only
      rw [hnextPcEq]
      refine ⟨⟨bioWellFormedInstr_implies_refinable hwf, hnoQNext, ?_⟩, ?_⟩
      · intro k rs1 rs2 imm64 hop
        cases k with
        | sb | sh => rw [hop] at htr; simp [PicoStoreKind.toOp, opToFastOp] at htr
        | sw =>
          rw [hop] at htr
          simp only [PicoStoreKind.toOp, opToFastOp, Option.bind_eq_bind,
            Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at htr
          obtain ⟨s2, hs2, s1, hs1, hfop⟩ := htr
          have h2 := sreg_ofReg_eq hs2; have h1 := sreg_ofReg_eq hs1; subst h2 h1
          subst hfop
          dsimp only [fastOpReady] at hready
          have ⟨hlo, hhi, _⟩ := hready
          have hr1 : d.raddr1 = s1.toReg := of_decide_eq_true hbrChk
          have hget1 : (buildKrakenEvalRegs cid c sh e d).get s1.toReg = fs.getR s1 :=
            buildKrakenEvalRegs_get_sreg cid c sh e fs hrel d s1 hr1
          dsimp only
          rw [hget1]
          have hne : ∀ δ : Nat, δ ≤ 4 →
              (BitVec.ofNat 32 (off + d.size) + BitVec.ofNat 32 δ).toNat < 0x1000 ∧
              (BitVec.ofNat 32 (off + d.size) + BitVec.ofNat 32 δ).extractLsb' 2 10 ≠
                (fs.getR s1 + imm64.toBitVec.setWidth 32).extractLsb' 2 10 := fun δ hδ => by
            have hadd : (BitVec.ofNat 32 (off + d.size) + BitVec.ofNat 32 δ).toNat =
                off + d.size + δ := by
              simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : off + d.size < 2 ^ 32),
                Nat.mod_eq_of_lt (by omega : δ < 2 ^ 32),
                Nat.mod_eq_of_lt (by omega : off + d.size + δ < 2 ^ 32)]
            refine ⟨by omega, fun heq => ?_⟩
            have ht := congrArg BitVec.toNat heq
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
              hadd] at ht
            omega
          have ⟨h0lt, h0ne⟩ := hne 0 (by omega)
          have ⟨h2lt, h2ne⟩ := hne 2 (by omega)
          have ⟨h4lt, h4ne⟩ := hne 4 (by omega)
          simp only [BitVec.add_zero] at h0lt h0ne
          exact ⟨bioWriteWord32_readWord32_ne cid _ _ _ _ hhi h0lt h0ne,
                 bioWriteWord32_readWord32_ne cid _ _ _ _ hhi h2lt h2ne,
                 bioWriteWord32_readWord32_ne cid _ _ _ _ hhi h4lt h4ne⟩
      · intro k rs1 rs2 imm64 hop
        cases k with
        | blt | bgeu => rw [hop] at htr; simp [PicoBranchKind.toOp, opToFastOp] at htr
        | beq | bne | bge | bltu =>
          rw [hop] at htr
          simp only [PicoBranchKind.toOp, opToFastOp, Option.bind_eq_bind,
            Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at htr
          obtain ⟨s1, hs1, s2, hs2, hfop⟩ := htr
          subst hfop
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbrChk
          obtain ⟨⟨htgtBnd, hnoQtgt⟩, hhiChk⟩ := hbrChk
          intro _
          have htgtEq : (BitVec.ofNat 32 off + imm64.toBitVec.setWidth 32) &&& ~~~1#32 =
              BitVec.ofNat 32 ((BitVec.ofNat 32 off +
                imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat := by
            apply BitVec.eq_of_toNat_eq; simp
          refine ⟨?_, ?_⟩
          · rw [htgtEq]
            exact noQ_sound cid sh img hload _ (by omega) (by omega) h4k hnoQtgt
          · intro hodd
            have hoddN : ((BitVec.ofNat 32 off +
              imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat / 2 % 2 = 1 := by
              simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one,
                Nat.one_and_eq_mod_two, bne_iff_ne] at hodd
              omega
            simp only [hoddN, ↓reduceIte, Bool.and_eq_true] at hhiChk
            unfold NoQuantaRdWord
            dsimp only
            rw [bioReadWord32_img cid sh img hload (off + d.size) (by omega) h4k,
                picoDecodeAll_rs1_eq, picoDecodeAll_rs2_eq]
            exact ⟨bne_iff_ne.mp hhiChk.1, bne_iff_ne.mp hhiChk.2⟩
    have hload' : BioImageLoaded cid (stepCoreCleanOp cid c sh env d.instr.op d.size).2.1 img := by
      have hrel' : FastRel cid (stepCoreCleanOp cid c sh env d.instr.op d.size).1
          (stepCoreCleanOp cid c sh env d.instr.op d.size).2.1
          (execFastOp cid env fop d.size fs) := hstep.2.1
      intro idx hidx
      rw [hrel'.memEq]
      by_cases hsw : ∃ s2 s1 off', fop = .sw s2 s1 off'
      · obtain ⟨s2, s1, off', rfl⟩ := hsw
        dsimp only [fastOpReady] at hready
        have ⟨hlo, hhi, _⟩ := hready
        dsimp only [execFastOp, FastState.writeMem]
        have hne : (BitVec.ofNat 10 idx == (fs.getR s1 + off').extractLsb' 2 10) = false := by
          apply beq_false_of_ne; intro heq
          have ht := congrArg BitVec.toNat heq
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at ht
          omega
        rw [hne]; exact (hrel.memEq _).symm.trans (hload idx hidx)
      · rw [execFastOp_mem_of_ne_sw cid env fop d.size fs (fun s2 s1 off' h =>
          hsw ⟨s2, s1, off', h⟩)]
        exact (hrel.memEq _).symm.trans (hload idx hidx)
    rw [hclean]
    exact ⟨hpre, hstep.1, hstep.2.1, hload', hstep.2.2⟩

/-- **Halt Trap Step Soundness (`bioCoreExec_trap_of_check`):**
From `checkTrapAt img off = true`, steps `stepCore` once into `trapped = true` with
`StepPrecondStream`. -/
theorem bioCoreExec_trap_of_check (cid : CoreId) (img : BioCryptoImage)
    (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (off : Nat) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 off)
    (hload : BioImageLoaded cid sh img)
    (hchk : checkTrapAt img off = true) :
    BioCoreExec cid [BitVec.ofNat 32 off] c sh { c with trapped := true } sh [env] := by
  unfold checkTrapAt at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨heven, hmod4⟩, hbound⟩, h4k⟩, hnone⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩,
    h8⟩,
    h9⟩, h10⟩, h11⟩, h12⟩ := hchk
  have hpc32 : c.pc &&& ~~~1#32 = BitVec.ofNat 32 off := by
    rw [hpc]; apply bv32_even_mask; simp [BitVec.getLsbD, Nat.testBit]; omega
  have hlt1 : off / 4 < img.imageBytes / 4 := by omega
  have hlt2 : (off + 2) / 4 < img.imageBytes / 4 := by omega
  have hfetchH : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = imgHalfAt (bioImgWords img) off := by
    rw [hpc32]; exact bioFetchHalf_img cid sh img hload off hlt1 h4k
  have hfetchW : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) = imgWord32At (bioImgWords img) off := by
    rw [hpc32]; exact bioFetchWord32_img cid sh img hload off hlt1 hlt2 h4k
  have hdecNone : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none := by
    rw [hfetchH, hfetchW]; exact Option.isNone_iff_eq_none.mp hnone
  have hpre : ∀ e : BioCoreEnv, StepPrecondStream cid c sh e := fun e => by
    unfold StepPrecondStream StepPrecond
    rw [hnt, hnp]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdecNone, hpc32, picoLatchedWord_img cid sh img hload off hlt1 hlt2 h4k,
        picoDecodeAll_rs1_eq, picoDecodeAll_rs2_eq]
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, trivial⟩
  have hstep : stepCore cid c sh env = ({ c with trapped := true }, sh, .trapped) := by
    unfold stepCore; rw [hnt, hnp]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdecNone]
  rw [← hpc]
  exact .trapStep hpre hstep

/-! ## 6. Straight-Line Basic Block Execution -/

/-- A statically decoded straight-line instruction entry `(pcOff, fop, sz)`. -/
abbrev FastEntry := Nat × FastOp × Nat

/-- Check every entry of a straight-line block against `img`. -/
noncomputable def checkFastBlock (img : BioCryptoImage) (blk : List FastEntry) : Bool :=
  blk.all fun (off, fop, sz) => checkFastStepAt img off fop sz

/-- PC list corresponding to a block `blk`. -/
def fastBlockPcs (blk : List FastEntry) : List (BitVec 32) :=
  blk.map fun (off, _, _) => BitVec.ofNat 32 off

/-- Execute a straight-line block on `FastState`. -/
def execFastBlock (cid : CoreId) : List FastEntry → List BioCoreEnv → FastState → FastState
  | [], _, fs => fs
  | (_, fop, sz) :: rest, env :: envs, fs =>
      execFastBlock cid rest envs (execFastOp cid env fop sz fs)
  | _, [], fs => fs

/-- Preconditions for a straight-line block to execute cleanly on `FastState`. -/
def fastBlockReady (cid : CoreId) (stackLo : Nat) :
    List FastEntry → List BioCoreEnv → FastState → Prop
  | [], [], _ => True
  | (off, fop, sz) :: rest, env :: envs, fs =>
      fs.pc = BitVec.ofNat 32 off ∧
      fastOpReady stackLo fop fs ∧
      fastBlockReady cid stackLo rest envs (execFastOp cid env fop sz fs)
  | _, _, _ => False

/-- **Straight-Line Block Lift (`bioCoreExecPure_of_fastBlock`):**
Lifts ANY verified straight-line block `blk` (`checkFastBlock img blk = true`) in ONE call
to `BioCoreExecPure`, `FastRel`, `BioImageLoaded`, and `BioSharedFrame`. -/
theorem bioCoreExecPure_of_fastBlock (cid : CoreId) (img : BioCryptoImage)
    (blk : List FastEntry) (envs : List BioCoreEnv)
    (c : BioCoreState) (sh : BioSharedState) (fs : FastState)
    (hrel : FastRel cid c sh fs)
    (hload : BioImageLoaded cid sh img)
    (hchk : checkFastBlock img blk = true)
    (hready : fastBlockReady cid img.imageBytes blk envs fs) :
    ∃ c' sh',
      BioCoreExecPure cid (fastBlockPcs blk) c sh c' sh' envs ∧
      FastRel cid c' sh' (execFastBlock cid blk envs fs) ∧
      BioImageLoaded cid sh' img ∧
      BioSharedFrame cid sh sh' := by
  induction blk generalizing envs c sh fs with
  | nil =>
    cases envs with
    | nil => exact ⟨c, sh, .nil c sh, hrel, hload, BioSharedFrame.refl cid sh⟩
    | cons _ _ => exact hready.elim
  | cons entry rest ih =>
    rcases entry with ⟨off, fop, sz⟩
    cases envs with
    | nil => exact hready.elim
    | cons env restEnvs =>
      simp only [checkFastBlock, List.all_cons, Bool.and_eq_true] at hchk
      obtain ⟨hchk1, hchkRest⟩ := hchk
      obtain ⟨hpc, hr1, hrRest⟩ := hready
      have hst := bioCoreExec_step_of_fastOp cid img c sh env fs off fop sz hrel hload hpc hchk1 hr1
      rcases hs : stepCore cid c sh env with ⟨c₁, sh₁, st₁⟩
      rw [hs] at hst
      obtain ⟨hpre, rfl, hrel₁, hload₁, hfr₁⟩ := hst
      obtain ⟨c₂, sh₂, hexec₂, hrel₂, hload₂, hfr₂⟩ :=
        ih restEnvs c₁ sh₁ (execFastOp cid env fop sz fs) hrel₁ hload₁ hchkRest hrRest
      refine ⟨c₂, sh₂, ?_, hrel₂, hload₂, hfr₁.trans hfr₂⟩
      have hpcC : c.pc = BitVec.ofNat 32 off := hrel.pcEq.trans hpc
      dsimp only [fastBlockPcs]
      rw [List.map_cons]
      dsimp only
      rw [← hpcC]
      exact .step hpre hs hexec₂

/-! ## 7. Fast O(log N) `WordTree` Image Checker & Pure Op-Sequence Combinators -/

/-- Complete binary tree of depth 10 for O(10) kernel lookup of 1024 32-bit SRAM words. -/
inductive WordTree where
  | leaf (v : BitVec 32)
  | node (l r : WordTree)

def WordTree.get : Nat → WordTree → Nat → BitVec 32
  | 0, .leaf v, _ => v
  | d + 1, .node l r, idx =>
      if (idx >>> d) &&& 1 == 1 then r.get d idx else l.get d idx
  | _, .leaf v, _ => v
  | _, .node _ _, _ => 0#32

/-- Build a depth-`d` `WordTree` from a list of words `ws` in one O(N log N) pass. -/
def WordTree.ofList : Nat → List (BitVec 32) → WordTree
  | 0, w :: _ => .leaf w
  | 0, [] => .leaf 0#32
  | d + 1, ws =>
      let half := 1 <<< d
      .node (ofList d (ws.take half)) (ofList d (ws.drop half))

theorem WordTree.get_ofList :
    ∀ (d : Nat) (ws : List (BitVec 32)) (i : Nat), i < 2 ^ d →
      (WordTree.ofList d ws).get d i = ws.getD i 0#32 := by
  intro d
  induction d with
  | zero =>
    intro ws i hi
    have hi0 : i = 0 := by omega
    subst hi0
    cases ws <;> rfl
  | succ d ih =>
    intro ws i hi
    dsimp only [WordTree.ofList, WordTree.get]
    have hsh1 : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hbit : ((i >>> d) &&& 1 == 1) = decide (2 ^ d ≤ i) := by
      simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      by_cases hge : 2 ^ d ≤ i
      · have hq : i / 2 ^ d = 1 := by
          have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
          have h1 : 1 * 2 ^ d ≤ i := by omega
          have h2 : i < (1 + 1) * 2 ^ d := by omega
          exact Nat.div_eq_of_lt_le h1 h2
        simp [hq, hge]
      · have hq : i / 2 ^ d = 0 := Nat.div_eq_of_lt (by omega)
        simp [hq, hge]
    rw [hbit, hsh1]
    by_cases hge : 2 ^ d ≤ i
    · simp only [hge, decide_true, ↓reduceIte]
      have hidx : (WordTree.ofList d (ws.drop (2 ^ d))).get d i =
          (WordTree.ofList d (ws.drop (2 ^ d))).get d (i - 2 ^ d) := by
        have hmod : ∀ (k : Nat) (t : WordTree) (a b : Nat), a % 2 ^ k = b % 2 ^ k →
            t.get k a = t.get k b := by
          intro k
          induction k with
          | zero => intro t a b _; cases t <;> rfl
          | succ k ihk =>
            intro t a b hab
            cases t with
            | leaf _ => rfl
            | node l r =>
              dsimp only [WordTree.get]
              have hb : ((a >>> k) &&& 1) = ((b >>> k) &&& 1) := by
                simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
                have h1 : a % (2 ^ k * 2) / 2 ^ k = a / 2 ^ k % 2 :=
                  Nat.mod_mul_right_div_self a (2 ^ k) 2
                have h2 : b % (2 ^ k * 2) / 2 ^ k = b / 2 ^ k % 2 :=
                  Nat.mod_mul_right_div_self b (2 ^ k) 2
                rw [Nat.pow_succ] at hab
                rw [← h1, ← h2, hab]
              rw [hb]
              have hab' : a % 2 ^ k = b % 2 ^ k := by
                have hdvd : 2 ^ k ∣ 2 ^ (k + 1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _
                rw [← Nat.mod_mod_of_dvd a hdvd, ← Nat.mod_mod_of_dvd b hdvd, hab]
              split
              · exact ihk r a b hab'
              · exact ihk l a b hab'
        apply hmod d _ i (i - 2 ^ d)
        have hadd := Nat.add_mod_right (i - 2 ^ d) (2 ^ d)
        rwa [Nat.sub_add_cancel hge] at hadd
      rw [hidx, ih (ws.drop (2 ^ d)) (i - 2 ^ d) (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_cancel' hge]
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih (ws.take (2 ^ d)) i (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : i < 2 ^ d)]

def treeHalfAt (t : WordTree) (off : Nat) : BitVec 16 :=
  let w := t.get 10 (off / 4)
  if (off / 2) % 2 == 1 then w.extractLsb' 16 16 else w.extractLsb' 0 16

def treeWord32At (t : WordTree) (off : Nat) : BitVec 32 :=
  treeHalfAt t (off + 2) ++ treeHalfAt t off

def treeLatchedAt (t : WordTree) (off : Nat) : BitVec 32 :=
  let lo16 := treeHalfAt t off
  if ((off / 2) % 2 == 1) && (lo16.extractLsb' 0 2 != 3#2) then 0#16 ++ lo16 else treeWord32At t off

noncomputable def checkFastStepTree (t : WordTree) (imgBytes : Nat)
    (off : Nat) (fop : FastOp) (sz : Nat) : Bool :=
  let noQ (a : Nat) : Bool :=
    let dec := decodeStage1Eval (treeLatchedAt t a)
    (dec.decoded_rs1 != 20#5) && (dec.decoded_rs2 != 20#5)
  let noQHi (a : Nat) : Bool :=
    let w := t.get 10 (a / 4)
    let dec := decodeStage1Eval (0#16 ++ w.extractLsb' 16 16)
    (dec.decoded_rs1 != 20#5) && (dec.decoded_rs2 != 20#5)
  (off % 2 == 0) && (imgBytes % 4 == 0) && (off + sz + 6 < imgBytes) && (imgBytes <= 0x1000) &&
  (match bioDecode (treeHalfAt t off) (treeWord32At t off) with
   | some d =>
       bioWellFormedInstr d && (d.size == sz) && decide (opToFastOp d.instr.op = some fop) &&
       noQ (off + sz) &&
       (match fop with
        | .sw _ r1 _ => decide (d.raddr1 = r1.toReg)
        | .beq _ _ ofs | .bne _ _ ofs | .bge _ _ ofs | .bltu _ _ ofs =>
            let tgt := ((BitVec.ofNat 32 off + ofs) &&& ~~~1#32).toNat
            (tgt + 4 ≤ imgBytes) && noQ tgt &&
              (if (tgt / 2) % 2 == 1 then noQHi (off + sz) else true)
        | _ => true)
   | none => false)

noncomputable def checkFastBlockTree (t : WordTree) (imgBytes : Nat)
    (blk : List FastEntry) : Bool :=
  blk.all fun (off, fop, sz) => checkFastStepTree t imgBytes off fop sz

theorem checkFastStepTree_sound (img : BioCryptoImage) (t : WordTree)
    (ht : ∀ i, i < 1024 → t.get 10 i = (bioImgWords img).getD i 0#32)
    (off : Nat) (fop : FastOp) (sz : Nat)
    (h : checkFastStepTree t img.imageBytes off fop sz = true) :
    checkFastStepAt img off fop sz = true := by
  unfold checkFastStepTree at h
  unfold checkFastStepAt
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨heven, hmod4⟩, hbound⟩, h4k⟩, hrest⟩ := h
  have hhalf : ∀ a, a + 2 ≤ 4096 → treeHalfAt t a = imgHalfAt (bioImgWords img) a := fun a ha => by
    unfold treeHalfAt imgHalfAt; rw [ht (a / 4) (by omega)]
  have hw32 : ∀ a, a + 4 ≤ 4096 → treeWord32At t a = imgWord32At (bioImgWords img) a :=
    fun a ha => by
    unfold treeWord32At imgWord32At; rw [hhalf a (by omega), hhalf (a + 2) (by omega)]
  have hlat : ∀ a, a + 4 ≤ 4096 → treeLatchedAt t a = imgLatchedAt (bioImgWords img) a :=
    fun a ha => by
    unfold treeLatchedAt imgLatchedAt; rw [hhalf a (by omega), hw32 a ha]
  refine ⟨⟨⟨⟨heven, hmod4⟩, hbound⟩, h4k⟩, ?_⟩
  rw [hhalf off (by omega), hw32 off (by omega)] at hrest
  cases hdec : bioDecode (imgHalfAt (bioImgWords img) off) (imgWord32At (bioImgWords img) off) with
  | none => rw [hdec] at hrest; cases hrest
  | some d =>
    rw [hdec] at hrest
    dsimp only at hrest ⊢
    rw [hlat (off + sz) (by omega)] at hrest
    cases fop with
    | beq _ _ ofs | bne _ _ ofs | bge _ _ ofs | bltu _ _ ofs =>
      dsimp only at hrest ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest ⊢
      obtain ⟨⟨⟨⟨hwf, hsz⟩, htr⟩, hnq⟩, ⟨⟨htb, hnt⟩, hhi⟩⟩ := hrest
      refine ⟨⟨⟨⟨hwf, hsz⟩, htr⟩, hnq⟩, ⟨⟨htb, ?_⟩, ?_⟩⟩
      · rw [hlat _ (by omega)] at hnt; exact hnt
      · rw [ht ((off + sz) / 4) (by omega)] at hhi; exact hhi
    | _ => exact hrest

theorem checkFastBlockTree_sound (img : BioCryptoImage) (t : WordTree)
    (ht : ∀ i, i < 1024 → t.get 10 i = (bioImgWords img).getD i 0#32)
    (blk : List FastEntry) (h : checkFastBlockTree t img.imageBytes blk = true) :
    checkFastBlock img blk = true := by
  induction blk with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨off, fop, sz⟩
    simp only [checkFastBlockTree, List.all_cons, Bool.and_eq_true] at h
    simp only [checkFastBlock, List.all_cons, Bool.and_eq_true]
    exact ⟨checkFastStepTree_sound img t ht off fop sz h.1, ih h.2⟩

/-- Decode `n` consecutive instructions starting at byte offset `off` from `WordTree`. -/
def decodeRangeTree (t : WordTree) : Nat → Nat → List FastEntry
  | _, 0 => []
  | off, fuel + 1 =>
    match bioDecode (treeHalfAt t off) (treeWord32At t off) with
    | some d =>
      match opToFastOp d.instr.op with
      | some fop => (off, fop, d.size) :: decodeRangeTree t (off + d.size) fuel
      | none => []
    | none => []

theorem execFastBlock_append (cid : CoreId) (b1 b2 : List FastEntry)
    (e1 e2 : List BioCoreEnv) (fs : FastState) (hl : e1.length = b1.length) :
    execFastBlock cid (b1 ++ b2) (e1 ++ e2) fs =
      execFastBlock cid b2 e2 (execFastBlock cid b1 e1 fs) := by
  induction b1 generalizing e1 fs with
  | nil =>
    cases e1 with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons entry rest ih =>
    cases e1 with
    | nil => simp at hl
    | cons env restE =>
      rcases entry with ⟨off, fop, sz⟩
      exact ih restE (execFastOp cid env fop sz fs) (by simp at hl; exact hl)

theorem fastBlockReady_append (cid : CoreId) (stackLo : Nat) (b1 b2 : List FastEntry)
    (e1 e2 : List BioCoreEnv) (fs : FastState) (hl : e1.length = b1.length) :
    fastBlockReady cid stackLo (b1 ++ b2) (e1 ++ e2) fs ↔
      fastBlockReady cid stackLo b1 e1 fs ∧
      fastBlockReady cid stackLo b2 e2 (execFastBlock cid b1 e1 fs) := by
  induction b1 generalizing e1 fs with
  | nil =>
    cases e1 with
    | nil => simp [fastBlockReady, execFastBlock]
    | cons _ _ => simp at hl
  | cons entry rest ih =>
    cases e1 with
    | nil => simp at hl
    | cons env restE =>
      rcases entry with ⟨off, fop, sz⟩
      simp only [List.cons_append, fastBlockReady, execFastBlock,
        ih restE (execFastOp cid env fop sz fs) (by simp at hl; exact hl), and_assoc]

/-! ## 8. Universal 32-Bit Carry / Borrow / MAC Arithmetic Lemmas -/

theorem bv32_add_carry (a b : BitVec 32) :
    (a + b).toNat + (if a + b < b then 1 else 0) * 2 ^ 32 = a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.lt_def, BitVec.toNat_add]
  by_cases h : a.toNat + b.toNat < 2 ^ 32
  · have hmod : (a.toNat + b.toNat) % 2 ^ 32 = a.toNat + b.toNat := Nat.mod_eq_of_lt h
    rw [hmod]; split <;> omega
  · have hmod : (a.toNat + b.toNat) % 2 ^ 32 = a.toNat + b.toNat - 2 ^ 32 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; split <;> omega

theorem bv32_sub_borrow (a b : BitVec 32) :
    (a - b).toNat + b.toNat = a.toNat + (if a < b then 1 else 0) * 2 ^ 32 := by
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.lt_def, BitVec.toNat_sub]
  by_cases h : a.toNat < b.toNat
  · have hmod : (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 = 2 ^ 32 - b.toNat + a.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]; simp only [h, ↓reduceIte]; omega
  · have hmod : (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 = a.toNat - b.toNat := by
      have : 2 ^ 32 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 32 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; simp only [h, ↓reduceIte]; omega

theorem bv32_mul_mulhu (a b : BitVec 32) :
    (a * b).toNat + (rvMulhu a b).toNat * 2 ^ 32 = a.toNat * b.toNat := by
  unfold rvMulhu
  have ha := a.isLt; have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 := by
    have : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  simp only [BitVec.toNat_mul, BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt hprod]
  have hdiv : a.toNat * b.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt hdiv, Nat.mul_comm _ (2 ^ 32), Nat.add_comm]
  exact Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 32)

theorem bv32_wmac0_exact (w ai y : BitVec 32) :
    let lo := ai * y
    let hi := rvMulhu ai y
    let w' := w + lo
    let c := hi + (if w' < lo then 1#32 else 0#32)
    w'.toNat + c.toNat * 2 ^ 32 = w.toNat + ai.toNat * y.toNat := by
  dsimp only
  have hm := bv32_mul_mulhu ai y
  have ha := bv32_add_carry w (ai * y)
  have hprod : ai.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt ai.isLt) (Nat.le_sub_one_of_lt y.isLt)
  generalize ai * y = lo at hm ha ⊢
  generalize rvMulhu ai y = hi at hm ⊢
  generalize ai.toNat * y.toNat = prod at hm hprod ⊢
  have hhi : hi.toNat ≤ 2 ^ 32 - 2 := by omega
  have hc : (hi + if w + lo < lo then 1#32 else 0#32).toNat =
      hi.toNat + (if w + lo < lo then 1 else 0) := by
    split <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  rw [hc, Nat.add_mul]
  have h1 : (w + lo).toNat + (hi.toNat * 2 ^ 32 + (if w + lo < lo then 1 else 0) * 2 ^ 32) =
      ((w + lo).toNat + (if w + lo < lo then 1 else 0) * 2 ^ 32) + hi.toNat * 2 ^ 32 := by ac_rfl
  rw [h1, ha, Nat.add_assoc, hm]

theorem bv32_wmac_exact (w ai y cin : BitVec 32) :
    let lo := ai * y
    let hi := rvMulhu ai y
    let w1 := w + lo
    let c1 := if w1 < lo then 1#32 else 0#32
    let w2 := w1 + cin
    let c2 := if w2 < cin then 1#32 else 0#32
    let cout := (hi + c1) + c2
    w2.toNat + cout.toNat * 2 ^ 32 = w.toNat + ai.toNat * y.toNat + cin.toNat := by
  dsimp only
  have hm := bv32_mul_mulhu ai y
  have ha1 := bv32_add_carry w (ai * y)
  have ha2 := bv32_add_carry (w + ai * y) cin
  have hprod : ai.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt ai.isLt) (Nat.le_sub_one_of_lt y.isLt)
  have hw := w.isLt; have hcin := cin.isLt
  generalize ai * y = lo at hm ha1 ha2 ⊢
  generalize rvMulhu ai y = hi at hm ⊢
  generalize ai.toNat * y.toNat = prod at hm hprod ⊢
  have htot : hi.toNat +
      (if w + lo < lo then 1 else 0) +
      (if (w + lo) + cin < cin then 1 else 0) < 2 ^ 32 := by omega
  have hc : ((hi + if w + lo < lo then 1#32 else 0#32) +
      if (w + lo) + cin < cin then 1#32 else 0#32).toNat =
      hi.toNat +
      (if w + lo < lo then 1 else 0) +
      (if (w + lo) + cin < cin then 1 else 0) := by
    by_cases h1 : w + lo < lo <;> by_cases h2 : (w + lo) + cin < cin <;>
      simp only [h1, h2, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat] at htot ⊢ <;> omega
  rw [hc, Nat.add_mul, Nat.add_mul]
  have h1 : (w + lo + cin).toNat +
      (hi.toNat * 2 ^ 32 + (if w + lo < lo then 1 else 0) * 2 ^ 32 +
       (if w + lo + cin < cin then 1 else 0) * 2 ^ 32) =
      ((w + lo + cin).toNat + (if w + lo + cin < cin then 1 else 0) * 2 ^ 32) +
      (if w + lo < lo then 1 else 0) * 2 ^ 32 + hi.toNat * 2 ^ 32 := by ac_rfl
  rw [h1, ha2]
  have h2 : (w + lo).toNat + cin.toNat + (if w + lo < lo then 1 else 0) * 2 ^ 32 +
      hi.toNat * 2 ^ 32 =
      ((w + lo).toNat + (if w + lo < lo then 1 else 0) * 2 ^ 32) +
      hi.toNat * 2 ^ 32 + cin.toNat := by ac_rfl
  rw [h2, ha1]
  have h3 : w.toNat + lo.toNat + hi.toNat * 2 ^ 32 + cin.toNat =
      w.toNat + (lo.toNat + hi.toNat * 2 ^ 32) + cin.toNat := by ac_rfl
  rw [h3, hm]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
