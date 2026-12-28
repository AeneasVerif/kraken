/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.BioExec
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 4. 1-Step BIO IO Rules (`fifoPush`, `fifoPop`, `addFifoPop`, `clkRead`, `halt`) -/

/-- Architectural write of a scratch GPR (`rd ∈ x0..x15 ∪ {x26, x27}`) onto `BioCoreState`. -/
noncomputable def writeScratchReg (c : BioCoreState) (rd : Reg) (v : BitVec 32) : BioCoreState :=
  match rd with
  | .x0 => c
  | .x26 => { c with gpioMask := v }
  | .x27 => { c with eventMask := v }
  | _ => { c with regs := c.regs.set rd v }

private theorem applyDeviceWrite_scratch (c : BioCoreState) (sh : BioSharedState)
    (rd : Reg) (v : BitVec 32) (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true) :
    applyDeviceWrite c sh rd v = (writeScratchReg c rd v, sh) := by
  cases rd <;> first
    | exact absurd rfl hrd0
    | rfl
    | exact absurd hrdSc (by decide)

private theorem xyzzRel_update_scratch {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc pc' : Nat}
    (h : XyzzRel c sh regs st pc) (hpc'Lt : pc' < 2780) (hpc'Ev : pc' % 2 = 0)
    (rd : Reg) (v : BitVec 32) (hrd : isRv32eScratchReg rd = true) :
    XyzzRel { writeScratchReg c rd v with pc := BitVec.ofNat 32 pc' }
      sh (regs.set rd v) st pc' := by
  rcases h with ⟨him, hnt, hnp, _, _, _, hregs, hx26, hx27, hst⟩
  cases rd with
  | x0 =>
    have hset0 : regs.set .x0 v = regs := by cases regs; rfl
    rw [hset0]
    exact ⟨him, hnt, hnp, rfl, hpc'Lt, hpc'Ev, hregs, hx26, hx27, hst⟩
  | x26 =>
    refine ⟨him, hnt, hnp, rfl, hpc'Lt, hpc'Ev, fun r hr => ?_, ?_, ?_, hst⟩
    · have hne : r ≠ .x26 := fun hx => by rw [hx] at hr; exact absurd hr (by decide)
      rw [RegFile.get_set_of_ne regs (Ne.symm hne)]; exact hregs r hr
    · dsimp only [writeScratchReg]; rw [RegFile.get_set_same regs (by decide)]
    · rw [RegFile.get_set_of_ne regs (by decide)]; exact hx27
  | x27 =>
    refine ⟨him, hnt, hnp, rfl, hpc'Lt, hpc'Ev, fun r hr => ?_, ?_, ?_, hst⟩
    · have hne : r ≠ .x27 := fun hx => by rw [hx] at hr; exact absurd hr (by decide)
      rw [RegFile.get_set_of_ne regs (Ne.symm hne)]; exact hregs r hr
    · rw [RegFile.get_set_of_ne regs (by decide)]; exact hx26
    · dsimp only [writeScratchReg]; rw [RegFile.get_set_same regs (by decide)]
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    refine ⟨him, hnt, hnp, rfl, hpc'Lt, hpc'Ev, fun r hr => ?_, ?_, ?_, hst⟩
    · simp only [writeScratchReg]
      cases r <;> first
        | (simp [BioRegs.get, BioRegs.set, RegFile.get_set_same, RegFile.get_set_of_ne]
           try exact hregs _ hr)
        | exact absurd hr (by decide)
    · rw [RegFile.get_set_of_ne regs (by decide)]; exact hx26
    · rw [RegFile.get_set_of_ne regs (by decide)]; exact hx27
  | _ => exact absurd hrd (by decide)

private theorem stepPrecondStream_of_nonStore_nonBranch {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr}
    (him : XyzzKgImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpcLt : c.pc.toNat < 2780) (hpcEv : c.pc.toNat % 2 = 0)
    (hv : isValidHalf (c.pc.toNat / 2) = true)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hns : ∀ (k : PicoStoreKind) (rs1 rs2 : Reg) (imm64 : Int64),
      d.instr.op ≠ k.toOp rs1 rs2 imm64)
    (hnb : ∀ (k : PicoBranchKind) (rs1 rs2 : Reg) (imm64 : Int64),
      d.instr.op ≠ k.toOp rs1 rs2 imm64) :
    ∀ e : BioCoreEnv, StepPrecondStream 0 c sh e := fun _ => by
  have hmask : c.pc &&& ~~~1#32 = c.pc := by wnf_omega
  have hnqr := noQuantaRdAt_next_of_valid him hpcLt hpcEv hv hdec
  unfold StepPrecondStream StepPrecond
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
  refine ⟨⟨bioWellFormedInstr_implies_refinable hwf, ?_,
    fun k rs1 rs2 imm64 hop => absurd hop (hns k rs1 rs2 imm64)⟩,
    fun k rs1 rs2 imm64 hop _ => absurd hop (hnb k rs1 rs2 imm64)⟩
  rwa [hmask]

private theorem bioReadReg_scratch {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc : Nat}
    (h : XyzzRel c sh regs st pc) (env : BioCoreEnv) {r : Reg}
    (hr : isRv32eScratchReg r = true) :
    readBioReg 0 c sh env r = regs.get r := by
  by_cases h16 : r.toNat < 16
  · have : readBioReg 0 c sh env r = c.regs.get r := by
      cases r <;> first | rfl | exact absurd h16 (by decide)
    rw [this]; exact h.2.2.2.2.2.2.1 r h16
  · cases r with
    | x26 => exact h.2.2.2.2.2.2.2.1
    | x27 => exact h.2.2.2.2.2.2.2.2.1
    | _ => first | exact absurd (by decide) h16 | exact absurd hr (by decide)

private theorem execBioDatapathOp_add_val (shared : BioSharedState)
    (evalRegs : RegFile 32) (pc32 : BitVec 32) (rd rs1 rs2 : Reg) (sz : Nat)
    (hrd : rd ≠ .x0) :
    execBioDatapathOp 0 shared evalRegs pc32 (.ADD rd rs1 rs2) sz (some rd) =
      some ((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32,
        some (evalRegs.get rs1 + evalRegs.get rs2), shared) := by
  unfold execBioDatapathOp
  have hpc :
      (Int64.toBitVec (Int64.ofBitVec
        (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64))).setWidth 32 &&& ~~~1#32 =
      (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32 := by wnf_omega
  dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits]
  change some ((Int64.toBitVec (Int64.ofBitVec
      (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64))).setWidth 32 &&& ~~~1#32,
    some ((evalRegs.set rd (evalRegs.get rs1 + evalRegs.get rs2)).get rd), shared) = _
  rw [RegFile.get_set_same _ hrd, hpc]

private theorem evalRegs_get_scratch {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc : Nat}
    (h : XyzzRel c sh regs st pc) (env : BioCoreEnv) (op : Operation)
    {r : Reg} (hr : isRv32eScratchReg r = true)
    (hsrc : (opSrcRegs op).1 = some r ∨ (opSrcRegs op).2 = some r) :
    (archEvalRegs 0 c sh env op).get r = regs.get r := by
  unfold archEvalRegs
  have hlt0 : r.toNat < 16 → c.regs.toRegFile.get r = regs.get r := fun hl => by
    rw [BioRegs.toRegFile_get_lt16 _ hl]; exact h.2.2.2.2.2.2.1 r hl
  cases hs1 : (opSrcRegs op).1 <;> cases hs2 : (opSrcRegs op).2 <;>
    simp only [hs1, hs2] at hsrc ⊢
  · rcases hsrc with h1' | h2'
    · cases h1'
    · cases h2'
  · rename_i r2
    have heq : r2 = r := by rcases hsrc with h1' | h2'
                            · cases h1'
                            · exact Option.some.inj h2'
    subst r2
    by_cases hge : r.toNat ≥ 16
    · have hne0 : r ≠ .x0 := fun hx => by rw [hx] at hge; exact absurd hge (by decide)
      simp [hge, RegFile.get_set_same _ hne0, bioReadReg_scratch h env hr]
    · simp [hge, hlt0 (by omega)]
  · rename_i r1
    have heq : r1 = r := by rcases hsrc with h1' | h2'
                            · exact Option.some.inj h1'
                            · cases h2'
    subst r1
    by_cases hge : r.toNat ≥ 16
    · have hne0 : r ≠ .x0 := fun hx => by rw [hx] at hge; exact absurd hge (by decide)
      simp [hge, RegFile.get_set_same _ hne0, bioReadReg_scratch h env hr]
    · simp [hge, hlt0 (by omega)]
  · rename_i r1 r2
    by_cases h2eq : r2 = r
    · subst r2
      by_cases hge : r.toNat ≥ 16
      · have hne0 : r ≠ .x0 := fun hx => by rw [hx] at hge; exact absurd hge (by decide)
        simp [hge, RegFile.get_set_same _ hne0, bioReadReg_scratch h env hr]
      · by_cases h1eq : r1 = r
        · subst r1; simp [hge, hlt0 (by omega)]
        · by_cases h1ge : r1.toNat ≥ 16
          · rw [ite_eq_right hge, ite_eq_left h1ge, RegFile.get_set_of_ne _ h1eq]
            exact hlt0 (by omega)
          · rw [ite_eq_right hge, ite_eq_right h1ge]; exact hlt0 (by omega)
    · have h1eq : r1 = r := by
        rcases hsrc with h1' | h2'
        · exact Option.some.inj h1'
        · exact absurd (Option.some.inj h2') h2eq
      subst r1
      by_cases h2ge : r2.toNat ≥ 16
      · rw [ite_eq_left h2ge, RegFile.get_set_of_ne _ h2eq]
        by_cases hge : r.toNat ≥ 16
        · have hne0 : r ≠ .x0 := fun hx => by rw [hx] at hge; exact absurd hge (by decide)
          simp [hge, RegFile.get_set_same _ hne0, bioReadReg_scratch h env hr]
        · simp [hge, hlt0 (by omega)]
      · rw [ite_eq_right h2ge]
        by_cases hge : r.toNat ≥ 16
        · have hne0 : r ≠ .x0 := fun hx => by rw [hx] at hge; exact absurd hge (by decide)
          simp [hge, RegFile.get_set_same _ hne0, bioReadReg_scratch h env hr]
        · simp [hge, hlt0 (by omega)]

/-- 1-step BIO IO rule: `c.mv x(16+fid), rs` (`ADD (fifoReg fid) .x0 rs`, `isRv32eScratchReg rs`)
when FIFO `fid` is writable. -/
theorem xyzz_step_fifoPush_add
    {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc : Nat}
    {d : DecodedBioInstr} {fid : FifoId} {rs : Reg} (clk : BitVec 30)
    (hrel : XyzzRel c sh regs st pc)
    (hv : isValidHalf (pc / 2) = true)
    (hdec : bioDecode (readU16LE xyzzKgTextImg pc)
      (if pc + 4 ≤ xyzzKgTextImg.size then readU32LE xyzzKgTextImg pc
       else 0#16 ++ readU16LE xyzzKgTextImg pc) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD (fifoReg fid) .x0 rs)
    (hrs : isRv32eScratchReg rs = true)
    (hw : (sh.fifos.get fid).writable = true)
    (hnextLt : pc + d.size < 2780) :
    let v := regs.get rs
    let sh' := { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
    let c' := { c with pc := BitVec.ofNat 32 (pc + d.size) }
    XyzzExec c sh [clk] c' sh' [.fifoPush fid v] [BitVec.ofNat 32 pc] ∧
      XyzzRel c' sh' regs st (pc + d.size) := by
  have hsz := xyzzKgTextImg_size
  have hszEv := (bioDecode_spec hdec).2.2.1
  have hpcLt := hrel.2.2.2.2.1; have hpcEv := hrel.2.2.2.2.2.1
  have hnextEv : (pc + d.size) % 2 = 0 := by rcases hszEv with h2 | h4 <;> omega
  have hdecSh : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hrel.2.2.2.1]; exact bioDecode_at_of_imem hrel.1 (by omega) hpcEv hdec
  have hpcNext : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (pc + d.size) := by
    rw [hrel.2.2.2.1]; rcases hszEv with h | h <;> (rw [h]; wnf_omega)
  have hStepAny : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore 0 c { sh with gpio := g } e =
        ({ c with pc := BitVec.ofNat 32 (pc + d.size) },
         { { sh with gpio := g } with
           fifos := sh.fifos.set fid ((sh.fifos.get fid).push (regs.get rs)) }, .stepped) :=
    fun g e => by
      let shG := { sh with gpio := g }
      have hrelG : XyzzRel c shG regs st pc := hrel
      have hdecG : bioDecode (bioFetchHalf 0 shG (c.pc &&& ~~~1#32))
          (bioFetchWord32 0 shG (c.pc &&& ~~~1#32)) = some d := hdecSh
      rw [stepCore_eq_clean_of_wellFormed 0 c shG e hrel.2.1 hrel.2.2.1 hdecG hwf, hop]
      have hrsP : fifoMaskOfReg rs = 0#4 ∧ (some rs == some .x30) = false := by
        cases rs <;> first | exact ⟨rfl, rfl⟩ | exact absurd hrs (by decide)
      have hne0 : fifoReg fid ≠ .x0 := by
        rcases fid with ⟨n, hn⟩; have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases h4 with rfl | rfl | rfl | rfl <;> simp [fifoReg]
      have hrb : checkArchReadBlock c shG (.ADD (fifoReg fid) .x0 rs) = none := by
        unfold checkArchReadBlock archFifoRdMask archEventRd
        dsimp only [opSrcRegs]
        rw [hrsP.1]
        have h30 : (some rs == some .x30) = false := hrsP.2
        have h030 : (some Reg.x0 == some .x30) = false := rfl
        simp [fifoMaskOfReg, firstEmptyFifo, h30, h030]
      have hfm : archFifoRdMask (.ADD (fifoReg fid) .x0 rs) = 0#4 := by
        unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hrsP.1]; rfl
      have hrd : opArchRd (.ADD (fifoReg fid) .x0 rs) = some (fifoReg fid) := by
        unfold opArchRd bioDestReg; dsimp only
        have : (fifoReg fid == .x0) = false := by
          cases h : fifoReg fid <;> first | exact absurd h hne0 | rfl
        rw [this]; rfl
      have hev0 : (archEvalRegs 0 c shG e (.ADD (fifoReg fid) .x0 rs)).get .x0 = 0#32 :=
        evalRegs_get_scratch hrelG e (.ADD (fifoReg fid) .x0 rs) (r := .x0) (by decide) (Or.inl rfl)
      have hevS : (archEvalRegs 0 c shG e (.ADD (fifoReg fid) .x0 rs)).get rs = regs.get rs :=
        evalRegs_get_scratch hrelG e (.ADD (fifoReg fid) .x0 rs) hrs (Or.inr rfl)
      have hpop0 : popMaskedFifos shG 0#4 = shG := rfl
      unfold stepCoreCleanOp; rw [hrb, hfm, hrd, hpop0]
      dsimp only
      rw [execBioDatapathOp_add_val shG _ (c.pc &&& ~~~1#32) (fifoReg fid) .x0 rs d.size hne0,
        hev0, hevS, BitVec.zero_add, hpcNext]
      dsimp only
      rcases fid with ⟨n, hn⟩
      have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;>
        (simp only [fifoReg, checkWriteBlock, shG, hw, applyDeviceWrite]; cases sh; simp [Vec4.set,
          Vec4.get])
  have hstep : ∀ e, stepCore 0 c sh e =
      ({ c with pc := BitVec.ofNat 32 (pc + d.size) },
       { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (regs.get rs)) }, .stepped) :=
    fun e => by simpa using hStepAny sh.gpio e
  have hgpio : BioCoreGpioIrrel 0 c sh := fun e g => by dsimp only; rw [hstep e, hStepAny g e]
  have hio : CoreIoExec 0 c sh [clk] { c with pc := BitVec.ofNat 32 (pc + d.size) }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (regs.get rs)) }
      [.fifoPush fid (regs.get rs)] [c.pc] :=
    CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hrel.2.1
      (noQuantumAccess_of_stepCore_nonQuantum 0 c sh clk
        (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
      hgpio (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
  have hpcNat : c.pc.toNat = pc := by rw [hrel.2.2.2.1]; simp; omega
  have hpre := stepPrecondStream_of_nonStore_nonBranch hrel.1 hrel.2.1 hrel.2.2.1
    (hpcNat ▸ hpcLt) (hpcNat ▸ hpcEv) (hpcNat ▸ hv) hdecSh hwf
    (fun k _ _ _ h => by rw [hop] at h; cases k <;> cases h)
    (fun k _ _ _ h => by rw [hop] at h; cases k <;> cases h)
  refine ⟨?_, ?_⟩
  · rw [← hrel.2.2.2.1]; exact XyzzExec.single hio hrel.1 hrel.1 hpre
  · exact ⟨hrel.1, hrel.2.1, hrel.2.2.1, rfl, hnextLt, hnextEv,
      hrel.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.2.2⟩

/-- 1-step BIO IO rule: `mv x(16+fid), zero` (`ADDI (fifoReg fid) .x0 0`) when FIFO `fid` is
writable. -/
theorem xyzz_step_fifoPush_zero
    {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc : Nat}
    {d : DecodedBioInstr} {fid : FifoId} (clk : BitVec 30)
    (hrel : XyzzRel c sh regs st pc)
    (hv : isValidHalf (pc / 2) = true)
    (hdec : bioDecode (readU16LE xyzzKgTextImg pc)
      (if pc + 4 ≤ xyzzKgTextImg.size then readU32LE xyzzKgTextImg pc
       else 0#16 ++ readU16LE xyzzKgTextImg pc) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI (fifoReg fid) .x0 (.int64 0))
    (hw : (sh.fifos.get fid).writable = true)
    (hnextLt : pc + d.size < 2780) :
    let sh' := { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push 0#32) }
    let c' := { c with pc := BitVec.ofNat 32 (pc + d.size) }
    XyzzExec c sh [clk] c' sh' [.fifoPush fid 0#32] [BitVec.ofNat 32 pc] ∧
      XyzzRel c' sh' regs st (pc + d.size) := by
  have hsz := xyzzKgTextImg_size
  have hszEv := (bioDecode_spec hdec).2.2.1
  have hpcLt := hrel.2.2.2.2.1; have hpcEv := hrel.2.2.2.2.2.1
  have hnextEv : (pc + d.size) % 2 = 0 := by rcases hszEv with h2 | h4 <;> omega
  have hdecSh : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hrel.2.2.2.1]; exact bioDecode_at_of_imem hrel.1 (by omega) hpcEv hdec
  have hpcNext : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (pc + d.size) := by
    rw [hrel.2.2.2.1]; rcases hszEv with h | h <;> (rw [h]; wnf_omega)
  have hio0 := coreIoExec_fifoPush clk hrel.2.1 hrel.2.2.1 hdecSh hwf hop (by decide) hw
  have hx0 : c.regs.get .x0 = 0#32 := by rw [hrel.2.2.2.2.2.2.1 .x0 (by decide)]; rfl
  rw [hpcNext, hx0] at hio0
  have hpcNat : c.pc.toNat = pc := by rw [hrel.2.2.2.1]; simp; omega
  have hpre := stepPrecondStream_of_nonStore_nonBranch hrel.1 hrel.2.1 hrel.2.2.1
    (hpcNat ▸ hpcLt) (hpcNat ▸ hpcEv) (hpcNat ▸ hv) hdecSh hwf
    (fun k _ _ _ h => by rw [hop] at h; cases k <;> cases h)
    (fun k _ _ _ h => by rw [hop] at h; cases k <;> cases h)
  refine ⟨?_, ?_⟩
  · rw [← hrel.2.2.2.1]; exact XyzzExec.single hio0 hrel.1 hrel.1 hpre
  · exact ⟨hrel.1, hrel.2.1, hrel.2.2.1, rfl, hnextLt, hnextEv,
      hrel.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.2.2⟩

/-- Unified 1-step BIO IO rule for BOTH `c.mv rd, x(16+fid)` (`rs1 = .x0`) AND direct ALU-FIFO
pop `add rd, rs1, x(16+fid)` (`rd ≠ .x0`, `isRv32eScratchReg rd`, `isRv32eScratchReg rs1`). -/
theorem xyzz_step_add_fifoPop
    {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc : Nat}
    {d : DecodedBioInstr} {fid : FifoId} {rd rs1 : Reg}
    {v : BitVec 32} {rest : List (BitVec 32)} (clk : BitVec 30)
    (hrel : XyzzRel c sh regs st pc)
    (hv : isValidHalf (pc / 2) = true)
    (hdec : bioDecode (readU16LE xyzzKgTextImg pc)
      (if pc + 4 ≤ xyzzKgTextImg.size then readU32LE xyzzKgTextImg pc
       else 0#16 ++ readU16LE xyzzKgTextImg pc) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd rs1 (fifoReg fid))
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true)
    (hrs1Sc : isRv32eScratchReg rs1 = true)
    (hent : (sh.fifos.get fid).entries = v :: rest)
    (hnextLt : pc + d.size < 2780) :
    let res := regs.get rs1 + v
    let sh' := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    let c' := { writeScratchReg c rd res with pc := BitVec.ofNat 32 (pc + d.size) }
    XyzzExec c sh [clk] c' sh' [.fifoPop fid v] [BitVec.ofNat 32 pc] ∧
      XyzzRel c' sh' (regs.set rd res) st (pc + d.size) := by
  have hsz := xyzzKgTextImg_size
  have hszEv := (bioDecode_spec hdec).2.2.1
  have hpcLt := hrel.2.2.2.2.1; have hpcEv := hrel.2.2.2.2.2.1
  have hnextEv : (pc + d.size) % 2 = 0 := by rcases hszEv with h2 | h4 <;> omega
  have hdecSh : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hrel.2.2.2.1]; exact bioDecode_at_of_imem hrel.1 (by omega) hpcEv hdec
  have hpcNext : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (pc + d.size) := by
    rw [hrel.2.2.2.1]; rcases hszEv with h | h <;> (rw [h]; wnf_omega)
  have hreadable : (sh.fifos.get fid).readable = true := by simp [BioFifo.readable, hent]
  have hvPop : (sh.fifos.get fid).pop.1 = v := by
    cases hf : sh.fifos.get fid with
    | mk es lr => simp only [hf] at hent; simp [BioFifo.pop, hent]
  have hStepAny : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore 0 c { sh with gpio := g } e =
        ({ writeScratchReg c rd (regs.get rs1 + v) with pc := BitVec.ofNat 32 (pc + d.size) },
         { { sh with gpio := g } with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 },
         .stepped) := fun g e => by
    let shG := { sh with gpio := g }
    have hrelG : XyzzRel c shG regs st pc := hrel
    have hdecG : bioDecode (bioFetchHalf 0 shG (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 shG (c.pc &&& ~~~1#32)) = some d := hdecSh
    rw [stepCore_eq_clean_of_wellFormed 0 c shG e hrel.2.1 hrel.2.2.1 hdecG hwf, hop]
    have hrs1P : fifoMaskOfReg rs1 = 0#4 ∧ (some rs1 == some .x30) = false := by
      cases rs1 <;> first | exact ⟨rfl, rfl⟩ | exact absurd hrs1Sc (by decide)
    have hrdProps : (rd == .x0) = false ∧ (∀ s' e', checkWriteBlock s' e' rd = none) := by
      cases rd <;> first
        | exact absurd rfl hrd0
        | exact ⟨rfl, fun _ _ => rfl⟩
        | exact absurd hrdSc (by decide)
    have hev1 : (archEvalRegs 0 c shG e (.ADD rd rs1 (fifoReg fid))).get rs1 = regs.get rs1 :=
      evalRegs_get_scratch hrelG e (.ADD rd rs1 (fifoReg fid)) hrs1Sc (Or.inl rfl)
    have hvPeek : (sh.fifos.get fid).peek = v := by
      cases hf : sh.fifos.get fid with
      | mk es lr => simp only [hf] at hent; simp [BioFifo.peek, hent]
    have hev2 : (archEvalRegs 0 c shG e (.ADD rd rs1 (fifoReg fid))).get (fifoReg fid) = v := by
      unfold archEvalRegs; dsimp only [opSrcRegs]
      rcases fid with ⟨n, hn⟩; have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl
      · simp only [fifoReg, Reg.toNat, ge_iff_le, show 16 ≤ 16 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]; exact hvPeek
      · simp only [fifoReg, Reg.toNat, ge_iff_le, show 16 ≤ 17 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]; exact hvPeek
      · simp only [fifoReg, Reg.toNat, ge_iff_le, show 16 ≤ 18 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]; exact hvPeek
      · simp only [fifoReg, Reg.toNat, ge_iff_le, show 16 ≤ 19 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]; exact hvPeek
    unfold stepCoreCleanOp
    have hfm : archFifoRdMask (.ADD rd rs1 (fifoReg fid)) = fifoMaskOfReg (fifoReg fid) := by
      unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hrs1P.1, BitVec.zero_or]
    have hrb : checkArchReadBlock c shG (.ADD rd rs1 (fifoReg fid)) = none := by
      unfold checkArchReadBlock; rw [hfm]
      have hevF : archEventRd (.ADD rd rs1 (fifoReg fid)) = false := by
        unfold archEventRd; simp only [opSrcRegs, hrs1P.2, Bool.false_or]
        rcases fid with ⟨n, hn⟩; have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases h4 with rfl | rfl | rfl | rfl <;> rfl
      rw [hevF]
      have hne0 : firstEmptyFifo shG (fifoMaskOfReg (fifoReg fid)) = none := by
        rcases fid with ⟨n, hn⟩
        have hr' : (shG.fifos.get ⟨n, hn⟩).readable = true := hreadable
        have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases h4 with rfl | rfl | rfl | rfl <;>
          (simp only [fifoReg, fifoMaskOfReg, firstEmptyFifo, shG, Vec4.get] at hr' ⊢
           simp [hr'])
      rw [hne0]; rfl
    have hpop : popMaskedFifos shG (fifoMaskOfReg (fifoReg fid)) =
        { shG with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } := by
      rcases fid with ⟨n, hn⟩; have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;>
        (simp only [fifoReg, fifoMaskOfReg, popMaskedFifos, shG]; cases sh; simp [Vec4.set])
    have hrdEq : opArchRd (.ADD rd rs1 (fifoReg fid)) = some rd := by
      unfold opArchRd bioDestReg; dsimp only; rw [hrdProps.1]; rfl
    rw [hrb, hfm, hpop, hrdEq]
    dsimp only
    rw [execBioDatapathOp_add_val _ _ (c.pc &&& ~~~1#32) rd rs1 (fifoReg fid) d.size hrd0,
      hev1, hev2, hpcNext]
    dsimp only
    rw [hrdProps.2, applyDeviceWrite_scratch _ _ rd _ hrd0 hrdSc]
  have hstep : ∀ e, stepCore 0 c sh e =
      ({ writeScratchReg c rd (regs.get rs1 + v) with pc := BitVec.ofNat 32 (pc + d.size) },
       { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped) := fun e => by
    simpa using hStepAny sh.gpio e
  have hgpio : BioCoreGpioIrrel 0 c sh := fun e g => by dsimp only; rw [hstep e, hStepAny g e]
  have hio : CoreIoExec 0 c sh [clk]
      { writeScratchReg c rd (regs.get rs1 + v) with pc := BitVec.ofNat 32 (pc + d.size) }
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
      [.fifoPop fid v] [c.pc] :=
    CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hrel.2.1
      (noQuantumAccess_of_stepCore_nonQuantum 0 c sh clk
        (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
      hgpio (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
  have hpcNat : c.pc.toNat = pc := by rw [hrel.2.2.2.1]; simp; omega
  have hpre := stepPrecondStream_of_nonStore_nonBranch hrel.1 hrel.2.1 hrel.2.2.1
    (hpcNat ▸ hpcLt) (hpcNat ▸ hpcEv) (hpcNat ▸ hv) hdecSh hwf
    (fun k _ _ _ h => by rw [hop] at h; cases k <;> cases h)
    (fun k _ _ _ h => by rw [hop] at h; cases k <;> cases h)
  refine ⟨?_, ?_⟩
  · rw [← hrel.2.2.2.1]; exact XyzzExec.single hio hrel.1 hrel.1 hpre
  · exact xyzzRel_update_scratch hrel hnextLt hnextEv rd (regs.get rs1 + v) hrdSc

/-- 1-step BIO IO rule for uncompressed `mv rd, x(16+fid)` (`ADDI rd (fifoReg fid) 0`, `rd < 16`).
-/
theorem xyzz_step_addi_fifoPop
    {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc : Nat}
    {d : DecodedBioInstr} {fid : FifoId} {rd : Reg}
    {v : BitVec 32} {rest : List (BitVec 32)} (clk : BitVec 30)
    (hrel : XyzzRel c sh regs st pc)
    (hv : isValidHalf (pc / 2) = true)
    (hdec : bioDecode (readU16LE xyzzKgTextImg pc)
      (if pc + 4 ≤ xyzzKgTextImg.size then readU32LE xyzzKgTextImg pc
       else 0#16 ++ readU16LE xyzzKgTextImg pc) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI rd (fifoReg fid) (.int64 0))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hent : (sh.fifos.get fid).entries = v :: rest)
    (hnextLt : pc + d.size < 2780) :
    let sh' := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    let c' := { c with pc := BitVec.ofNat 32 (pc + d.size), regs := c.regs.set rd v }
    XyzzExec c sh [clk] c' sh' [.fifoPop fid v] [BitVec.ofNat 32 pc] ∧
      XyzzRel c' sh' (regs.set rd v) st (pc + d.size) := by
  have hsz := xyzzKgTextImg_size
  have hszEv := (bioDecode_spec hdec).2.2.1
  have hpcLt := hrel.2.2.2.2.1; have hpcEv := hrel.2.2.2.2.2.1
  have hnextEv : (pc + d.size) % 2 = 0 := by rcases hszEv with h2 | h4 <;> omega
  have hdecSh : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hrel.2.2.2.1]; exact bioDecode_at_of_imem hrel.1 (by omega) hpcEv hdec
  have hpcNext : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (pc + d.size) := by
    rw [hrel.2.2.2.1]; rcases hszEv with h | h <;> (rw [h]; wnf_omega)
  have hio0 := coreIoExec_fifoPop clk hrel.2.1 hrel.2.2.1 hdecSh hwf hop hrd0 hrd16 hent
  rw [hpcNext] at hio0
  have hpcNat : c.pc.toNat = pc := by rw [hrel.2.2.2.1]; simp; omega
  have hpre := stepPrecondStream_of_nonStore_nonBranch hrel.1 hrel.2.1 hrel.2.2.1
    (hpcNat ▸ hpcLt) (hpcNat ▸ hpcEv) (hpcNat ▸ hv) hdecSh hwf
    (fun k _ _ _ h => by rw [hop] at h; cases k <;> cases h)
    (fun k _ _ _ h => by rw [hop] at h; cases k <;> cases h)
  have hwr : { writeScratchReg c rd v with pc := BitVec.ofNat 32 (pc + d.size) } =
      { c with pc := BitVec.ofNat 32 (pc + d.size), regs := c.regs.set rd v } := by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  refine ⟨?_, ?_⟩
  · rw [← hrel.2.2.2.1]; exact XyzzExec.single hio0 hrel.1 hrel.1 hpre
  · rw [← hwr]
    exact xyzzRel_update_scratch hrel hnextLt hnextEv rd v (isRv32eScratchReg_of_lt16 hrd16)

/-- 1-step BIO IO rule: `c.mv rd, x31` (`ADD rd .x0 .x31`, `rd ∈ x1..x15`). -/
theorem xyzz_step_clkRead
    {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc : Nat}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hrel : XyzzRel c sh regs st pc)
    (hv : isValidHalf (pc / 2) = true)
    (hdec : bioDecode (readU16LE xyzzKgTextImg pc)
      (if pc + 4 ≤ xyzzKgTextImg.size then readU32LE xyzzKgTextImg pc
       else 0#16 ++ readU16LE xyzzKgTextImg pc) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x31)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hnextLt : pc + d.size < 2780) :
    let v := (0#2 : BitVec 2) ++ clk
    let c' := { c with pc := BitVec.ofNat 32 (pc + d.size), regs := c.regs.set rd v }
    XyzzExec c sh [clk] c' sh [.clkRead v] [BitVec.ofNat 32 pc] ∧
      XyzzRel c' sh (regs.set rd v) st (pc + d.size) := by
  have hsz := xyzzKgTextImg_size
  have hszEv := (bioDecode_spec hdec).2.2.1
  have hpcLt := hrel.2.2.2.2.1; have hpcEv := hrel.2.2.2.2.2.1
  have hnextEv : (pc + d.size) % 2 = 0 := by rcases hszEv with h2 | h4 <;> omega
  have hdecSh : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hrel.2.2.2.1]; exact bioDecode_at_of_imem hrel.1 (by omega) hpcEv hdec
  have hpcNext : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (pc + d.size) := by
    rw [hrel.2.2.2.1]; rcases hszEv with h | h <;> (rw [h]; wnf_omega)
  have hStepAny : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore 0 c { sh with gpio := g } e =
        ({ c with pc := BitVec.ofNat 32 (pc + d.size),
                  regs := c.regs.set rd ((0#2 : BitVec 2) ++ e.clkCount) },
         { sh with gpio := g }, .stepped) := fun g e => by
    let shG := { sh with gpio := g }
    have hdecG : bioDecode (bioFetchHalf 0 shG (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 shG (c.pc &&& ~~~1#32)) = some d := hdecSh
    rw [stepCore_eq_clean_of_wellFormed 0 c shG e hrel.2.1 hrel.2.2.1 hdecG hwf, hop]
    have hrdProps : (rd == .x0) = false ∧ (∀ s' e', checkWriteBlock s' e' rd = none) ∧
        (∀ c' s' w, applyDeviceWrite c' s' rd w = ({ c' with regs := c'.regs.set rd w }, s')) := by
      cases rd <;> first
        | exact absurd rfl hrd0
        | exact ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
        | exact absurd hrd16 (by decide)
    have hrdEq : opArchRd (.ADD rd .x0 .x31) = some rd := by
      unfold opArchRd bioDestReg; dsimp only; rw [hrdProps.1]; rfl
    have hev0 : (archEvalRegs 0 c shG e (.ADD rd .x0 .x31)).get .x0 = 0#32 := by
      unfold archEvalRegs; dsimp only [opSrcRegs]
      rw [ite_eq_left (by decide : Reg.x31.toNat ≥ 16), RegFile.get_set_of_ne _ (by decide),
        ite_eq_right (by decide : ¬ Reg.x0.toNat ≥ 16), BioRegs.toRegFile_get_lt16 _ (by decide),
        hrel.2.2.2.2.2.2.1 .x0 (by decide)]; rfl
    have hev31 : (archEvalRegs 0 c shG e (.ADD rd .x0 .x31)).get .x31 =
        (0#2 : BitVec 2) ++ e.clkCount := by
      unfold archEvalRegs; dsimp only [opSrcRegs]
      rw [ite_eq_left (by decide : Reg.x31.toNat ≥ 16), RegFile.get_set_same _ (by decide)]
      rfl
    have hrb : checkArchReadBlock c shG (.ADD rd .x0 .x31) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs, fifoMaskOfReg, firstEmptyFifo]; rfl
    have hfm : archFifoRdMask (.ADD rd .x0 .x31) = 0#4 := rfl
    have hpop0 : popMaskedFifos shG 0#4 = shG := rfl
    unfold stepCoreCleanOp
    rw [hrb, hfm, hrdEq, hpop0]
    dsimp only
    rw [execBioDatapathOp_add_val shG _ (c.pc &&& ~~~1#32) rd .x0 .x31 d.size hrd0,
      hev0, hev31, BitVec.zero_add, hpcNext]
    dsimp only; rw [hrdProps.2.1, hrdProps.2.2]
  have hstep : ∀ e, stepCore 0 c sh e =
      ({ c with pc := BitVec.ofNat 32 (pc + d.size),
                regs := c.regs.set rd ((0#2 : BitVec 2) ++ e.clkCount) },
       sh, .stepped) := fun e => by simpa using hStepAny sh.gpio e
  have hgpio : BioCoreGpioIrrel 0 c sh := fun e g => by dsimp only; rw [hstep e, hStepAny g e]
  have hio : CoreIoExec 0 c sh [clk]
      { c with pc := BitVec.ofNat 32 (pc + d.size),
               regs := c.regs.set rd ((0#2 : BitVec 2) ++ clk) }
      sh [.clkRead ((0#2 : BitVec 2) ++ clk)] [c.pc] :=
    CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hrel.2.1
      (noQuantumAccess_of_stepCore_nonQuantum 0 c sh clk
        (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
      hgpio (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
  have hpcNat : c.pc.toNat = pc := by rw [hrel.2.2.2.1]; simp; omega
  have hpre := stepPrecondStream_of_nonStore_nonBranch hrel.1 hrel.2.1 hrel.2.2.1
    (hpcNat ▸ hpcLt) (hpcNat ▸ hpcEv) (hpcNat ▸ hv) hdecSh hwf
    (fun k _ _ _ h => by rw [hop] at h; cases k <;> cases h)
    (fun k _ _ _ h => by rw [hop] at h; cases k <;> cases h)
  have hwr : { writeScratchReg c rd ((0#2 : BitVec 2) ++ clk) with
      pc := BitVec.ofNat 32 (pc + d.size) } =
      { c with pc := BitVec.ofNat 32 (pc + d.size),
               regs := c.regs.set rd ((0#2 : BitVec 2) ++ clk) } := by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  refine ⟨?_, ?_⟩
  · rw [← hrel.2.2.2.1]; exact XyzzExec.single hio hrel.1 hrel.1 hpre
  · rw [← hwr]
    exact xyzzRel_update_scratch hrel hnextLt hnextEv rd ((0#2 : BitVec 2) ++ clk)
      (isRv32eScratchReg_of_lt16 hrd16)

/-- 1-step BIO IO rule: `c.mv x19, x31` (`ADD .x19 .x0 .x31` at `0x72e`) — reads `0#2 ++ clk`
from `x31` and pushes directly to FIFO3 (`x19`) in one cycle! -/
theorem xyzz_step_clkPushFifo3
    {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc : Nat}
    {d : DecodedBioInstr} (clk : BitVec 30)
    (hrel : XyzzRel c sh regs st pc)
    (hv : isValidHalf (pc / 2) = true)
    (hdec : bioDecode (readU16LE xyzzKgTextImg pc)
      (if pc + 4 ≤ xyzzKgTextImg.size then readU32LE xyzzKgTextImg pc
       else 0#16 ++ readU16LE xyzzKgTextImg pc) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD .x19 .x0 .x31)
    (hw : (sh.fifos.get 3).writable = true)
    (hnextLt : pc + d.size < 2780) :
    let v := (0#2 : BitVec 2) ++ clk
    let sh' := { sh with fifos := sh.fifos.set 3 ((sh.fifos.get 3).push v) }
    let c' := { c with pc := BitVec.ofNat 32 (pc + d.size) }
    XyzzExec c sh [clk] c' sh' [.fifoPush 3 v] [BitVec.ofNat 32 pc] ∧
      XyzzRel c' sh' regs st (pc + d.size) := by
  have hsz := xyzzKgTextImg_size
  have hszEv := (bioDecode_spec hdec).2.2.1
  have hpcLt := hrel.2.2.2.2.1; have hpcEv := hrel.2.2.2.2.2.1
  have hnextEv : (pc + d.size) % 2 = 0 := by rcases hszEv with h2 | h4 <;> omega
  have hdecSh : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hrel.2.2.2.1]; exact bioDecode_at_of_imem hrel.1 (by omega) hpcEv hdec
  have hpcNext : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (pc + d.size) := by
    rw [hrel.2.2.2.1]; rcases hszEv with h | h <;> (rw [h]; wnf_omega)
  have hStepAny : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore 0 c { sh with gpio := g } e =
        ({ c with pc := BitVec.ofNat 32 (pc + d.size) },
         { { sh with gpio := g } with
           fifos := sh.fifos.set 3 ((sh.fifos.get 3).push ((0#2 : BitVec 2) ++ e.clkCount)) },
         .stepped) := fun g e => by
    let shG := { sh with gpio := g }
    have hdecG : bioDecode (bioFetchHalf 0 shG (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 shG (c.pc &&& ~~~1#32)) = some d := hdecSh
    rw [stepCore_eq_clean_of_wellFormed 0 c shG e hrel.2.1 hrel.2.2.1 hdecG hwf, hop]
    have hev0 : (archEvalRegs 0 c shG e (.ADD .x19 .x0 .x31)).get .x0 = 0#32 := by
      unfold archEvalRegs; dsimp only [opSrcRegs]
      rw [ite_eq_left (by decide : Reg.x31.toNat ≥ 16), RegFile.get_set_of_ne _ (by decide),
        ite_eq_right (by decide : ¬ Reg.x0.toNat ≥ 16), BioRegs.toRegFile_get_lt16 _ (by decide),
        hrel.2.2.2.2.2.2.1 .x0 (by decide)]; rfl
    have hev31 : (archEvalRegs 0 c shG e (.ADD .x19 .x0 .x31)).get .x31 =
        (0#2 : BitVec 2) ++ e.clkCount := by
      unfold archEvalRegs; dsimp only [opSrcRegs]
      rw [ite_eq_left (by decide : Reg.x31.toNat ≥ 16), RegFile.get_set_same _ (by decide)]
      rfl
    have hrb : checkArchReadBlock c shG (.ADD .x19 .x0 .x31) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      dsimp only [opSrcRegs, fifoMaskOfReg, firstEmptyFifo]; rfl
    have hfm : archFifoRdMask (.ADD .x19 .x0 .x31) = 0#4 := rfl
    have hrdEq : opArchRd (.ADD .x19 .x0 .x31) = some .x19 := rfl
    have hpop0 : popMaskedFifos shG 0#4 = shG := rfl
    unfold stepCoreCleanOp
    rw [hrb, hfm, hrdEq, hpop0]
    dsimp only
    rw [execBioDatapathOp_add_val shG _ (c.pc &&& ~~~1#32) .x19 .x0 .x31 d.size (by decide),
      hev0, hev31, BitVec.zero_add, hpcNext]
    dsimp only
    have hwb : checkWriteBlock shG e .x19 = none := by
      unfold checkWriteBlock; simp [shG, hw]
    rw [hwb]; rfl
  have hstep : ∀ e, stepCore 0 c sh e =
      ({ c with pc := BitVec.ofNat 32 (pc + d.size) },
       { sh with fifos := sh.fifos.set 3 ((sh.fifos.get 3).push ((0#2 : BitVec 2) ++ e.clkCount)) },
       .stepped) := fun e => by simpa using hStepAny sh.gpio e
  have hgpio : BioCoreGpioIrrel 0 c sh := fun e g => by dsimp only; rw [hstep e, hStepAny g e]
  have hio : CoreIoExec 0 c sh [clk] { c with pc := BitVec.ofNat 32 (pc + d.size) }
      { sh with fifos := sh.fifos.set 3 ((sh.fifos.get 3).push ((0#2 : BitVec 2) ++ clk)) }
      [.fifoPush 3 ((0#2 : BitVec 2) ++ clk)] [c.pc] :=
    CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hrel.2.1
      (noQuantumAccess_of_stepCore_nonQuantum 0 c sh clk
        (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
      hgpio (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
  have hpcNat : c.pc.toNat = pc := by rw [hrel.2.2.2.1]; simp; omega
  have hpre := stepPrecondStream_of_nonStore_nonBranch hrel.1 hrel.2.1 hrel.2.2.1
    (hpcNat ▸ hpcLt) (hpcNat ▸ hpcEv) (hpcNat ▸ hv) hdecSh hwf
    (fun k _ _ _ h => by rw [hop] at h; cases k <;> cases h)
    (fun k _ _ _ h => by rw [hop] at h; cases k <;> cases h)
  refine ⟨?_, ?_⟩
  · rw [← hrel.2.2.2.1]; exact XyzzExec.single hio hrel.1 hrel.1 hpre
  · exact ⟨hrel.1, hrel.2.1, hrel.2.2.1, rfl, hnextLt, hnextEv,
      hrel.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.2.2⟩

/-- 1-step BIO halt trap at `pc = 0x0924` (`.hword 0x0000`). -/
theorem xyzz_step_halt
    {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} (clk : BitVec 30)
    (hrel : XyzzRel c sh regs st 0x0924) :
    XyzzExec c sh [clk] { c with trapped := true } sh [.halt] [0x0924#32] := by
  have hpc : c.pc = 0x0924#32 := hrel.2.2.2.1
  have hdecNone : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = none := by
    rw [hpc]
    have hmask : (0x0924#32 : BitVec 32) &&& ~~~1#32 = 0x0924#32 := by decide
    rw [hmask]
    obtain ⟨hh, hw4⟩ := bioFetch_eq_readU_of_imem hrel.1 (pc := 0x0924#32) (by decide)
    have hlo : readU16LE xyzzKgTextImg 0x0924 = textHalfAt 1170 := by
      simpa using textHalfAt_eq_readU16 (i := 1170) (by decide)
    have hhi : readU32LE xyzzKgTextImg 0x0924 =
        (textHalfAt 1171 ++ textHalfAt 1170).cast (by decide) := by
      simpa using textWordAt_eq_readU32 (i := 1170) (by decide)
    have h16 : (bioFetchHalf 0 sh 0x0924#32) = textHalfAt 1170 := by
      rw [hh (by rw [xyzzKgTextImg_size]; decide)]; exact hlo
    have h32 : (bioFetchWord32 0 sh 0x0924#32) =
        (textHalfAt 1171 ++ textHalfAt 1170).cast (by decide) := by
      rw [hw4 (by rw [xyzzKgTextImg_size]; decide)]; exact hhi
    rw [h16, h32]
    decide +kernel
  have hio := coreIoExec_halt_trap clk hrel.2.1 hrel.2.2.1 hdecNone
  have hpre : ∀ e : BioCoreEnv, StepPrecondStream 0 c sh e := fun _ => by
    have hlat : picoLatchedWord 0 sh (c.pc &&& ~~~1#32) =
        (textHalfAt 1171 ++ textHalfAt 1170).cast (by decide) := by
      rw [hpc, show (0x0924#32 : BitVec 32) &&& ~~~1#32 = 0x0924#32 by decide]
      obtain ⟨hh, hw4⟩ := bioFetch_eq_readU_of_imem hrel.1 (pc := 0x0924#32) (by decide)
      have h16 : bioFetchHalf 0 sh 0x0924#32 = textHalfAt 1170 := by
        rw [hh (by rw [xyzzKgTextImg_size]; decide)]
        simpa using textHalfAt_eq_readU16 (i := 1170) (by decide)
      have h32 : bioFetchWord32 0 sh 0x0924#32 =
          (textHalfAt 1171 ++ textHalfAt 1170).cast (by decide) := by
        rw [hw4 (by rw [xyzzKgTextImg_size]; decide)]
        simpa using textWordAt_eq_readU32 (i := 1170) (by decide)
      unfold picoLatchedWord
      have hb1 : (0x0924#32 : BitVec 32).getLsbD 1 = false := by decide
      simp only [hb1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h32]
    unfold StepPrecondStream StepPrecond
    simp only [hrel.2.1, Bool.false_eq_true, ↓reduceIte, hrel.2.2.1, hdecNone, hlat,
      picoDecodeAll_eq_direct]
    refine ⟨?_, trivial⟩
    decide +kernel
  have hx := XyzzExec.single hio hrel.1 hrel.1 hpre
  exact ⟨by simpa [hpc] using hx.io, hx.imem_at, hx.pre_at⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
