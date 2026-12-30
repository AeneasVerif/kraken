/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.ExecKit
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# BIO FIFO / Clock / Halt Stepping & Initial Kraken State (`Ecdh1Bio.IoKit`)

1. **Unified BIO `ADD` IO single-step rules** covering all 32 BIO-extended instructions in
   `p256_ecdh_1core` (every one of which decodes to `.ADD rd rs1 rs2` with `sz ∈ {2, 4}`),
   preserving `BioKrakenRelScratch`, `EcdhDmemDom`, and `EcdhImemLoaded` in lockstep:
   - `ecdhExec_step_readClk` (`c.mv a0, x31`)
   - `ecdhExec_step_popFifo` (`c.mv rd, x(16+k)`, `rd ∈ {x1..x15, x26, x27}`)
   - `ecdhExec_step_addFifo` (`add rd, rs1, x(16+k)`, `rd, rs1 ∈ {x1..x15, x26, x27}`)
   - `ecdhExec_step_pushFifo` (`c.mv x(16+k), rs2`, `rs2 ∈ {x1..x15, x26, x27}`)
2. **`ecdhFullExec_append_halt`**: appends the final clean halt trap (`.hword 0x0000` at
   `0x0264#32`) onto any pre-halt `EcdhExec`, producing `EcdhFullExec`.
3. **`ecdhInitKrakenState`**: constructs the initial `BioKrakenRelScratch` state from
   `c₀.pc = 0#32`, `c₀.trapped = false`, `c₀.pendingWb = none`, `EcdhImemLoaded sh₀.imems`
   with `dmem =⋆ ecdhRodataAt ⋆ wordsAt 0x0d10#32 pad8 ⋆ wordsAt 0x0d30#32 stack180`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. Helper Lemmas for Scratch Register Updates & `BioFifo` -/

/-- Map FIFO index `0..3` to its architectural register `x16..x19`. -/
def fifoReg (fid : FifoId) : Reg :=
  match fid.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19

private theorem fifoReg_val (fid : FifoId) :
    (fid = ⟨0, by decide⟩ ∧ fifoReg fid = .x16) ∨
    (fid = ⟨1, by decide⟩ ∧ fifoReg fid = .x17) ∨
    (fid = ⟨2, by decide⟩ ∧ fifoReg fid = .x18) ∨
    (fid = ⟨3, by decide⟩ ∧ fifoReg fid = .x19) := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl ⟨rfl, rfl⟩
  | 1, _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | 2, _ => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | 3, _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  | _ + 4, hn => omega

private theorem readBioReg_scratch {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch 0 ecdhImg 0#32 c sh ks) (env : BioCoreEnv)
    {r : Reg} (hr : isRv32eScratchReg r = true) :
    readBioReg 0 c sh env r = ks.data.regs.get r := by
  by_cases h16 : r.toNat < 16
  · have : readBioReg 0 c sh env r = c.regs.get r := by
      cases r <;> first | rfl | exact absurd h16 (by decide)
    rw [this]; exact (hrel.regsEq r h16).symm
  · cases r with
    | x26 => exact hrel.x26Eq.symm
    | x27 => exact hrel.x27Eq.symm
    | _ => first | exact absurd (by decide) h16 | exact absurd hr (by decide)

private theorem applyDeviceWrite_scratch_rel {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} (hrel : BioKrakenRelScratch 0 ecdhImg 0#32 c sh ks)
    {rd : Reg} (hrd : isRv32eScratchReg rd = true) (v : BitVec 32) {nextPc : BitVec 32}
    (hnextEv : nextPc.getLsbD 0 = false) :
    let r := applyDeviceWrite c sh rd v
    r.2 = sh ∧
    BioKrakenRelScratch 0 ecdhImg 0#32 { r.1 with pc := nextPc } sh
      ⟨{ ks.data with regs := ks.data.regs.set rd v }, Int64.ofBitVec (nextPc.zeroExtend 64)⟩ := by
  have h1 : ∀ (c' : BioCoreState),
      c'.trapped = false → c'.pendingWb = none →
      (∀ r : Reg, r.toNat < 16 → (ks.data.regs.set rd v).get r = c'.regs.get r) →
      (ks.data.regs.set rd v).get .x26 = c'.gpioMask →
      (ks.data.regs.set rd v).get .x27 = c'.eventMask →
      BioKrakenRelScratch 0 ecdhImg 0#32 { c' with pc := nextPc } sh
        ⟨{ ks.data with regs := ks.data.regs.set rd v }, Int64.ofBitVec (nextPc.zeroExtend 64)⟩ :=
    fun c' ht hp hregs hx26 hx27 =>
      ⟨⟨ht, hp, hnextEv, rfl, hregs, hrel.memEq, hrel.memDom, hrel.codeEq, hrel.codeDisj⟩,
        hx26, hx27⟩
  by_cases h0 : rd = .x0
  · subst h0
    refine ⟨rfl, h1 c hrel.notTrapped hrel.noPending (fun r hr => ?_) ?_ ?_⟩
    · change (ks.data.regs.set .x0 v).get r = c.regs.get r
      rw [RegFile.set_x0]; exact hrel.regsEq r hr
    · rw [RegFile.set_x0]; exact hrel.x26Eq
    · rw [RegFile.set_x0]; exact hrel.x27Eq
  · by_cases h16 : rd.toNat < 16
    · have hadw : applyDeviceWrite c sh rd v = ({ c with regs := c.regs.set rd v }, sh) := by
        cases rd <;> first | exact absurd rfl h0 | rfl | exact absurd h16 (by decide)
      rw [hadw]
      refine ⟨rfl, h1 { c with regs := c.regs.set rd v } hrel.notTrapped hrel.noPending
        (fun r hr => ?_)
        (by
          have hne : rd ≠ .x26 := fun h => by rw [h] at h16; exact absurd h16 (by decide)
          rw [RegFile.get_set_of_ne _ hne]; exact hrel.x26Eq)
        (by
          have hne : rd ≠ .x27 := fun h => by rw [h] at h16; exact absurd h16 (by decide)
          rw [RegFile.get_set_of_ne _ hne]; exact hrel.x27Eq)⟩
      by_cases heq : r = rd
      · subst heq
        rw [RegFile.get_set_same _ h0, BioRegs.get_set_same _ h0 h16]
      · rw [RegFile.get_set_of_ne _ (Ne.symm heq), BioRegs.get_set_of_ne _ (Ne.symm heq)]
        exact hrel.regsEq r hr
    · cases rd with
      | x26 =>
        refine ⟨rfl, h1 { c with gpioMask := v } hrel.notTrapped hrel.noPending
          (fun r hr => ?_) (RegFile.get_set_same ks.data.regs (by decide) v)
          (by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrel.x27Eq)⟩
        have hne : r ≠ .x26 := fun h => by rw [h] at hr; exact absurd hr (by decide)
        rw [RegFile.get_set_of_ne _ hne.symm]; exact hrel.regsEq r hr
      | x27 =>
        refine ⟨rfl, h1 { c with eventMask := v } hrel.notTrapped hrel.noPending
          (fun r hr => ?_) (by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrel.x26Eq)
          (RegFile.get_set_same ks.data.regs (by decide) v)⟩
        have hne : r ≠ .x27 := fun h => by rw [h] at hr; exact absurd hr (by decide)
        rw [RegFile.get_set_of_ne _ hne.symm]; exact hrel.regsEq r hr
      | _ => first | exact absurd (by decide) h16 | exact absurd hrd (by decide)

private theorem rel_update_fifos {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch 0 ecdhImg 0#32 c sh ks) (fs : Vec4 BioFifo) :
    BioKrakenRelScratch 0 ecdhImg 0#32 c { sh with fifos := fs } ks :=
  ⟨⟨hrel.notTrapped, hrel.noPending, hrel.pcEven, hrel.pcEq, hrel.regsEq,
    hrel.memEq, hrel.memDom, hrel.codeEq, hrel.codeDisj⟩, hrel.x26Eq, hrel.x27Eq⟩

private theorem stepCore_add_bio_eval {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {rd rs1 rs2 : Reg} {sz : Nat} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd rs1 rs2) (hsz : d.size = sz) (hrd0 : rd ≠ .x0)
    (hrb : checkArchReadBlock c sh (.ADD rd rs1 rs2) = none)
    (hcw : checkWriteBlock (popMaskedFifos sh (archFifoRdMask (.ADD rd rs1 rs2))) env rd = none) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let sh1 := popMaskedFifos sh (archFifoRdMask (.ADD rd rs1 rs2))
    let v := readBioReg 0 c sh env rs1 + readBioReg 0 c sh env rs2
    let (c', sh') := applyDeviceWrite c sh1 rd v
    stepCore 0 c sh env = ({ c' with pc := nextPc }, sh', .stepped) := by
  rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hdec hwf, hop, hsz]
  unfold stepCoreCleanOp
  rw [hrb]
  dsimp only
  have hrdEq : opArchRd (.ADD rd rs1 rs2) = some rd := by
    cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hval : ∀ (r : Reg), (archEvalRegs 0 c sh env (.ADD rd rs1 rs2)).get r =
      if r = rs1 ∨ r = rs2 then readBioReg 0 c sh env r else c.regs.toRegFile.get r := by
    intro r
    unfold archEvalRegs opSrcRegs
    dsimp only
    have hltRead : ∀ (x : Reg), x.toNat < 16 → c.regs.get x = readBioReg 0 c sh env x :=
      fun x hx => by
      cases x <;> first | rfl | exact absurd hx (by decide)
    by_cases h2 : r = rs2
    · subst h2
      simp only [or_true, ↓reduceIte]
      by_cases h16 : r.toNat ≥ 16
      · have hne0 : r ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by decide)
        rw [ite_eq_left h16, RegFile.get_set_same _ hne0]
      · rw [ite_eq_right h16]
        by_cases h1 : rs1.toNat ≥ 16
        · have hne : rs1 ≠ r := fun h => by rw [h] at h1; omega
          rw [ite_eq_left h1, RegFile.get_set_of_ne _ hne,
            BioRegs.toRegFile_get_lt16 _ (by omega), hltRead _ (by omega)]
        · rw [ite_eq_right h1, BioRegs.toRegFile_get_lt16 _ (by omega), hltRead _ (by omega)]
    · by_cases h1 : r = rs1
      · subst h1
        simp only [true_or, ↓reduceIte]
        by_cases hr2 : rs2.toNat ≥ 16
        · rw [ite_eq_left hr2, RegFile.get_set_of_ne _ (Ne.symm h2)]
          by_cases h16 : r.toNat ≥ 16
          · have hne0 : r ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by decide)
            rw [ite_eq_left h16, RegFile.get_set_same _ hne0]
          · rw [ite_eq_right h16, BioRegs.toRegFile_get_lt16 _ (by omega), hltRead _ (by omega)]
        · rw [ite_eq_right hr2]
          by_cases h16 : r.toNat ≥ 16
          · have hne0 : r ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by decide)
            rw [ite_eq_left h16, RegFile.get_set_same _ hne0]
          · rw [ite_eq_right h16, BioRegs.toRegFile_get_lt16 _ (by omega), hltRead _ (by omega)]
      · simp only [h1, h2, or_self, ↓reduceIte]
        by_cases hr2 : rs2.toNat ≥ 16
        · rw [ite_eq_left hr2, RegFile.get_set_of_ne _ (Ne.symm h2)]
          by_cases hr1 : rs1.toNat ≥ 16
          · rw [ite_eq_left hr1, RegFile.get_set_of_ne _ (Ne.symm h1)]
          · rw [ite_eq_right hr1]
        · rw [ite_eq_right hr2]
          by_cases hr1 : rs1.toNat ≥ 16
          · rw [ite_eq_left hr1, RegFile.get_set_of_ne _ (Ne.symm h1)]
          · rw [ite_eq_right hr1]
  have hdp : execBioDatapathOp 0 (popMaskedFifos sh (archFifoRdMask (.ADD rd rs1 rs2)))
      (archEvalRegs 0 c sh env (.ADD rd rs1 rs2)) (c.pc &&& ~~~1#32) (.ADD rd rs1 rs2) sz
      (opArchRd (.ADD rd rs1 rs2)) =
      some (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32,
        some (readBioReg 0 c sh env rs1 + readBioReg 0 c sh env rs2),
        popMaskedFifos sh (archFifoRdMask (.ADD rd rs1 rs2))) := by
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects]
    rw [hrdEq, Option.map_some, RegFile.get_set_same _ hrd0, hval rs1, hval rs2]
    simp only [true_or, or_true, ↓reduceIte]
    have hpcW : (Int64.ofBitVec ((((c.pc &&& ~~~1#32) +
      BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
        (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32) := by
      rw [Int64.toBitVec_ofBitVec]
      generalize ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) = x; wnf_omega
    rw [hpcW]; rfl
  rw [hdp, hrdEq]
  dsimp only
  rw [hcw]

/-- Static BIO-IO instruction metadata extracted from `ecdh1_text_meta_ok`. -/
theorem ecdh_ioPc_meta {sh : BioSharedState} (him : EcdhImemLoaded sh.imems)
    {pc : BitVec 32} (hv : isValidEcdhPc pc = true) (hne264 : pc.toNat ≠ 0x0264)
    {d : DecodedBioInstr}
    (hdec : bioDecode (ecdhHalfAt pc) (ecdhWord32At pc) = some d) :
    pc.toNat % 2 = 0 ∧ pc.toNat < 3054 ∧
    bioDecode (bioFetchHalf 0 sh pc) (bioFetchWord32 0 sh pc) = some d ∧
    bioWellFormedInstr d = true ∧ bioRefinableInstr d = true ∧
    NoQuantaRdAt 0 sh (pc + BitVec.ofNat 32 d.size) ∧
    decodeMemAccessSpec (bioFetchHalf 0 sh pc) (bioFetchWord32 0 sh pc) =
      opMemAccessSpec d.instr.op ∧
    pc.toNat + d.size ≤ 3054 := by
  have hv' := hv
  unfold isValidEcdhPc at hv'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv'
  have heven : pc.toNat % 2 = 0 := hv'.1.1
  have hlt : pc.toNat < 3054 := by omega
  have hok := ecdh1_instrAt_ok hv
  unfold checkEcdhInstrAt at hok
  rw [show (pc.toNat == 0x0264) = false from beq_false_of_ne hne264] at hok
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq, hdec,
    Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hwf, href⟩, _⟩, hnq1⟩, hmemD⟩, _⟩, _⟩, _⟩ := hok
  have hszLe : d.size = 2 ∨ d.size = 4 := by have := (bioDecode_spec hdec).2.2.1; omega
  have hpcEnd : pc.toNat + d.size ≤ 3054 := by
    rcases hszLe with h2 | h4
    · omega
    · by_cases h52 : pc.toNat = 3052
      · have hpcEq : pc = 3052#32 := BitVec.eq_of_toNat_eq (by simp [h52])
        subst hpcEq
        have h16 : ((ecdhHalfAt 3052#32).extractLsb' 0 2 == 3#2) = false := by decide +kernel
        unfold bioDecode at hdec
        rw [ite_eq_right (by rw [h16]; decide)] at hdec
        cases hd16 : decode16 .RV32 (ecdhHalfAt 3052#32) with
        | none => rw [hd16] at hdec; cases hdec
        | some ins =>
          rw [hd16] at hdec; dsimp only at hdec
          split at hdec
          · cases hdec
          · cases hdec; cases h4
      · omega
  have hfetchH : bioFetchHalf 0 sh pc = ecdhHalfAt pc := bioFetchHalf_eq_ecdhHalfAt him hlt
  have hfetchW : bioFetchWord32 0 sh pc = ecdhWord32At pc := by
    by_cases hlt52 : pc.toNat + 2 < 3054
    · exact bioFetchWord32_eq_ecdhWord32At him hlt52
    · have hpcEq : pc = 3052#32 := BitVec.eq_of_toNat_eq (by simp; omega)
      subst hpcEq; exact bioFetchWord32_3052 him
  have hnq1' : NoQuantaRdAt 0 sh (pc + BitVec.ofNat 32 d.size) := by
    by_cases hlt1 : (pc + BitVec.ofNat 32 d.size).toNat + 2 < 3054
    · exact noQuantaRdAt_of_checkImg him hlt1 hnq1
    · have hval : (pc + BitVec.ofNat 32 d.size).toNat = 3052 ∨
          (pc + BitVec.ofNat 32 d.size).toNat = 3054 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlt1 ⊢; omega
      rcases hval with h52 | h54
      · have hEq : pc + BitVec.ofNat 32 d.size = 3052#32 := BitVec.eq_of_toNat_eq h52
        rw [hEq]; exact noQuantaRdAt_3052 him
      · have hEq : pc + BitVec.ofNat 32 d.size = 3054#32 := BitVec.eq_of_toNat_eq h54
        rw [hEq]; exact noQuantaRdAt_3054 him
  rw [hfetchH, hfetchW]
  exact ⟨heven, hlt, hdec, hwf, href, hnq1', hmemD, hpcEnd⟩

private theorem add_stepPrecondStream {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 rs2 : Reg}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpcEven : c.pc &&& ~~~1#32 = c.pc)
    (hdec : bioDecode (bioFetchHalf 0 sh c.pc) (bioFetchWord32 0 sh c.pc) = some d)
    (href : bioRefinableInstr d = true)
    (hnq1 : NoQuantaRdAt 0 sh (c.pc + BitVec.ofNat 32 d.size))
    (hop : d.instr.op = .ADD rd rs1 rs2) (env : BioCoreEnv) :
    StepPrecondStream 0 c sh env := by
  refine ⟨?_, ?_⟩
  · unfold StepPrecond; rw [hnt, hnp]; dsimp only; rw [hpcEven, hdec]
    refine ⟨href, hnq1, fun k _ _ _ hst => ?_⟩
    rw [hop] at hst; cases k <;> cases hst
  · rw [hnt, hnp]; dsimp only; rw [hpcEven, hdec]
    intro k _ _ _ hbr; rw [hop] at hbr; cases k <;> cases hbr

/-! ## 2. The 4 BIO IO Single-Step Rules (`readClk`, `popFifo`, `addFifo`, `pushFifo`) -/

/-- **BIO Clock Read Step (`c.mv rd, x31`):** reads `0#2 ++ clk` into `rd ∈ {x1..x15, x26, x27}`,
updating `ks.data.regs` in lockstep, preserving `BioKrakenRelScratch` & `EcdhImemLoaded`, and
emitting `EcdhExec` with `ops = []` and `obs = [mkStepObs pc]`. -/
theorem ecdhExec_step_readClk
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {rd : Reg} {d : DecodedBioInstr} (clk : BitVec 30)
    (hrel : BioKrakenRelScratch 0 ecdhImg 0#32 c sh ks)
    (him : EcdhImemLoaded sh.imems)
    (hv : isValidEcdhPc c.pc = true) (hne264 : c.pc.toNat ≠ 0x0264)
    (hdec : bioDecode (ecdhHalfAt c.pc) (ecdhWord32At c.pc) = some d)
    (hop : d.instr.op = .ADD rd .x0 .x31) (hsz : d.size = 2)
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true)
    (hcb : checkReadBlock c sh { quantum := false, clkCount := clk } d = none)
    (hrdEq : d.rd = some rd) (hmask0 : bioFifoRdMask d = 0#4)
    (hnextLt : c.pc.toNat + 4 < 3054) :
    let v : BitVec 32 := (0#2 : BitVec 2) ++ clk
    let nextPc : BitVec 32 := c.pc + 2#32
    let c' := { (applyDeviceWrite c sh rd v).1 with pc := nextPc }
    let ks' : MachineState 32 :=
      ⟨{ ks.data with regs := ks.data.regs.set rd v }, Int64.ofBitVec (nextPc.zeroExtend 64)⟩
    EcdhExec c sh [clk] c' sh [] [c.pc] [mkStepObs c.pc] ∧
    BioKrakenRelScratch 0 ecdhImg 0#32 c' sh ks' := by
  have hpcEven : c.pc &&& ~~~1#32 = c.pc := by have := hrel.pcEven; wnf_omega
  obtain ⟨heven, hlt, hdecLive, hwf, href, hnq1, hmemD, _⟩ := ecdh_ioPc_meta him hv hne264 hdec
  have hnextEv : (c.pc + 2#32).getLsbD 0 = false := by have := hrel.pcEven; wnf_bv
  have hnextAl : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = c.pc + 2#32 := by
    rw [hpcEven]; wnf_omega
  have hcw : ∀ (e : BioCoreEnv), checkWriteBlock sh e rd = none := fun e => by
    cases rd <;> first | rfl | exact absurd hrdSc (by decide)
  have hrbClk : ∀ s : BioSharedState, checkArchReadBlock c s (.ADD rd .x0 .x31) = none :=
    fun _ => by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl,
      show firstEmptyFifo _ 0#4 = none from rfl,
      show archEventRd (.ADD rd .x0 .x31) = false from rfl]
    rfl
  have hstep : ∀ e : BioCoreEnv,
      stepCore 0 c sh e =
        ({ (applyDeviceWrite c sh rd ((0#2 : BitVec 2) ++ e.clkCount)).1 with pc := c.pc + 2#32 },
          sh, .stepped) := fun e => by
    have hs := stepCore_add_bio_eval hrel.notTrapped hrel.noPending (by rwa [hpcEven]) hwf hop hsz
      hrd0 (hrbClk sh)
      (by rw [show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl,
        popMaskedFifos_zero]; exact hcw e)
    dsimp only at hs
    rw [show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl, popMaskedFifos_zero, hnextAl] at hs
    have hvEq : readBioReg 0 c sh e .x0 + readBioReg 0 c sh e .x31 = (0#2 : BitVec 2) ++
      e.clkCount := by
      simp [readBioReg]
    rw [hvEq,
      (applyDeviceWrite_scratch_rel hrel hrdSc ((0#2 : BitVec 2) ++ e.clkCount) hnextEv).1] at hs
    exact hs
  have hgpioIrrel : BioCoreGpioIrrel 0 c sh := fun e g => by
    have hs1 := hstep e
    have hdecG : bioDecode (bioFetchHalf 0 { sh with gpio := g } (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 { sh with gpio := g } (c.pc &&& ~~~1#32)) = some d := by
      rwa [hpcEven]
    have hcwG : checkWriteBlock { sh with gpio := g } e rd = none := by
      cases rd <;> first | rfl | exact absurd hrdSc (by decide)
    have hs2 := stepCore_add_bio_eval hrel.notTrapped hrel.noPending hdecG hwf hop hsz hrd0
      (hrbClk _)
      (by rw [show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl,
        popMaskedFifos_zero]; exact hcwG)
    dsimp only at hs2
    rw [show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl, popMaskedFifos_zero, hnextAl] at hs2
    have hvEq : readBioReg 0 c { sh with gpio := g } e .x0 +
        readBioReg 0 c { sh with gpio := g } e .x31 = (0#2 : BitVec 2) ++ e.clkCount := by
      simp [readBioReg]
    rw [hvEq] at hs2
    have hadwG : applyDeviceWrite c { sh with gpio := g } rd ((0#2 : BitVec 2) ++ e.clkCount) =
        ((applyDeviceWrite c sh rd ((0#2 : BitVec 2) ++ e.clkCount)).1, { sh with gpio := g }) := by
      cases rd <;> first | rfl | exact absurd hrdSc (by decide)
    rw [hadwG] at hs2; rw [hs1, hs2]
  have hPre : ∀ e : BioCoreEnv, StepPrecondStream 0 c sh e :=
    add_stepPrecondStream hrel.notTrapped hrel.noPending hpcEven hdecLive href hnq1 hop
  have hma : bioCoreMemAccess 0 c sh = none := by
    unfold bioCoreMemAccess; rw [hrel.notTrapped, hpcEven]; dsimp only
    rw [hmemD, hop]; rfl
  have hIo : CoreIoExec 0 c sh [clk]
      { (applyDeviceWrite c sh rd ((0#2 : BitVec 2) ++ clk)).1 with pc :=
        c.pc + 2#32 } sh [] [c.pc] :=
    { run_eq := by simp [nonQuantumEnvs, bioCoreSteps, hstep]
    , pcs_len := rfl
    , pcs_at := fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; rfl
    , prefix_safe := fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        refine ⟨hrel.notTrapped, ?_, hgpioIrrel⟩
        unfold NoQuantumAccess isWaitingQuantum; rw [hstep]
    , comm_eq := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    , gpio_eq := rfl
    , other_imem_eq := fun _ _ => rfl }
  have hExact : ExactCycleStepPrecond 0 c sh { quantum := false, clkCount := clk } := by
    refine ⟨(hPre _).1, ?_, d, by rwa [hpcEven], hcb, fun r hr => ?_, fun k _ _ _ hbr => ?_⟩
    · change NoQuantaRdAt 0 sh (stepCore 0 c sh { quantum := false, clkCount := clk }).1.pc
      rw [hstep]; simpa [hsz] using hnq1
    · rw [hrdEq] at hr; cases hr; rw [hmask0, popMaskedFifos_zero]; exact hcw _
    · rw [hop] at hbr; cases k <;> cases hbr
  have hImg : ImgMatchesStep 0 p256_ecdh_1core sh c.pc (c.pc + 2#32) :=
    imgMatchesStep_of_imem him hnextLt (by
      rw [BitVec.toNat_add, show (2#32 : BitVec 32).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega)
  exact ⟨EcdhExec.single hIo him him hPre hpcEven hma (by rw [hstep]) hExact hImg,
    (applyDeviceWrite_scratch_rel hrel hrdSc ((0#2 : BitVec 2) ++ clk) hnextEv).2⟩

/-- **BIO FIFO Pop / Add-Pop Step (`c.mv rd, x(16+fid)` or `add rd, rs1, x(16+fid)`):**
pops head word `v` from non-empty FIFO `fid`, writes `ks.data.regs.get rs1 + v` into scratch
register `rd ∈ {x1..x15, x26, x27}`, preserves `BioKrakenRelScratch` & `EcdhImemLoaded`, and
emits `EcdhExec` with `ops = [.fifoPop fid]` and `obs = [mkStepObs pc]`. -/
theorem ecdhExec_step_addFifo
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {rd rs1 : Reg} {fid : FifoId} {sz : Nat} {d : DecodedBioInstr}
    {v : BitVec 32} {rest : List (BitVec 32)} (clk : BitVec 30)
    (hrel : BioKrakenRelScratch 0 ecdhImg 0#32 c sh ks)
    (him : EcdhImemLoaded sh.imems)
    (hv : isValidEcdhPc c.pc = true) (hne264 : c.pc.toNat ≠ 0x0264)
    (hdec : bioDecode (ecdhHalfAt c.pc) (ecdhWord32At c.pc) = some d)
    (hop : d.instr.op = .ADD rd rs1 (fifoReg fid)) (hsz : d.size = sz) (hsz24 : sz = 2 ∨ sz = 4)
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true) (hrs1Sc : isRv32eScratchReg rs1 = true)
    (hFifo : (sh.fifos.get fid).entries = v :: rest)
    (hrdEq : d.rd = some rd) (hmask : bioFifoRdMask d = (1#4 : BitVec 4) <<< fid.val)
    (hnqD : bioQuantaRd d = false) (hneD : bioEventRd d = false)
    (hnextLt : c.pc.toNat + 4 < 3054) :
    let val : BitVec 32 := ks.data.regs.get rs1 + v
    let nextPc : BitVec 32 := c.pc + BitVec.ofNat 32 sz
    let sh' : BioSharedState :=
      { sh with fifos := sh.fifos.set fid { entries := rest, lastRead := v } }
    let c' : BioCoreState := { (applyDeviceWrite c sh' rd val).1 with pc := nextPc }
    let ks' : MachineState 32 :=
      ⟨{ ks.data with regs := ks.data.regs.set rd val }, Int64.ofBitVec (nextPc.zeroExtend 64)⟩
    EcdhExec c sh [clk] c' sh' [.fifoPop fid v] [c.pc] [mkStepObs c.pc] ∧
    BioKrakenRelScratch 0 ecdhImg 0#32 c' sh' ks' := by
  have hpcEven : c.pc &&& ~~~1#32 = c.pc := by have := hrel.pcEven; wnf_omega
  obtain ⟨heven, hlt, hdecLive, hwf, href, hnq1, hmemD, _⟩ := ecdh_ioPc_meta him hv hne264 hdec
  have hnextEv : (c.pc + BitVec.ofNat 32 sz).getLsbD 0 = false := by
    have := hrel.pcEven; rcases hsz24 with rfl | rfl <;> wnf_bv
  have hnextAl : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
    c.pc + BitVec.ofNat 32 sz := by
    rw [hpcEven]; wnf_omega
  have hRdble : (sh.fifos.get fid).readable = true := by
    unfold BioFifo.readable; rw [hFifo]; rfl
  have hPeek : (sh.fifos.get fid).peek = v := by unfold BioFifo.peek; rw [hFifo]
  have hPop : (sh.fifos.get fid).pop = (v, { entries := rest, lastRead := v }) := by
    unfold BioFifo.pop; rw [hFifo]
  have hrs1NotBio : rs1 ≠ .x16 ∧ rs1 ≠ .x17 ∧ rs1 ≠ .x18 ∧ rs1 ≠ .x19 ∧ rs1 ≠ .x20 ∧
      rs1 ≠ .x21 ∧ rs1 ≠ .x30 := by
    cases rs1 <;>
      first | exact absurd hrs1Sc (by decide) | exact ⟨by decide, by decide, by decide, by decide,
        by decide, by decide, by decide⟩
  have hMaskArch : archFifoRdMask (.ADD rd rs1 (fifoReg fid)) = (1#4 : BitVec 4) <<< fid.val := by
    unfold archFifoRdMask opSrcRegs
    rcases fifoReg_val fid with ⟨rfl, hfr⟩ | ⟨rfl, hfr⟩ | ⟨rfl, hfr⟩ | ⟨rfl, hfr⟩ <;>
      (rw [hfr]; cases rs1 <;> first | rfl | exact absurd hrs1Sc (by decide))
  have hFirstEmpty : ∀ s : BioSharedState, (s.fifos.get fid).readable = true →
      firstEmptyFifo s ((1#4 : BitVec 4) <<< fid.val) = none := fun s hr => by
    rcases fifoReg_val fid with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (
      unfold firstEmptyFifo
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      change (if !((s.fifos.get _).readable) then _ else _) = none
      rw [hr]; rfl)
  have hPopMasked : ∀ s : BioSharedState, (s.fifos.get fid).entries = v :: rest →
      popMaskedFifos s ((1#4 : BitVec 4) <<< fid.val) =
        { s with fifos := s.fifos.set fid { entries := rest, lastRead := v } } := fun s hf => by
    have hp : (s.fifos.get fid).pop = (v, { entries := rest, lastRead := v }) := by
      unfold BioFifo.pop; rw [hf]
    rcases fifoReg_val fid with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (
      unfold popMaskedFifos; dsimp only
      simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      exact congrArg (s.fifos.set _) (congrArg Prod.snd hp))
  have hReadFifo : ∀ (s : BioSharedState) (e : BioCoreEnv), (s.fifos.get fid).entries = v :: rest →
      readBioReg 0 c s e (fifoReg fid) = v := fun s e hf => by
    rcases fifoReg_val fid with ⟨rfl, hfr⟩ | ⟨rfl, hfr⟩ | ⟨rfl, hfr⟩ | ⟨rfl, hfr⟩ <;>
      (rw [hfr]; unfold readBioReg BioFifo.peek; rw [hf])
  have hcw : ∀ (s : BioSharedState) (e : BioCoreEnv), checkWriteBlock s e rd = none := fun _ _ => by
    cases rd <;> first | rfl | exact absurd hrdSc (by decide)
  have hrbArch : ∀ s : BioSharedState, (s.fifos.get fid).readable = true →
      checkArchReadBlock c s (.ADD rd rs1 (fifoReg fid)) = none := fun s hr => by
    have hevF : archEventRd (.ADD rd rs1 (fifoReg fid)) = false := by
      unfold archEventRd opSrcRegs
      rcases fifoReg_val fid with ⟨rfl, hfr⟩ | ⟨rfl, hfr⟩ | ⟨rfl, hfr⟩ | ⟨rfl, hfr⟩ <;>
        (rw [hfr]; cases rs1 <;> first | rfl | exact absurd hrs1Sc (by decide))
    unfold checkArchReadBlock
    rw [hMaskArch, hFirstEmpty s hr, hevF]; rfl
  have hstep : ∀ (e : BioCoreEnv),
      stepCore 0 c sh e =
        ({ (applyDeviceWrite c
            { sh with fifos := sh.fifos.set fid { entries := rest, lastRead := v } } rd
            (ks.data.regs.get rs1 + v)).1 with pc := c.pc + BitVec.ofNat 32 sz },
          { sh with fifos := sh.fifos.set fid { entries := rest, lastRead := v } }, .stepped) :=
            fun e => by
    have hs := stepCore_add_bio_eval hrel.notTrapped hrel.noPending (by rwa [hpcEven]) hwf hop hsz
      hrd0 (hrbArch sh hRdble) (hcw _ e)
    dsimp only at hs
    rw [hMaskArch, hPopMasked sh hFifo, hnextAl, readBioReg_scratch hrel e hrs1Sc,
      hReadFifo sh e hFifo] at hs
    have hrelF := rel_update_fifos hrel (sh.fifos.set fid { entries := rest, lastRead := v })
    rw [(applyDeviceWrite_scratch_rel hrelF hrdSc (ks.data.regs.get rs1 + v) hnextEv).1] at hs
    exact hs
  have hgpioIrrel : BioCoreGpioIrrel 0 c sh := fun e g => by
    have hs1 := hstep e
    have hdecG : bioDecode (bioFetchHalf 0 { sh with gpio := g } (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 { sh with gpio := g } (c.pc &&& ~~~1#32)) = some d := by
      rwa [hpcEven]
    have hs2 := stepCore_add_bio_eval hrel.notTrapped hrel.noPending hdecG hwf hop hsz hrd0
      (hrbArch { sh with gpio := g } hRdble) (hcw _ e)
    dsimp only at hs2
    rw [hMaskArch, hPopMasked { sh with gpio := g } hFifo, hnextAl,
      show readBioReg 0 c { sh with gpio := g } e rs1 = ks.data.regs.get rs1 from by
        have hrelG : BioKrakenRelScratch 0 ecdhImg 0#32 c { sh with gpio := g } ks :=
          ⟨⟨hrel.notTrapped, hrel.noPending, hrel.pcEven, hrel.pcEq, hrel.regsEq,
            hrel.memEq, hrel.memDom, hrel.codeEq, hrel.codeDisj⟩, hrel.x26Eq, hrel.x27Eq⟩
        exact readBioReg_scratch hrelG e hrs1Sc,
      hReadFifo { sh with gpio := g } e hFifo] at hs2
    have hadwG : ∀ s : BioSharedState,
        applyDeviceWrite c { s with gpio := g } rd (ks.data.regs.get rs1 + v) =
          ((applyDeviceWrite c s rd (ks.data.regs.get rs1 + v)).1, { s with gpio := g }) :=
            fun _ => by
      cases rd <;> first | rfl | exact absurd hrdSc (by decide)
    rw [hadwG { sh with fifos := sh.fifos.set fid { entries := rest, lastRead := v } }] at hs2
    rw [hs1, hs2]
  have hPre : ∀ e : BioCoreEnv, StepPrecondStream 0 c sh e :=
    add_stepPrecondStream hrel.notTrapped hrel.noPending hpcEven hdecLive href hnq1 hop
  have hma : bioCoreMemAccess 0 c sh = none := by
    unfold bioCoreMemAccess; rw [hrel.notTrapped, hpcEven]; dsimp only
    rw [hmemD, hop]; rfl
  have hIo : CoreIoExec 0 c sh [clk]
      { (applyDeviceWrite c
          { sh with fifos := sh.fifos.set fid { entries := rest, lastRead := v } } rd
          (ks.data.regs.get rs1 + v)).1 with pc := c.pc + BitVec.ofNat 32 sz }
      { sh with fifos := sh.fifos.set fid { entries := rest, lastRead := v } }
      [.fifoPop fid v] [c.pc] :=
    { run_eq := by simp [nonQuantumEnvs, bioCoreSteps, hstep]
    , pcs_len := rfl
    , pcs_at := fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; rfl
    , prefix_safe := fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        refine ⟨hrel.notTrapped, ?_, hgpioIrrel⟩
        unfold NoQuantumAccess isWaitingQuantum; rw [hstep]
    , comm_eq := by
        unfold SharedCommStateEq applyBioIoOps
        dsimp only [List.foldl_cons, List.foldl_nil, applyBioIoOp]
        rw [hPop]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    , gpio_eq := rfl
    , other_imem_eq := fun _ _ => rfl }
  have hExact : ExactCycleStepPrecond 0 c sh { quantum := false, clkCount := clk } := by
    refine ⟨(hPre _).1, ?_, d, by rwa [hpcEven], ?_, fun r hr => ?_, fun k _ _ _ hbr => ?_⟩
    · change NoQuantaRdAt 0 sh (stepCore 0 c sh { quantum := false, clkCount := clk }).1.pc
      rw [hstep]; simpa [hsz] using hnq1
    · unfold checkReadBlock; rw [hnqD, hneD, hmask, hFirstEmpty sh hRdble]; rfl
    · rw [hrdEq] at hr; cases hr; exact hcw _ _
    · rw [hop] at hbr; cases k <;> cases hbr
  have hImg : ImgMatchesStep 0 p256_ecdh_1core sh c.pc (c.pc + BitVec.ofNat 32 sz) :=
    imgMatchesStep_of_imem him hnextLt (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
  have hrelF := rel_update_fifos hrel (sh.fifos.set fid { entries := rest, lastRead := v })
  exact ⟨EcdhExec.single hIo him him hPre hpcEven hma (by rw [hstep]) hExact hImg,
    (applyDeviceWrite_scratch_rel hrelF hrdSc (ks.data.regs.get rs1 + v) hnextEv).2⟩

/-- **BIO FIFO Push Step (`c.mv x(16+fid), rs2`):** pushes `ks.data.regs.get rs2` (`rs2 ∈ {x1..x15,
x26, x27}`) onto non-full FIFO `fid` (`entries.length < 9`), preserving `BioKrakenRelScratch` &
`EcdhImemLoaded`,
  and emitting `EcdhExec` with `ops = [.fifoPush fid v]` and `obs = [mkStepObs pc]`. -/
theorem ecdhExec_step_pushFifo
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {fid : FifoId} {rs2 : Reg} {d : DecodedBioInstr} (clk : BitVec 30)
    (hrel : BioKrakenRelScratch 0 ecdhImg 0#32 c sh ks)
    (him : EcdhImemLoaded sh.imems)
    (hv : isValidEcdhPc c.pc = true) (hne264 : c.pc.toNat ≠ 0x0264)
    (hdec : bioDecode (ecdhHalfAt c.pc) (ecdhWord32At c.pc) = some d)
    (hop : d.instr.op = .ADD (fifoReg fid) .x0 rs2) (hsz : d.size = 2)
    (hrs2Sc : isRv32eScratchReg rs2 = true)
    (hw : (sh.fifos.get fid).entries.length < bioFifoDepth)
    (hrdEq : d.rd = some (fifoReg fid)) (hmask0 : bioFifoRdMask d = 0#4)
    (hcb : checkReadBlock c sh { quantum := false, clkCount := clk } d = none)
    (hnextLt : c.pc.toNat + 4 < 3054) :
    let v : BitVec 32 := ks.data.regs.get rs2
    let nextPc : BitVec 32 := c.pc + 2#32
    let f' : BioFifo := { (sh.fifos.get fid) with entries := (sh.fifos.get fid).entries ++ [v] }
    let sh' : BioSharedState := { sh with fifos := sh.fifos.set fid f' }
    let c' : BioCoreState := { c with pc := nextPc }
    let ks' : MachineState 32 := ⟨ks.data, Int64.ofBitVec (nextPc.zeroExtend 64)⟩
    EcdhExec c sh [clk] c' sh' [.fifoPush fid v] [c.pc] [mkStepObs c.pc] ∧
    BioKrakenRelScratch 0 ecdhImg 0#32 c' sh' ks' := by
  have hpcEven : c.pc &&& ~~~1#32 = c.pc := by have := hrel.pcEven; wnf_omega
  obtain ⟨heven, hlt, hdecLive, hwf, href, hnq1, hmemD, _⟩ := ecdh_ioPc_meta him hv hne264 hdec
  have hnextEv : (c.pc + 2#32).getLsbD 0 = false := by have := hrel.pcEven; wnf_bv
  have hnextAl : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = c.pc + 2#32 := by
    rw [hpcEven]; wnf_omega
  have hWrble : (sh.fifos.get fid).writable = true := by
    unfold BioFifo.writable; exact decide_eq_true hw
  have hPush : (sh.fifos.get fid).push (ks.data.regs.get rs2) =
      { (sh.fifos.get fid) with entries := (sh.fifos.get fid).entries ++ [ks.data.regs.get rs2] } :=
        by
    unfold BioFifo.push; rw [hWrble]; rfl
  have hrd0 : fifoReg fid ≠ .x0 := by
    rcases fifoReg_val fid with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide
  have hMask0 : archFifoRdMask (.ADD (fifoReg fid) .x0 rs2) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    cases rs2 <;> first | rfl | exact absurd hrs2Sc (by decide)
  have hrbArch : ∀ s : BioSharedState, checkArchReadBlock c s (.ADD (fifoReg fid) .x0 rs2) = none :=
    fun s => by
    have hevF : archEventRd (.ADD (fifoReg fid) .x0 rs2) = false := by
      unfold archEventRd opSrcRegs
      cases rs2 <;> first | rfl | exact absurd hrs2Sc (by decide)
    unfold checkArchReadBlock
    rw [hMask0, show firstEmptyFifo s 0#4 = none from rfl, hevF]; rfl
  have hcw : ∀ (s : BioSharedState) (e : BioCoreEnv), (s.fifos.get fid).writable = true →
      checkWriteBlock s e (fifoReg fid) = none := fun s _ h => by
    rcases fifoReg_val fid with ⟨rfl, hfr⟩ | ⟨rfl, hfr⟩ | ⟨rfl, hfr⟩ | ⟨rfl, hfr⟩ <;>
      (rw [hfr]; unfold checkWriteBlock; dsimp only; rw [h]; rfl)
  have hadw : ∀ (s : BioSharedState) (v : BitVec 32),
      applyDeviceWrite c s (fifoReg fid) v =
        (c, { s with fifos := s.fifos.set fid ((s.fifos.get fid).push v) }) := fun s v => by
    rcases fifoReg_val fid with ⟨rfl, hfr⟩ | ⟨rfl, hfr⟩ | ⟨rfl, hfr⟩ | ⟨rfl, hfr⟩ <;>
      (rw [hfr]; rfl)
  let fPushed : BioFifo :=
    { (sh.fifos.get fid) with entries := (sh.fifos.get fid).entries ++ [ks.data.regs.get rs2] }
  have hstep : ∀ (e : BioCoreEnv),
      stepCore 0 c sh e =
        ({ c with pc := c.pc + 2#32 }, { sh with fifos := sh.fifos.set fid fPushed }, .stepped) :=
          fun e => by
    have hs := stepCore_add_bio_eval hrel.notTrapped hrel.noPending (by rwa [hpcEven]) hwf hop hsz
      hrd0 (hrbArch sh) (by rw [hMask0, popMaskedFifos_zero]; exact hcw sh e hWrble)
    dsimp only at hs
    rw [hMask0, popMaskedFifos_zero, hnextAl, readBioReg_scratch hrel e hrs2Sc,
      show readBioReg 0 c sh e .x0 = 0#32 from rfl, BitVec.zero_add, hadw, hPush] at hs
    exact hs
  have hgpioIrrel : BioCoreGpioIrrel 0 c sh := fun e g => by
    have hs1 := hstep e
    have hdecG : bioDecode (bioFetchHalf 0 { sh with gpio := g } (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 { sh with gpio := g } (c.pc &&& ~~~1#32)) = some d := by
      rwa [hpcEven]
    have hs2 := stepCore_add_bio_eval hrel.notTrapped hrel.noPending hdecG hwf hop hsz hrd0
      (hrbArch _) (by rw [hMask0, popMaskedFifos_zero]; exact hcw _ e hWrble)
    dsimp only at hs2
    have hrelG : BioKrakenRelScratch 0 ecdhImg 0#32 c { sh with gpio := g } ks :=
      ⟨⟨hrel.notTrapped, hrel.noPending, hrel.pcEven, hrel.pcEq, hrel.regsEq,
        hrel.memEq, hrel.memDom, hrel.codeEq, hrel.codeDisj⟩, hrel.x26Eq, hrel.x27Eq⟩
    rw [hMask0, popMaskedFifos_zero, hnextAl, readBioReg_scratch hrelG e hrs2Sc,
      show readBioReg 0 c { sh with gpio := g } e .x0 = 0#32 from rfl, BitVec.zero_add,
      hadw, hPush] at hs2
    rw [hs1]; exact hs2
  have hPre : ∀ e : BioCoreEnv, StepPrecondStream 0 c sh e :=
    add_stepPrecondStream hrel.notTrapped hrel.noPending hpcEven hdecLive href hnq1 hop
  have hma : bioCoreMemAccess 0 c sh = none := by
    unfold bioCoreMemAccess; rw [hrel.notTrapped, hpcEven]; dsimp only
    rw [hmemD, hop]; rfl
  have hIo : CoreIoExec 0 c sh [clk] { c with pc := c.pc + 2#32 }
      { sh with fifos := sh.fifos.set fid fPushed }
      [.fifoPush fid (ks.data.regs.get rs2)] [c.pc] :=
    { run_eq := by simp [nonQuantumEnvs, bioCoreSteps, hstep]
    , pcs_len := rfl
    , pcs_at := fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; rfl
    , prefix_safe := fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        refine ⟨hrel.notTrapped, ?_, hgpioIrrel⟩
        unfold NoQuantumAccess isWaitingQuantum; rw [hstep]
    , comm_eq := by
        unfold SharedCommStateEq applyBioIoOps
        dsimp only [List.foldl_cons, List.foldl_nil, applyBioIoOp]
        rw [hPush]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    , gpio_eq := rfl
    , other_imem_eq := fun _ _ => rfl }
  have hExact : ExactCycleStepPrecond 0 c sh { quantum := false, clkCount := clk } := by
    refine ⟨(hPre _).1, ?_, d, by rwa [hpcEven], hcb, fun r hr => ?_, fun k _ _ _ hbr => ?_⟩
    · change NoQuantaRdAt 0 sh (stepCore 0 c sh { quantum := false, clkCount := clk }).1.pc
      rw [hstep]; simpa [hsz] using hnq1
    · rw [hrdEq] at hr; cases hr; rw [hmask0, popMaskedFifos_zero]; exact hcw sh _ hWrble
    · rw [hop] at hbr; cases k <;> cases hbr
  have hImg : ImgMatchesStep 0 p256_ecdh_1core sh c.pc (c.pc + 2#32) :=
    imgMatchesStep_of_imem him hnextLt (by
      rw [BitVec.toNat_add, show (2#32 : BitVec 32).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega)
  exact ⟨EcdhExec.single hIo him him hPre hpcEven hma (by rw [hstep]) hExact hImg,
    ⟨⟨hrel.notTrapped, hrel.noPending, hnextEv, rfl, hrel.regsEq,
      hrel.memEq, hrel.memDom, hrel.codeEq, hrel.codeDisj⟩, hrel.x26Eq, hrel.x27Eq⟩⟩

/-! ## 3. Clean Halt Trap Appender (`ecdhFullExec_append_halt` at `0x0264#32`) -/

/-- Append the final `.hword 0x0000` clean halt trap at `pc = 0x0264#32` onto a pre-halt
`EcdhExec`, producing `EcdhFullExec` ending in `trapped = true, pc = 0x0264#32`. -/
theorem ecdhFullExec_append_halt
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {clks : List (BitVec 30)} (clkHalt : BitVec 30)
    {ops : List BioIoOp} {pcs : List (BitVec 32)} {obs : List BioObsStep}
    (hpre : EcdhExec c₀ sh₀ clks c₁ sh₁ ops pcs obs)
    (hnt : c₁.trapped = false) (hnp : c₁.pendingWb = none) (hpc : c₁.pc = 0x0264#32)
    (him₁ : EcdhImemLoaded sh₁.imems) :
    EcdhFullExec c₀ sh₀ (clks ++ [clkHalt]) { c₁ with trapped := true } sh₁ ops
      (pcs ++ [0x0264#32])
      (obs ++ [{ pc := 0x0264#32, memAccess := none, status := some .trapped }]) := by
  have hlo0 : bioFetchHalf 0 sh₁ 0x0264#32 = 0#16 := by
    rw [bioFetchHalf_eq_ecdhHalfAt him₁ (by decide)]; decide +kernel
  have hw0 : bioFetchWord32 0 sh₁ 0x0264#32 = ecdhWord32At 0x0264#32 :=
    bioFetchWord32_eq_ecdhWord32At him₁ (by decide)
  have hdecNone : bioDecode (bioFetchHalf 0 sh₁ (0x0264#32 &&& ~~~1#32))
      (bioFetchWord32 0 sh₁ (0x0264#32 &&& ~~~1#32)) = none := by
    rw [show (0x0264#32 &&& ~~~1#32 : BitVec 32) = 0x0264#32 by decide, hlo0, hw0]; decide +kernel
  have hstep : ∀ e : BioCoreEnv, stepCore 0 c₁ sh₁ e = ({ c₁ with trapped :=
    true }, sh₁, .trapped) :=
    fun e =>
      by unfold stepCore; rw [hnt, hnp, hpc]; simp only [Bool.false_eq_true, ↓reduceIte, hdecNone]
  have hPreHalt : ∀ e : BioCoreEnv, StepPrecondStream 0 c₁ sh₁ e := fun e => by
    refine ⟨?_, ?_⟩
    · unfold StepPrecond; rw [hnt, hnp, hpc]; simp only [Bool.false_eq_true, ↓reduceIte, hdecNone]
      unfold picoLatchedWord
      dsimp only
      rw [show (0x0264#32 &&& ~~~1#32 : BitVec 32) = 0x0264#32 by decide, hlo0, hw0,
        picoDecodeAll_eq_direct]
      decide +kernel
    · rw [hnt, hnp, hpc]; simp only [Bool.false_eq_true, ↓reduceIte, hdecNone]
  have hma : bioCoreMemAccess 0 c₁ sh₁ = none := by
    unfold bioCoreMemAccess; rw [hnt, hpc]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (0x0264#32 &&& ~~~1#32 : BitVec 32) = 0x0264#32 by decide, hlo0, hw0]
    exact (by decide +kernel : decodeMemAccessSpec 0#16 (ecdhWord32At 0x0264#32) = none) ▸ rfl
  have hIoHalt : CoreIoExec 0 c₁ sh₁ [clkHalt] { c₁ with trapped := true } sh₁ [] [0x0264#32] :=
    { run_eq := by simp [nonQuantumEnvs, bioCoreSteps, hstep]
    , pcs_len := rfl
    , pcs_at := fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; exact hpc
    , prefix_safe := fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        refine ⟨hnt, ?_, fun e g => ?_⟩
        · unfold NoQuantumAccess isWaitingQuantum; rw [hstep]
        · dsimp only
          have hdecG : bioDecode (bioFetchHalf 0 { sh₁ with gpio := g } (0x0264#32 &&& ~~~1#32))
              (bioFetchWord32 0 { sh₁ with gpio := g } (0x0264#32 &&& ~~~1#32)) = none := hdecNone
          rw [hstep e]
          unfold stepCore; rw [hnt, hnp, hpc]; simp only [Bool.false_eq_true, ↓reduceIte, hdecG]
    , comm_eq := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    , gpio_eq := rfl
    , other_imem_eq := fun _ _ => rfl }
  have hIoAll := hpre.io.trans hIoHalt
  rw [List.append_nil] at hIoAll
  refine ⟨hIoAll, ?_, ?_, ?_⟩
  · have hE : nonQuantumEnvs (clks ++ [clkHalt]) =
        nonQuantumEnvs clks ++ [{ quantum := false, clkCount := clkHalt }] := by
      simp [nonQuantumEnvs]
    rw [hE]
    have hA := bioCoreObsTrace_append_steps 0 c₀ sh₀ (nonQuantumEnvs clks)
      [{ quantum := false, clkCount := clkHalt }]
    rw [hpre.io.run_eq] at hA
    rw [hA, hpre.obs_eq]
    simp only [bioCoreObsTrace, hstep, hpc, hma]
  · intro k hk
    by_cases hle : k ≤ clks.length
    · rw [List.take_append_of_le_length hle]; exact hpre.imem_at k hle
    · have hkEq : k = clks.length + 1 := by simp at hk; omega
      subst hkEq
      rw [show (clks ++ [clkHalt]).take (clks.length + 1) = clks ++ [clkHalt] from
        List.take_of_length_le (by simp), hIoAll.run_eq]
      exact him₁
  · intro k hk env
    by_cases hlt : k < clks.length
    · rw [List.take_append_of_le_length (by omega)]; exact hpre.pre_at k hlt env
    · have hkEq : k = clks.length := by simp at hk; omega
      subst hkEq
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hpre.io.run_eq]
      exact hPreHalt env

/-! ## 4. Initial Kraken State Construction (`ecdhInitKrakenState`) -/

private theorem u32_toBytes_eq (w : BitVec 32) :
    (UInt32.ofBitVec w).toBytes = u32ToLEBytes w := by
  have hbyte : ∀ (x : Int) (k : Nat),
      x % 256 = (((w.toNat / 2 ^ k) % 256 : Nat) : Int) →
      (x.take 8).toNat.toUInt8 = UInt8.ofBitVec (w.extractLsb' k 8) := fun x k hx => by
    have htake : x.take 8 = x % 256 := rfl
    rw [htake, hx, Int.toNat_natCast]
    apply UInt8.toBitVec_inj.mp
    rw [UInt8.toBitVec_ofBitVec]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 8 ((w.toNat / 2 ^ k) % 256)).toNat = (w.extractLsb' k 8).toNat
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hw := w.isLt
  have hmod : w.toInt = (w.toNat : Int) ∨ w.toInt = (w.toNat : Int) - 2 ^ 32 := by
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
    split <;> omega
  simp only [UInt32.toBytes, u32ToLEBytes, Int.toBytes]
  rw [hbyte _ 0 (by rcases hmod with h | h <;> omega),
    hbyte _ 8 (by rcases hmod with h | h <;> omega),
    hbyte _ 16 (by rcases hmod with h | h <;> omega),
    hbyte _ 24 (by rcases hmod with h | h <;> omega)]

private theorem wordsAt_eq_bytesAt (base : BitVec 32) (ws : List (BitVec 32))
    (hfit : 4 * ws.length ≤ 2 ^ 32) :
    wordsAt base ws = Eq ((words32ToBytes ws).At base) := by
  induction ws generalizing base with
  | nil =>
    funext m
    have h0 : ([] : List UInt8).At base = ∅ := by
      apply Std.ExtHashMap.ext_getElem?; intro k
      rw [Std.ExtHashMap.getElem?_empty,
        Std.ExtHashMap.getElem?_eq_none (by simp [_root_.mem_At_iff])]
    rw [wordsAt, words32ToBytes, h0]
  | cons w rest ih =>
    have hfit' : 4 * rest.length ≤ 2 ^ 32 := by simp at hfit; omega
    rw [wordsAt, ih (base + 4#32) hfit', words32ToBytes]
    have h1 : (UInt32.ofBitVec w).At base = (u32ToLEBytes w).At base := by
      rw [UInt32.At, u32_toBytes_eq]
    rw [h1]
    have hsep := Mem.At_append_sep (u32ToLEBytes w) (words32ToBytes rest) base
      (by rw [words32ToBytes_length]; simp [u32ToLEBytes] at *; omega)
    simpa [u32ToLEBytes] using hsep.symm

private theorem pack_extract_byte (lo hi : BitVec 16) (m : Nat) (hm : m < 4) :
    (match m with
      | 0 => (hi ++ lo).extractLsb' 0 8
      | 1 => (hi ++ lo).extractLsb' 8 8
      | 2 => (hi ++ lo).extractLsb' 16 8
      | _ => (hi ++ lo).extractLsb' 24 8) =
    (match m with
      | 0 => lo.extractLsb' 0 8
      | 1 => lo.extractLsb' 8 8
      | 2 => hi.extractLsb' 0 8
      | _ => hi.extractLsb' 8 8) := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> wnf_bv

private theorem bioCodeMatchesImage_ecdh_aux {img : ByteArray} {sh₀ : BioSharedState}
    (him : EcdhImemLoaded sh₀.imems)
    (hszImg : img.size = 3054)
    (hu16Img : ∀ k, k < 1527 → readU16LE img (2 * k) = p256_ecdh_1core.textHalfwords.getD k 0#16) :
    bioCodeMatchesImage 0 sh₀ img 0#32 := by
  refine ⟨by rw [hszImg]; decide, fun off hoff => ?_, fun off hoff => ?_⟩
  · rw [hszImg] at hoff
    unfold isFlatBioAddr
    exact Or.inl (by rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  · rw [hszImg] at hoff
    have hidx : off / 2 < 1527 := by omega
    have hW := imem_readWord_eq_hws him (a := 0#32 + BitVec.ofNat 32 off)
      (by rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have hu16 := hu16Img (off / 2) hidx
    unfold bioReadByte
    rw [hW]
    have hOff : (0#32 + BitVec.ofNat 32 off).toNat = off := by
      rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hByte : byteAt img off =
        if off % 2 =
          0 then UInt8.ofBitVec ((p256_ecdh_1core.textHalfwords.getD
            (off / 2) 0#16).extractLsb' 0 8)
        else UInt8.ofBitVec ((p256_ecdh_1core.textHalfwords.getD (off / 2) 0#16).extractLsb' 8 8) :=
          by
      have hlo : (readU16LE img (2 * (off / 2))).extractLsb' 0 8 =
        (byteAt img (2 * (off / 2))).toBitVec := by
        unfold readU16LE
        generalize byteAt img (2 * (off / 2) + 1) = b1
        generalize byteAt img (2 * (off / 2)) = b0; wnf_bv
      have hhi : (readU16LE img (2 * (off / 2))).extractLsb' 8 8 =
        (byteAt img (2 * (off / 2) + 1)).toBitVec := by
        unfold readU16LE
        generalize byteAt img (2 * (off / 2) + 1) = b1
        generalize byteAt img (2 * (off / 2)) = b0; wnf_bv
      by_cases he : off % 2 = 0
      · rw [ite_eq_left he]
        apply UInt8.toBitVec_inj.mp
        rw [UInt8.toBitVec_ofBitVec, ← hu16]
        have hoffEq : off = 2 * (off / 2) := by omega
        conv => lhs; rw [hoffEq]
        exact hlo.symm
      · rw [ite_eq_right he]
        apply UInt8.toBitVec_inj.mp
        rw [UInt8.toBitVec_ofBitVec, ← hu16]
        have hoffEq : off = 2 * (off / 2) + 1 := by omega
        conv => lhs; rw [hoffEq]
        exact hhi.symm
    rw [hByte, hOff]
    have hmod4 : ((0#32 + BitVec.ofNat 32 off).extractLsb' 0 2).toNat = off % 4 := by
      simp only [BitVec.zero_add, BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat]
      omega
    rw [hmod4]
    dsimp only
    rcases (by omega : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3) with
      hm | hm | hm | hm
    · rw [hm, ite_eq_left (by omega : off % 2 = 0),
        show 2 * (off / 4) = off / 2 by omega, UInt8.toBitVec_ofBitVec]
      exact pack_extract_byte _ _ 0 (by decide)
    · rw [hm, ite_eq_right (by omega : ¬ off % 2 = 0),
        show 2 * (off / 4) = off / 2 by omega, UInt8.toBitVec_ofBitVec]
      exact pack_extract_byte _ _ 1 (by decide)
    · rw [hm, ite_eq_left (by omega : off % 2 = 0),
        show 2 * (off / 4) + 1 = off / 2 by omega, UInt8.toBitVec_ofBitVec]
      exact pack_extract_byte _ _ 2 (by decide)
    · rw [hm, ite_eq_right (by omega : ¬ off % 2 = 0),
        show 2 * (off / 4) + 1 = off / 2 by omega, UInt8.toBitVec_ofBitVec]
      exact pack_extract_byte _ _ 3 (by decide)

/-- Construct the initial Kraken `MachineState 32` for `p256_ecdh_1core` at `pc = 0#32`, with
`dmem` covering all 260 words `[0x0bf0, 0x1000)` (`ecdhRodataAt ⋆ wordsAt 0x0d10 pad8 ⋆
wordsAt 0x0d30 stack180`) and `BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀`. -/
theorem ecdhInitKrakenState {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : EcdhImemLoaded sh₀.imems) :
    ∃ (ks₀ : MachineState 32) (pad8 stack180 : List (BitVec 32)),
      BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀ ∧
      EcdhDmemDom ks₀.data.dmem ∧
      pad8.length = 8 ∧ stack180.length = 180 ∧
      ks₀.pc = pcAt 0#32 0 ∧
      ks₀.data.dmem =⋆
        wordsAt 0x0bf0#32 p256_ecdh_1core.rodataWords ⋆
        wordsAt 0x0d10#32 pad8 ⋆
        wordsAt 0x0d30#32 stack180 := by
  let allW := readBioWords 0 sh₀ 0x0bf0#32 260
  let dm0 : Mem 32 := (words32ToBytes allW).At 0x0bf0#32
  let ks0 : MachineState 32 :=
    ⟨{ regs := c₀.toScratchRegFile, dmem := dm0, csrs := {} }, pcAt 0#32 0⟩
  have hDom : EcdhDmemDom dm0 := fun a ha => by
    rw [_root_.mem_At_iff, words32ToBytes_length, readBioWords_length] at ha
    rcases ha with ⟨off, hoff, rfl⟩
    rw [BitVec.toNat_add, show (0x0bf0#32 : BitVec 32).toNat = 0x0bf0 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hCode : bioCodeMatchesImage 0 sh₀ ecdhImg 0#32 :=
    bioCodeMatchesImage_ecdh_aux him ecdhImg_size fun k hk =>
      readU16LE_bioHalfwordsToBytes_pub p256_ecdh_1core.textHalfwords k
        (by rw [ecdhTextHws_length]; exact hk)
  have hRel : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks0 :=
    ⟨⟨hnt, hnp, by rw [hpc]; decide, by rw [hpc]; rfl,
      fun r hr => BioCoreState.toScratchRegFile_get_lt16 c₀ hr,
      bioMemAgrees_of_readBioWords 0 sh₀ 0x0bf0#32 260 (by decide) (by decide),
      fun a ha => Or.inl (hDom a ha).2,
      hCode,
      fun a ha ⟨_, hlt⟩ => by
        rw [ecdhImg_size, show (0#32 : BitVec 32).toNat = 0 from rfl] at hlt
        have := (hDom a ha).1; omega⟩,
     BioCoreState.toScratchRegFile_get_x26 c₀,
     BioCoreState.toScratchRegFile_get_x27 c₀⟩
  have hRo : allW.take 72 = p256_ecdh_1core.rodataWords := by
    apply List.ext_getElem (by simp [allW, readBioWords_length, ecdhRodataWords_length])
    intro i hi1 hi2
    have hi72 : i < 72 := by rw [ecdhRodataWords_length] at hi2; exact hi2
    rw [List.getElem_take]
    dsimp only [allW]
    rw [readBioWords_getElem 0 sh₀ 0x0bf0#32 (by omega)]
    have ha : (0x0bf0#32 + BitVec.ofNat 32 (4 * i)).toNat = 4 * (764 + i) := by
      rw [BitVec.toNat_add, show (0x0bf0#32 : BitVec 32).toNat = 3056 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have htop : (((0x0bf0#32 + BitVec.ofNat 32 (4 * i)) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by
      wnf_omega
    unfold bioReadWord32 routeAddr; dsimp only; rw [htop]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hidx : (((0x0bf0#32 + BitVec.ofNat 32 (4 * i)) &&& ~~~3#32).extractLsb' 2 10) =
        BitVec.ofNat 10 (764 + i) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : ((0x0bf0#32 + BitVec.ofNat 32 (4 * i)) &&& ~~~3#32).toNat = 4 * (764 + i) := by
        wnf_omega
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]; omega
    rw [hidx,
      him (764 + i) (by change 764 + i < ecdhImemWords.length; rw [ecdhImemWords_length]; omega)]
    simp only [imemWordsOfImage]
    rw [List.getElem_append_right (by rw [ecdhTextWords_length]; omega)]
    simp only [ecdhTextWords_length, Nat.add_sub_cancel_left]
  let pad8 := (allW.drop 72).take 8
  let stack180 := allW.drop 80
  have hSplit : allW = p256_ecdh_1core.rodataWords ++ pad8 ++ stack180 := by
    rw [← hRo]
    have h1 := List.take_append_drop 72 allW
    have h2 := List.take_append_drop 8 (allW.drop 72)
    rw [List.drop_drop, show 72 + 8 = 80 from rfl] at h2
    rw [List.append_assoc, h2, h1]
  have hSep : dm0 =⋆
      wordsAt 0x0bf0#32 p256_ecdh_1core.rodataWords ⋆
      wordsAt 0x0d10#32 pad8 ⋆
      wordsAt 0x0d30#32 stack180 := by
    have hlenPadW : pad8.length = 8 := by simp [pad8, allW, readBioWords_length]
    have hlenStkW : stack180.length = 180 := by simp [stack180, allW, readBioWords_length]
    rw [wordsAt_eq_bytesAt _ _ (by rw [ecdhRodataWords_length]; decide),
      wordsAt_eq_bytesAt _ _ (by rw [hlenPadW]; decide),
      wordsAt_eq_bytesAt _ _ (by rw [hlenStkW]; decide)]
    have hlenRo : (words32ToBytes p256_ecdh_1core.rodataWords).length = 288 := by
      rw [words32ToBytes_length, ecdhRodataWords_length]
    have hlenPad : (words32ToBytes pad8).length = 32 := by
      rw [words32ToBytes_length, hlenPadW]
    have hlenStk : (words32ToBytes stack180).length = 720 := by
      rw [words32ToBytes_length, hlenStkW]
    have hcat : words32ToBytes allW =
        words32ToBytes p256_ecdh_1core.rodataWords ++
        (words32ToBytes pad8 ++ words32ToBytes stack180) := by
      rw [hSplit, words32ToBytes_append, words32ToBytes_append, List.append_assoc]
    have hA1 := Mem.At_append_sep (words32ToBytes p256_ecdh_1core.rodataWords)
      (words32ToBytes pad8 ++ words32ToBytes stack180) 0x0bf0#32
      (by rw [hlenRo, List.length_append, hlenPad, hlenStk]; decide)
    have hA2 := Mem.At_append_sep (words32ToBytes pad8) (words32ToBytes stack180) 0x0d10#32
      (by rw [hlenPad, hlenStk]; decide)
    rw [hlenRo, show (0x0bf0#32 + BitVec.ofNat 32 288 : BitVec 32) = 0x0d10#32 by decide] at hA1
    rw [hlenPad, show (0x0d10#32 + BitVec.ofNat 32 32 : BitVec 32) = 0x0d30#32 by decide] at hA2
    have hdmR : dm0 =⋆
        Eq ((words32ToBytes p256_ecdh_1core.rodataWords).At 0x0bf0#32) ⋆
        (Eq ((words32ToBytes pad8).At 0x0d10#32) ⋆
         Eq ((words32ToBytes stack180).At 0x0d30#32)) := by
      dsimp only [dm0]
      rw [hcat, ← hA2, ← hA1]
    rw [Std.ExtHashMap.sep_assoc]
    exact hdmR
  exact ⟨ks0, pad8, stack180, hRel, hDom,
    by simp [pad8, allW, readBioWords_length],
    by simp [stack180, allW, readBioWords_length], rfl, hSep⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
