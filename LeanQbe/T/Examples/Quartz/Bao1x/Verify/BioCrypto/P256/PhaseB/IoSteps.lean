/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.Bridge
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# BIO-IO & Halt-Trap Single-Step Rules (`P256.PhaseB.IoSteps`)

Four clean `BioIsa.Clean` single-step rules lifting every non-pure instruction in
`p256_1core_phase_b_ecdsa` directly into `PhaseBExec` while preserving `BioKrakenRelScratch`,
`RodataInv`, `BioLocalSramDom`, and `bioOffDmemPreserved` with UNCHANGED `dmem`:
1. `phaseB_step_add_fifoPop`: `ADD rd rs1 (fifoReg fid)` (`rd ∈ x1..x15`, `rs1 < 16`) —
   covers BOTH `c.mv rd, x16..x19` (`rs1 = x0`) AND `add rd, rs1, x16`!
2. `phaseB_step_cmv_fifoPush`: `ADD (fifoReg fid) .x0 rs` (`rs ∈ {x0..x15, x26, x27}`) —
   covers ALL `c.mv x16..x19, rs` including `c.mv x16, x27` at `0x0bd0`!
3. `phaseB_step_cmv_clkRead`: `ADD rd .x0 .x31` (`rd ∈ x1..x15`) — both `mv a3, x31` sites.
4. `phaseB_step_halt_trap`: `.hword 0x0000` at `0x0eca` -> `trapped = true`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Shared Fetch, `StepPrecondStream` & `BioKrakenRelScratch` Helpers for IO Ops -/

private theorem ioReadWord32_eq {sh : BioSharedState} (him : PhaseBImemLoaded sh.imems)
    {off : Nat} (hoff : off < 0x0efc) :
    bioReadWord32 0 sh (BitVec.ofNat 32 off) = phaseBWordFast (off / 4) := by
  have hidx : off / 4 < 959 := by omega
  have htop : ((BitVec.ofNat 32 off &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [htop, ← phaseBWordFast_eq_imem him hidx]
  apply congrArg (sh.imems.get 0).readWord
  have h1 : ((BitVec.ofNat 32 off) &&& ~~~3#32).toNat = 4 * (off / 4) := by wnf_omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]
  omega

private theorem ioFetchHalf_eq {sh : BioSharedState} (him : PhaseBImemLoaded sh.imems)
    {off : Nat} (heven : off % 2 = 0) (hoff : off < 0x0efc) :
    bioFetchHalf 0 sh (BitVec.ofNat 32 off) = phaseBHalfFast (off / 2) := by
  unfold bioFetchHalf bioReadHalf
  rw [ioReadWord32_eq him hoff]
  have hb1 : (BitVec.ofNat 32 off).getLsbD 1 = decide (off % 4 ≥ 2) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
    by_cases h : off % 4 ≥ 2 <;> simp [h] <;> omega
  rw [hb1, ← phaseBWordFast_extract_half heven]
  by_cases h : off % 4 < 2
  · have h2 : ¬ off % 4 ≥ 2 := by omega
    simp [h, h2]
  · have h2 : off % 4 ≥ 2 := by omega
    simp [h, h2]

private theorem ioFetchWord32_eq {sh : BioSharedState} (him : PhaseBImemLoaded sh.imems)
    {off : Nat} (heven : off % 2 = 0) (hoff : off + 2 < 0x0efc) :
    bioFetchWord32 0 sh (BitVec.ofNat 32 off) = phaseBFetch32Fast (off / 2) := by
  unfold bioFetchWord32 phaseBFetch32Fast
  have hdiv : (off + 2) / 2 = off / 2 + 1 := by omega
  rw [show BitVec.ofNat 32 off + 2#32 = BitVec.ofNat 32 (off + 2) by
      apply BitVec.eq_of_toNat_eq
      simp,
    show bioReadHalf 0 sh (BitVec.ofNat 32 (off + 2)) =
      bioFetchHalf 0 sh (BitVec.ofNat 32 (off + 2)) from rfl,
    show bioReadHalf 0 sh (BitVec.ofNat 32 off) =
      bioFetchHalf 0 sh (BitVec.ofNat 32 off) from rfl,
    ioFetchHalf_eq him (by omega) hoff, ioFetchHalf_eq him heven (by omega), hdiv]

private theorem ioLatchedWord_eq {sh : BioSharedState} (him : PhaseBImemLoaded sh.imems)
    {off : Nat} (heven : off % 2 = 0) (hoff : off + 2 < 0x0efc) :
    picoLatchedWord 0 sh (BitVec.ofNat 32 off) = phaseBLatchedAt off := by
  unfold picoLatchedWord phaseBLatchedAt
  dsimp only
  rw [ioFetchHalf_eq him heven (by omega), ioFetchWord32_eq him heven hoff]
  have hb1 : (BitVec.ofNat 32 off).getLsbD 1 = decide (off % 4 ≥ 2) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
    by_cases h : off % 4 ≥ 2 <;> simp [h] <;> omega
  rw [hb1]
  by_cases h : off % 4 ≥ 2 <;> simp [h]

theorem phaseBImemLoaded_of_rel_ro' {core : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32}
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hro : RodataInv ks.data.dmem) : PhaseBImemLoaded sh.imems := by
  rcases hro with ⟨R, hsep⟩
  have hroWords : readBioWords 0 sh 0x0ecc#32 12 = phaseBRodataWords := by
    simpa [phaseBRodataWords_len] using
      bioMemAgrees_readBioWords_sep (cid := 0) (sh := sh) (dmem := ks.data.dmem)
        (ws := phaseBRodataWords) (baseAddr := 0x0ecc#32) (R := R)
        (by decide) (by decide) hrel.memEq hsep
  exact phaseBImemLoaded_of_code_and_rodata hrel.codeEq hroWords

private theorem fin4_cases (f : FifoId) : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by
  rcases f with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

private theorem opArchRd_add_ne_x0 {rd rs1 rs2 : Reg} (h : rd ≠ .x0) :
    opArchRd (.ADD rd rs1 rs2) = some rd := by
  cases rd <;> first | exact absurd rfl h | rfl

private theorem bioKrakenRelScratch_update_add {core : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {nextPc : BitVec 32} {fifos' : Vec4 BioFifo}
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hnextEv : nextPc.getLsbD 0 = false)
    {rd? : Option (Reg × BitVec 32)}
    (hrdOk : match rd? with | none => True | some (rd, _) => rd ≠ .x0 ∧ rd.toNat < 16) :
    let core' : BioCoreState := match rd? with
      | none => { core with pc := nextPc }
      | some (rd, v) => { core with pc := nextPc, regs := core.regs.set rd v }
    let ks' : MachineState 32 := match rd? with
      | none => { ks with pc := Int64.ofBitVec (nextPc.zeroExtend 64) }
      | some (rd, v) => { data := { ks.data with regs := ks.data.regs.set rd v },
                          pc := Int64.ofBitVec (nextPc.zeroExtend 64) }
    BioKrakenRelScratch 0 phaseBTextImg 0#32 core' { sh with fifos := fifos' } ks' := by
  cases rd? with
  | none =>
    exact ⟨⟨hrel.notTrapped, hrel.noPending, hnextEv, rfl, hrel.regsEq, hrel.memEq,
      hrel.memDom, hrel.codeEq, hrel.codeDisj⟩, hrel.x26Eq, hrel.x27Eq⟩
  | some p =>
    rcases p with ⟨rd, v⟩
    rcases hrdOk with ⟨hrd0, hrd16⟩
    refine ⟨⟨hrel.notTrapped, hrel.noPending, hnextEv, rfl, ?_, hrel.memEq,
      hrel.memDom, hrel.codeEq, hrel.codeDisj⟩, ?_, ?_⟩
    · intro r hr
      dsimp only
      by_cases heq : r = rd
      · subst heq
        rw [RegFile.get_set_same _ hrd0, BioRegs.get_set_same _ hrd0 hrd16]
      · rw [RegFile.get_set_of_ne _ (Ne.symm heq), BioRegs.get_set_of_ne _ (Ne.symm heq)]
        exact hrel.regsEq r hr
    · dsimp only
      have hne : rd ≠ .x26 := fun h => by
        rw [h] at hrd16
        exact absurd hrd16 (by decide)
      rw [RegFile.get_set_of_ne _ hne]
      exact hrel.x26Eq
    · dsimp only
      have hne : rd ≠ .x27 := fun h => by
        rw [h] at hrd16
        exact absurd hrd16 (by decide)
      rw [RegFile.get_set_of_ne _ hne]
      exact hrel.x27Eq

private theorem stepPrecondStream_of_add {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 rs2 : Reg} {off : Nat}
    (him : PhaseBImemLoaded sh.imems)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 off)
    (heven : off % 2 = 0) (hoff : off + d.size + 2 < 0x0efc)
    (hsz : d.size = 2 ∨ d.size = 4)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd rs1 rs2)
    (hnq : checkNoQuantaWord (phaseBLatchedAt (off + d.size)) = true) :
    ∀ env : BioCoreEnv, StepPrecondStream 0 c sh env := by
  intro env
  have hpcAl : c.pc &&& ~~~1#32 = c.pc := by
    rw [hpc]
    wnf_omega
  have hnextEq : c.pc + BitVec.ofNat 32 d.size = BitVec.ofNat 32 (off + d.size) := by
    rw [hpc]
    apply BitVec.eq_of_toNat_eq
    simp
  unfold StepPrecondStream StepPrecond
  dsimp only
  rw [hnt, hnp, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, hpcAl, hnextEq]
  refine ⟨⟨bioWellFormedInstr_implies_refinable hwf, ?_, ?_⟩, ?_⟩
  · unfold NoQuantaRdAt
    rw [ioLatchedWord_eq him (by rcases hsz with h | h <;> omega) hoff]
    exact noQuantaRdWord_of_check hnq
  · intro k _ _ _ hst
    rw [hop] at hst
    cases k <;> cases hst
  · intro k _ _ _ hbr
    rw [hop] at hbr
    cases k <;> cases hbr

private theorem execBioDatapathOp_add (cid : CoreId) (sh : BioSharedState)
    (evalRegs : RegFile 32) (pc32 : BitVec 32) (rd rs1 rs2 : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) :
    execBioDatapathOp cid sh evalRegs pc32 (.ADD rd rs1 rs2) sz (some rd) =
      some (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32),
        some (evalRegs.get rs1 + evalRegs.get rs2), sh) := by
  unfold execBioDatapathOp
  dsimp only [Operation.interp, evalBioEffects, MachineData.setReg, isFenceOp, Config.rv32imc,
    Config.bits, Xlen.bits]
  simp only [Option.map, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hrd0]
  have hpc : (Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend
    64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32 := by wnf_omega
  rw [hpc]

private theorem bioCoreGpioIrrel_of_add {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 rs2 : Reg}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd rs1 rs2)
    (hrs1 : rs1 ≠ .x21) (hrs2 : rs2 ≠ .x21)
    (hrd : rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25) :
    BioCoreGpioIrrel 0 c sh := by
  intro env g
  let sh' : BioSharedState := { sh with gpio := g }
  have hdec' : bioDecode (bioFetchHalf 0 sh' (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh' (c.pc &&& ~~~1#32)) = some d := hdec
  dsimp only
  rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hdec hwf,
      stepCore_eq_clean_of_wellFormed 0 c sh' env hnt hnp hdec' hwf, hop]
  have hRdReg : ∀ r : Reg, r ≠ .x21 → readBioReg 0 c sh' env r = readBioReg 0 c sh env r :=
    fun r hr => by cases r <;> first | rfl | exact absurd rfl hr
  have hEval : archEvalRegs 0 c sh' env (.ADD rd rs1 rs2) =
      archEvalRegs 0 c sh env (.ADD rd rs1 rs2) := by
    unfold archEvalRegs
    dsimp only [opSrcRegs]
    rw [hRdReg rs1 hrs1, hRdReg rs2 hrs2]
  have hDw : ∀ s w, applyDeviceWrite c { s with gpio := g } rd w =
      ((applyDeviceWrite c s rd w).1, { (applyDeviceWrite c s rd w).2 with gpio := g }) :=
    fun _ _ => by cases rd <;> first | rfl | grind
  have hCw : ∀ s, checkWriteBlock { s with gpio := g } env rd = checkWriteBlock s env rd :=
    fun _ => by cases rd <;> rfl
  unfold stepCoreCleanOp
  change (match checkArchReadBlock c sh' (.ADD rd rs1 rs2) with | _ => _) = _
  rw [show checkArchReadBlock c sh' (.ADD rd rs1 rs2) =
    checkArchReadBlock c sh (.ADD rd rs1 rs2) from rfl]
  cases checkArchReadBlock c sh (.ADD rd rs1 rs2) with
  | some _ => rfl
  | none =>
    dsimp only
    rw [hEval]
    by_cases hrd0 : rd = .x0
    · subst hrd0
      have hRd0 : opArchRd (.ADD .x0 rs1 rs2) = none := rfl
      rw [hRd0]
      unfold execBioDatapathOp
      dsimp only [Operation.interp, evalBioEffects, MachineData.setReg, isFenceOp, Config.rv32imc,
        Config.bits, Xlen.bits]
      rfl
    · have hRdOpt : opArchRd (.ADD rd rs1 rs2) = some rd := opArchRd_add_ne_x0 hrd0
      rw [hRdOpt, execBioDatapathOp_add 0 _ _ _ rd rs1 rs2 d.size hrd0,
        execBioDatapathOp_add 0 _ _ _ rd rs1 rs2 d.size hrd0]
      dsimp only
      rw [show popMaskedFifos sh' (archFifoRdMask (.ADD rd rs1 rs2)) =
        { popMaskedFifos sh (archFifoRdMask (.ADD rd rs1 rs2)) with gpio := g } from rfl, hCw]
      cases checkWriteBlock (popMaskedFifos sh (archFifoRdMask (.ADD rd rs1 rs2))) env rd with
      | none => simp [hDw]
      | some _ =>
        dsimp only
        split <;> rfl

/-- Decidable certificate for an `ADD`-encoded BIO-IO instruction at byte offset `off`. -/
noncomputable def checkPhaseBIoAdd (off : Nat) (sz : Nat) (rd rs1 rs2 : Reg) : Bool :=
  decide (off % 2 = 0) && decide (off + sz + 2 < 0x0efc) &&
  decide (sz = 2 ∨ sz = 4) &&
  match bioDecode (phaseBHalfFast (off / 2)) (phaseBFetch32Fast (off / 2)) with
  | none => false
  | some d =>
    bioWellFormedInstr d && decide (d.size = sz) &&
    decide (d.instr.op = .ADD rd rs1 rs2) &&
    checkNoQuantaWord (phaseBLatchedAt (off + sz))

private theorem decode_of_checkPhaseBIoAdd {sh : BioSharedState} {off sz : Nat} {rd rs1 rs2 : Reg}
    (him : PhaseBImemLoaded sh.imems)
    (hchk : checkPhaseBIoAdd off sz rd rs1 rs2 = true) :
    off % 2 = 0 ∧ off + sz + 2 < 0x0efc ∧ (sz = 2 ∨ sz = 4) ∧
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf 0 sh (BitVec.ofNat 32 off &&& ~~~1#32))
        (bioFetchWord32 0 sh (BitVec.ofNat 32 off &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.size = sz ∧ d.instr.op = .ADD rd rs1 rs2 ∧
      checkNoQuantaWord (phaseBLatchedAt (off + sz)) = true := by
  unfold checkPhaseBIoAdd at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hev, hfit⟩, hsz⟩, hdecChk⟩
  have hal : BitVec.ofNat 32 off &&& ~~~1#32 = BitVec.ofNat 32 off := by wnf_omega
  cases hd : bioDecode (phaseBHalfFast (off / 2)) (phaseBFetch32Fast (off / 2)) with
  | none =>
    rw [hd] at hdecChk
    cases hdecChk
  | some d =>
    rw [hd] at hdecChk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdecChk
    refine ⟨hev, hfit, hsz, d, ?_, hdecChk.1.1.1, hdecChk.1.1.2, hdecChk.1.2, hdecChk.2⟩
    rw [hal, ioFetchHalf_eq him hev (by omega), ioFetchWord32_eq him hev (by omega), hd]

/-! ## 2. Rule 1: `add rd, rs1, fifo` (Covers BOTH `c.mv rd, x16..x19` AND `add rd, rs1, x16`) -/

theorem phaseB_step_add_fifoPop
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {off sz : Nat} {rd rs1 : Reg} {fid : FifoId} {v : BitVec 32} {rest : List (BitVec 32)}
    (clk : BitVec 30)
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hro : RodataInv ks.data.dmem)
    (hpc : core.pc = BitVec.ofNat 32 off)
    (hchk : checkPhaseBIoAdd off sz rd rs1 (fifoReg fid) = true)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let nextPc := BitVec.ofNat 32 (off + sz)
    let res := ks.data.regs.get rs1 + v
    let core' : BioCoreState := { core with pc := nextPc, regs := core.regs.set rd res }
    let sh' : BioSharedState := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    let ks' : MachineState 32 :=
      { data := { ks.data with regs := ks.data.regs.set rd res },
        pc := Int64.ofBitVec (nextPc.zeroExtend 64) }
    PhaseBExec core sh [clk] core' sh' [.fifoPop fid v] [BitVec.ofNat 32 off] ∧
    BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
    RodataInv ks'.data.dmem ∧
    (sh'.fifos.get fid).entries = rest ∧
    (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) := by
  have him := phaseBImemLoaded_of_rel_ro' hrel hro
  obtain ⟨hev, hfit, hsz, d, hdec, hwf, hdsz, hop, hnq⟩ := decode_of_checkPhaseBIoAdd him hchk
  rw [← hpc] at hdec
  have hnextEq : ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (off + sz) := by
    rw [hpc, hdsz]
    rcases hsz with rfl | rfl <;> wnf_omega
  have hnextEv : (BitVec.ofNat 32 (off + sz)).getLsbD 0 = false := by
    rcases hsz with rfl | rfl <;> wnf_omega
  have hrs1Val : core.regs.get rs1 = ks.data.regs.get rs1 := (hrel.regsEq rs1 hrs1).symm
  have hstep : ∀ e : BioCoreEnv, stepCore 0 core sh e =
      ({ core with pc := BitVec.ofNat 32 (off + sz),
                   regs := core.regs.set rd (ks.data.regs.get rs1 + v) },
       { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped) := by
    intro e
    rw [stepCore_eq_clean_of_wellFormed 0 core sh e hrel.notTrapped hrel.noPending hdec hwf, hop]
    have hmask : archFifoRdMask (.ADD rd rs1 (fifoReg fid)) =
        match fid.val with | 0 => 1#4 | 1 => 2#4 | 2 => 4#4 | _ => 8#4 := by
      unfold archFifoRdMask opSrcRegs
      dsimp only
      rcases fin4_cases fid with rfl | rfl | rfl | rfl <;>
        (cases rs1 <;> first | exact absurd hrs1 (by decide) | rfl)
    have hReadOk : checkArchReadBlock core sh (.ADD rd rs1 (fifoReg fid)) = none := by
      have hr : (sh.fifos.get fid).readable = true := by simp [BioFifo.readable, hent]
      have hnv : archEventRd (.ADD rd rs1 (fifoReg fid)) = false := by
        unfold archEventRd opSrcRegs
        dsimp only
        rcases fin4_cases fid with rfl | rfl | rfl | rfl <;>
          (cases rs1 <;> first | exact absurd hrs1 (by decide) | rfl)
      unfold checkArchReadBlock
      rw [hnv, hmask]
      rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> simp [firstEmptyFifo, hr]
    have hPop : popMaskedFifos sh (archFifoRdMask (.ADD rd rs1 (fifoReg fid))) =
        { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } := by
      rw [hmask]
      unfold popMaskedFifos
      rcases fin4_cases fid with rfl | rfl | rfl | rfl <;>
        (cases sh
         simp [Vec4.set])
    have hRdOpt : opArchRd (.ADD rd rs1 (fifoReg fid)) = some rd := opArchRd_add_ne_x0 hrd0
    have hEval : (archEvalRegs 0 core sh e (.ADD rd rs1 (fifoReg fid))).get rs1 =
          ks.data.regs.get rs1 ∧
        (archEvalRegs 0 core sh e (.ADD rd rs1 (fifoReg fid))).get (fifoReg fid) = v := by
      have hf16 : (fifoReg fid).toNat ≥ 16 := by
        rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> decide
      have hf0 : fifoReg fid ≠ .x0 := by
        rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> decide
      have hne1 : rs1 ≠ fifoReg fid := fun h => by
        rw [h] at hrs1
        omega
      have hpeek : readBioReg 0 core sh e (fifoReg fid) = v := by
        rcases fin4_cases fid with rfl | rfl | rfl | rfl <;>
          simp [readBioReg, fifoReg, BioFifo.peek, hent]
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_left hf16, ite_eq_right (show ¬ rs1.toNat ≥ 16 by omega)]
      refine ⟨?_, ?_⟩
      · rw [RegFile.get_set_of_ne _ hne1.symm, BioRegs.toRegFile_get_lt16 _ hrs1, hrs1Val]
      · rw [RegFile.get_set_same _ hf0, hpeek]
    have hcw : ∀ s, checkWriteBlock s e rd = none := fun _ => by
      cases rd <;> first | rfl | exact absurd hrd16 (by decide)
    have hdw : ∀ s w, applyDeviceWrite core s rd w =
        ({ core with regs := core.regs.set rd w }, s) := fun _ _ => by
      cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
    unfold stepCoreCleanOp
    dsimp only
    rw [hReadOk, hPop, hRdOpt, execBioDatapathOp_add 0 _ _ _ rd rs1 (fifoReg fid) d.size hrd0]
    dsimp only
    rw [hEval.1, hEval.2, hnextEq, hcw]
    dsimp only
    rw [hdw]
  have hio : CoreIoExec 0 core sh [clk]
      { core with pc := BitVec.ofNat 32 (off + sz),
                  regs := core.regs.set rd (ks.data.regs.get rs1 + v) }
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
      [.fifoPop fid v] [BitVec.ofNat 32 off] := by
    rw [← hpc]
    exact CoreIoExec.single (by
      rw [hstep]
      exact ⟨rfl, rfl⟩) hrel.notTrapped
      (noQuantumAccess_of_stepCore_nonQuantum 0 core sh clk
        (by
          rw [hstep]
          intro h
          cases h) (by
            rw [hstep]
            intro h
            cases h))
      (bioCoreGpioIrrel_of_add hrel.notTrapped hrel.noPending hdec hwf hop
        (by cases rs1 <;> first | decide | exact absurd hrs1 (by decide))
        (by rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> decide)
        (by cases rd <;> first
          | exact ⟨by decide, by decide, by decide, by decide, by decide⟩
          | exact absurd hrd16 (by decide)))
      (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
  have hpopEnt : ((sh.fifos.get fid).pop.2).entries = rest := by
    cases hf : sh.fifos.get fid with
    | mk es lr =>
      rw [hf] at hent
      dsimp only at hent
      subst hent
      rfl
  refine ⟨hpc ▸ PhaseBExec.single (hpc.symm ▸ hio) him him
      (stepPrecondStream_of_add him hrel.notTrapped hrel.noPending hpc hev (by
        rw [hdsz]
        exact hfit)
        (by
          rw [hdsz]
          exact hsz) hdec hwf hop (by
            rw [hdsz]
            exact hnq))
      (by
        rw [hstep, hrel.notTrapped]
        rfl),
    bioKrakenRelScratch_update_add (rd? := some (rd, ks.data.regs.get rs1 + v)) hrel hnextEv
      ⟨hrd0, hrd16⟩,
    hro, by simp [Vec4.get_set_same, hpopEnt], fun f hf => by
      rw [Vec4.get_set_of_ne _ (Ne.symm hf)]⟩

/-! ## 3. Rule 2: `c.mv fifo, rs` (Covers ALL `rs ∈ {x0..x15, x26, x27}`, Including `x27`!) -/

theorem phaseB_step_cmv_fifoPush
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {off sz : Nat} {fid : FifoId} {rs : Reg}
    (clk : BitVec 30)
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hro : RodataInv ks.data.dmem)
    (hpc : core.pc = BitVec.ofNat 32 off)
    (hchk : checkPhaseBIoAdd off sz (fifoReg fid) .x0 rs = true)
    (hrs : isRv32eScratchReg rs = true)
    (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := BitVec.ofNat 32 (off + sz)
    let v := ks.data.regs.get rs
    let core' : BioCoreState := { core with pc := nextPc }
    let sh' : BioSharedState := { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
    let ks' : MachineState 32 := { ks with pc := Int64.ofBitVec (nextPc.zeroExtend 64) }
    PhaseBExec core sh [clk] core' sh' [.fifoPush fid v] [BitVec.ofNat 32 off] ∧
    BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
    RodataInv ks'.data.dmem ∧
    (sh'.fifos.get fid).entries = (sh.fifos.get fid).entries ++ [v] ∧
    (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) := by
  have him := phaseBImemLoaded_of_rel_ro' hrel hro
  obtain ⟨hev, hfit, hsz, d, hdec, hwf, hdsz, hop, hnq⟩ := decode_of_checkPhaseBIoAdd him hchk
  rw [← hpc] at hdec
  have hnextEq : ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (off + sz) := by
    rw [hpc, hdsz]
    rcases hsz with rfl | rfl <;> wnf_omega
  have hnextEv : (BitVec.ofNat 32 (off + sz)).getLsbD 0 = false := by
    rcases hsz with rfl | rfl <;> wnf_omega
  have hstep : ∀ e : BioCoreEnv, stepCore 0 core sh e =
      ({ core with pc := BitVec.ofNat 32 (off + sz) },
       { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (ks.data.regs.get rs)) },
       .stepped) := by
    intro e
    rw [stepCore_eq_clean_of_wellFormed 0 core sh e hrel.notTrapped hrel.noPending hdec hwf, hop]
    have hNoBlock : checkArchReadBlock core sh (.ADD (fifoReg fid) .x0 rs) = none ∧
        archFifoRdMask (.ADD (fifoReg fid) .x0 rs) = 0#4 := by
      cases rs <;> first
        | exact absurd hrs (by decide)
        | exact ⟨by
            simp [checkArchReadBlock, firstEmptyFifo, archEventRd, archFifoRdMask,
              opSrcRegs, fifoMaskOfReg]
            intro h
            exact absurd h (by decide),
            by
              unfold archFifoRdMask opSrcRegs
              rfl⟩
    have hPop0 : popMaskedFifos sh 0#4 = sh := by
      cases sh
      rfl
    have hf0 : fifoReg fid ≠ .x0 := by
      rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> decide
    have hRdOpt : opArchRd (.ADD (fifoReg fid) .x0 rs) = some (fifoReg fid) :=
      opArchRd_add_ne_x0 hf0
    have hEval : (archEvalRegs 0 core sh e (.ADD (fifoReg fid) .x0 rs)).get .x0 +
        (archEvalRegs 0 core sh e (.ADD (fifoReg fid) .x0 rs)).get rs = ks.data.regs.get rs := by
      have h0 : (archEvalRegs 0 core sh e (.ADD (fifoReg fid) .x0 rs)).get .x0 = 0#32 := by
        simp [RegFile.get]
      rw [h0, BitVec.zero_add]
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      by_cases h16 : rs.toNat < 16
      · rw [ite_eq_right (by omega), ite_eq_right (by decide), BioRegs.toRegFile_get_lt16 _ h16]
        exact (hrel.regsEq rs h16).symm
      · cases rs with
        | x26 =>
          rw [ite_eq_left (by decide), ite_eq_right (by decide), RegFile.get_set_same _ (by decide)]
          exact hrel.x26Eq.symm
        | x27 =>
          rw [ite_eq_left (by decide), ite_eq_right (by decide), RegFile.get_set_same _ (by decide)]
          exact hrel.x27Eq.symm
        | _ => first | exact absurd (by decide) h16 | exact absurd hrs (by decide)
    have hcw : checkWriteBlock sh e (fifoReg fid) = none := by
      rcases fin4_cases fid with rfl | rfl | rfl | rfl <;>
        simp [checkWriteBlock, fifoReg, hw]
    have hdw : ∀ w, applyDeviceWrite core sh (fifoReg fid) w =
        (core, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push w) }) := fun _ => by
      rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> rfl
    unfold stepCoreCleanOp
    dsimp only
    rw [hNoBlock.1, hNoBlock.2, hPop0, hRdOpt,
      execBioDatapathOp_add 0 _ _ _ (fifoReg fid) .x0 rs d.size hf0]
    dsimp only
    rw [hEval, hnextEq, hcw]
    dsimp only
    rw [hdw]
  have hio : CoreIoExec 0 core sh [clk]
      { core with pc := BitVec.ofNat 32 (off + sz) }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (ks.data.regs.get rs)) }
      [.fifoPush fid (ks.data.regs.get rs)] [BitVec.ofNat 32 off] := by
    rw [← hpc]
    exact CoreIoExec.single (by
      rw [hstep]
      exact ⟨rfl, rfl⟩) hrel.notTrapped
      (noQuantumAccess_of_stepCore_nonQuantum 0 core sh clk
        (by
          rw [hstep]
          intro h
          cases h) (by
            rw [hstep]
            intro h
            cases h))
      (bioCoreGpioIrrel_of_add hrel.notTrapped hrel.noPending hdec hwf hop (by decide)
        (by cases rs <;> first | decide | exact absurd hrs (by decide))
        (by rcases fin4_cases fid with rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by decide, by decide, by decide, by decide⟩))
      (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
  have hpushEnt : ((sh.fifos.get fid).push (ks.data.regs.get rs)).entries =
      (sh.fifos.get fid).entries ++ [ks.data.regs.get rs] := by
    unfold BioFifo.push
    simp [hw]
  refine ⟨hpc ▸ PhaseBExec.single (hpc.symm ▸ hio) him him
      (stepPrecondStream_of_add him hrel.notTrapped hrel.noPending hpc hev (by
        rw [hdsz]
        exact hfit)
        (by
          rw [hdsz]
          exact hsz) hdec hwf hop (by
            rw [hdsz]
            exact hnq))
      (by
        rw [hstep, hrel.notTrapped]
        rfl),
    bioKrakenRelScratch_update_add (rd? := none) hrel hnextEv trivial,
    hro, by simp [Vec4.get_set_same, hpushEnt], fun f hf => by
      rw [Vec4.get_set_of_ne _ (Ne.symm hf)]⟩

/-! ## 4. Rule 3: `c.mv rd, x31` (`ADD rd .x0 .x31`) -/

theorem phaseB_step_cmv_clkRead
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {off sz : Nat} {rd : Reg}
    (clk : BitVec 30)
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hro : RodataInv ks.data.dmem)
    (hpc : core.pc = BitVec.ofNat 32 off)
    (hchk : checkPhaseBIoAdd off sz rd .x0 .x31 = true)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := BitVec.ofNat 32 (off + sz)
    let clkVal : BitVec 32 := 0#2 ++ clk
    let core' : BioCoreState := { core with pc := nextPc, regs := core.regs.set rd clkVal }
    let ks' : MachineState 32 :=
      { data := { ks.data with regs := ks.data.regs.set rd clkVal },
        pc := Int64.ofBitVec (nextPc.zeroExtend 64) }
    PhaseBExec core sh [clk] core' sh [.clkRead clkVal] [BitVec.ofNat 32 off] ∧
    BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh ks' ∧
    RodataInv ks'.data.dmem := by
  have him := phaseBImemLoaded_of_rel_ro' hrel hro
  obtain ⟨hev, hfit, hsz, d, hdec, hwf, hdsz, hop, hnq⟩ := decode_of_checkPhaseBIoAdd him hchk
  rw [← hpc] at hdec
  have hnextEq : ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (off + sz) := by
    rw [hpc, hdsz]
    rcases hsz with rfl | rfl <;> wnf_omega
  have hnextEv : (BitVec.ofNat 32 (off + sz)).getLsbD 0 = false := by
    rcases hsz with rfl | rfl <;> wnf_omega
  have hstep : ∀ e : BioCoreEnv, stepCore 0 core sh e =
      ({ core with pc := BitVec.ofNat 32 (off + sz),
                   regs := core.regs.set rd (0#2 ++ e.clkCount) }, sh, .stepped) := by
    intro e
    rw [stepCore_eq_clean_of_wellFormed 0 core sh e hrel.notTrapped hrel.noPending hdec hwf, hop]
    have hRdOpt : opArchRd (.ADD rd .x0 .x31) = some rd := opArchRd_add_ne_x0 hrd0
    have hPop0 : popMaskedFifos sh 0#4 = sh := by
      cases sh
      rfl
    have hcw : checkWriteBlock sh e rd = none := by
      cases rd <;> first | rfl | exact absurd hrd16 (by decide)
    have hdw : ∀ w, applyDeviceWrite core sh rd w =
        ({ core with regs := core.regs.set rd w }, sh) := fun _ => by
      cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
    have hEval : (archEvalRegs 0 core sh e (.ADD rd .x0 .x31)).get .x0 +
        (archEvalRegs 0 core sh e (.ADD rd .x0 .x31)).get .x31 = 0#2 ++ e.clkCount := by
      have h0 : (archEvalRegs 0 core sh e (.ADD rd .x0 .x31)).get .x0 = 0#32 := by
        simp [RegFile.get]
      rw [h0, BitVec.zero_add]
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_left (by decide), ite_eq_right (by decide), RegFile.get_set_same _ (by decide)]
      rfl
    have hReadOk : checkArchReadBlock core sh (.ADD rd .x0 .x31) = none := by
      simp [checkArchReadBlock, firstEmptyFifo, archEventRd, archFifoRdMask,
        opSrcRegs, fifoMaskOfReg]
      intro h
      exact absurd h (by decide)
    have hMask0 : archFifoRdMask (.ADD rd .x0 .x31) = 0#4 := rfl
    unfold stepCoreCleanOp
    dsimp only
    rw [hReadOk, hMask0, hPop0, hRdOpt, execBioDatapathOp_add 0 _ _ _ rd .x0 .x31 d.size hrd0]
    dsimp only
    rw [hEval, hnextEq, hcw]
    dsimp only
    rw [hdw]
  have hio : CoreIoExec 0 core sh [clk]
      { core with pc := BitVec.ofNat 32 (off + sz), regs := core.regs.set rd (0#2 ++ clk) }
      sh [.clkRead (0#2 ++ clk)] [BitVec.ofNat 32 off] := by
    rw [← hpc]
    exact CoreIoExec.single (by
      rw [hstep]
      exact ⟨rfl, rfl⟩) hrel.notTrapped
      (noQuantumAccess_of_stepCore_nonQuantum 0 core sh clk
        (by
          rw [hstep]
          intro h
          cases h) (by
            rw [hstep]
            intro h
            cases h))
      (bioCoreGpioIrrel_of_add hrel.notTrapped hrel.noPending hdec hwf hop (by decide) (by decide)
        (by
          cases rd <;> first
            | exact ⟨by decide, by decide, by decide, by decide, by decide⟩
            | exact absurd hrd16 (by decide)))
      (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
  refine ⟨hpc ▸ PhaseBExec.single (hpc.symm ▸ hio) him him
      (stepPrecondStream_of_add him hrel.notTrapped hrel.noPending hpc hev (by
        rw [hdsz]
        exact hfit)
        (by
          rw [hdsz]
          exact hsz) hdec hwf hop (by
            rw [hdsz]
            exact hnq))
      (by
        rw [hstep, hrel.notTrapped]
        rfl),
    bioKrakenRelScratch_update_add (fifos' := sh.fifos)
      (rd? := some (rd, 0#2 ++ clk)) hrel hnextEv ⟨hrd0, hrd16⟩,
    hro⟩

/-! ## 5. Rule 4: BIO Halt Trap (`.hword 0x0000` at `0x0eca`) -/

theorem phaseB_step_halt_trap
    {core : BioCoreState} {sh : BioSharedState}
    (clk : BitVec 30)
    (him : PhaseBImemLoaded sh.imems)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hpc : core.pc = 0x0eca#32) :
    PhaseBExec core sh [clk] { core with trapped := true } sh [.halt] [0x0eca#32] := by
  have hal : (0x0eca#32 : BitVec 32) &&& ~~~1#32 = BitVec.ofNat 32 0x0eca := by decide
  have hdec : bioDecode (bioFetchHalf 0 sh (core.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (core.pc &&& ~~~1#32)) = none := by
    rw [hpc, hal, ioFetchHalf_eq him (by decide) (by decide),
      ioFetchWord32_eq him (by decide) (by decide)]
    decide
  have hio := coreIoExec_halt_trap (cid := 0) clk hnt hnp hdec
  have hpre : ∀ env : BioCoreEnv, StepPrecondStream 0 core sh env := by
    intro env
    unfold StepPrecondStream StepPrecond
    dsimp only
    rw [hnt, hnp, hdec]
    simp only [Bool.false_eq_true, ↓reduceIte, hpc, hal,
      ioLatchedWord_eq him (off := 0x0eca) (by decide) (by decide)]
    decide
  rw [← hpc]
  exact PhaseBExec.single hio him him hpre (by
    unfold stepCore
    rw [hnt, hnp]
    dsimp only
    rw [hdec]
    rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
