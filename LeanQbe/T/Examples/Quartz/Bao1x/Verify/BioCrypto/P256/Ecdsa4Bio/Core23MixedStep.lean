/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23Io
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23PureLift
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Mixed Pure + BIO IO `BioKrakenRelScratch` Stepping Kit (`Ecdsa4Bio.Core23MixedStep`)

Provides composable 1-step `CoreIoExec` + `BioKrakenRelScratch` preservation theorems for:
1. `checkBioInsnAt` (`O(1)` `decide +kernel` decoder for any IO instruction in `c23ImemWords cid`).
2. `step_pushFifo` (`ADD (fifoReg fid) .x0 rs` for ANY `isRv32eScratchReg rs`, incl. `x26`/`x27`).
3. `step_popFifo_add` (`ADD rd rs1 (fifoReg fid)`) and `step_popFifo_addi` (`ADDI rd (fifoReg fid)
0`).
4. `step_sw_popFifo` (`SW (fifoReg fid) ⟨base, imm⟩`, updating `ks.data.dmem` via
`Mem.storeInt_sep`).
5. `step_lw_pushFifo` (`LW (fifoReg fid) ⟨base, imm⟩`, reading directly from `ks.data.dmem`).
6. `step_evWrite` (`x27`/`x28`/`x29`) and `step_evWait` (`x30`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `O(1)` BIO IO Instruction Decoder (`checkBioInsnAt`) -/

/-- Decidable check that halfword `h0` of `ws` decodes under `bioDecode` to a well-formed
instruction of byte-length `sz` and operation `op`. -/
noncomputable def checkBioInsnAt (ws : List (BitVec 32)) (h0 sz : Nat) (op : Operation) : Bool :=
  match (wordsToHalfwords ws).drop h0 with
  | lo :: rest =>
    if lo.extractLsb' 0 2 == 3#2 then
      match rest with
      | hi :: _ =>
        match bioDecode lo (hi ++ lo) with
        | some d => decide (d.size = sz ∧ d.instr.op = op) && bioWellFormedInstr d
        | none => false
      | [] => false
    else
      match bioDecode lo (0#16 ++ lo) with
      | some d => decide (d.size = sz ∧ d.instr.op = op) && bioWellFormedInstr d
      | none => false
  | [] => false

private theorem bioReadHalf_even_eq (cid : CoreId) (sh : BioSharedState) (a : BitVec 32)
    (hev : a.getLsbD 0 = false) :
    bioReadHalf cid sh a = bioReadByte cid sh (a + 1#32) ++ bioReadByte cid sh a := by
  have hw : bioReadWord32 cid sh (a + 1#32) = bioReadWord32 cid sh a := by
    unfold bioReadWord32 routeAddr
    rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_omega]
  have hmod0 : a.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hev; omega
  have hbit1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
    rw [hbit1]
    have hex : (a.extractLsb' 0 2).toNat = a.toNat % 4 := by simp [BitVec.extractLsb']
    rw [hex]; by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
    rw [hbit1]; have ha := a.isLt
    have hex : ((a + 1#32).extractLsb' 0 2).toNat = (a.toNat + 1) % 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
      omega
    rw [hex]; by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  unfold bioReadHalf bioReadByte
  rw [hw, hl0, hl1]
  cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)

/-- Exact `.text` word count (4-byte aligned, before `.rodata`) for core `cid`. -/
noncomputable def c23TextWordCount (cid : CoreId) : Nat :=
  match cid.val with
  | 0 => 658
  | 1 => 642
  | 2 => 640
  | _ => 659

/-- Exact `.text` words `[0, rodata_base)` of core `cid`. -/
noncomputable def c23TextWords (cid : CoreId) : List (BitVec 32) :=
  (c23ImemWords cid).take (c23TextWordCount cid)

/-- Exact `.text` byte image `[0, rodata_base)` of core `cid`, disjoint from `.rodata` and stack. -/
noncomputable def c23TextBytes (cid : CoreId) : ByteArray :=
  wordsToByteArray (c23TextWords cid)

/-- Exact `.rodata` words `[rodata_base, image_bytes)` of core `cid`. -/
noncomputable def c23RodataWords (cid : CoreId) : List (BitVec 32) :=
  (c23ImemWords cid).drop (c23TextWordCount cid)

theorem c23TextWords_length (cid : CoreId) :
    (c23TextWords cid).length = c23TextWordCount cid := by
  simp only [c23TextWords, List.length_take, c23ImemWords_length, c23TextWordCount]
  rcases cid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp only; omega

theorem c23TextBytes_subimage (cid : CoreId) :
    SubImageAt (c23Bytes cid) (c23TextBytes cid) 0#32 0#32 :=
  subImageAt_of_wordSlice (w0 := 0) (c23Words_fit cid)
    (by
      rw [c23TextWords_length, c23ImemWords_length, c23TextWordCount]
      rcases cid with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp only; omega)
    (by simp [c23TextWords])

theorem c23_bioCodeMatchesText {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) (c23Img cid)) :
    bioCodeMatchesImage cid sh (c23TextBytes cid) 0#32 := by
  have hfull := c23_bioCodeMatchesImage him
  have hsub := c23TextBytes_subimage cid
  have hsz : (c23TextBytes cid).size ≤ (c23Bytes cid).size := by
    have := hsub.2.2.1; simp at this; omega
  refine ⟨by have := hfull.1; omega, fun off hoff => hfull.2.1 off (by omega), fun off hoff => ?_⟩
  rw [hfull.2.2 off (by omega)]
  have hbe := hsub.2.2.2 off hoff
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_self, Nat.zero_add] at hbe
  rw [hbe]

theorem bioDecode_of_checkBioInsnAt {cid : CoreId} {core : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 sz : Nat} {op : Operation}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core sh ks)
    (hpc : core.pc = BitVec.ofNat 32 (2 * h0))
    (hchk : checkBioInsnAt (c23TextWords cid) h0 sz op = true) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf cid sh (core.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (core.pc &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.size = sz ∧ d.instr.op = op := by
  have hpcAl : core.pc &&& ~~~1#32 = core.pc := and_not_one_eq_self_of_even' hrel.pcEven
  rw [hpcAl]
  unfold checkBioInsnAt at hchk
  cases hdrop : (wordsToHalfwords (c23TextWords cid)).drop h0 with
  | nil => rw [hdrop] at hchk; cases hchk
  | cons lo tl =>
    rw [hdrop] at hchk
    dsimp only at hchk
    have hlenDrop : ((wordsToHalfwords (c23TextWords cid)).drop h0).length =
        2 * (c23TextWords cid).length - h0 := by
      rw [List.length_drop, wordsToHalfwords_length]
    have hh0 : h0 < 2 * (c23TextWords cid).length := by
      have := congrArg List.length hdrop; rw [hlenDrop] at this; simp at this; omega
    have hloEq : lo =
      (wordsToHalfwords (c23TextWords cid))[h0]'(by rw [wordsToHalfwords_length]; exact hh0) := by
      have h1 := congrArg (fun l => l[0]?) hdrop
      rw [List.getElem?_drop, Nat.add_zero,
        List.getElem?_eq_getElem (by rw [wordsToHalfwords_length]; exact hh0)] at h1
      exact (Option.some.inj h1).symm
    have hbyte : ∀ k : Nat, 2 * h0 + k < (c23TextBytes cid).size →
        bioReadByte cid sh (core.pc + BitVec.ofNat 32 k) =
          (byteAt (c23TextBytes cid) (2 * h0 + k)).toBitVec := by
      intro k hk
      have heq : 0#32 + BitVec.ofNat 32 (2 * h0 + k) = core.pc + BitVec.ofNat 32 k := by
        rw [BitVec.zero_add, hpc, BitVec.ofNat_add]
      rw [← heq]
      exact hrel.codeEq.2.2 _ hk
    have hszBytes : (c23TextBytes cid).size = 4 * (c23TextWords cid).length :=
      wordsToByteArray_size (c23TextWords cid)
    have hloFetch : bioFetchHalf cid sh core.pc = lo := by
      unfold bioFetchHalf
      rw [bioReadHalf_even_eq cid sh core.pc hrel.pcEven]
      have h0b := hbyte 0 (by omega)
      have h1b := hbyte 1 (by omega)
      rw [BitVec.add_zero] at h0b
      rw [h0b, show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl, h1b]
      have := readU16LE_wordsToByteArray (c23TextWords cid) h0 hh0
      rw [← hloEq] at this
      exact this
    rw [hloFetch]
    by_cases h32 : (lo.extractLsb' 0 2 == 3#2) = true
    · rw [ite_eq_left h32] at hchk
      cases htl : tl with
      | nil => rw [htl] at hchk; cases hchk
      | cons hi tl2 =>
        rw [htl] at hdrop hchk
        dsimp only at hchk
        have hh1 : h0 + 1 < 2 * (c23TextWords cid).length := by
          have := congrArg List.length hdrop; rw [hlenDrop] at this; simp at this; omega
        have hhiEq : hi =
          (wordsToHalfwords (c23TextWords cid))[h0 +
          1]'(by rw [wordsToHalfwords_length]; exact hh1) := by
          have h1 := congrArg (fun l => l[1]?) hdrop
          rw [List.getElem?_drop,
            List.getElem?_eq_getElem (by rw [wordsToHalfwords_length]; exact hh1)] at h1
          exact (Option.some.inj h1).symm
        have hev2 : (core.pc + 2#32).getLsbD 0 = false := by have := hrel.pcEven; wnf_bv
        have hw32Fetch : bioFetchWord32 cid sh core.pc = hi ++ lo := by
          unfold bioFetchWord32
          rw [bioReadHalf_even_eq cid sh core.pc hrel.pcEven,
              bioReadHalf_even_eq cid sh (core.pc + 2#32) hev2]
          have h0b := hbyte 0 (by omega)
          have h1b := hbyte 1 (by omega)
          have h2b := hbyte 2 (by omega)
          have h3b := hbyte 3 (by omega)
          rw [BitVec.add_zero] at h0b
          rw [h0b, show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl, h1b,
              show core.pc + 2#32 = core.pc + BitVec.ofNat 32 2 from rfl, h2b,
              show core.pc + BitVec.ofNat 32 2 + 1#32 = core.pc + BitVec.ofNat 32 3 from by
                rw [BitVec.add_assoc]; rfl, h3b]
          have hru := readU32LE_wordsToByteArray (c23TextWords cid) h0 hh1
          rw [← hhiEq, ← hloEq] at hru
          rw [← hru]
          dsimp only [c23TextBytes, readU32LE]
          wnf_bv
        rw [hw32Fetch]
        cases hbd : bioDecode lo (hi ++ lo) with
        | none => rw [hbd] at hchk; cases hchk
        | some d =>
          rw [hbd] at hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          exact ⟨d, rfl, hchk.2, hchk.1.1, hchk.1.2⟩
    · rw [ite_eq_right h32] at hchk
      have hbdEq : bioDecode lo (bioFetchWord32 cid sh core.pc) = bioDecode lo (0#16 ++ lo) := by
        unfold bioDecode; simp [Bool.eq_false_iff.mpr h32]
      rw [hbdEq]
      cases hbd : bioDecode lo (0#16 ++ lo) with
      | none => rw [hbd] at hchk; cases hchk
      | some d =>
        rw [hbd] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        exact ⟨d, rfl, hchk.2, hchk.1.1, hchk.1.2⟩

/-! ## 2. Extra 1-Step IO Rules: Scratch Push (`x26`/`x27`) & 4B `ADDI rd, fifo, 0` Pop -/

private theorem nextPc_roundtrip' (pc : BitVec 32) (sz : Nat) :
    (Int64.toBitVec (Int64.ofBitVec
      (((pc &&& ~~~1#32) + BitVec.ofNat 32 sz &&& ~~~1#32).zeroExtend 64))).setWidth 32
      &&& ~~~1#32 = ((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

private theorem coreIoExec_of_clean_step' {cid : CoreId} {c c₁ : BioCoreState}
    {sh sh₁ : BioSharedState} {d : DecodedBioInstr} {clk : BitVec 30} {ops : List BioIoOp}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hclean : ∀ g : GpioState,
      stepCoreCleanOp cid c { sh with gpio := g } { quantum := false, clkCount := clk }
        d.instr.op d.size = (c₁, { sh₁ with gpio := g }, .stepped))
    (hnoq : NoQuantumAccess cid c sh)
    (hcomm : SharedCommStateEq sh₁ (applyBioIoOps sh ops))
    (hgpio : sh₁.gpio = sh.gpio)
    (hoth : ∀ other : CoreId, other ≠ cid → sh₁.imems.get other = sh.imems.get other)
    (henvIrr : ∀ (e : BioCoreEnv) (g : GpioState),
      stepCoreCleanOp cid c { sh with gpio := g } e d.instr.op d.size =
        let r := stepCoreCleanOp cid c sh e d.instr.op d.size
        (r.1, { r.2.1 with gpio := g }, r.2.2)) :
    CoreIoExec cid c sh [clk] c₁ sh₁ ops [c.pc] := by
  have hst : stepCore cid c sh { quantum := false, clkCount := clk } = (c₁, sh₁, .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf]
    have h0 := hclean sh.gpio
    have heq : ({ sh with gpio := sh.gpio } : BioSharedState) = sh := by cases sh; rfl
    have heq1 : ({ sh₁ with gpio := sh.gpio } : BioSharedState) = sh₁ := by rw [← hgpio]
    rwa [heq, heq1] at h0
  exact CoreIoExec.single (by rw [hst]; exact ⟨rfl, rfl⟩) hnt hnoq
    (fun env g => by
      dsimp only
      have hdecG : bioDecode (bioFetchHalf cid { sh with gpio := g } (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid { sh with gpio := g } (c.pc &&& ~~~1#32)) = some d := hdec
      rw [stepCore_eq_clean_of_wellFormed cid c _ env hnt hnp hdecG hwf,
          stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf]
      exact henvIrr env g)
    hcomm hgpio hoth

private theorem noQuantum_of_clean' {cid : CoreId} {c c₁ : BioCoreState}
    {sh sh₁ : BioSharedState} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hstep : stepCoreCleanOp cid c sh { quantum := false, clkCount := 0#30 }
      d.instr.op d.size = (c₁, sh₁, .stepped)) :
    NoQuantumAccess cid c sh :=
  noQuantumAccess_of_stepCore_nonQuantum cid c sh 0#30
    (by rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hstep]; intro h; cases h)
    (by rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hstep]; intro h; cases h)

/-- Read value of any `isRv32eScratchReg` (`x0..x15`, `x26`, `x27`) from `BioCoreState`. -/
noncomputable def getScratchReg (c : BioCoreState) : Reg → BitVec 32
  | .x26 => c.gpioMask
  | .x27 => c.eventMask
  | r    => c.regs.get r

theorem getScratchReg_eq_ks {cid : CoreId} {img : ByteArray} {base : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32} {r : Reg}
    (hrel : BioKrakenRelScratch cid img base c sh ks) (hr : isRv32eScratchReg r = true) :
    getScratchReg c r = ks.data.regs.get r := by
  by_cases h16 : r.toNat < 16
  · have hgs : getScratchReg c r = c.regs.get r := by
      cases r <;> first | exact absurd h16 (by decide) | rfl
    rw [hgs]
    exact (hrel.regsEq r h16).symm
  · cases r <;> first
      | exact absurd hr (by decide)
      | exact absurd (by decide) h16
      | exact hrel.x26Eq.symm
      | exact hrel.x27Eq.symm

/-- 1-step BIO IO rule for `c.mv x(16+fid), rs` where `rs ∈ {x26, x27}` (`gpioMask`/`eventMask`). -/
theorem coreIoExec_cmv_pushFifo_scratch {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD (fifoReg fid) .x0 rs)
    (hrs : rs = .x26 ∨ rs = .x27) (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := getScratchReg c rs
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [c.pc] := by
  have hstep : ∀ (s : BioSharedState) (e : BioCoreEnv),
      s.fifos.get fid = sh.fifos.get fid →
      stepCoreCleanOp cid c s e (.ADD (fifoReg fid) .x0 rs) d.size =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { s with fifos := s.fifos.set fid ((s.fifos.get fid).push (getScratchReg c rs)) },
         .stepped) := by
    intro s e hfeq
    have hpc := nextPc_roundtrip' c.pc d.size
    have hw' : (s.fifos.get fid).writable = true := hfeq ▸ hw
    have hmask : archFifoRdMask (.ADD (fifoReg fid) .x0 rs) = 0#4 := by
      rcases hrs with rfl | rfl <;> (unfold archFifoRdMask opSrcRegs fifoMaskOfReg; rfl)
    have hev : archEventRd (.ADD (fifoReg fid) .x0 rs) = false := by
      rcases hrs with rfl | rfl <;> (unfold archEventRd opSrcRegs; rfl)
    have hrb : checkArchReadBlock c s (.ADD (fifoReg fid) .x0 rs) = none := by
      unfold checkArchReadBlock
      rw [hmask, show firstEmptyFifo s 0#4 = none from rfl, hev]
      rfl
    have hpop : popMaskedFifos s (archFifoRdMask (.ADD (fifoReg fid) .x0 rs)) = s := by
      rw [hmask]; rfl
    rcases hrs with rfl | rfl <;> (
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, h | 1, h | 2, h | 3, h =>
        unfold stepCoreCleanOp
        rw [hrb, hpop]
        unfold archEvalRegs
        dsimp only [fifoReg, opSrcRegs, opArchRd, bioDestReg, execBioDatapathOp, Operation.interp]
        simp only [MachineData.setReg, evalBioEffects,
          Reg.toNat, ge_iff_le, show (16 : Nat) ≤ 26 by decide, show (16 : Nat) ≤ 27 by decide,
          ↓reduceIte, readBioReg, RegFile.get_x0, RegFile.get_set_same,
          ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add, hpc, checkWriteBlock, hw',
          applyDeviceWrite, getScratchReg]
        rfl)
  exact coreIoExec_of_clean_step' hnt hnp hdec hwf
    (fun g => by rw [hop]; exact hstep { sh with gpio := g } _ rfl)
    (noQuantum_of_clean' hnt hnp hdec hwf (by rw [hop]; exact hstep sh _ rfl))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
    (fun e g => by dsimp only; rw [hop, hstep { sh with gpio := g } e rfl, hstep sh e rfl])

/-- 1-step BIO IO rule for 4B `ADDI rd, x(16+fid), 0` (`mv rd, fifo`) with `rd ∈ {x1..x15, x26,
x27}`. -/
theorem coreIoExec_addi_popFifo {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rd : Reg}
    {v : BitVec 32} {rest : List (BitVec 32)} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI rd (fifoReg fid) (.int64 0))
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] (setScratchRegPc c nextPc rd v)
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
      [.fifoPop fid v] [c.pc] := by
  have hstep : ∀ (s : BioSharedState) (e : BioCoreEnv),
      s.fifos.get fid = sh.fifos.get fid →
      let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
      stepCoreCleanOp cid c s e (.ADDI rd (fifoReg fid) (.int64 0)) d.size =
        (setScratchRegPc c nextPc rd v,
         { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 }, .stepped) := by
    intro s e hfeq
    have hpc := nextPc_roundtrip' c.pc d.size
    have hfent : (s.fifos.get fid).entries = v :: rest := hfeq ▸ hent
    have hrdbl : (s.fifos.get fid).readable = true := by simp [BioFifo.readable, hfent]
    have hpk : (s.fifos.get fid).peek = v := by
      cases hf : s.fifos.get fid with | mk es lr =>
        simp only [hf] at hfent; simp [BioFifo.peek, hfent]
    have hrb : checkArchReadBlock c s (.ADDI rd (fifoReg fid) (.int64 0)) = none := by
      unfold checkArchReadBlock archFifoRdMask archEventRd
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        unfold fifoReg opSrcRegs fifoMaskOfReg firstEmptyFifo
        simp only [hrdbl, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rfl
    have hpop : popMaskedFifos s (archFifoRdMask (.ADDI rd (fifoReg fid) (.int64 0))) =
        { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 } := by
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        cases s; unfold archFifoRdMask opSrcRegs fifoReg fifoMaskOfReg popMaskedFifos
        simp [Vec4.set, Vec4.get]
    have hgetf : (archEvalRegs cid c s e (.ADDI rd (fifoReg fid) (.int64 0))).get (fifoReg fid) =
      v := by
      unfold archEvalRegs
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [opSrcRegs, fifoReg, Reg.toNat, ge_iff_le,
          show (16 : Nat) ≤ 16 by decide, show (16 : Nat) ≤ 17 by decide,
          show (16 : Nat) ≤ 18 by decide, show (16 : Nat) ≤ 19 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]
        exact hpk
    have hrdBeq : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
    have hcw : ∀ s', checkWriteBlock s' e rd = none := fun s' => by
      cases rd <;> first | exact absurd hrdSc (by decide) | rfl
    have hdw : ∀ (s' : BioSharedState) (w : BitVec 32),
        applyDeviceWrite c s' rd w =
          (match rd with
            | .x26 => { c with gpioMask := w }
            | .x27 => { c with eventMask := w }
            | _    => { c with regs := c.regs.set rd w }, s') := fun s' w => by
      cases rd <;> first | exact absurd rfl hrd0 | exact absurd hrdSc (by decide) | rfl
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp]
    simp only [hrdBeq, Bool.false_eq_true, ↓reduceIte, MachineData.setReg, evalBioEffects,
      ConstExpr.interp!, isFenceOp, hgetf, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      BitVec.add_zero, Option.map_some, RegFile.get_set_same _ hrd0, hpc, hcw, hdw,
      setScratchRegPc]
    cases rd <;> first | exact absurd rfl hrd0 | exact absurd hrdSc (by decide) | rfl
  exact coreIoExec_of_clean_step' hnt hnp hdec hwf
    (fun g => by rw [hop]; exact hstep { sh with gpio := g } _ rfl)
    (noQuantum_of_clean' hnt hnp hdec hwf (by rw [hop]; exact hstep sh _ rfl))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)
    (fun e g => by dsimp only; rw [hop, hstep { sh with gpio := g } e rfl, hstep sh e rfl])

/-! ## 3. `BioKrakenRelScratch` Preservation Across Single IO Steps -/

private theorem pc_next_even {pc : BitVec 32} (hev : pc.getLsbD 0 = false) (sz : Nat)
    (hsz : sz = 2 ∨ sz = 4) :
    (((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32) = pc + BitVec.ofNat 32 sz ∧
    (pc + BitVec.ofNat 32 sz).getLsbD 0 = false := by
  have hev' : (pc + BitVec.ofNat 32 sz).getLsbD 0 = false := by
    rcases hsz with rfl | rfl <;> wnf_bv
  rw [and_not_one_eq_self_of_even' hev, and_not_one_eq_self_of_even' hev']
  exact ⟨rfl, hev'⟩

theorem bioKrakenRelScratch_update_fifo_pc {cid : CoreId} {img : ByteArray} {base : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {fid : FifoId} {f' : BioFifo} {nextPc : BitVec 32}
    (hrel : BioKrakenRelScratch cid img base c sh ks)
    (hev : nextPc.getLsbD 0 = false) :
    BioKrakenRelScratch cid img base { c with pc := nextPc }
      { sh with fifos := sh.fifos.set fid f' }
      { ks with pc := Int64.ofBitVec (nextPc.zeroExtend 64) } :=
  { notTrapped := hrel.notTrapped, noPending := hrel.noPending, pcEven := hev, pcEq := rfl,
    regsEq := hrel.regsEq, memEq := hrel.memEq, memDom := hrel.memDom,
    codeEq := hrel.codeEq, codeDisj := hrel.codeDisj,
    x26Eq := hrel.x26Eq, x27Eq := hrel.x27Eq }

theorem bioKrakenRelScratch_update_fifo_reg {cid : CoreId} {img : ByteArray} {base : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {fid : FifoId} {f' : BioFifo} {nextPc v : BitVec 32} {rd : Reg}
    (hrel : BioKrakenRelScratch cid img base c sh ks)
    (hev : nextPc.getLsbD 0 = false) (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true) :
    BioKrakenRelScratch cid img base (setScratchRegPc c nextPc rd v)
      { sh with fifos := sh.fifos.set fid f' }
      { data := { ks.data with regs := ks.data.regs.set rd v },
        pc := Int64.ofBitVec (nextPc.zeroExtend 64) } := by
  have hregs : ∀ r : Reg, r.toNat < 16 →
      (ks.data.regs.set rd v).get r = (setScratchRegPc c nextPc rd v).regs.get r := by
    intro r hr
    by_cases heq : r = rd
    · subst heq
      have hsc : r ≠ .x26 ∧ r ≠ .x27 := by
        constructor <;> (intro h; subst h; exact absurd hr (by decide))
      have hset : (setScratchRegPc c nextPc r v).regs = c.regs.set r v := by
        cases r <;> first | exact absurd rfl hsc.1 | exact absurd rfl hsc.2 | rfl
      rw [hset, RegFile.get_set_same _ hrd0, BioRegs.get_set_same _ hrd0 hr]
    · have hne : rd ≠ r := Ne.symm heq
      rw [RegFile.get_set_of_ne _ hne]
      cases rd <;> first
        | exact absurd rfl hrd0
        | exact absurd hrdSc (by decide)
        | (dsimp only [setScratchRegPc]; exact hrel.regsEq r hr)
        | (dsimp only [setScratchRegPc]; rw [BioRegs.get_set_of_ne _ hne]; exact hrel.regsEq r hr)
  have hx26 : (ks.data.regs.set rd v).get .x26 = (setScratchRegPc c nextPc rd v).gpioMask := by
    cases rd <;> first
      | exact absurd rfl hrd0
      | exact absurd hrdSc (by decide)
      | (dsimp only [setScratchRegPc]; rw [RegFile.get_set_same _ (by decide)])
      | (dsimp only [setScratchRegPc]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hrel.x26Eq)
  have hx27 : (ks.data.regs.set rd v).get .x27 = (setScratchRegPc c nextPc rd v).eventMask := by
    cases rd <;> first
      | exact absurd rfl hrd0
      | exact absurd hrdSc (by decide)
      | (dsimp only [setScratchRegPc]; rw [RegFile.get_set_same _ (by decide)])
      | (dsimp only [setScratchRegPc]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hrel.x27Eq)
  exact ⟨⟨(by cases rd <;> exact hrel.notTrapped), (by cases rd <;> exact hrel.noPending),
    (by cases rd <;> exact hev), (by cases rd <;> rfl), hregs, hrel.memEq, hrel.memDom,
    hrel.codeEq, hrel.codeDisj⟩, hx26, hx27⟩

/-- Ready-to-chain 1-step FIFO push (`mv x(16+fid), rs`, ANY `isRv32eScratchReg rs`). -/
theorem step_pushFifo {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 sz : Nat} {fid : FifoId} {rs : Reg}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c sh ks)
    (hpc : c.pc = BitVec.ofNat 32 (2 * h0)) (hsz : sz = 2 ∨ sz = 4)
    (hchk : checkBioInsnAt (c23TextWords cid) h0 sz (.ADD (fifoReg fid) .x0 rs) = true)
    (hrs : isRv32eScratchReg rs = true)
    (hw : (sh.fifos.get fid).writable = true) :
    let v := ks.data.regs.get rs
    let nextPc := BitVec.ofNat 32 (2 * h0 + sz)
    let c' := { c with pc := nextPc }
    let sh' := { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
    let ks' := { ks with pc := pcAt 0#32 (2 * h0 + sz) }
    (∀ clk : BitVec 30,
      CoreIoExec cid c sh [clk] c' sh' [.fifoPush fid v] [BitVec.ofNat 32 (2 * h0)]) ∧
    BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' := by
  obtain ⟨d, hdec, hwf, hdsz, hdop⟩ := bioDecode_of_checkBioInsnAt hrel hpc hchk
  have ⟨hnext, hev⟩ := pc_next_even hrel.pcEven sz hsz
  have hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * h0 + sz) := by
    rw [hdsz, hnext, hpc, ← BitVec.ofNat_add]
  have hev' : (BitVec.ofNat 32 (2 * h0 + sz)).getLsbD 0 = false := by
    rw [hpc, ← BitVec.ofNat_add] at hev; exact hev
  have hpcAt : pcAt 0#32 (2 * h0 + sz) =
      Int64.ofBitVec ((BitVec.ofNat 32 (2 * h0 + sz)).zeroExtend 64) := by
    unfold pcAt; rw [BitVec.zero_add]
  have hvEq : getScratchReg c rs = ks.data.regs.get rs := getScratchReg_eq_ks hrel hrs
  refine ⟨fun clk => ?_, hpcAt ▸ bioKrakenRelScratch_update_fifo_pc hrel hev'⟩
  by_cases h16 : rs.toNat < 16
  · have h := coreIoExec_cmv_pushFifo clk hrel.notTrapped hrel.noPending hdec hwf hdop h16 hw
    have hrEq : c.regs.get rs = ks.data.regs.get rs := (hrel.regsEq rs h16).symm
    dsimp only at h ⊢
    rwa [hnextEq, hrEq, hpc] at h
  · have hsc : rs = .x26 ∨ rs = .x27 := by
      cases rs <;> first | exact absurd hrs (by decide) | exact absurd (by decide) h16 |
        exact Or.inl rfl | exact Or.inr rfl
    have h := coreIoExec_cmv_pushFifo_scratch clk hrel.notTrapped hrel.noPending hdec hwf hdop hsc
      hw
    dsimp only at h ⊢
    rwa [hnextEq, hvEq, hpc] at h

/-- Ready-to-chain 1-step FIFO pop-add (`ADD rd, rs1, x(16+fid)`, `rs1 < 16`, `rd` scratch ≠ x0). -/
theorem step_popFifo_add {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 sz : Nat} {fid : FifoId} {rd rs1 : Reg}
    {v : BitVec 32} {rest : List (BitVec 32)}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c sh ks)
    (hpc : c.pc = BitVec.ofNat 32 (2 * h0)) (hsz : sz = 2 ∨ sz = 4)
    (hchk : checkBioInsnAt (c23TextWords cid) h0 sz (.ADD rd rs1 (fifoReg fid)) = true)
    (hrs1 : rs1.toNat < 16) (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let val := ks.data.regs.get rs1 + v
    let nextPc := BitVec.ofNat 32 (2 * h0 + sz)
    let c' := setScratchRegPc c nextPc rd val
    let sh' := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    let ks' := { data := { ks.data with regs := ks.data.regs.set rd val },
                 pc := pcAt 0#32 (2 * h0 + sz) }
    (∀ clk : BitVec 30,
      CoreIoExec cid c sh [clk] c' sh' [.fifoPop fid v] [BitVec.ofNat 32 (2 * h0)]) ∧
    BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' := by
  obtain ⟨d, hdec, hwf, hdsz, hdop⟩ := bioDecode_of_checkBioInsnAt hrel hpc hchk
  have ⟨hnext, hev⟩ := pc_next_even hrel.pcEven sz hsz
  have hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * h0 + sz) := by
    rw [hdsz, hnext, hpc, ← BitVec.ofNat_add]
  have hev' : (BitVec.ofNat 32 (2 * h0 + sz)).getLsbD 0 = false := by
    rw [hpc, ← BitVec.ofNat_add] at hev; exact hev
  have hpcAt : pcAt 0#32 (2 * h0 + sz) =
      Int64.ofBitVec ((BitVec.ofNat 32 (2 * h0 + sz)).zeroExtend 64) := by
    unfold pcAt; rw [BitVec.zero_add]
  have hrsEq : c.regs.get rs1 = ks.data.regs.get rs1 := (hrel.regsEq rs1 hrs1).symm
  refine ⟨fun clk => ?_, hpcAt ▸ bioKrakenRelScratch_update_fifo_reg hrel hev' hrd0 hrdSc⟩
  have h := coreIoExec_add_popFifo clk hrel.notTrapped hrel.noPending hdec hwf hdop
    hrs1 hrd0 hrdSc hent
  dsimp only at h ⊢
  rwa [hnextEq, hrsEq, hpc] at h

/-- Ready-to-chain 1-step 4B FIFO pop-move (`ADDI rd, x(16+fid), 0`, `rd` scratch ≠ x0). -/
theorem step_popFifo_addi {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 : Nat} {fid : FifoId} {rd : Reg}
    {v : BitVec 32} {rest : List (BitVec 32)}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c sh ks)
    (hpc : c.pc = BitVec.ofNat 32 (2 * h0))
    (hchk : checkBioInsnAt (c23TextWords cid) h0 4 (.ADDI rd (fifoReg fid) (.int64 0)) = true)
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let nextPc := BitVec.ofNat 32 (2 * h0 + 4)
    let c' := setScratchRegPc c nextPc rd v
    let sh' := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    let ks' := { data := { ks.data with regs := ks.data.regs.set rd v },
                 pc := pcAt 0#32 (2 * h0 + 4) }
    (∀ clk : BitVec 30,
      CoreIoExec cid c sh [clk] c' sh' [.fifoPop fid v] [BitVec.ofNat 32 (2 * h0)]) ∧
    BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' := by
  obtain ⟨d, hdec, hwf, hdsz, hdop⟩ := bioDecode_of_checkBioInsnAt hrel hpc hchk
  have ⟨hnext, hev⟩ := pc_next_even hrel.pcEven 4 (Or.inr rfl)
  have hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * h0 + 4) := by
    rw [hdsz, hnext, hpc, ← BitVec.ofNat_add]
  have hev' : (BitVec.ofNat 32 (2 * h0 + 4)).getLsbD 0 = false := by
    rw [hpc, ← BitVec.ofNat_add] at hev; exact hev
  have hpcAt : pcAt 0#32 (2 * h0 + 4) =
      Int64.ofBitVec ((BitVec.ofNat 32 (2 * h0 + 4)).zeroExtend 64) := by
    unfold pcAt; rw [BitVec.zero_add]
  refine ⟨fun clk => ?_, hpcAt ▸ bioKrakenRelScratch_update_fifo_reg hrel hev' hrd0 hrdSc⟩
  have h := coreIoExec_addi_popFifo clk hrel.notTrapped hrel.noPending hdec hwf hdop
    hrd0 hrdSc hent
  dsimp only at h ⊢
  rwa [hnextEq, hpc] at h

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
