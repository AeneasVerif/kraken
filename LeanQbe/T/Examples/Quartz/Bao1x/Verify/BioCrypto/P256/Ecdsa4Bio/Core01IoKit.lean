/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.SharedDivsteps
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 0 & Core 1 Mixed Pure + BIO IO Stepping Kit (`Ecdsa4Bio.Core01IoKit`)

Provides reusable mixed `CoreIoExec` + `BioKrakenRelScratch` stepping lemmas for
`p256_4core_c0` and `p256_4core_c1`:
1. `.text` slicing (`c01TextBytes cid`) disjoint from `.rodata` and stack.
2. `O(1)` IO instruction checker `checkBioInsnAt` + `bioDecode_of_checkBioInsnAt`.
3. `coreIoExec_cmv_pushFifo_scratch` (supports `x26`/`x27` used in `fe_mul`) and
   `coreIoExec_addi_popFifo` (`ADDI rd (fifoReg fid) 0` used in `fe_mul`).
4. `BioKrakenRelScratch`-preserving 1-step IO rules (`step_pushFifo`, `step_popFifo_add`,
   `step_popFifo_addi`, `step_sw_popFifo`, `step_lw_pushFifo`, `step_evWrite`,
   `step_evWait`, `step_clkRead`).
5. Fetch-pure CT lifter `coreIoExec_of_kraken_ct_fetchPure` + subimage lifter
   `coreIoExec_of_subimage_ct_fetchPure` (lifts any `byteStepCT` theorem directly into
   `CoreIoExec` + `BioKrakenRelScratch` on `c01TextBytes cid`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `.text` Image Slicing & `O(1)` IO Decoder -/

/-- Exact `.text` word count (before `.rodata`) for each 4-core ECDSA core. -/
def c01TextWordCount (cid : CoreId) : Nat :=
  match cid.val with
  | 0 => 658
  | 1 => 642
  | 2 => 640
  | _ => 659

/-- Exact `.text` word slice `[0, rodata_base)` of core `cid`. -/
def c01TextWords (cid : CoreId) : List (BitVec 32) :=
  (ecdsa4ImemWords cid).take (c01TextWordCount cid)

/-- Exact `.text` byte image `[0, rodata_base)` of core `cid`, disjoint from `.rodata`/stack. -/
def c01TextBytes (cid : CoreId) : ByteArray :=
  wordsToByteArray (c01TextWords cid)

theorem c01TextWords_length (cid : CoreId) :
    (c01TextWords cid).length = c01TextWordCount cid := by
  simp only [c01TextWords, List.length_take, ecdsa4ImemWords_length, c01TextWordCount]
  rcases cid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp only; omega

theorem c01TextBytes_size (cid : CoreId) :
    (c01TextBytes cid).size = 4 * c01TextWordCount cid := by
  rw [c01TextBytes, wordsToByteArray_size, c01TextWords_length]

theorem c01Words_fit (cid : CoreId) :
    (0#32 : BitVec 32).toNat + 4 * (ecdsa4ImemWords cid).length ≤ 2 ^ 32 := by
  rw [ecdsa4ImemWords_length]
  rcases cid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp only; decide

theorem c01TextWords_fit (cid : CoreId) :
    4 * (c01TextWords cid).length ≤ 2 ^ 32 := by
  rw [c01TextWords_length, c01TextWordCount]
  rcases cid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp only; decide

theorem c01TextBytes_subimage (cid : CoreId) :
    SubImageAt (ecdsa4Bytes cid) (c01TextBytes cid) 0#32 0#32 := by
  have hbytes : ecdsa4Bytes cid = wordsToByteArray (ecdsa4ImemWords cid) := by
    unfold ecdsa4Bytes wordsToByteArray
    rfl
  rw [hbytes]
  exact subImageAt_of_wordSlice (w0 := 0)
    (by
      rw [ecdsa4ImemWords_length]
      rcases cid with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp only; decide)
    (by
      rw [c01TextWords_length, ecdsa4ImemWords_length, c01TextWordCount]
      rcases cid with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp only; omega)
    (by simp [c01TextWords])

theorem bioCodeMatchesImage_of_subimage {cid : CoreId} {sh : BioSharedState}
    {big sub : ByteArray} {bigBase subBase : BitVec 32}
    (hmatch : bioCodeMatchesImage cid sh big bigBase)
    (hsub : SubImageAt big sub bigBase subBase) :
    bioCodeMatchesImage cid sh sub subBase := by
  have hfitBig := hmatch.1
  have hlo := hsub.2.1
  have hhi := hsub.2.2.1
  have hadd : ∀ i, i < sub.size →
      subBase + BitVec.ofNat 32 i =
        bigBase + BitVec.ofNat 32 (subBase.toNat - bigBase.toNat + i) := fun i hi => by
    apply BitVec.eq_of_toNat_eq
    have hlt1 : subBase.toNat - bigBase.toNat + i < 2 ^ 32 := by
      have := subBase.isLt
      have := bigBase.isLt
      omega
    have hlt2 : i < 2 ^ 32 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
    congr 1
    omega
  refine ⟨by omega, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hadd i hi]
    exact hmatch.2.1 _ (by omega)
  · rw [hadd i hi, hmatch.2.2 _ (by omega)]
    exact congrArg UInt8.toBitVec (hsub.2.2.2 i hi)

theorem c01_bioCodeMatchesText {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) (ecdsa4Img cid)) :
    bioCodeMatchesImage cid sh (c01TextBytes cid) 0#32 :=
  bioCodeMatchesImage_of_subimage (ecdsa4_bioCodeMatchesImage him) (c01TextBytes_subimage cid)

/-- Decidable check that halfword `h0` of `ws` decodes under `bioDecode` to a well-formed
instruction of byte-length `sz` and operation `op`. -/
def checkBioInsnAt (ws : List (BitVec 32)) (h0 sz : Nat) (op : Operation) : Bool :=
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
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hev
    omega
  have hbit1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
    rw [hbit1]
    have hex : (a.extractLsb' 0 2).toNat = a.toNat % 4 := by simp [BitVec.extractLsb']
    rw [hex]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
    rw [hbit1]
    have ha := a.isLt
    have hex : ((a + 1#32).extractLsb' 0 2).toNat = (a.toNat + 1) % 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
      omega
    rw [hex]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  unfold bioReadHalf bioReadByte
  rw [hw, hl0, hl1]
  cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)

private theorem bioFetchHalf_eq_readU16LE {cid : CoreId} {sh : BioSharedState}
    {ws : List (BitVec 32)} {h0 : Nat}
    (hmatch : bioCodeMatchesImage cid sh (wordsToByteArray ws) 0#32)
    (hfit : 4 * ws.length ≤ 2 ^ 32) (hh0 : h0 < 2 * ws.length) :
    bioFetchHalf cid sh (BitVec.ofNat 32 (2 * h0)) =
      (wordsToHalfwords ws)[h0]'(by rw [wordsToHalfwords_length]; exact hh0) := by
  have hlt : 2 * h0 < 2 ^ 32 := by omega
  have hev : (BitVec.ofNat 32 (2 * h0)).getLsbD 0 = false := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    rw [Nat.mod_eq_of_lt hlt]
    omega
  unfold bioFetchHalf
  rw [bioReadHalf_even_eq cid sh _ hev]
  have hb0 := hmatch.2.2 (2 * h0) (by rw [wordsToByteArray_size]; omega)
  have hb1 := hmatch.2.2 (2 * h0 + 1) (by rw [wordsToByteArray_size]; omega)
  simp only [BitVec.zero_add] at hb0 hb1
  have hadd1 : BitVec.ofNat 32 (2 * h0) + 1#32 = BitVec.ofNat 32 (2 * h0 + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hadd1, hb0, hb1]
  have hru := readU16LE_wordsToByteArray ws h0 hh0
  rw [← hru]
  unfold readU16LE
  have hsz : 2 * h0 + 1 < (wordsToByteArray ws).size := by rw [wordsToByteArray_size]; omega
  simp [byteAt, hsz, show 2 * h0 < (wordsToByteArray ws).size by omega]

private theorem bioFetchWord32_eq_readU32LE {cid : CoreId} {sh : BioSharedState}
    {ws : List (BitVec 32)} {h0 : Nat}
    (hmatch : bioCodeMatchesImage cid sh (wordsToByteArray ws) 0#32)
    (hfit : 4 * ws.length ≤ 2 ^ 32) (hh0 : h0 + 1 < 2 * ws.length) :
    bioFetchWord32 cid sh (BitVec.ofNat 32 (2 * h0)) =
      ((wordsToHalfwords ws)[h0 + 1]'(by rw [wordsToHalfwords_length]; exact hh0)) ++
      ((wordsToHalfwords ws)[h0]'(by rw [wordsToHalfwords_length]; omega)) := by
  have h2 : BitVec.ofNat 32 (2 * h0) + 2#32 = BitVec.ofNat 32 (2 * (h0 + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold bioFetchWord32
  rw [h2]
  have hlo := bioFetchHalf_eq_readU16LE hmatch hfit (by omega : h0 < 2 * ws.length)
  have hhi := bioFetchHalf_eq_readU16LE hmatch hfit hh0
  unfold bioFetchHalf at hlo hhi
  rw [hlo, hhi]

/-- Extract `bioDecode = some d`, `d.size = sz`, `d.instr.op = op`, and `bioWellFormedInstr d`
from `checkBioInsnAt ws h0 sz op = true`. -/
theorem bioDecode_of_checkBioInsnAt {cid : CoreId} {sh : BioSharedState}
    {ws : List (BitVec 32)} {h0 sz : Nat} {op : Operation}
    (hmatch : bioCodeMatchesImage cid sh (wordsToByteArray ws) 0#32)
    (hfit : 4 * ws.length ≤ 2 ^ 32)
    (hchk : checkBioInsnAt ws h0 sz op = true) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf cid sh (BitVec.ofNat 32 (2 * h0)))
        (bioFetchWord32 cid sh (BitVec.ofNat 32 (2 * h0))) = some d ∧
      d.size = sz ∧ d.instr.op = op ∧ bioWellFormedInstr d = true := by
  unfold checkBioInsnAt at hchk
  cases hdrop : (wordsToHalfwords ws).drop h0 with
  | nil => rw [hdrop] at hchk; cases hchk
  | cons lo rest =>
    rw [hdrop] at hchk
    have hlenDrop : ((wordsToHalfwords ws).drop h0).length = 2 * ws.length - h0 := by
      rw [List.length_drop, wordsToHalfwords_length]
    have hh0 : h0 < 2 * ws.length := by
      have := congrArg List.length hdrop
      rw [hlenDrop] at this
      simp at this
      omega
    have hloEq : lo = (wordsToHalfwords ws)[h0]'(by rw [wordsToHalfwords_length]; exact hh0) := by
      have h1 := congrArg (fun l => l[0]?) hdrop
      rw [List.getElem?_drop, Nat.add_zero,
        List.getElem?_eq_getElem (by rw [wordsToHalfwords_length]; exact hh0)] at h1
      exact (Option.some.inj h1).symm
    have hfh := bioFetchHalf_eq_readU16LE hmatch hfit hh0
    rw [← hloEq] at hfh
    by_cases h32 : (lo.extractLsb' 0 2 == 3#2) = true
    · simp only [h32, ↓reduceIte] at hchk
      cases rest with
      | nil => cases hchk
      | cons hi tl =>
        dsimp only at hchk
        have hh1 : h0 + 1 < 2 * ws.length := by
          have := congrArg List.length hdrop
          rw [hlenDrop] at this
          simp at this
          omega
        have hhiEq : hi = (wordsToHalfwords ws)[h0 + 1]'(by
          rw [wordsToHalfwords_length]; exact hh1) := by
          have h1 := congrArg (fun l => l[1]?) hdrop
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at h1
          rw [List.getElem?_drop,
            List.getElem?_eq_getElem (by rw [wordsToHalfwords_length]; exact hh1)] at h1
          exact (Option.some.inj h1).symm
        have hfw := bioFetchWord32_eq_readU32LE hmatch hfit hh1
        rw [← hloEq, ← hhiEq] at hfw
        cases hdec : bioDecode lo (hi ++ lo) with
        | none => rw [hdec] at hchk; cases hchk
        | some d =>
          rw [hdec, Bool.and_eq_true, decide_eq_true_eq] at hchk
          exact ⟨d, by rw [hfh, hfw, hdec], hchk.1.1, hchk.1.2, hchk.2⟩
    · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hchk
      have hbio16 : ∀ w32 : BitVec 32, bioDecode lo w32 = bioDecode lo (0#16 ++ lo) := fun w32 => by
        unfold bioDecode
        simp [h32]
      cases hdec : bioDecode lo (0#16 ++ lo) with
      | none => rw [hdec] at hchk; cases hchk
      | some d =>
        rw [hdec, Bool.and_eq_true, decide_eq_true_eq] at hchk
        exact ⟨d, by rw [hfh, hbio16, hdec], hchk.1.1, hchk.1.2, hchk.2⟩

/-! ## 2. Scratch Register Read & Extended 1-Step BIO IO Rules (`x26`/`x27` Push, `ADDI` Pop) -/

/-- Read `x0..x15`, `x26` (`gpioMask`), or `x27` (`eventMask`) from `BioCoreState`. -/
def getScratchReg (c : BioCoreState) : Reg → BitVec 32
  | .x26 => c.gpioMask
  | .x27 => c.eventMask
  | r    => c.regs.get r

theorem getScratchReg_eq_ks {cid : CoreId} {img : ByteArray} {base : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch cid img base c sh ks)
    {r : Reg} (hr : isRv32eScratchReg r = true) :
    getScratchReg c r = ks.data.regs.get r := by
  cases r with
  | x26 => exact hrel.x26Eq.symm
  | x27 => exact hrel.x27Eq.symm
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    dsimp only [getScratchReg]
    refine (hrel.regsEq _ ?_).symm
    decide
  | _ => exact absurd hr (by decide)

private theorem nextPc_roundtrip' (pc : BitVec 32) (sz : Nat) :
    (Int64.toBitVec (Int64.ofBitVec
      (((pc &&& ~~~1#32) + BitVec.ofNat 32 sz &&& ~~~1#32).zeroExtend 64))).setWidth 32
      &&& ~~~1#32 = ((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

private theorem fifoMaskOfReg_scratch {r : Reg} (hr : isRv32eScratchReg r = true) :
    fifoMaskOfReg r = 0#4 := by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem reg_scratch_ne_x30 {r : Reg} (hr : isRv32eScratchReg r = true) :
    (r == .x30) = false := by
  cases r <;> first | exact absurd hr (by decide) | rfl

/-- 1-step BIO IO rule for `c.mv x(16+fid), rs` (`ADD (fifoReg fid) .x0 rs`) supporting
ANY scratch register `rs ∈ {x0..x15, x26, x27}` (needed by `fe_mul`!). -/
theorem coreIoExec_cmv_pushFifo_scratch {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD (fifoReg fid) .x0 rs)
    (hrs : isRv32eScratchReg rs = true) (hw : (sh.fifos.get fid).writable = true) :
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
    have hmask : archFifoRdMask (.ADD (fifoReg fid) .x0 rs) = 0#4 := by
      unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [fifoMaskOfReg_scratch hrs]; rfl
    have hev : archEventRd (.ADD (fifoReg fid) .x0 rs) = false := by
      unfold archEventRd; dsimp only [opSrcRegs]
      cases rs <;> first | exact absurd hrs (by decide) | rfl
    have hrb : checkArchReadBlock c s (.ADD (fifoReg fid) .x0 rs) = none := by
      unfold checkArchReadBlock; rw [hmask, hev]
      cases s; rfl
    have hpop : popMaskedFifos s (archFifoRdMask (.ADD (fifoReg fid) .x0 rs)) = s := by
      rw [hmask]; rfl
    have hget0 : (archEvalRegs cid c s e (.ADD (fifoReg fid) .x0 rs)).get .x0 = 0#32 := by
      unfold archEvalRegs; dsimp only [opSrcRegs]
      cases rs with
      | x26 | x27 =>
        simp only [Reg.toNat, ge_iff_le, show ¬((0 : Nat) ≥ 16) by decide,
          show (26 : Nat) ≥ 16 by decide, show (27 : Nat) ≥ 16 by decide, ↓reduceIte]
        rw [RegFile.get_set_of_ne _ (by decide)]
        rfl
      | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
        simp only [Reg.toNat, ge_iff_le, show ¬((0 : Nat) ≥ 16) by decide]
        rfl
      | _ => exact absurd hrs (by decide)
    have hgetrs : (archEvalRegs cid c s e (.ADD (fifoReg fid) .x0 rs)).get rs =
        getScratchReg c rs := by
      unfold archEvalRegs; dsimp only [opSrcRegs]
      cases rs with
      | x26 =>
        simp only [Reg.toNat, ge_iff_le, show (26 : Nat) ≥ 16 by decide,
          show ¬((0 : Nat) ≥ 16) by decide, ↓reduceIte]
        rw [RegFile.get_set_same (r := .x26) _ (by decide)]
        rfl
      | x27 =>
        simp only [Reg.toNat, ge_iff_le, show (27 : Nat) ≥ 16 by decide,
          show ¬((0 : Nat) ≥ 16) by decide, ↓reduceIte]
        rw [RegFile.get_set_same (r := .x27) _ (by decide)]
        rfl
      | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
        simp only [Reg.toNat, ge_iff_le, getScratchReg]
        refine BioRegs.toRegFile_get_lt16 _ ?_
        decide
      | _ => exact absurd hrs (by decide)
    have hw' : (s.fifos.get fid).writable = true := hfeq ▸ hw
    have hfidNe : fifoReg fid ≠ .x0 := by
      rcases fid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp [fifoReg]
    have hfidBeq : (fifoReg fid == .x0) = false := by
      rcases fid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    unfold stepCoreCleanOp
    rw [hrb, hpop]
    dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp,
      MachineData.setReg, evalBioEffects]
    rw [hget0, hgetrs]
    simp only [BitVec.zero_add, hfidBeq, Bool.false_eq_true, ↓reduceIte,
      Option.map_some, isFenceOp, hpc, RegFile.get_set_same _ hfidNe]
    rcases fid with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [fifoReg, checkWriteBlock, hw', applyDeviceWrite]
      rfl
  have hnoq : NoQuantumAccess cid c sh :=
    noQuantumAccess_of_stepCore_nonQuantum cid c sh 0#30
      (by
        rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hop,
        hstep sh _ rfl]; intro h; cases h)
      (by
        rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hop,
        hstep sh _ rfl]; intro h; cases h)
  have hclean : ∀ g e, stepCore cid c { sh with gpio := g } e =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
       { sh with gpio := g, fifos :=
         sh.fifos.set fid ((sh.fifos.get fid).push (getScratchReg c rs)) },
       .stepped) := fun g e => by
    rw [stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } e hnt hnp hdec hwf, hop]
    exact hstep { sh with gpio := g } e rfl
  exact CoreIoExec.single
    (by
      rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hop,
      hstep sh _ rfl]; exact ⟨rfl, rfl⟩)
    hnt hnoq
    (fun e g => by
      dsimp only
      rw [hclean g e, hclean sh.gpio e])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for `ADDI rd, x(16+fid), 0` (used in `fe_mul` at `0x3ec` and `0x43c`). -/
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
      cases hf : s.fifos.get fid with
      | mk es lr => simp only [hf] at hfent; simp [BioFifo.peek, hfent]
    have hmask : archFifoRdMask (.ADDI rd (fifoReg fid) (.int64 0)) =
        fifoMaskOfReg (fifoReg fid) := by
      unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [BitVec.or_zero]
    have hev : archEventRd (.ADDI rd (fifoReg fid) (.int64 0)) = false := by
      unfold archEventRd; dsimp only [opSrcRegs]
      rcases fid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have hrb : checkArchReadBlock c s (.ADDI rd (fifoReg fid) (.int64 0)) = none := by
      unfold checkArchReadBlock; rw [hmask, hev]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        unfold fifoReg fifoMaskOfReg firstEmptyFifo
        simp only [hrdbl, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl
    have hpop : popMaskedFifos s (archFifoRdMask (.ADDI rd (fifoReg fid) (.int64 0))) =
        { s with fifos := s.fifos.set fid (s.fifos.get fid).pop.2 } := by
      rw [hmask]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        cases s; unfold fifoReg fifoMaskOfReg popMaskedFifos; simp [Vec4.set, Vec4.get]
    have hgetF : (archEvalRegs cid c s e (.ADDI rd (fifoReg fid) (.int64 0))).get (fifoReg fid) =
      v := by
      unfold archEvalRegs; dsimp only [opSrcRegs]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [fifoReg, Reg.toNat, ge_iff_le, show (16 : Nat) ≤ 16 by decide,
          show (16 : Nat) ≤ 17 by decide, show (16 : Nat) ≤ 18 by decide,
          show (16 : Nat) ≤ 19 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]
        exact hpk
    have hrdNE : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd0 | rfl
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
    dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp, ConstExpr.interp!,
      Config.bits, Xlen.bits, MachineData.setReg, evalBioEffects]
    rw [hgetF]
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
      hrdNE, Bool.false_eq_true, ↓reduceIte, Option.map_some, isFenceOp, hpc,
      RegFile.get_set_same _ hrd0, hcw, hdw, setScratchRegPc]
    cases rd <;> first | exact absurd rfl hrd0 | exact absurd hrdSc (by decide) | rfl
  have hnoq : NoQuantumAccess cid c sh :=
    noQuantumAccess_of_stepCore_nonQuantum cid c sh 0#30
      (by
        rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hop,
        hstep sh _ rfl]; intro h; cases h)
      (by
        rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hop,
        hstep sh _ rfl]; intro h; cases h)
  have hclean : ∀ g e, stepCore cid c { sh with gpio := g } e =
      (setScratchRegPc c (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32) rd v,
       { sh with gpio := g, fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 },
       .stepped) := fun g e => by
    rw [stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } e hnt hnp hdec hwf, hop]
    exact hstep { sh with gpio := g } e rfl
  exact CoreIoExec.single
    (by
      rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, hop,
      hstep sh _ rfl]; exact ⟨rfl, rfl⟩)
    hnt hnoq
    (fun e g => by
      dsimp only
      rw [hclean g e, hclean sh.gpio e])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-! ## 3. `BioKrakenRelScratch`-Preserving 1-Step BIO IO Wrappers -/

private theorem nextPc_even_of_even {pc : BitVec 32} (_hev : pc.getLsbD 0 = false)
    {sz : Nat} (_hsz : sz % 2 = 0) :
    (((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32).getLsbD 0 = false := by
  simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not]
  wnf_omega

private theorem pc_and_not1_of_even {pc : BitVec 32} (hev : pc.getLsbD 0 = false) :
    pc &&& ~~~1#32 = pc := by
  have h0 : pc.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hev
    omega
  wnf_omega

private theorem nextPc_eq_add_of_even {pc : BitVec 32} (hev : pc.getLsbD 0 = false)
    {sz : Nat} (hsz : sz % 2 = 0) :
    ((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 = pc + BitVec.ofNat 32 sz := by
  rw [pc_and_not1_of_even hev]
  have h0 : pc.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hev
    omega
  have ha := pc.isLt
  have h2 : (pc + BitVec.ofNat 32 sz).toNat % 2 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  generalize pc + BitVec.ofNat 32 sz = q at h2 ⊢
  wnf_omega

theorem bioKrakenRelScratch_update_fifo_pc {cid : CoreId} {img : ByteArray} {base : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {fid : FifoId} {f' : BioFifo} {pc' : BitVec 32}
    (hrel : BioKrakenRelScratch cid img base c sh ks)
    (hev' : pc'.getLsbD 0 = false) :
    BioKrakenRelScratch cid img base { c with pc := pc' }
      { sh with fifos := sh.fifos.set fid f' }
      { ks with pc := Int64.ofBitVec (pc'.zeroExtend 64) } :=
  { notTrapped := hrel.notTrapped
    noPending := hrel.noPending
    pcEq := rfl
    pcEven := hev'
    regsEq := hrel.regsEq
    memEq := hrel.memEq
    memDom := hrel.memDom
    codeEq := hrel.codeEq
    codeDisj := hrel.codeDisj
    x26Eq := hrel.x26Eq
    x27Eq := hrel.x27Eq }

private theorem bioRegs_get_set_eq (regs : BioRegs) (r : Reg) (hr0 : r ≠ .x0) (hr16 : r.toNat < 16)
    (v : BitVec 32) : (regs.set r v).get r = v := by
  cases r <;> first | exact absurd hr0 (by decide) | exact absurd hr16 (by decide) | rfl

private theorem bioRegs_get_set_ne (regs : BioRegs) {r₁ r₂ : Reg} (hne : r₁ ≠ r₂) (v : BitVec 32) :
    (regs.set r₁ v).get r₂ = regs.get r₂ := by
  cases r₁ <;> cases r₂ <;> first | exact absurd rfl hne | rfl

theorem bioKrakenRelScratch_update_fifo_reg {cid : CoreId} {img : ByteArray} {base : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {fid : FifoId} {f' : BioFifo} {pc' : BitVec 32} {rd : Reg} {v : BitVec 32}
    (hrel : BioKrakenRelScratch cid img base c sh ks)
    (hev' : pc'.getLsbD 0 = false) (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true) :
    BioKrakenRelScratch cid img base (setScratchRegPc c pc' rd v)
      { sh with fifos := sh.fifos.set fid f' }
      { data := { ks.data with regs := ks.data.regs.set rd v }
        pc := Int64.ofBitVec (pc'.zeroExtend 64) } := by
  by_cases h26 : rd = .x26
  · subst h26
    exact
      { notTrapped := hrel.notTrapped, noPending := hrel.noPending, pcEq := rfl, pcEven := hev'
        regsEq := fun r hr => by
          rw [RegFile.get_set_of_ne _ (by intro h; subst h; exact absurd hr (by decide))]
          exact hrel.regsEq r hr
        memEq := hrel.memEq, memDom := hrel.memDom, codeEq := hrel.codeEq, codeDisj := hrel.codeDisj
        x26Eq := by rw [RegFile.get_set_same _ (by decide)]; rfl
        x27Eq := by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrel.x27Eq }
  · by_cases h27 : rd = .x27
    · subst h27
      exact
        { notTrapped := hrel.notTrapped, noPending := hrel.noPending, pcEq := rfl, pcEven := hev'
          regsEq := fun r hr => by
            rw [RegFile.get_set_of_ne _ (by intro h; subst h; exact absurd hr (by decide))]
            exact hrel.regsEq r hr
          memEq := hrel.memEq, memDom := hrel.memDom, codeEq := hrel.codeEq,
            codeDisj := hrel.codeDisj
          x26Eq := by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrel.x26Eq
          x27Eq := by rw [RegFile.get_set_same _ (by decide)]; rfl }
    · have hrd16 : rd.toNat < 16 := by
        cases rd <;>
          first | exact absurd rfl h26 | exact absurd rfl h27
                | exact absurd hrdSc (by decide) | decide
      have hsetEq : setScratchRegPc c pc' rd v =
          { c with pc := pc', regs := c.regs.set rd v } := by
        cases rd <;> first | exact absurd rfl h26 | exact absurd rfl h27 | rfl
      rw [hsetEq]
      exact
        { notTrapped := hrel.notTrapped, noPending := hrel.noPending, pcEq := rfl, pcEven := hev'
          regsEq := fun r hr => by
            by_cases hre : r = rd
            · subst hre
              rw [RegFile.get_set_same _ hrd0, bioRegs_get_set_eq _ _ hrd0 hrd16]
            · rw [RegFile.get_set_of_ne _ (Ne.symm hre), bioRegs_get_set_ne _ (Ne.symm hre)]
              exact hrel.regsEq r hr
          memEq := hrel.memEq, memDom := hrel.memDom, codeEq := hrel.codeEq,
            codeDisj := hrel.codeDisj
          x26Eq := by rw [RegFile.get_set_of_ne _ h26]; exact hrel.x26Eq
          x27Eq := by rw [RegFile.get_set_of_ne _ h27]; exact hrel.x27Eq }

/-- 1-step `CoreIoExec` + `BioKrakenRelScratch` rule for `mv x(16+fid), rs` (any scratch `rs`). -/
theorem step_pushFifo {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {fid : FifoId} {rs : Reg} {h0 sz : Nat}
    (hrel : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks)
    (hpc : c.pc = BitVec.ofNat 32 (2 * h0)) (hsz : sz % 2 = 0)
    (hchk : checkBioInsnAt (c01TextWords cid) h0 sz (.ADD (fifoReg fid) .x0 rs) = true)
    (hrs : isRv32eScratchReg rs = true) (hw : (sh.fifos.get fid).writable = true) :
    let v := ks.data.regs.get rs
    let pc' := c.pc + BitVec.ofNat 32 sz
    let c' := { c with pc := pc' }
    let sh' := { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
    let ks' := { ks with pc := Int64.ofBitVec (pc'.zeroExtend 64) }
    (∀ clk : BitVec 30, CoreIoExec cid c sh [clk] c' sh' [.fifoPush fid v] [c.pc]) ∧
    BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' := by
  obtain ⟨d, hdec, hdsz, hdop, hwf⟩ :=
    bioDecode_of_checkBioInsnAt hrel.codeEq (c01TextWords_fit cid) hchk
  have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [pc_and_not1_of_even hrel.pcEven, hpc]
    exact hdec
  have hv : getScratchReg c rs = ks.data.regs.get rs := getScratchReg_eq_ks hrel hrs
  have hpc' : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      c.pc + BitVec.ofNat 32 sz := by
    rw [hdsz]
    exact nextPc_eq_add_of_even hrel.pcEven hsz
  have hev' : (c.pc + BitVec.ofNat 32 sz).getLsbD 0 = false := by
    rw [← hpc']
    exact nextPc_even_of_even hrel.pcEven (hdsz ▸ hsz)
  refine ⟨fun clk => ?_, bioKrakenRelScratch_update_fifo_pc hrel hev'⟩
  have h := coreIoExec_cmv_pushFifo_scratch clk hrel.notTrapped hrel.noPending hdec' hwf hdop hrs hw
  simpa only [hpc', hv] using h

/-- 1-step `CoreIoExec` + `BioKrakenRelScratch` rule for `ADD rd, rs1, x(16+fid)`. -/
theorem step_popFifo_add {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {fid : FifoId} {rd rs1 : Reg} {h0 sz : Nat}
    {v : BitVec 32} {rest : List (BitVec 32)}
    (hrel : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks)
    (hpc : c.pc = BitVec.ofNat 32 (2 * h0)) (hsz : sz % 2 = 0)
    (hchk : checkBioInsnAt (c01TextWords cid) h0 sz (.ADD rd rs1 (fifoReg fid)) = true)
    (hrs1 : rs1.toNat < 16) (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let v' := ks.data.regs.get rs1 + v
    let pc' := c.pc + BitVec.ofNat 32 sz
    let c' := setScratchRegPc c pc' rd v'
    let sh' := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    let ks' := { data := { ks.data with regs := ks.data.regs.set rd v' }
                 pc := Int64.ofBitVec (pc'.zeroExtend 64) }
    (∀ clk : BitVec 30, CoreIoExec cid c sh [clk] c' sh' [.fifoPop fid v] [c.pc]) ∧
    BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' := by
  obtain ⟨d, hdec, hdsz, hdop, hwf⟩ :=
    bioDecode_of_checkBioInsnAt hrel.codeEq (c01TextWords_fit cid) hchk
  have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [pc_and_not1_of_even hrel.pcEven, hpc]
    exact hdec
  have hrs1Eq : c.regs.get rs1 = ks.data.regs.get rs1 := (hrel.regsEq rs1 hrs1).symm
  have hpc' : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      c.pc + BitVec.ofNat 32 sz := by
    rw [hdsz]
    exact nextPc_eq_add_of_even hrel.pcEven hsz
  have hev' : (c.pc + BitVec.ofNat 32 sz).getLsbD 0 = false := by
    rw [← hpc']
    exact nextPc_even_of_even hrel.pcEven (hdsz ▸ hsz)
  refine ⟨fun clk => ?_, bioKrakenRelScratch_update_fifo_reg hrel hev' hrd0 hrdSc⟩
  have h := coreIoExec_add_popFifo clk hrel.notTrapped hrel.noPending hdec' hwf hdop
    hrs1 hrd0 hrdSc hent
  simpa only [hpc', hrs1Eq] using h

/-- 1-step `CoreIoExec` + `BioKrakenRelScratch` rule for `ADDI rd, x(16+fid), 0`. -/
theorem step_popFifo_addi {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {fid : FifoId} {rd : Reg} {h0 sz : Nat}
    {v : BitVec 32} {rest : List (BitVec 32)}
    (hrel : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks)
    (hpc : c.pc = BitVec.ofNat 32 (2 * h0)) (hsz : sz % 2 = 0)
    (hchk : checkBioInsnAt (c01TextWords cid) h0 sz (.ADDI rd (fifoReg fid) (.int64 0)) = true)
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let pc' := c.pc + BitVec.ofNat 32 sz
    let c' := setScratchRegPc c pc' rd v
    let sh' := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    let ks' := { data := { ks.data with regs := ks.data.regs.set rd v }
                 pc := Int64.ofBitVec (pc'.zeroExtend 64) }
    (∀ clk : BitVec 30, CoreIoExec cid c sh [clk] c' sh' [.fifoPop fid v] [c.pc]) ∧
    BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' := by
  obtain ⟨d, hdec, hdsz, hdop, hwf⟩ :=
    bioDecode_of_checkBioInsnAt hrel.codeEq (c01TextWords_fit cid) hchk
  have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [pc_and_not1_of_even hrel.pcEven, hpc]
    exact hdec
  have hpc' : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      c.pc + BitVec.ofNat 32 sz := by
    rw [hdsz]
    exact nextPc_eq_add_of_even hrel.pcEven hsz
  have hev' : (c.pc + BitVec.ofNat 32 sz).getLsbD 0 = false := by
    rw [← hpc']
    exact nextPc_even_of_even hrel.pcEven (hdsz ▸ hsz)
  refine ⟨fun clk => ?_, bioKrakenRelScratch_update_fifo_reg hrel hev' hrd0 hrdSc⟩
  have h := coreIoExec_addi_popFifo clk hrel.notTrapped hrel.noPending hdec' hwf hdop
    hrd0 hrdSc hent
  simpa only [hpc'] using h

/-! ## 4. Fetch-Pure `byteStepCT` → `CoreIoExec` Lifter -/

/-- Fetch-level purity predicate: every PC in `P` that falls inside `(img, baseAddr)` decodes
to a pure RV32E+Zmmul+`{x26, x27}` BIO instruction (never requires purity on unexecuted
mid-32-bit halfwords or IO instructions elsewhere in `.text`!). -/
def PurePcSet (img : ByteArray) (baseAddr : BitVec 32) (P : BitVec 32 → Prop) : Prop :=
  ∀ (pc : BitVec 32), P pc → pc.getLsbD 0 = false →
    pcInImage baseAddr img.size (Int64.ofBitVec (pc.zeroExtend 64)) →
    let off := pc.toNat - baseAddr.toNat
    off + 2 ≤ img.size →
    let lo16 := readU16LE img off
    if lo16.extractLsb' 0 2 == 3#2 then
      off + 4 ≤ img.size →
      (decode32 .RV32 (readU32LE img off)).isSome = true →
      match bioDecode lo16 (readU32LE img off) with
      | some d => isPureRv32eScratchBioInstr d = true
      | none   => False
    else
      (decode16 .RV32 lo16).isSome = true →
      match bioDecode lo16 (0#16 ++ lo16) with
      | some d => isPureRv32eScratchBioInstr d = true
      | none   => False

private theorem int64_setWidth32_zext (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp only [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth]
  omega

private theorem bioWriteMasked_extMem_local (cid : CoreId) (sh : BioSharedState)
    (addr wdata : BitVec 32) (strb : BitVec 4) (h : addr.toNat < 0x1000) :
    (bioWriteMasked cid sh addr wdata strb).extMem = sh.extMem := by
  have h0 : ((addr &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true := by
    have h1 : (addr &&& ~~~3#32).toNat < 0x1000 := by wnf_omega
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat]
    omega
  unfold bioWriteMasked routeAddr
  dsimp only
  rw [h0]
  rfl

private theorem bioCoreGpioIrrel_of_pure {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hpure : isPureRv32eScratchBioInstr d = true) :
    BioCoreGpioIrrel cid c sh := by
  have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
  have hop : opUsesOnlyRv32eScratchRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hpure).2
  unfold opUsesOnlyRv32eScratchRegs at hop
  simp only [Bool.and_eq_true] at hop
  have hNotGpio : ∀ {r : Reg}, isRv32eScratchReg r = true →
      r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 := fun {r} hr => by
    cases r <;> first | exact absurd hr (by decide) | exact ⟨by decide, by decide, by decide,
      by decide, by decide⟩
  intro env g
  let sh' : BioSharedState := { sh with gpio := g }
  dsimp only
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
      stepCore_eq_clean_of_wellFormed cid c sh' env hnt hnp hdec hwf]
  have hRdReg : ∀ r : Reg, r ≠ .x21 → readBioReg cid c sh' env r = readBioReg cid c sh env r :=
    fun r hr => by cases r <;> first | rfl | exact absurd rfl hr
  have hEval : archEvalRegs cid c sh' env d.instr.op = archEvalRegs cid c sh env d.instr.op := by
    unfold archEvalRegs
    cases h1 : (opSrcRegs d.instr.op).1 <;> cases h2 : (opSrcRegs d.instr.op).2
    · simp only [h1, h2]
    · rename_i r2; rw [h2] at hop
      simp only [h1, h2, hRdReg r2 (hNotGpio hop.2).1]
    · rename_i r1; rw [h1] at hop
      simp only [h1, h2, hRdReg r1 (hNotGpio hop.1.2).1]
    · rename_i r1 r2; rw [h1, h2] at hop
      simp only [h1, h2, hRdReg r1 (hNotGpio hop.1.2).1, hRdReg r2 (hNotGpio hop.2).1]
  have hWr : ∀ s a w strb, bioWriteMasked cid { s with gpio := g } a w strb =
      { bioWriteMasked cid s a w strb with gpio := g } :=
    fun s a _ _ => by cases hr : routeAddr s.filter a <;> simp [bioWriteMasked, hr]
  have hEff : ∀ s eff, evalBioEffects cid { s with gpio := g } eff =
      (evalBioEffects cid s eff).map fun p => (p.1, { p.2 with gpio := g }) := fun s eff => by
    induction eff generalizing s with
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
      exact ih () s
    | nonmem_load _ _ _ _ ih => exact ih _ _ s
    | nonmem_store _ _ _ _ ih =>
      simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
      split <;> try split
      all_goals exact hWr .. ▸ ih _ _
    | _ => rfl
  have hRdW : ∀ s a, bioReadWord32 cid { s with gpio := g } a = bioReadWord32 cid s a :=
    fun _ _ => rfl
  have hDp : ∀ s er pc op sz rd?, execBioDatapathOp cid { s with gpio := g } er pc op sz rd? =
      (execBioDatapathOp cid s er pc op sz rd?).map fun p =>
        (p.1, p.2.1, { p.2.2 with gpio := g }) := fun s er pc op sz rd? => by
    simp only [execBioDatapathOp, hEff]
    cases evalBioEffects cid s _ <;> try rfl
    cases op <;> simp [execMisalignedFallback, bioReadHalf, hRdW, bioWriteHalf, bioWriteWord32, hWr]
  have hDw : ∀ s rd w, (rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25) →
      applyDeviceWrite c { s with gpio := g } rd w =
        ((applyDeviceWrite c s rd w).1, { (applyDeviceWrite c s rd w).2 with gpio := g }) :=
    fun _ rd _ h => by cases rd <;> first | rfl | grind
  have hCw : ∀ s rd, checkWriteBlock { s with gpio := g } env rd = checkWriteBlock s env rd :=
    fun _ rd => by cases rd <;> rfl
  unfold stepCoreCleanOp
  change (match checkArchReadBlock c sh' d.instr.op with | _ => _) = _
  rw [show checkArchReadBlock c sh' d.instr.op = checkArchReadBlock c sh d.instr.op from rfl]
  cases checkArchReadBlock c sh d.instr.op with
  | some _ => rfl
  | none =>
    dsimp only
    rw [hEval, show popMaskedFifos sh' (archFifoRdMask d.instr.op) =
      { popMaskedFifos sh (archFifoRdMask d.instr.op) with gpio := g } from rfl, hDp]
    cases execBioDatapathOp cid (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs cid c sh env d.instr.op) (c.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) with
    | none => rfl
    | some res =>
      rcases res with ⟨_, wbVal?, shM⟩
      cases hRdOpt : opArchRd d.instr.op <;> cases wbVal? <;> try rfl
      rename_i rd wdata; simp only [Option.map]; rw [hRdOpt] at hop; rw [hCw]
      cases checkWriteBlock shM env rd with
      | none => simp [hDw shM rd wdata (hNotGpio hop.1.1)]
      | some _ => dsimp only; split <;> rfl

private theorem mem_loadInt_some_mem' {dmem : Mem 32} {addr : BitVec 32} {n : Nat} {v : Int}
    (hn : 0 < n) (h : Mem.loadInt dmem addr n = some v) : addr ∈ dmem := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, Option.map_eq_some_iff] at h
  rcases h with ⟨bs, hbs, _⟩
  cases n with
  | zero => omega
  | succ m =>
    have hrange : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := List.range_succ_eq_map
    rw [hrange, List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind] at hbs
    cases h0 : dmem.get? (addr + BitVec.ofNat 32 0) with
    | none => rw [h0] at hbs; cases hbs
    | some _ =>
      rw [BitVec.add_zero, Std.ExtHashMap.get?_eq_getElem?] at h0
      exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h0]; rfl)

private def effLocalStores : Kraken.RISCV.Effects 32 → Prop
  | .done _ => True
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    effLocalStores (ok ())
  | .nonmem_load _ _ _ ret => ∀ v m, effLocalStores (ret v m)
  | @Kraken.Effects.nonmem_store _ _ _ a _ _ ret =>
    a.toNat < 0x1000 ∧ ∀ m, effLocalStores (ret m)
  | _ => True

private theorem evalBioEffects_extMem_local (cid : CoreId) (s : BioSharedState)
    (eff : Kraken.RISCV.Effects 32) (hloc : effLocalStores eff)
    {st' : MachineState 32} {sh' : BioSharedState}
    (he : evalBioEffects cid s eff = some (st', sh')) : sh'.extMem = s.extMem := by
  induction eff generalizing s with
  | done _ => cases he; rfl
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () s hloc he
  | nonmem_load _ _ _ _ ih => exact ih _ _ s (hloc _ _) he
  | nonmem_store _ a _ _ ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32] at he
    split at he <;> try split at he
    all_goals
      exact (ih _ _ (hloc.2 _) he).trans (bioWriteMasked_extMem_local _ _ _ _ _ hloc.1)
  | _ => cases he

private theorem bioFetch_eq_readU {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc) :
    let off := core.pc.toNat - baseAddr.toNat
    (off + 2 ≤ img.size → bioFetchHalf cid shared core.pc = readU16LE img off) ∧
    (off + 4 ≤ img.size → bioFetchWord32 cid shared core.pc = readU32LE img off) := by
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]
    change (BitVec.zeroExtend 64 core.pc).toNat = core.pc.toNat
    have := core.pc.isLt; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  have haddOff : ∀ k, core.pc.toNat - baseAddr.toNat + k < img.size →
      baseAddr + BitVec.ofNat 32 (core.pc.toNat - baseAddr.toNat + k) =
        core.pc + BitVec.ofNat 32 k := fun k hk => by
    apply BitVec.eq_of_toNat_eq
    have hge := hin.2.1; rw [hpcNat] at hge; have hfit := hrel.codeEq.1
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; congr 1; omega
  have hlo : core.pc.toNat - baseAddr.toNat + 2 ≤ img.size →
      bioFetchHalf cid shared core.pc = readU16LE img (core.pc.toNat - baseAddr.toNat) := fun h2 =>
        by
    have hb0 := hrel.codeEq.2.2 (core.pc.toNat - baseAddr.toNat) (by omega)
    have hb1 := hrel.codeEq.2.2 (core.pc.toNat - baseAddr.toNat + 1) (by omega)
    have h0 := haddOff 0 (by omega); simp only [Nat.add_zero, BitVec.add_zero] at h0
    rw [h0] at hb0; rw [haddOff 1 (by omega)] at hb1
    unfold bioFetchHalf
    rw [bioReadHalf_even_eq cid shared core.pc hrel.pcEven, hb0, hb1]
    unfold readU16LE
    simp [byteAt, show core.pc.toNat - baseAddr.toNat + 1 < img.size by omega,
      show core.pc.toNat - baseAddr.toNat < img.size by omega]
  refine ⟨hlo, fun h4 => ?_⟩
  have hb2 := hrel.codeEq.2.2 (core.pc.toNat - baseAddr.toNat + 2) (by omega)
  have hb3 := hrel.codeEq.2.2 (core.pc.toNat - baseAddr.toNat + 3) (by omega)
  rw [haddOff 2 (by omega)] at hb2
  rw [haddOff 3 (by omega), show BitVec.ofNat 32 3 = 2#32 + 1#32 from rfl,
    ← BitVec.add_assoc] at hb3
  have hev2 : (core.pc + 2#32).getLsbD 0 = false := by
    have h0 : core.pc.toNat % 2 = 0 := by
      have := hrel.pcEven; simp only [BitVec.getLsbD, Nat.testBit_zero,
        decide_eq_false_iff_not] at this; omega
    simp only [BitVec.getLsbD, Nat.testBit_zero, BitVec.toNat_add, BitVec.toNat_ofNat,
      decide_eq_false_iff_not]; omega
  unfold bioFetchWord32
  rw [bioReadHalf_even_eq cid shared (core.pc + 2#32) hev2, hb2, hb3]
  have hlo' : bioReadHalf cid shared core.pc = readU16LE img (core.pc.toNat - baseAddr.toNat) :=
    hlo (by omega)
  rw [hlo']; unfold readU32LE readU16LE
  simp only [byteAt, show core.pc.toNat - baseAddr.toNat < img.size by omega,
    show core.pc.toNat - baseAddr.toNat + 1 < img.size by omega,
    show core.pc.toNat - baseAddr.toNat + 2 < img.size by omega,
    show core.pc.toNat - baseAddr.toNat + 3 < img.size by omega, ↓reduceDIte]
  wnf_omega

private theorem purePcSet_at_rel {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {ks : MachineState 32}
    {P : MachineState 32 → Prop} {S : BitVec 32 → Prop}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img baseAddr ks P)
    (hS : S core.pc) (hpure : PurePcSet img baseAddr S) :
    match bioDecode (bioFetchHalf cid shared core.pc) (bioFetchWord32 cid shared core.pc) with
    | some d => isPureRv32eScratchBioInstr d = true
    | none   => False := by
  obtain ⟨_, hr, _⟩ := byteStepRel_exists hstep
  obtain ⟨sz, ins, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]; change (BitVec.zeroExtend 64 core.pc).toNat = core.pc.toNat
    have := core.pc.isLt; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  obtain ⟨hloFn, hw32Fn⟩ := bioFetch_eq_readU hrel hin
  have h1 := hpure core.pc hS hrel.pcEven (by rw [← hrel.pcEq]; exact hin)
  unfold fetchDecode at hfd
  simp only [hin, ↓reduceIte, hpcNat] at hfd
  split at hfd
  · split at hfd
    · rename_i h2
      have h1' := h1 h2; dsimp only at h1' hfd
      by_cases h32 : ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) =
        true
      · simp only [h32, ↓reduceIte] at hfd h1'
        split at hfd
        · rename_i h4
          cases hd : decode32 .RV32 (readU32LE img (core.pc.toNat - baseAddr.toNat)) with
          | none => rw [hd] at hfd; cases hfd
          | some _ => rw [hloFn h2, hw32Fn h4]; exact h1' h4 (by rw [hd]; rfl)
        · cases hfd
      · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hfd h1'
        cases hd : decode16 .RV32 (readU16LE img (core.pc.toNat - baseAddr.toNat)) with
        | none => rw [hd] at hfd; cases hfd
        | some _ =>
          have hbio16 : ∀ w32 : BitVec 32,
              bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat)) w32 =
              bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat))
                (0#16 ++ readU16LE img (core.pc.toNat - baseAddr.toNat)) := fun w32 => by
            unfold bioDecode; simp [h32]
          rw [hloFn h2, hbio16]; exact h1' (by rw [hd]; rfl)
    · cases hfd
  · cases hfd

private theorem stepCore_extMem_eq_of_localSram'
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {env : BioCoreEnv}
    {ks : MachineState 32} {Q : MachineState 32 → Prop}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hlocal : BioLocalSramDom ks.data.dmem)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img baseAddr ks Q)
    (hbio : match bioDecode (bioFetchHalf cid shared core.pc)
                            (bioFetchWord32 cid shared core.pc) with
            | some d => isPureRv32eScratchBioInstr d = true
            | none   => False) :
    (stepCore cid core shared env).2.1.extMem = shared.extMem := by
  obtain ⟨ks', hr, _⟩ := byteStepRel_exists hstep
  obtain ⟨sz, ins, hfd, _, hexec⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hpcAl : core.pc &&& ~~~1#32 = core.pc := pc_and_not1_of_even hrel.pcEven
  cases hdec : bioDecode (bioFetchHalf cid shared core.pc)
      (bioFetchWord32 cid shared core.pc) with
  | none => rw [hdec] at hbio; exact hbio.elim
  | some d =>
    rw [hdec] at hbio
    have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hbio
    have hsup : isBioSupportedOp d.instr.op = true := (bioDecode_spec hdec).1
    rw [stepCore_eq_clean_of_wellFormed cid core shared env
      hrel.notTrapped hrel.noPending (by rwa [hpcAl]) hwf]
    have ⟨hszMatch, hmatch⟩ : d.size = sz ∧ d.instr = ins := by
      have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
        rw [hrel.pcEq]; change (BitVec.zeroExtend 64 core.pc).toNat = core.pc.toNat
        have := core.pc.isLt; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
      obtain ⟨hloFn, hw32Fn⟩ := bioFetch_eq_readU hrel hin
      unfold fetchDecode at hfd; simp only [hin, ↓reduceIte, hpcNat] at hfd
      split at hfd
      · split at hfd
        · rename_i h2
          by_cases h32 : ((readU16LE img (core.pc.toNat -
            baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
          · simp only [h32, ↓reduceIte] at hfd
            split at hfd
            · rename_i h4
              unfold bioDecode at hdec; rw [hloFn h2, hw32Fn h4] at hdec
              simp only [h32, ↓reduceIte] at hdec
              cases hd32 : decode32 .RV32 (readU32LE img (core.pc.toNat - baseAddr.toNat)) with
              | none => rw [hd32] at hfd; cases hfd
              | some _ =>
                rw [hd32] at hfd hdec; dsimp only at hfd hdec; cases hfd
                cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hdec
                · cases hdec
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    Option.some.injEq] at hdec
                  subst hdec; exact ⟨rfl, rfl⟩
            · cases hfd
          · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hfd
            unfold bioDecode at hdec; rw [hloFn h2] at hdec
            simp only [h32, Bool.false_eq_true, ↓reduceIte] at hdec
            cases hd16 : decode16 .RV32 (readU16LE img (core.pc.toNat - baseAddr.toNat)) with
            | none => rw [hd16] at hfd; cases hfd
            | some _ =>
              rw [hd16] at hfd hdec; dsimp only at hfd hdec; cases hfd
              cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hdec
              · cases hdec
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
                subst hdec; exact ⟨rfl, rfl⟩
        · cases hfd
      · cases hfd
    have hDeviceExt : ∀ c' sh' rd w, (applyDeviceWrite c' sh' rd w).2.extMem = sh'.extMem :=
      fun _ _ rd _ => by cases rd <;> rfl
    unfold stepCoreCleanOp
    cases hrb : checkArchReadBlock core shared d.instr.op with
    | some _ => rfl
    | none =>
      dsimp only
      have hM : ∀ nextPc wbVal? shM,
          execBioDatapathOp cid (popMaskedFifos shared (archFifoRdMask d.instr.op))
            (archEvalRegs cid core shared env d.instr.op) (core.pc &&& ~~~1#32)
            d.instr.op d.size (opArchRd d.instr.op) = some (nextPc, wbVal?, shM) →
          shM.extMem = shared.extMem := by
        intro nextPc wbVal? shM hdp
        letI : Kraken.Labels := ⟨fun _ => none⟩
        have hPopEq : (popMaskedFifos shared (archFifoRdMask d.instr.op)).extMem = shared.extMem :=
          rfl
        have hopSc : opUsesOnlyRv32eScratchRegs d.instr.op = true :=
          ((Bool.and_eq_true _ _).mp hbio).2
        have hexec' : effectsReach ks' (execDecoded Config.rv32imc ks sz d.instr .done) :=
          hmatch ▸ hexec
        unfold execDecoded Instr.interp at hexec'
        have hReadSc : ∀ r : Reg, isRv32eScratchReg r = true →
            readBioReg cid core shared env r = ks.data.regs.get r := fun r hr => by
          have := getScratchReg_eq_ks hrel hr
          cases r <;> first | exact absurd hr (by decide) | exact this
        have hNextPcEq : (((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32) =
            (ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz := by
          rw [hszMatch, hrel.pcEq, int64_setWidth32_zext]
          have hszEven : sz % 2 = 0 := by have := (bioDecode_spec hdec).2.2.1; omega
          exact nextPc_eq_add_of_even hrel.pcEven hszEven
        have hStoreLocal : ∀ (rs2 : Reg) (dst : MemExpr),
            (d.instr.op = .SB rs2 dst ∨ d.instr.op = .SH rs2 dst ∨ d.instr.op = .SW rs2 dst) →
            (dst.eval (archEvalRegs cid core shared env d.instr.op)
              ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
               Int64.ofBitVec ((((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&&
                 ~~~1#32).zeroExtend 64)⟩).toNat <
              0x1000 := by
          intro rs2 dst hstore
          have hbaseSc : isRv32eScratchReg dst.base = true := by
            rcases hstore with hop | hop | hop <;>
              (rw [hop] at hopSc; unfold opUsesOnlyRv32eScratchRegs at hopSc;
               simp only [opSrcRegs, Bool.and_eq_true] at hopSc; exact hopSc.1.2)
          have hbaseEq : (archEvalRegs cid core shared env d.instr.op).get dst.base =
              ks.data.regs.get dst.base := by
            have hsrc : opSrcRegs d.instr.op = (some dst.base, some rs2) := by
              rcases hstore with hop | hop | hop <;> simp [hop, opSrcRegs]
            unfold archEvalRegs; rw [hsrc]; dsimp only
            by_cases heq : rs2 = dst.base
            · subst heq
              by_cases h16 : dst.base.toNat ≥ 16
              · have hne0 : dst.base ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by
                  decide)
                simp only [h16, ↓reduceIte, RegFile.get_set_same _ hne0, hReadSc _ hbaseSc]
              · simp only [h16, ↓reduceIte]
                rw [BioRegs.toRegFile_get_lt16 core.regs (r := dst.base) (by omega)]
                exact (hrel.regsEq dst.base (by omega)).symm
            · by_cases h16_2 : rs2.toNat ≥ 16
              · simp only [h16_2, ↓reduceIte, RegFile.get_set_of_ne _ heq]
                by_cases h16 : dst.base.toNat ≥ 16
                · have hne0 : dst.base ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by
                    decide)
                  simp only [h16, ↓reduceIte, RegFile.get_set_same _ hne0, hReadSc _ hbaseSc]
                · simp only [h16, ↓reduceIte]
                  rw [BioRegs.toRegFile_get_lt16 core.regs (r := dst.base) (by omega)]
                  exact (hrel.regsEq dst.base (by omega)).symm
              · simp only [h16_2, ↓reduceIte]
                by_cases h16 : dst.base.toNat ≥ 16
                · have hne0 : dst.base ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by
                    decide)
                  simp only [h16, ↓reduceIte, RegFile.get_set_same _ hne0, hReadSc _ hbaseSc]
                · simp only [h16, ↓reduceIte]
                  rw [BioRegs.toRegFile_get_lt16 core.regs (r := dst.base) (by omega)]
                  exact (hrel.regsEq dst.base (by omega)).symm
          have hme : dst.eval (archEvalRegs cid core shared env d.instr.op)
              ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
               Int64.ofBitVec ((((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&&
                 ~~~1#32).zeroExtend 64)⟩ =
              dst.eval ks.data.regs
                ⟨ks.pc, Int64.ofBitVec (((ks.pc.toBitVec.setWidth 32) +
                  BitVec.ofNat 32 sz).zeroExtend 64)⟩ := by
            unfold MemExpr.eval; rw [hbaseEq, hNextPcEq, hpcAl, ← hrel.pcEq]
          rw [hme]
          have hreq : ∀ {a n k},
            effectsReach ks' (Kraken.require_access Kraken.Effects.require_write_access a n k) →
              effectsReach ks' (k ()) := fun {a n k} h => by
            unfold Kraken.require_access at h; dsimp only at h; split at h <;> exact h
          rcases hstore with hop | hop | hop <;>
            (rw [hop] at hexec'
             unfold effectsReach Operation.interp MachineData.store at hexec'
             dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits] at hexec'
             split at hexec'
             · cases hexec'
             · have hexec'' := hreq hexec'
               cases hld : Mem.loadInt ks.data.dmem _ _ with
               | none => rw [hld] at hexec''; cases hexec''
               | some _ => exact hlocal _ (mem_loadInt_some_mem' (by decide) hld))
        have hStoreEff : ∀ {rf : RegFile 32} {mw : MemWidth} {addr : BitVec 32} {v : mw.type}
            {ret : MachineData 32 → Effects 32},
            addr.toNat < 0x1000 → (∀ md, effLocalStores (ret md)) →
            effLocalStores
              (MachineData.store { regs := rf, dmem := ∅, csrs := {} } addr v ret) := by
          intro rf mw addr v ret hL hret
          unfold MachineData.store; split
          · exact trivial
          · unfold Kraken.require_access; dsimp only
            split <;> (cases Mem.loadInt (∅ : Mem 32) _ _ with
              | some _ => exact hret _
              | none => exact ⟨hL, fun _ => hret _⟩)
        unfold execBioDatapathOp at hdp; dsimp only at hdp
        cases heff : evalBioEffects cid (popMaskedFifos shared (archFifoRdMask d.instr.op)) _ with
        | some res =>
          rcases res with ⟨st', sh'⟩; rw [heff] at hdp; cases hdp
          refine (evalBioEffects_extMem_local cid _ _ ?_ heff).trans hPopEq
          cases hop : d.instr.op with
          | SB rs2 dst =>
            have hL := hStoreLocal rs2 dst (Or.inl hop); rw [hop] at hL
            dsimp only [Operation.interp, Config.bits, Xlen.bits]
            exact hStoreEff hL (fun _ => trivial)
          | SH rs2 dst =>
            have hL := hStoreLocal rs2 dst (Or.inr (Or.inl hop)); rw [hop] at hL
            dsimp only [Operation.interp, Config.bits, Xlen.bits]
            exact hStoreEff hL (fun _ => trivial)
          | SW rs2 dst =>
            have hL := hStoreLocal rs2 dst (Or.inr (Or.inr hop)); rw [hop] at hL
            dsimp only [Operation.interp, Config.bits, Xlen.bits]
            exact hStoreEff hL (fun _ => trivial)
          | LB _ _ | LBU _ _ | LH _ _ | LHU _ _ | LW _ _ =>
            unfold Operation.interp MachineData.load
            dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits]
            split
            · exact trivial
            · unfold Kraken.require_access; dsimp only
              split <;> (cases Mem.loadInt (∅ : Mem 32) _ _ with
                | some _ => exact trivial
                | none => intro _ _; exact trivial)
          | LUI _ _ | AUIPC _ _ | JAL _ _ | JALR _ _ _
          | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _
          | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
          | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _
          | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
          | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
          | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
          | FENCE _ _ =>
            unfold Operation.interp; dsimp only [Config.bits, Xlen.bits]
            repeat split
            all_goals exact trivial
          | _ => rw [hop] at hsup; cases hsup
        | none =>
          rw [heff] at hdp
          cases hop : d.instr.op with
          | SH rs2 dst =>
            have hL := hStoreLocal rs2 dst (Or.inr (Or.inl hop)); rw [hop] at hL hdp
            simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
            rcases hdp with ⟨_, _, rfl⟩
            exact (bioWriteMasked_extMem_local _ _ _ _ _ hL).trans hPopEq
          | SW rs2 dst =>
            have hL := hStoreLocal rs2 dst (Or.inr (Or.inr hop)); rw [hop] at hL hdp
            simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
            rcases hdp with ⟨_, _, rfl⟩
            exact (bioWriteMasked_extMem_local _ _ _ _ _ hL).trans hPopEq
          | _ =>
            rw [hop] at hdp; simp only [execMisalignedFallback] at hdp
            cases hdp <;> exact hPopEq
      cases hdp : execBioDatapathOp cid (popMaskedFifos shared (archFifoRdMask d.instr.op))
          (archEvalRegs cid core shared env d.instr.op) (core.pc &&& ~~~1#32)
          d.instr.op d.size (opArchRd d.instr.op) with
      | none => rfl
      | some res =>
        rcases res with ⟨nextPc, wbVal?, shM⟩
        have hMeq := hM nextPc wbVal? shM hdp
        cases hrd : opArchRd d.instr.op <;> cases wbVal? <;> try exact hMeq
        rename_i rd wdata; dsimp only
        cases checkWriteBlock shM env rd with
        | none => dsimp only; rw [hDeviceExt, hMeq]
        | some _ => dsimp only; split <;> first | exact hMeq | rfl

/-- **Fetch-Pure `byteStepCT` → `CoreIoExec` Lifter:**
Lifts ANY `Eventually (byteStepCT Config.rv32imc prof img baseAddr)` proof whose fetched PCs
`fetchPcsOfLeak L` all satisfy `PurePcSet img baseAddr` directly into `CoreIoExec` +
`BioKrakenRelScratch`. -/
theorem coreIoExec_of_kraken_ct_fetchPure
    {prof : CtProfile} {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ L : LeakTrace 32} {P : MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid img baseAddr core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpure : PurePcSet img baseAddr (fun pc => pc ∈ fetchPcsOfLeak L))
    (hev : Eventually (byteStepCT Config.rv32imc prof img baseAddr)
      (fun st => P st.ms ∧ st.leak = k₀ ++ L) ⟨ks₀, k₀⟩) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧
      P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  suffices hmain : ∀ (st₀ : MachineStateCT 32) (target : LeakTrace 32),
      Eventually (byteStepCT Config.rv32imc prof img baseAddr)
        (fun st => P st.ms ∧ st.leak = target) st₀ →
      ∀ (core₀ : BioCoreState) (shared₀ : BioSharedState) (L : LeakTrace 32),
      target = st₀.leak ++ L →
      BioKrakenRelScratch cid img baseAddr core₀ shared₀ st₀.ms →
      BioLocalSramDom st₀.ms.data.dmem →
      PurePcSet img baseAddr (fun pc => pc ∈ fetchPcsOfLeak L) →
      ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
        (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
          CoreIoExec cid core₀ shared₀ clks core' shared' [] (fetchPcsOfLeak L)) ∧
        BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧
        P ks' ∧
        (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ st₀.ms.data.dmem) ∧
        bioOffDmemPreserved cid st₀.ms.data.dmem shared₀ shared' from
    hmain ⟨ks₀, k₀⟩ (k₀ ++ L) hev core₀ shared₀ L rfl hrel₀ hlocal₀ hpure
  intro st₀ target hev'
  induction hev' with
  | done st hq =>
    intro core₀ shared₀ L ht hrel₀ hlocal₀ _
    have hLnil : L = [] := by
      have := congrArg List.length (hq.2.trans ht)
      simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hLnil
    exact ⟨core₀, shared₀, st.ms,
      (fun clks hlen => by
        cases clks with
        | nil => exact CoreIoExec.refl cid core₀ shared₀
        | cons _ _ => cases hlen),
      hrel₀, hq.1, (fun _ => Iff.rfl), ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | step st midP hstep hcont ih =>
    intro core₀ shared₀ L ht hrel₀ hlocal₀ hpure
    rcases st with ⟨ks₀, k₀⟩
    dsimp only at ht hrel₀ hlocal₀ ⊢
    have hstep1 : byteStep1 Config.rv32imc img baseAddr ks₀
        (fun ms' => midP ⟨ms', k₀ ++ byteStepDelta Config.rv32imc prof img baseAddr ks₀⟩) :=
      (byteStepCT_iff_byteStep1_delta ..).mp hstep
    by_cases hin : pcInImage baseAddr img.size ks₀.pc
    · obtain ⟨_, hr1, _⟩ := byteStepRel_exists hstep1
      let Δ := byteStepDelta Config.rv32imc prof img baseAddr ks₀
      have hΔpc : fetchPcsOfLeak Δ = [core₀.pc] := by
        have h1 := fetchPcsOfLeak_byteStepDelta_inImage (prof := prof) hin hr1
        rw [hrel₀.pcEq] at h1
        simpa [int64_setWidth32_zext] using h1
      have hpref : ∃ L', L = Δ ++ L' := by
        obtain ⟨ms1, _, hmid1⟩ := byteStepRel_exists hstep1
        have hreach := hcont ⟨ms1, k₀ ++ Δ⟩ hmid1
        have hmono : ∀ {stA : MachineStateCT 32},
            Eventually (byteStepCT Config.rv32imc prof img baseAddr)
              (fun stF => P stF.ms ∧ stF.leak = target) stA →
            ∃ suf, target = stA.leak ++ suf := by
          intro stA he
          induction he with
          | done sF hF => exact ⟨[], by simp [hF.2]⟩
          | step sA mA hsA _ ihA =>
            have hs1 := (byteStepCT_iff_byteStep1_delta ..).mp hsA
            obtain ⟨msB, _, hmB⟩ := byteStepRel_exists hs1
            obtain ⟨suf, hsuf⟩ := ihA ⟨msB,
              sA.leak ++ byteStepDelta Config.rv32imc prof img baseAddr sA.ms⟩ hmB
            exact ⟨byteStepDelta Config.rv32imc prof img baseAddr sA.ms ++ suf,
              by simpa [List.append_assoc] using hsuf⟩
        obtain ⟨L', hL'⟩ := hmono hreach
        dsimp only at hL'
        rw [ht, List.append_assoc] at hL'
        exact ⟨L', List.append_cancel_left hL'⟩
      obtain ⟨L', rfl⟩ := hpref
      have hpcMem : core₀.pc ∈ fetchPcsOfLeak (Δ ++ L') := by
        rw [fetchPcsOfLeak_append, hΔpc]
        exact List.mem_cons_self
      have hbio := purePcSet_at_rel hrel₀ hin hstep1 hpcMem hpure
      have hsim := stepCore_simulates_byteStep1_scratch (env := {}) hrel₀ hin hstep1 hbio
      have hext := stepCore_extMem_eq_of_localSram' (env := {}) hrel₀ hlocal₀ hin hstep1 hbio
      rcases hst : stepCore cid core₀ shared₀ {} with ⟨c1, sh1, st1⟩
      dsimp only at hsim hext
      rw [hst] at hsim hext
      rcases hsim with ⟨rfl, hfif, hgp, hevb, hfev, hflt, hirq, him, hoff,
        ks1, hdom1, hrel1, hmid1⟩
      have hpcAl : core₀.pc &&& ~~~1#32 = core₀.pc := pc_and_not1_of_even hrel₀.pcEven
      have ⟨hirr, hnog⟩ : (∀ env, stepCore cid core₀ shared₀ env = (c1, sh1, .stepped)) ∧
          BioCoreGpioIrrel cid core₀ shared₀ := by
        cases hdec : bioDecode (bioFetchHalf cid shared₀ core₀.pc)
            (bioFetchWord32 cid shared₀ core₀.pc) with
        | none => rw [hdec] at hbio; exact hbio.elim
        | some d =>
          rw [hdec] at hbio
          refine ⟨fun env => ?_,
            bioCoreGpioIrrel_of_pure hrel₀.notTrapped hrel₀.noPending
              (by rwa [hpcAl]) hbio⟩
          rw [← hst]
          exact stepCore_env_irrelevant_of_pureRv32eScratch cid core₀ shared₀ env {}
            hrel₀.notTrapped hrel₀.noPending (by rwa [hpcAl]) hbio
      have hnoq : NoQuantumAccess cid core₀ shared₀ :=
        noQuantumAccess_of_stepCore_nonQuantum cid core₀ shared₀ 0#30
          (by rw [hirr]; intro h; cases h) (by rw [hirr]; intro h; cases h)
      have hlocal1 : BioLocalSramDom ks1.data.dmem := fun a ha => hlocal₀ a ((hdom1 a).mp ha)
      have hpure' : PurePcSet img baseAddr (fun pc => pc ∈ fetchPcsOfLeak L') := fun pc hpc =>
        hpure pc (by rw [fetchPcsOfLeak_append]; exact List.mem_append_right _ hpc)
      obtain ⟨core', shared', ks', hExec, hrel', hP', hdom', hoff'⟩ :=
        ih ⟨ks1, k₀ ++ Δ⟩ hmid1 c1 sh1 L' (by simpa [List.append_assoc] using ht)
          hrel1 hlocal1 hpure'
      refine ⟨core', shared', ks', fun clks hcl => ?_, hrel', hP',
        (fun a => (hdom' a).trans (hdom1 a)),
        ⟨fun a ha hf => (hoff'.1 a (fun hm =>
          ha ((hdom1 a).mp hm)) (hflt ▸ hf)).trans (hoff.1 a ha hf),
         fun w hw => (hoff'.2.1 w fun k hk hm => hw k hk ((hdom1 _).mp hm)).trans (hoff.2.1 w hw),
         fun w hw => (hoff'.2.2 w fun k hk hm => hw k hk ((hdom1 _).mp hm)).trans (hoff.2.2 w hw)⟩⟩
      rw [fetchPcsOfLeak_append, hΔpc] at hcl ⊢
      cases clks with
      | nil => simp at hcl
      | cons clk rest =>
        have h1 : CoreIoExec cid core₀ shared₀ [clk] c1 sh1 [] [core₀.pc] :=
          CoreIoExec.single (by rw [hirr]; exact ⟨rfl, rfl⟩) hrel₀.notTrapped hnoq hnog
            ⟨hfif, hevb, hfev, hext, hflt, hirq⟩ hgp him
        have hRest := hExec rest (by simp at hcl; exact hcl)
        simpa using h1.trans hRest
    · have hΔnil : byteStepDelta Config.rv32imc prof img baseAddr ks₀ = [] := by
        unfold byteStepDelta fetchDecode
        simp [hin]
      have hmid : midP ⟨ks₀, k₀⟩ := by
        unfold byteStep1 stepB at hstep1
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hstep1
        exact hstep1
      exact ih ⟨ks₀, k₀⟩ hmid core₀ shared₀ L ht hrel₀ hlocal₀ hpure

/-- **Subimage Fetch-Pure `byteStepCT` → `CoreIoExec` Lifter:**
Lifts any relocatable subimage proof (`SharedField`, `SharedFieldOps`, `SharedSub`, `SharedCneg`,
`SharedSubrs`, `SharedDivsteps`) directly into `CoreIoExec` + `BioKrakenRelScratch` on
`c01TextBytes cid`! -/
theorem coreIoExec_of_subimage_ct_fetchPure
    {prof : CtProfile} {cid : CoreId} {subImg : ByteArray} {subBase : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ L : LeakTrace 32} {P : MachineState 32 → Prop}
    (hsub : SubImageAt (c01TextBytes cid) subImg 0#32 subBase)
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpure : PurePcSet subImg subBase (fun pc => pc ∈ fetchPcsOfLeak L))
    (hev : Eventually (byteStepCT Config.rv32imc prof subImg subBase)
      (fun st => P st.ms ∧ st.leak = k₀ ++ L) ⟨ks₀, k₀⟩) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 core' shared' ks' ∧
      P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hrelSub : BioKrakenRelScratch cid subImg subBase core₀ shared₀ ks₀ :=
    { hrel₀ with
      codeEq := bioCodeMatchesImage_of_subimage hrel₀.codeEq hsub
      codeDisj := fun a ha hrange =>
        hrel₀.codeDisj a ha ⟨by have := hsub.2.1; omega, by have := hsub.2.2.1; omega⟩ }
  obtain ⟨core', shared', ks', hExec, hrel', hP', hdom', hoff'⟩ :=
    coreIoExec_of_kraken_ct_fetchPure hrelSub hlocal₀ hpure hev
  have hExec0 := hExec (List.replicate (fetchPcsOfLeak L).length 0#30) (List.length_replicate ..)
  have hfltEq : shared'.filter = shared₀.filter := hExec0.comm_eq.2.2.2.2.1
  have hcode' : bioCodeMatchesImage cid shared' (c01TextBytes cid) 0#32 := by
    refine ⟨hrel₀.codeEq.1, fun off hoff => ?_, fun off hoff => ?_⟩
    · rw [hfltEq]; exact hrel₀.codeEq.2.1 off hoff
    · have hnotin : (0#32 + BitVec.ofNat 32 off) ∉ ks₀.data.dmem := fun hm =>
        hrel₀.codeDisj _ hm ⟨by simp, by
          rw [BitVec.zero_add, BitVec.toNat_ofNat]
          have hlt : off < 2 ^ 32 := by have := hrel₀.codeEq.1; omega
          rw [Nat.mod_eq_of_lt hlt]
          simpa using hoff⟩
      rw [hoff'.1 _ hnotin (hrel₀.codeEq.2.1 off hoff)]
      exact hrel₀.codeEq.2.2 off hoff
  have hdisj' : ∀ a : BitVec 32, a ∈ ks'.data.dmem →
      ¬((0#32 : BitVec 32).toNat ≤ a.toNat ∧
        a.toNat < (0#32 : BitVec 32).toNat + (c01TextBytes cid).size) :=
    fun a ha => hrel₀.codeDisj a ((hdom' a).mp ha)
  exact ⟨core', shared', ks', hExec, { hrel' with codeEq := hcode', codeDisj := hdisj' },
    hP', hdom', hoff'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
