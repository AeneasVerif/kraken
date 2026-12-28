/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0BioLift
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Trace-Exact Pure-PC Lifter for Core 0 (`MlKem3Prod.Core0PcLift`)

Generalizes `Core0BioLift.c0_lift_subr` so that any `Eventually (byteStepCT ... (c0Subr lo hi) ...)`
only requires **`∀ pc ∈ fetchPcsOfLeak L, c0PcPure pc = true`** (checking ONLY actual executed
instruction PCs, never unexecuted upper halfwords of 32-bit instructions!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-- Decidable check that Core 0 instruction at `pc` is a pure RV32IMC+`{x26, x27}` instruction. -/
def c0PcPure (pc : BitVec 32) : Bool :=
  let n := pc.toNat
  if n % 2 == 0 && n + 2 ≤ 2564 then
    let loHw := c0HwAt (n / 2)
    if loHw.extractLsb' 0 2 == 3#2 then
      if n + 4 ≤ 2564 then
        match bioDecode loHw (c0HwAt (n / 2 + 1) ++ loHw) with
        | some d => isPureRv32eScratchBioInstr d
        | none => false
      else false
    else
      match bioDecode loHw (0#16 ++ loHw) with
      | some d => isPureRv32eScratchBioInstr d
      | none => false
  else false

private theorem c0_bioFetchHalf_of_code {sh : BioSharedState}
    (hcode : bioCodeMatchesImage 0 sh c0TextBytes 0#32)
    (pcNat : Nat) (hhi : pcNat + 2 ≤ 2564) (hev : pcNat % 2 = 0) :
    bioFetchHalf 0 sh (BitVec.ofNat 32 pcNat) = c0HwAt (pcNat / 2) := by
  have hbyte : ∀ k, pcNat + k < 2564 →
      bioReadByte 0 sh (BitVec.ofNat 32 (pcNat + k)) = (c0ByteAt (pcNat + k)).toBitVec :=
    fun k hk => by
      have h := hcode.2.2 (pcNat + k) (by rw [c0TextBytes_size]; exact hk)
      rw [BitVec.zero_add, byteAt_c0TextBytes (pcNat + k) hk] at h
      exact h
  have hword : bioReadWord32 0 sh (BitVec.ofNat 32 (pcNat + 1)) =
      bioReadWord32 0 sh (BitVec.ofNat 32 pcNat) := by
    unfold bioReadWord32 routeAddr
    rw [show BitVec.ofNat 32 (pcNat + 1) &&& ~~~3#32 = BitVec.ofNat 32 pcNat &&& ~~~3#32 by
      wnf_omega]
  have h0 := hbyte 0 (by omega)
  have h1 := hbyte 1 (by omega)
  simp only [Nat.add_zero] at h0
  unfold bioFetchHalf bioReadHalf
  unfold bioReadByte at h0 h1
  rw [hword] at h1
  have hl0 : ((BitVec.ofNat 32 pcNat).extractLsb' 0 2).toNat = pcNat % 4 := by wnf_omega
  have hl1 : ((BitVec.ofNat 32 (pcNat + 1)).extractLsb' 0 2).toNat = (pcNat + 1) % 4 := by
    wnf_omega
  have hbit1 : (BitVec.ofNat 32 pcNat).getLsbD 1 = decide ((pcNat / 2) % 2 = 1) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pcNat < 2 ^ 32),
      Nat.testBit_eq_decide_div_mod_eq]
  rw [hl0] at h0; rw [hl1] at h1; rw [hbit1]
  have hmod : pcNat % 4 = 0 ∨ pcNat % 4 = 2 := by omega
  rcases hmod with hm | hm
  · have h1m : (pcNat + 1) % 4 = 1 := by omega
    have hb : decide ((pcNat / 2) % 2 = 1) = false := by simp only [decide_eq_false_iff_not]; omega
    rw [hm] at h0; rw [h1m] at h1; rw [hb]
    change (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 0 8 = _ at h0
    change (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 8 8 = _ at h1
    change (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 0 16 = _
    have heq : (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 0 16 =
        (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 8 8 ++
        (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 0 8 := by wnf_bv
    rw [heq, h1, h0]
    unfold c0ByteAt
    simp only [show (pcNat + 1) / 2 = pcNat / 2 by omega,
      show ¬((pcNat + 1) % 2 = 0) by omega, hev, ↓reduceIte]
    generalize c0HwAt (pcNat / 2) = hw; wnf_bv
  · have h1m : (pcNat + 1) % 4 = 3 := by omega
    have hb : decide ((pcNat / 2) % 2 = 1) = true := by simp only [decide_eq_true_eq]; omega
    rw [hm] at h0; rw [h1m] at h1; rw [hb]
    change (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 16 8 = _ at h0
    change (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 24 8 = _ at h1
    change (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 16 16 = _
    have heq : (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 16 16 =
        (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 24 8 ++
        (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 16 8 := by wnf_bv
    rw [heq, h1, h0]
    unfold c0ByteAt
    simp only [show (pcNat + 1) / 2 = pcNat / 2 by omega,
      show ¬((pcNat + 1) % 2 = 0) by omega, hev, ↓reduceIte]
    generalize c0HwAt (pcNat / 2) = hw; wnf_bv

private theorem c0_bioFetchWord32_of_code {sh : BioSharedState}
    (hcode : bioCodeMatchesImage 0 sh c0TextBytes 0#32)
    (pcNat : Nat) (hhi : pcNat + 4 ≤ 2564) (hev : pcNat % 2 = 0) :
    bioFetchWord32 0 sh (BitVec.ofNat 32 pcNat) =
      c0HwAt (pcNat / 2 + 1) ++ c0HwAt (pcNat / 2) := by
  unfold bioFetchWord32
  rw [show BitVec.ofNat 32 pcNat + 2#32 = BitVec.ofNat 32 (pcNat + 2) from
      (BitVec.ofNat_add pcNat 2).symm]
  change bioFetchHalf 0 sh (BitVec.ofNat 32 (pcNat + 2)) ++
    bioFetchHalf 0 sh (BitVec.ofNat 32 pcNat) = c0HwAt (pcNat / 2 + 1) ++ c0HwAt (pcNat / 2)
  rw [c0_bioFetchHalf_of_code hcode (pcNat + 2) (by omega) (by omega),
    c0_bioFetchHalf_of_code hcode pcNat (by omega) hev,
    show (pcNat + 2) / 2 = pcNat / 2 + 1 by omega]

private theorem c0PcPure_implies_bioDecode {sh : BioSharedState}
    (hcode : bioCodeMatchesImage 0 sh c0TextBytes 0#32)
    (pc : BitVec 32) (hp : c0PcPure pc = true) :
    match bioDecode (bioFetchHalf 0 sh pc) (bioFetchWord32 0 sh pc) with
    | some d => isPureRv32eScratchBioInstr d = true
    | none => False := by
  unfold c0PcPure at hp
  dsimp only at hp
  split at hp
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    have hpcEq : BitVec.ofNat 32 pc.toNat = pc := by simp
    have hfh : bioFetchHalf 0 sh pc = c0HwAt (pc.toNat / 2) := by
      have h := c0_bioFetchHalf_of_code hcode pc.toNat hcond.2 hcond.1
      rwa [hpcEq] at h
    split at hp
    · split at hp
      · rename_i h4
        have hfw : bioFetchWord32 0 sh pc = c0HwAt (pc.toNat / 2 + 1) ++ c0HwAt (pc.toNat / 2) := by
          have h := c0_bioFetchWord32_of_code hcode pc.toNat h4 hcond.1
          rwa [hpcEq] at h
        rw [hfh, hfw]
        cases hd : bioDecode (c0HwAt (pc.toNat / 2))
            (c0HwAt (pc.toNat / 2 + 1) ++ c0HwAt (pc.toNat / 2)) with
        | none => rw [hd] at hp; cases hp
        | some d => rw [hd] at hp; exact hp
      · cases hp
    · rename_i h16
      have h16f : ((c0HwAt (pc.toNat / 2)).extractLsb' 0 2 == 3#2) = false :=
        Bool.eq_false_iff.mpr h16
      have hbd : bioDecode (bioFetchHalf 0 sh pc) (bioFetchWord32 0 sh pc) =
          bioDecode (c0HwAt (pc.toNat / 2)) (0#16 ++ c0HwAt (pc.toNat / 2)) := by
        rw [hfh]
        unfold bioDecode
        simp only [h16f, Bool.false_eq_true, ↓reduceIte]
      rw [hbd]
      cases hd : bioDecode (c0HwAt (pc.toNat / 2)) (0#16 ++ c0HwAt (pc.toNat / 2)) with
      | none => rw [hd] at hp; cases hp
      | some d => rw [hd] at hp; exact hp
  · cases hp

private theorem c0_bioWriteMasked_extMem_of_local (cid : CoreId) (s : BioSharedState)
    (a val : BitVec 32) (strb : BitVec 4) (h : a.toNat < 0x1000) :
    (bioWriteMasked cid s a val strb).extMem = s.extMem := by
  have htop : (a &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by wnf_omega
  unfold bioWriteMasked routeAddr
  simp only [htop, beq_self_eq_true, ↓reduceIte]

private theorem and_not_one_eq_self_of_even {a : BitVec 32} (h : a.getLsbD 0 = false) :
    a &&& ~~~1#32 = a := by wnf_bv

private theorem int64_setWidth32_zeroExtend (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a :=
  int64_ofBitVec_setWidth32 a

private theorem int64_toUInt64_toNat_zeroExtend (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toUInt64.toNat = a.toNat := by
  have ha := a.isLt
  change (BitVec.zeroExtend 64 a).toNat = a.toNat
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64)]

private theorem mem_loadInt_some_mem {dmem : Mem 32} {addr : BitVec 32} {n : Nat} {v : Int}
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
    | some b =>
      rw [BitVec.add_zero, Std.ExtHashMap.get?_eq_getElem?] at h0
      exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h0]; rfl)

private theorem bioReadHalf_eq_bytes_even (cid : CoreId) (shared : BioSharedState) (a : BitVec 32)
    (heven : a.getLsbD 0 = false) :
    bioReadHalf cid shared a =
      bioReadByte cid shared (a + 1#32) ++ bioReadByte cid shared a := by
  have hw : bioReadWord32 cid shared (a + 1#32) = bioReadWord32 cid shared a := by
    unfold bioReadWord32 routeAddr
    rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_omega]
  have hmod0 : a.toNat % 2 = 0 := by
    have := heven
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at this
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

private theorem bioFetch_eq_readU_of_rel {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc) :
    baseAddr.toNat ≤ core.pc.toNat ∧
    (core.pc.toNat - baseAddr.toNat + 2 ≤ img.size →
      bioFetchHalf cid shared core.pc = readU16LE img (core.pc.toNat - baseAddr.toNat)) ∧
    (core.pc.toNat - baseAddr.toNat + 4 ≤ img.size →
      bioFetchWord32 cid shared core.pc = readU32LE img (core.pc.toNat - baseAddr.toNat)) := by
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]; exact int64_toUInt64_toNat_zeroExtend core.pc
  have hle : baseAddr.toNat ≤ core.pc.toNat := by have := hin.2.1; rwa [hpcNat] at this
  have hbo := hrel.codeEq.1
  let off := core.pc.toNat - baseAddr.toNat
  have hRB : ∀ k, off + k < img.size →
      bioReadByte cid shared (core.pc + BitVec.ofNat 32 k) =
        (byteAt img (off + k)).toBitVec := fun k hk => by
    have ha : core.pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 (off + k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [ha]
    exact hrel.codeEq.2.2 (off + k) hk
  refine ⟨hle, fun h2 => ?_, fun h4 => ?_⟩
  · have h0 : bioReadByte cid shared core.pc = (byteAt img off).toBitVec := by
      simpa using hRB 0 (by omega)
    unfold bioFetchHalf readU16LE
    rw [bioReadHalf_eq_bytes_even cid shared core.pc hrel.pcEven,
      show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl, hRB 1 (by omega), h0]
  · have h0 : bioReadByte cid shared core.pc = (byteAt img off).toBitVec := by
      simpa using hRB 0 (by omega)
    have he2 : (core.pc + 2#32).getLsbD 0 = false := by have := hrel.pcEven; wnf_bv
    unfold bioFetchWord32 readU32LE
    rw [bioReadHalf_eq_bytes_even cid shared core.pc hrel.pcEven,
      bioReadHalf_eq_bytes_even cid shared (core.pc + 2#32) he2,
      show core.pc + 2#32 + 1#32 = core.pc + BitVec.ofNat 32 3 by wnf_omega,
      show core.pc + 2#32 = core.pc + BitVec.ofNat 32 2 from rfl,
      show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl,
      hRB 3 (by omega), hRB 2 (by omega), hRB 1 (by omega), h0]
    wnf_omega

private theorem c0_bioCoreGpioIrrel_of_pure {cid : CoreId} {c : BioCoreState}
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
  intro env g
  let sh' : BioSharedState := { sh with gpio := g }
  have hdec' : bioDecode (bioFetchHalf cid sh' (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh' (c.pc &&& ~~~1#32)) = some d := hdec
  dsimp only
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
      stepCore_eq_clean_of_wellFormed cid c sh' env hnt hnp hdec' hwf]
  have hRdReg : ∀ r : Reg, isRv32eScratchReg r = true →
      readBioReg cid c sh' env r = readBioReg cid c sh env r := fun r hr => by
    cases r <;> first | rfl | exact absurd hr (by decide)
  have hEval : archEvalRegs cid c sh' env d.instr.op = archEvalRegs cid c sh env d.instr.op := by
    unfold archEvalRegs
    cases h1 : (opSrcRegs d.instr.op).1 <;> cases h2 : (opSrcRegs d.instr.op).2
    · simp only [h1, h2]
    · rename_i r2
      rw [h2] at hop
      simp only [h1, h2, hRdReg r2 hop.2]
    · rename_i r1
      rw [h1] at hop
      simp only [h1, h2, hRdReg r1 hop.1.2]
    · rename_i r1 r2
      rw [h1, h2] at hop
      simp only [h1, h2, hRdReg r1 hop.1.2, hRdReg r2 hop.2]
  have hWr : ∀ s a w strb,
      bioWriteMasked cid { s with gpio := g } a w strb =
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
  have hDp : ∀ s er pc op sz rd?,
      execBioDatapathOp cid { s with gpio := g } er pc op sz rd? =
        (execBioDatapathOp cid s er pc op sz rd?).map fun p =>
          (p.1, p.2.1, { p.2.2 with gpio := g }) := fun s er pc op sz rd? => by
    simp only [execBioDatapathOp, hEff]
    cases evalBioEffects cid s _ <;> try rfl
    cases op <;> simp [execMisalignedFallback, bioReadHalf, hRdW, bioWriteHalf, bioWriteWord32, hWr]
  have hDw : ∀ s rd w, isRv32eScratchReg rd = true →
      applyDeviceWrite c { s with gpio := g } rd w =
        ((applyDeviceWrite c s rd w).1, { (applyDeviceWrite c s rd w).2 with gpio := g }) :=
    fun _ rd _ hr => by cases rd <;> first | rfl | exact absurd hr (by decide)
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
      rename_i rd wdata
      simp only [Option.map]
      rw [hRdOpt] at hop
      rw [hCw]
      cases checkWriteBlock shM env rd with
      | none => simp [hDw shM rd wdata hop.1.1]
      | some _ =>
        dsimp only
        split <;> rfl

private def c0EffectsLocalStores : Kraken.RISCV.Effects 32 → Prop
  | .done _ => True
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    c0EffectsLocalStores (ok ())
  | .nonmem_load _ _ _ ret => ∀ v m, c0EffectsLocalStores (ret v m)
  | @Kraken.Effects.nonmem_store _ _ _ a _ _ ret =>
    a.toNat < 0x1000 ∧ ∀ m, c0EffectsLocalStores (ret m)
  | _ => True

private theorem c0_effectsReach_req {ks' : MachineState 32} {ctor a n k}
    (hctor : ∀ sp c, effectsReach ks' (ctor sp c) → effectsReach ks' (c ()))
    (h : effectsReach ks' (Kraken.require_access ctor a n k)) : effectsReach ks' (k ()) := by
  unfold Kraken.require_access at h
  dsimp only at h
  split at h
  · exact hctor _ _ h
  · exact hctor _ _ (hctor _ _ h)

private theorem c0_effectsLocalStores_req {ctor a n k}
    (hctor : ∀ sp c, c0EffectsLocalStores (c ()) → c0EffectsLocalStores (ctor sp c))
    (hk : c0EffectsLocalStores (k ())) :
    c0EffectsLocalStores (Kraken.require_access ctor a n k) := by
  unfold Kraken.require_access
  dsimp only
  split
  · exact hctor _ _ hk
  · exact hctor _ _ (hctor _ _ hk)

private theorem c0_evalBioEffects_extMem_eq (cid : CoreId) (s : BioSharedState)
    (eff : Kraken.RISCV.Effects 32) (hloc : c0EffectsLocalStores eff)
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
      exact (ih _ _ (hloc.2 _) he).trans (c0_bioWriteMasked_extMem_of_local _ _ _ _ _ hloc.1)
  | _ => cases he

private theorem c0_stepCore_extMem_eq_of_localSram
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {env : BioCoreEnv}
    {ks : MachineState 32} {Q : MachineState 32 → Prop}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hlocal : BioLocalSramDom ks.data.dmem) (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img baseAddr ks Q)
    (hbio : match bioDecode (bioFetchHalf cid shared core.pc)
                            (bioFetchWord32 cid shared core.pc) with
            | some d => isPureRv32eScratchBioInstr d = true
            | none   => False) :
    (stepCore cid core shared env).2.1.extMem = shared.extMem := by
  obtain ⟨ks', hr, _⟩ := byteStepRel_exists hstep
  obtain ⟨sz, ins, hfd, _, hexec⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hpcAl : core.pc &&& ~~~1#32 = core.pc := and_not_one_eq_self_of_even hrel.pcEven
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
        rw [hrel.pcEq]; exact int64_toUInt64_toNat_zeroExtend core.pc
      obtain ⟨_, hloFn, hw32Fn⟩ := bioFetch_eq_readU_of_rel hrel hin
      unfold fetchDecode at hfd
      simp only [hin, ↓reduceIte, hpcNat] at hfd
      split at hfd
      · split at hfd
        · rename_i _ h2
          by_cases h32 :
              ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
          · rw [ite_eq_left h32] at hfd
            split at hfd
            · rename_i h4
              unfold bioDecode at hdec
              rw [hloFn h2, hw32Fn h4, ite_eq_left h32] at hdec
              cases hd32 : decode32 .RV32 (readU32LE img (core.pc.toNat - baseAddr.toNat)) with
              | none => rw [hd32] at hfd; cases hfd
              | some ins0 =>
                rw [hd32] at hfd hdec; dsimp only at hfd hdec; cases hfd
                cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hdec
                · cases hdec
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    Option.some.injEq] at hdec
                  subst hdec; exact ⟨rfl, rfl⟩
            · cases hfd
          · rw [ite_eq_right h32] at hfd
            dsimp only [Config.rv32imc] at hfd
            unfold bioDecode at hdec
            rw [hloFn h2, ite_eq_right h32] at hdec
            cases hd16 : decode16 .RV32 (readU16LE img (core.pc.toNat - baseAddr.toNat)) with
            | none => rw [hd16] at hfd; cases hfd
            | some ins0 =>
              rw [hd16] at hfd hdec; dsimp only at hfd hdec; cases hfd
              cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hdec
              · cases hdec
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hdec
                subst hdec; exact ⟨rfl, rfl⟩
        · cases hfd
      · cases hfd
    have hReadScratch : ∀ r : Reg, isRv32eScratchReg r = true →
        readBioReg cid core shared env r = ks.data.regs.get r := fun r hr => by
      by_cases h16 : r.toNat < 16
      · have hrg : readBioReg cid core shared env r = core.regs.get r := by
          cases r <;> first | rfl | exact absurd h16 (by decide)
        rw [hrg]; exact (hrel.regsEq r h16).symm
      · cases r with
        | x26 => exact hrel.x26Eq.symm
        | x27 => exact hrel.x27Eq.symm
        | _ => first | exact absurd (by decide) h16 | exact absurd hr (by decide)
    have hDeviceExt : ∀ c' sh' rd w, (applyDeviceWrite c' sh' rd w).2.extMem = sh'.extMem :=
      fun _ _ rd _ => by cases rd <;> rfl
    unfold stepCoreCleanOp
    cases checkArchReadBlock core shared d.instr.op with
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
        have hNextPcEq :
            (((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32) =
              (ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz := by
          rw [hpcAl, hszMatch, hrel.pcEq, int64_setWidth32_zeroExtend]
          have hszEven : sz = 2 ∨ sz = 4 := by have := (bioDecode_spec hdec).2.2.1; omega
          have hev : (core.pc + BitVec.ofNat 32 sz).getLsbD 0 = false := by
            have := hrel.pcEven
            rcases hszEven with rfl | rfl <;> wnf_bv
          exact and_not_one_eq_self_of_even hev
        let nextPc32 := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
        have hStoreLocal : ∀ (rs2 : Reg) (dst : MemExpr),
            (d.instr.op = .SB rs2 dst ∨ d.instr.op = .SH rs2 dst ∨ d.instr.op = .SW rs2 dst) →
            (dst.eval (archEvalRegs cid core shared env d.instr.op)
              ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
               Int64.ofBitVec (nextPc32.zeroExtend 64)⟩).toNat < 0x1000 := by
          intro rs2 dst hstore
          have hbaseSc : isRv32eScratchReg dst.base = true := by
            rcases hstore with hop | hop | hop <;>
              (rw [hop] at hopSc
               unfold opUsesOnlyRv32eScratchRegs at hopSc
               dsimp only [opSrcRegs] at hopSc
               exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hopSc).1).2)
          have hBaseStep : ∀ rf : RegFile 32,
              (if dst.base.toNat ≥ 16 then
                rf.set dst.base (readBioReg cid core shared env dst.base) else rf).get dst.base =
              if dst.base.toNat ≥ 16 then ks.data.regs.get dst.base else rf.get dst.base :=
            fun rf => by
              by_cases h16 : dst.base.toNat ≥ 16
              · have hne0 : dst.base ≠ .x0 := fun h => by
                  rw [h] at h16; exact absurd h16 (by decide)
                rw [ite_eq_left h16, ite_eq_left h16, RegFile.get_set_same _ hne0,
                  hReadScratch dst.base hbaseSc]
              · rw [ite_eq_right h16, ite_eq_right h16]
          have hbaseEq : (archEvalRegs cid core shared env d.instr.op).get dst.base =
              ks.data.regs.get dst.base := by
            have hsrc : opSrcRegs d.instr.op = (some dst.base, some rs2) := by
              rcases hstore with hop | hop | hop <;> (rw [hop]; rfl)
            unfold archEvalRegs; rw [hsrc]; dsimp only
            by_cases heq : rs2 = dst.base
            · subst heq; rw [hBaseStep]
              by_cases h16 : dst.base.toNat ≥ 16
              · rw [ite_eq_left h16]
              · rw [ite_eq_right h16, hBaseStep, ite_eq_right h16,
                  BioRegs.toRegFile_get_lt16 _ (by omega), (hrel.regsEq dst.base (by omega)).symm]
            · by_cases h16_2 : rs2.toNat ≥ 16
              · rw [ite_eq_left h16_2, RegFile.get_set_of_ne _ heq, hBaseStep]
                by_cases h16 : dst.base.toNat ≥ 16
                · rw [ite_eq_left h16]
                · rw [ite_eq_right h16, BioRegs.toRegFile_get_lt16 _ (by omega),
                    (hrel.regsEq dst.base (by omega)).symm]
              · rw [ite_eq_right h16_2, hBaseStep]
                by_cases h16 : dst.base.toNat ≥ 16
                · rw [ite_eq_left h16]
                · rw [ite_eq_right h16, BioRegs.toRegFile_get_lt16 _ (by omega),
                    (hrel.regsEq dst.base (by omega)).symm]
          have hme : dst.eval (archEvalRegs cid core shared env d.instr.op)
              ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
               Int64.ofBitVec
                 ((((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩ =
              dst.eval ks.data.regs
                ⟨ks.pc, Int64.ofBitVec
                  (((ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)⟩ := by
            unfold MemExpr.eval; rw [hbaseEq, hNextPcEq, hpcAl, ← hrel.pcEq]
          rw [hme]
          rcases hstore with hop | hop | hop <;>
            (rw [hop] at hexec'
             unfold effectsReach Operation.interp MachineData.store at hexec'
             dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits] at hexec'
             split at hexec'
             · cases hexec'
             · have hexec'' := c0_effectsReach_req (ctor := Kraken.Effects.require_write_access)
                 (fun _ _ h => h) hexec'
               cases hld : Mem.loadInt ks.data.dmem _ _ with
               | none => rw [hld] at hexec''; cases hexec''
               | some _ => exact hlocal _ (mem_loadInt_some_mem (by decide) hld))
        have hStoreEff : ∀ {rf : RegFile 32} {mw : MemWidth} {addr : BitVec 32} {v : mw.type}
            {ret : MachineData 32 → Effects 32},
            addr.toNat < 0x1000 → (∀ md, c0EffectsLocalStores (ret md)) →
            c0EffectsLocalStores (MachineData.store
              { regs := rf, dmem := ∅, csrs := {} } addr v ret) := by
          intro rf mw addr v ret hL hret
          unfold MachineData.store
          split
          · exact trivial
          · refine c0_effectsLocalStores_req (fun _ _ h => h) ?_
            cases Mem.loadInt (∅ : Mem 32) _ _ with
            | some _ => exact hret _
            | none => exact ⟨hL, fun _ => hret _⟩
        unfold execBioDatapathOp at hdp; dsimp only at hdp
        cases heff : evalBioEffects cid (popMaskedFifos shared (archFifoRdMask d.instr.op)) _ with
        | some res =>
          rcases res with ⟨st', sh'⟩
          rw [heff] at hdp; cases hdp
          refine (c0_evalBioEffects_extMem_eq cid _ _ ?_ heff).trans hPopEq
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
            · refine c0_effectsLocalStores_req (fun _ _ h => h) ?_
              cases Mem.loadInt (∅ : Mem 32) _ _ with
              | some _ => exact trivial | none => intro _ _; exact trivial
          | LUI _ _ | AUIPC _ _ | JAL _ _ | JALR _ _ _
          | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _
          | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
          | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _
          | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
          | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
          | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _ | FENCE _ _ =>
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
            exact (c0_bioWriteMasked_extMem_of_local _ _ _ _ _ hL).trans hPopEq
          | SW rs2 dst =>
            have hL := hStoreLocal rs2 dst (Or.inr (Or.inr hop)); rw [hop] at hL hdp
            simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
            rcases hdp with ⟨_, _, rfl⟩
            exact (c0_bioWriteMasked_extMem_of_local _ _ _ _ _ hL).trans hPopEq
          | _ =>
            rw [hop] at hdp
            simp only [execMisalignedFallback] at hdp
            cases hdp <;> exact hPopEq
      cases hdp : execBioDatapathOp cid (popMaskedFifos shared (archFifoRdMask d.instr.op))
          (archEvalRegs cid core shared env d.instr.op) (core.pc &&& ~~~1#32)
          d.instr.op d.size (opArchRd d.instr.op) with
      | none => rfl
      | some res =>
        rcases res with ⟨nextPc, wbVal?, shM⟩
        have hMeq := hM nextPc wbVal? shM hdp
        cases opArchRd d.instr.op <;> cases wbVal? <;> try exact hMeq
        rename_i rd wdata; dsimp only
        cases checkWriteBlock shM env rd with
        | none => dsimp only; rw [hDeviceExt, hMeq]
        | some _ => dsimp only; split <;> first | exact hMeq | rfl

private theorem eventually_byteStepCT_exists_final {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec 32} {ks : MachineState 32} {k : LeakTrace 32}
    {Q : MachineStateCT 32 → Prop}
    (hev : Eventually (byteStepCT Config.rv32imc prof img baseAddr) Q ⟨ks, k⟩) :
    ∃ ks' Δ, Q ⟨ks', k ++ Δ⟩ := by
  generalize hst : (⟨ks, k⟩ : MachineStateCT 32) = st at hev
  induction hev generalizing ks k with
  | done s hq => cases hst; exact ⟨ks, [], by simpa using hq⟩
  | step s midP hstep _ ih =>
    cases hst
    have hstep1 := (byteStepCT_iff_byteStep1_delta ..).mp hstep
    by_cases hin : pcInImage baseAddr img.size ks.pc
    · obtain ⟨ks1, _, hmid1⟩ := byteStepRel_exists hstep1
      obtain ⟨ks', Δ', hq⟩ := ih _ hmid1 rfl
      exact ⟨ks', byteStepDelta Config.rv32imc prof img baseAddr ks ++ Δ',
        by simpa [List.append_assoc] using hq⟩
    · have hΔnil : byteStepDelta Config.rv32imc prof img baseAddr ks = [] := by
        unfold byteStepDelta fetchDecode; simp [hin]
      have hmid : midP ⟨ks, k⟩ := by
        unfold byteStep1 stepB at hstep1
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hstep1
        exact hstep1
      exact ih _ hmid rfl

private theorem c0_bioKrakenRelScratch_restrict {img subr : ByteArray}
    {baseAddr subrBase : BitVec 32} {core : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hrel : BioKrakenRelScratch 0 img baseAddr core sh ks) :
    BioKrakenRelScratch 0 subr subrBase core sh ks :=
  ⟨⟨hrel.notTrapped, hrel.noPending, hrel.pcEven, hrel.pcEq, hrel.regsEq, hrel.memEq,
    hrel.memDom,
    ⟨by have h0 := hsub.1; have h1 := hsub.2.2.1; omega,
     fun off hoff => by
       have ho := hsub.2.1; have hfit := hsub.2.2.1
       have hflat := hrel.codeEq.2.1 (subrBase.toNat - baseAddr.toNat + off) (by omega)
       have haddr : subrBase + BitVec.ofNat 32 off =
           baseAddr + BitVec.ofNat 32 (subrBase.toNat - baseAddr.toNat + off) := by
         apply BitVec.eq_of_toNat_eq
         simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
       rwa [haddr],
     fun off hoff => by
       have ho := hsub.2.1; have hfit := hsub.2.2.1
       have haddr : subrBase + BitVec.ofNat 32 off =
           baseAddr + BitVec.ofNat 32 (subrBase.toNat - baseAddr.toNat + off) := by
         apply BitVec.eq_of_toNat_eq
         simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
       rw [haddr, hrel.codeEq.2.2 _ (by omega), hsub.2.2.2 off hoff]⟩,
    fun a ha ⟨hlo, hhi⟩ =>
      hrel.codeDisj a ha ⟨by have := hsub.2.1; omega, by have := hsub.2.2.1; omega⟩⟩,
   hrel.x26Eq, hrel.x27Eq⟩

private theorem c0_bioOffDmem_trans {dmem₀ dmem₁ : Mem 32} {sh₀ sh₁ sh₂ : BioSharedState}
    (hdom : ∀ a : BitVec 32, a ∈ dmem₁ ↔ a ∈ dmem₀) (hflt : sh₁.filter = sh₀.filter)
    (h₁ : bioOffDmemPreserved 0 dmem₀ sh₀ sh₁) (h₂ : bioOffDmemPreserved 0 dmem₁ sh₁ sh₂) :
    bioOffDmemPreserved 0 dmem₀ sh₀ sh₂ :=
  ⟨fun a ha hf => (h₂.1 a (fun hm => ha ((hdom a).mp hm)) (hflt ▸ hf)).trans (h₁.1 a ha hf),
   fun w hw => (h₂.2.1 w fun k hk hm => hw k hk ((hdom _).mp hm)).trans (h₁.2.1 w hw),
   fun w hw => (h₂.2.2 w fun k hk hm => hw k hk ((hdom _).mp hm)).trans (h₁.2.2 w hw)⟩

private theorem c0_codeMatches_step {dmem : Mem 32} {sh₀ sh₁ : BioSharedState}
    (hcode₀ : bioCodeMatchesImage 0 sh₀ c0TextBytes 0#32)
    (hdisj : ∀ a : BitVec 32, a ∈ dmem → ¬ (a.toNat < 2564))
    (hflt : sh₁.filter = sh₀.filter) (hoff : bioOffDmemPreserved 0 dmem sh₀ sh₁) :
    bioCodeMatchesImage 0 sh₁ c0TextBytes 0#32 := by
  refine ⟨hcode₀.1, fun off hoff' => hflt ▸ hcode₀.2.1 off hoff', fun off hoff' => ?_⟩
  have hlt : off < 2564 := by rw [c0TextBytes_size] at hoff'; exact hoff'
  have hnotMem : 0#32 + BitVec.ofNat 32 off ∉ dmem := fun hm =>
    hdisj _ hm (by simp only [BitVec.zero_add, BitVec.toNat_ofNat]; omega)
  exact (hoff.1 _ hnotMem (hcode₀.2.1 off hoff')).trans (hcode₀.2.2 off hoff')

private theorem c0_coreIoExec_of_kraken_ct_pcs
    {subr : ByteArray} {subrBase : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ L : LeakTrace 32} {P : MachineState 32 → Prop}
    (hcode₀ : bioCodeMatchesImage 0 sh₀ c0TextBytes 0#32)
    (hdisjText : ∀ a : BitVec 32, a ∈ ks₀.data.dmem → ¬ (a.toNat < 2564))
    (hrel₀ : BioKrakenRelScratch 0 subr subrBase core₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpcs : ∀ pc ∈ fetchPcsOfLeak L, c0PcPure pc = true)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
      (fun st => st.ms.pc = ra ∧ P st.ms ∧ st.leak = k₀ ++ L) ⟨ks₀, k₀⟩) :
    ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec 0 core₀ sh₀ clks core' sh' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch 0 subr subrBase core' sh' ks' ∧
      ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  have hgen : ∀ (st₀ : MachineStateCT 32),
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
        (fun st => st.ms.pc = ra ∧ P st.ms ∧ st.leak = k₀ ++ L) st₀ →
      ∀ (core₀ : BioCoreState) (sh₀ : BioSharedState) (ks₀ : MachineState 32)
        (pre L' : LeakTrace 32),
        st₀ = ⟨ks₀, pre⟩ → pre ++ L' = k₀ ++ L →
        bioCodeMatchesImage 0 sh₀ c0TextBytes 0#32 →
        (∀ a : BitVec 32, a ∈ ks₀.data.dmem → ¬ (a.toNat < 2564)) →
        BioKrakenRelScratch 0 subr subrBase core₀ sh₀ ks₀ →
        BioLocalSramDom ks₀.data.dmem →
        (∀ pc ∈ fetchPcsOfLeak L', c0PcPure pc = true) →
        ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
          (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L').length →
            CoreIoExec 0 core₀ sh₀ clks core' sh' [] (fetchPcsOfLeak L')) ∧
          BioKrakenRelScratch 0 subr subrBase core' sh' ks' ∧
          ks'.pc = ra ∧ P ks' ∧
          (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
          bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
    intro st₀ hev'
    induction hev' with
    | done s hq =>
      intro core₀ sh₀ ks₀ pre L' hst₀ hsplit _ _ hrel₀ _ _
      cases hst₀
      rcases hq with ⟨hpc, hP, hLk⟩
      dsimp only at hLk
      have hLnil : L' = [] := by
        have h1 : pre ++ L' = pre ++ [] := by rw [hsplit, List.append_nil]; exact hLk.symm
        exact List.append_cancel_left h1
      subst hLnil
      exact ⟨core₀, sh₀, ks₀,
        (fun clks hcl => by
          cases clks with
          | nil => exact CoreIoExec.refl 0 core₀ sh₀
          | cons _ _ => cases hcl),
        hrel₀, hpc, hP, fun _ => Iff.rfl, ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
    | step s midP hstep hcont ih =>
      intro core₀ sh₀ ks₀ pre L' hst₀ hsplit hcode₀ hdisjText hrel₀ hlocal₀ hpcs'
      cases hst₀
      have hstep1 := (byteStepCT_iff_byteStep1_delta ..).mp hstep
      by_cases hin : pcInImage subrBase subr.size ks₀.pc
      · obtain ⟨ks1, hr1, hmid1⟩ := byteStepRel_exists hstep1
        let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase ks₀
        have hΔpc : fetchPcsOfLeak Δ = [core₀.pc] := by
          rw [fetchPcsOfLeak_byteStepDelta_inImage hin hr1, hrel₀.pcEq, int64_setWidth32_zeroExtend]
        obtain ⟨_, Δ', _, _, hLkFin⟩ := eventually_byteStepCT_exists_final (hcont _ hmid1)
        dsimp only at hLkFin
        have hLsplit : Δ ++ Δ' = L' :=
          @List.append_cancel_left _ pre _ _ (by
            change pre ++ (Δ ++ Δ') = pre ++ L'
            rw [← List.append_assoc, hLkFin, ← hsplit])
        have hLpcs : fetchPcsOfLeak L' = core₀.pc :: fetchPcsOfLeak Δ' := by
          rw [← hLsplit, fetchPcsOfLeak_append, hΔpc]; rfl
        have hpcPure : c0PcPure core₀.pc = true :=
          hpcs' core₀.pc (by rw [hLpcs]; exact List.mem_cons_self ..)
        have hpcs'' : ∀ pc ∈ fetchPcsOfLeak Δ', c0PcPure pc = true :=
          fun pc hpc => hpcs' pc (by rw [hLpcs]; exact List.mem_cons_of_mem _ hpc)
        have hbio := c0PcPure_implies_bioDecode hcode₀ core₀.pc hpcPure
        have hsim := stepCore_simulates_byteStep1_scratch (env := {}) hrel₀ hin hstep1 hbio
        have hext := c0_stepCore_extMem_eq_of_localSram (env := {}) hrel₀ hlocal₀ hin hstep1 hbio
        rcases hst : stepCore 0 core₀ sh₀ {} with ⟨c1, sh1, st1⟩
        dsimp only at hsim hext; rw [hst] at hsim hext
        rcases hsim with ⟨rfl, hfif, hgp, hevb, hfev, hflt, hirq, himOth, hoff,
          ks1', hdom1, hrel1, hmid1'⟩
        have hpcAl : core₀.pc &&& ~~~1#32 = core₀.pc := and_not_one_eq_self_of_even hrel₀.pcEven
        have ⟨hirr, hnog⟩ : (∀ env, stepCore 0 core₀ sh₀ env = (c1, sh1, .stepped)) ∧
            BioCoreGpioIrrel 0 core₀ sh₀ := by
          cases hdec : bioDecode (bioFetchHalf 0 sh₀ core₀.pc) (bioFetchWord32 0 sh₀ core₀.pc) with
          | none => rw [hdec] at hbio; exact hbio.elim
          | some d =>
            rw [hdec] at hbio
            refine ⟨fun env => ?_, c0_bioCoreGpioIrrel_of_pure hrel₀.notTrapped hrel₀.noPending
              (by rwa [hpcAl]) hbio⟩
            rw [← hst]
            exact stepCore_env_irrelevant_of_pureRv32eScratch 0 core₀ sh₀ env {}
              hrel₀.notTrapped hrel₀.noPending (by rwa [hpcAl]) hbio
        have hnoq : NoQuantumAccess 0 core₀ sh₀ :=
          noQuantumAccess_of_stepCore_nonQuantum 0 core₀ sh₀ 0#30
            (by rw [hirr]; intro h; cases h) (by rw [hirr]; intro h; cases h)
        have hlocal1 : BioLocalSramDom ks1'.data.dmem := fun a ha => hlocal₀ a ((hdom1 a).mp ha)
        have hdisj1 : ∀ a : BitVec 32, a ∈ ks1'.data.dmem → ¬ (a.toNat < 2564) :=
          fun a ha => hdisjText a ((hdom1 a).mp ha)
        have hcode1 : bioCodeMatchesImage 0 sh1 c0TextBytes 0#32 :=
          c0_codeMatches_step hcode₀ hdisjText hflt hoff
        obtain ⟨core', sh', ks', hExec, hrel', hpc', hP', hdom', hoff'⟩ :=
          ih ⟨ks1', pre ++ Δ⟩ hmid1' c1 sh1 ks1' (pre ++ Δ) Δ' rfl
            (by rw [List.append_assoc, hLsplit, hsplit]) hcode1 hdisj1 hrel1 hlocal1 hpcs''
        refine ⟨core', sh', ks', fun clks hcl => ?_, hrel', hpc', hP',
          fun a => (hdom' a).trans (hdom1 a), c0_bioOffDmem_trans hdom1 hflt hoff hoff'⟩
        rw [hLpcs] at hcl ⊢
        cases clks with
        | nil => simp at hcl
        | cons clk rest =>
          have h1 : CoreIoExec 0 core₀ sh₀ [clk] c1 sh1 [] [core₀.pc] :=
            CoreIoExec.single (by rw [hirr]; exact ⟨rfl, rfl⟩) hrel₀.notTrapped hnoq hnog
              ⟨hfif, hevb, hfev, hext, hflt, hirq⟩ hgp himOth
          have hRest := hExec rest (by simp at hcl; exact hcl)
          simpa using h1.trans hRest
      · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x subr subrBase ks₀ = [] := by
          unfold byteStepDelta fetchDecode; simp [hin]
        have hmid : midP ⟨ks₀, pre⟩ := by
          unfold byteStep1 stepB at hstep1
          simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hstep1
          exact hstep1
        exact ih ⟨ks₀,
          pre⟩ hmid core₀ sh₀ ks₀ pre L' rfl hsplit hcode₀ hdisjText hrel₀ hlocal₀ hpcs'
  exact hgen ⟨ks₀, k₀⟩ hev core₀ sh₀ ks₀ k₀ L rfl rfl hcode₀ hdisjText hrel₀ hlocal₀ hpcs

/-- **Trace-Exact Sub-Image Lifter for Core 0 (`c0_lift_subr_pcs`):**
lifts ANY `Eventually (byteStepCT .rv32imc CtProfile.bao1x (c0Subr lo hi) ...)` into `CoreIoExec 0`
requiring ONLY `∀ pc ∈ fetchPcsOfLeak L, c0PcPure pc = true` (zero halfword-alignment false
positives!). -/
theorem c0_lift_subr_pcs {lo hi pc₀ : Nat} {ra : BitVec 32}
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st₀ polyA₀ vecBuf₀ : List (BitVec 32)} {L : LeakTrace 32}
    (P : RegFile 32 → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → Prop)
    (hle : lo ≤ hi) (hhi : hi ≤ 2564) (hpc₀ : pc₀ < 2564) (hev₀ : pc₀ % 2 = 0)
    (hpcs : ∀ pc ∈ fetchPcsOfLeak L, c0PcPure pc = true)
    (hs₀ : Core0SramState c₀ sh₀ st₀ polyA₀ vecBuf₀)
    (hpc : c₀.pc = BitVec.ofNat 32 pc₀)
    (hev : ∀ (d : MachineData 32) (R : Mem 32 → Prop),
      d.regs = c₀.toScratchRegFile →
      (d.dmem =⋆
        Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
        Eq ((words32ToBytes st₀).At c0StackBase) ⋆
        Eq ((words32ToBytes polyA₀).At c0PolyABase) ⋆
        Eq ((words32ToBytes vecBuf₀).At c0VecBufBase) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr lo hi) (BitVec.ofNat 32 lo))
        (fun st =>
          st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
          (∃ st₁ polyA₁ vecBuf₁ : List (BitVec 32),
            st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
            (st.ms.data.dmem =⋆
              Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
              Eq ((words32ToBytes st₁).At c0StackBase) ⋆
              Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
              Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
            P st.ms.data.regs st₁ polyA₁ vecBuf₁) ∧
          st.leak = [] ++ L)
        ⟨⟨d, Int64.ofNat pc₀⟩, []⟩) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (st₁ polyA₁ vecBuf₁ : List (BitVec 32))
      (rf₁ : RegFile 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ [] (fetchPcsOfLeak L)) ∧
      Core0SramState c₁ sh₁ st₁ polyA₁ vecBuf₁ ∧
      c₁.pc = ra ∧
      (∀ r : Reg, r.toNat < 16 → c₁.regs.get r = rf₁.get r) ∧
      c₁.gpioMask = rf₁.get .x26 ∧ c₁.eventMask = rf₁.get .x27 ∧
      P rf₁ st₁ polyA₁ vecBuf₁ ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  let gap := readBioWords 0 sh₀ c0GapBase 27
  have hgapL : gap.length = 27 := readBioWords_length 0 sh₀ c0GapBase 27
  let d₀ : MachineData 32 := ⟨c₀.toScratchRegFile, c0Dmem gap st₀ polyA₀ vecBuf₀, {}⟩
  let R₀ : Mem 32 → Prop := Eq ((words32ToBytes gap).At c0GapBase)
  have hcode₀ := c0_bioCodeMatchesImage_of_imem hs₀.2.2.1
  have hrelFull : BioKrakenRelScratch 0 c0TextBytes 0#32 c₀ sh₀ ⟨d₀, Int64.ofNat pc₀⟩ :=
    ⟨⟨hs₀.1, hs₀.2.1,
      (by rw [hpc]; simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero,
            decide_eq_false_iff_not]; omega),
      (by rw [hpc]; exact (int64_ofNat_eq_zeroExtend pc₀ (by omega)).symm),
      fun r hr => c₀.toScratchRegFile_get_lt16 hr,
      c0Dmem_memAgrees hs₀,
      bioLocalSramDom_implies_noAliasDom (c0Dmem_local hgapL hstL hpL hvL),
      hcode₀,
      fun a ha ⟨_, hlt⟩ => c0Dmem_disj_text hgapL hstL hpL hvL a ha
        (by rw [c0TextBytes_size] at hlt; simp at hlt; omega)⟩,
     c₀.toScratchRegFile_get_x26, c₀.toScratchRegFile_get_x27⟩
  have hrelSub := c0_bioKrakenRelScratch_restrict (c0Subr_subImageAt lo hi hle hhi) hrelFull
  obtain ⟨c₁, sh₁, ks₁, hExec, hrel₁, hpc₁, ⟨st₁, polyA₁, vecBuf₁, hst₁L, hp₁L, hv₁L, hdm₁, hP⟩,
      _, hoff₁⟩ :=
    c0_coreIoExec_of_kraken_ct_pcs
      (P := fun ms => ∃ st₁ polyA₁ vecBuf₁ : List (BitVec 32),
        st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
        (ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes st₁).At c0StackBase) ⋆
          Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
          Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R₀) ∧
        P ms.data.regs st₁ polyA₁ vecBuf₁)
      hcode₀ (c0Dmem_disj_text hgapL hstL hpL hvL) hrelSub (c0Dmem_local hgapL hstL hpL hvL)
      hpcs (hev d₀ R₀ rfl (c0Dmem_sep hgapL hstL hpL hvL))
  have hpcEq : c₁.pc = ra := by
    have h1 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) (hrel₁.pcEq.symm.trans hpc₁)
    simpa [int64_ofBitVec_setWidth32] using h1
  have him₁ : C0ImemOk sh₁.imems :=
    c0_imemOk_preserved hs₀.2.2.1 (c0Dmem_disj_text hgapL hstL hpL hvL) hoff₁ hrel₁.memEq
      (by have : ks₁.data.dmem =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            (Eq ((words32ToBytes st₁).At c0StackBase) ⋆
             Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
             Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R₀) := by ecancel
          exact this)
  have hstR : readBioWords 0 sh₁ c0StackBase 16 = st₁ := by
    have hsep : ks₁.data.dmem =⋆ Eq ((words32ToBytes st₁).At c0StackBase) ⋆
        (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
         Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
         Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R₀) := by ecancel
    simpa [hst₁L] using bioMemAgrees_readBioWords_sep (by decide) (by rw [hst₁L]; decide)
      hrel₁.memEq hsep
  have hpR : readBioWords 0 sh₁ c0PolyABase 128 = polyA₁ := by
    have hsep : ks₁.data.dmem =⋆ Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
        (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
         Eq ((words32ToBytes st₁).At c0StackBase) ⋆
         Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R₀) := by ecancel
    simpa [hp₁L] using bioMemAgrees_readBioWords_sep (by decide) (by rw [hp₁L]; decide)
      hrel₁.memEq hsep
  have hvR : readBioWords 0 sh₁ c0VecBufBase 128 = vecBuf₁ := by
    have hsep : ks₁.data.dmem =⋆ Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆
        (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
         Eq ((words32ToBytes st₁).At c0StackBase) ⋆
         Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆ R₀) := by ecancel
    simpa [hv₁L] using bioMemAgrees_readBioWords_sep (by decide) (by rw [hv₁L]; decide)
      hrel₁.memEq hsep
  have hcomm :=
    (hExec (List.replicate (fetchPcsOfLeak L).length 0#30) List.length_replicate).comm_eq
  exact ⟨c₁, sh₁, st₁, polyA₁, vecBuf₁, ks₁.data.regs, hExec,
    ⟨hrel₁.notTrapped, hrel₁.noPending, him₁, hst₁L, hp₁L, hv₁L, hstR, hpR, hvR⟩,
    hpcEq, fun r hr => (hrel₁.regsEq r hr).symm, hrel₁.x26Eq.symm, hrel₁.x27Eq.symm, hP,
    hcomm.1, hcomm.2.1, hcomm.2.2.1⟩

theorem fetchPcs_all_pure_append {L₁ L₂ : LeakTrace 32}
    (h1 : ∀ pc ∈ fetchPcsOfLeak L₁, c0PcPure pc = true)
    (h2 : ∀ pc ∈ fetchPcsOfLeak L₂, c0PcPure pc = true) :
    ∀ pc ∈ fetchPcsOfLeak (L₁ ++ L₂), c0PcPure pc = true := by
  intro pc hpc
  rw [fetchPcsOfLeak_append, List.mem_append] at hpc
  exact hpc.elim (h1 pc) (h2 pc)

theorem fetchPcs_all_pure_flatten_map {α : Type} {xs : List α} {f : α → LeakTrace 32}
    (h : ∀ x ∈ xs, ∀ pc ∈ fetchPcsOfLeak (f x), c0PcPure pc = true) :
    ∀ pc ∈ fetchPcsOfLeak (xs.map f).flatten, c0PcPure pc = true := by
  induction xs with
  | nil => intro _ hpc; cases hpc
  | cons a rest ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact fetchPcs_all_pure_append
      (h a (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
