/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0Base
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 0 (`p256_3core_c0`) BIO I/O Halfword Certificates & 1-Step Primitives (`Core0IoStep`)

Foundational zero-Kraken 1-step `CoreIoExec 0` building blocks for `p256_3core_c0`:
1. Exact halfword decode certificate (`c0_io_hw_certs`) covering all 33 IO/control PCs.
2. Clean 1-step `CoreIoExec` rules for `LUI`, `ADDI`, `ADD`, `JAL`, `JALR`, `BNE`, and blocked
   `evWait` (`ADD x14 x0 x30`).
3. Local SRAM word-sequence read/write helpers (`c0WriteWordsImem`, `c0ReadWordsImem`) proving
   that stack writes in `[0x0ec8, 0x1000)` strictly preserve `C0ImemLoaded`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Exact Halfword Instruction Certificates on `c0TextHws` -/

/-- Check decoded instruction at halfword index `k` of `c0TextHws` (`k + 1 < 1312`). -/
noncomputable def c0CheckBioDecodeHw (k sz : Nat) (op : Operation) : Bool :=
  if hk : k + 1 < c0TextHws.length then
    let lo := c0TextHws[k]'(by omega)
    let hi := c0TextHws[k + 1]'hk
    match bioDecode lo (hi ++ lo) with
    | some d =>
      decide (d.size = sz ∧ d.instr.op = op ∧
        bioWellFormedInstr d = true ∧ bioInstrNoGpio d = true)
    | none => false
  else false

/-- Check that `bioDecode` returns `none` (architectural trap) at halfword index `k`. -/
noncomputable def c0CheckBioDecodeNoneHw (k : Nat) : Bool :=
  if hk : k + 1 < c0TextHws.length then
    let lo := c0TextHws[k]'(by omega)
    let hi := c0TextHws[k + 1]'hk
    (bioDecode lo (hi ++ lo)).isNone
  else false

private theorem c0_bioReadHalf_of_even {sh : BioSharedState} (a : BitVec 32)
    (ha : a.getLsbD 0 = false) :
    bioReadHalf 0 sh a = bioReadByte 0 sh (a + 1#32) ++ bioReadByte 0 sh a := by
  have hw : bioReadWord32 0 sh (a + 1#32) = bioReadWord32 0 sh a := by
    unfold bioReadWord32 routeAddr
    rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_omega]
  have h0 : a.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at ha
    omega
  have h1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
    rw [h1]
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
    by_cases hb : (a.toNat / 2) % 2 = 1 <;> simp [hb] <;> omega
  have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
    rw [h1]
    have := a.isLt
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
    by_cases hb : (a.toNat / 2) % 2 = 1 <;> simp [hb] <;> omega
  unfold bioReadHalf bioReadByte
  rw [hw, hl0, hl1]
  cases a.getLsbD 1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    wnf_omega
  · simp only [↓reduceIte]
    wnf_omega

private theorem c0_bioFetchHalf_eq {sh : BioSharedState}
    (hload : C0ImemLoaded (sh.imems.get 0)) {k : Nat} (hk : k < c0TextHws.length) :
    bioFetchHalf 0 sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32) = c0TextHws[k] := by
  have hhl : c0TextHws.length = 1312 := c0TextHws_length
  have hsz : c0TextBytes.size = 0xa40 := c0TextBytes_size
  have hcm := c0ImemLoaded_codeMatches hload
  have hpcEq : BitVec.ofNat 32 (2 * k) &&& ~~~1#32 = BitVec.ofNat 32 (2 * k) := by wnf_omega
  have hev : (BitVec.ofNat 32 (2 * k)).getLsbD 0 = false := by wnf_omega
  have hrb : ∀ j, 2 * k + j < 0xa40 →
      bioReadByte 0 sh (BitVec.ofNat 32 (2 * k) + BitVec.ofNat 32 j) =
        (byteAt c0TextBytes (2 * k + j)).toBitVec := fun j hj => by
    have ha : BitVec.ofNat 32 (2 * k) + BitVec.ofNat 32 j =
        0#32 + BitVec.ofNat 32 (2 * k + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [ha]
    exact hcm.2.2 (2 * k + j) (by omega)
  rw [hpcEq]
  unfold bioFetchHalf
  rw [c0_bioReadHalf_of_even _ hev,
    show BitVec.ofNat 32 (2 * k) + 1#32 = BitVec.ofNat 32 (2 * k) + BitVec.ofNat 32 1 from rfl,
    hrb 1 (by omega), show bioReadByte 0 sh (BitVec.ofNat 32 (2 * k)) =
      (byteAt c0TextBytes (2 * k)).toBitVec by simpa using hrb 0 (by omega)]
  exact readU16LE_c0TextBytes hk

private theorem c0_bioFetchWord32_eq {sh : BioSharedState}
    (hload : C0ImemLoaded (sh.imems.get 0)) {k : Nat} (hk : k + 1 < c0TextHws.length) :
    bioFetchWord32 0 sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32) =
      c0TextHws[k + 1] ++ c0TextHws[k] := by
  have hhl : c0TextHws.length = 1312 := c0TextHws_length
  have hsz : c0TextBytes.size = 0xa40 := c0TextBytes_size
  have hcm := c0ImemLoaded_codeMatches hload
  have hpcEq : BitVec.ofNat 32 (2 * k) &&& ~~~1#32 = BitVec.ofNat 32 (2 * k) := by wnf_omega
  have hev0 : (BitVec.ofNat 32 (2 * k)).getLsbD 0 = false := by wnf_omega
  have hev2 : (BitVec.ofNat 32 (2 * k) + 2#32).getLsbD 0 = false := by wnf_omega
  have hrb : ∀ j, 2 * k + j < 0xa40 →
      bioReadByte 0 sh (BitVec.ofNat 32 (2 * k) + BitVec.ofNat 32 j) =
        (byteAt c0TextBytes (2 * k + j)).toBitVec := fun j hj => by
    have ha : BitVec.ofNat 32 (2 * k) + BitVec.ofNat 32 j =
        0#32 + BitVec.ofNat 32 (2 * k + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [ha]
    exact hcm.2.2 (2 * k + j) (by omega)
  rw [hpcEq]
  unfold bioFetchWord32
  rw [c0_bioReadHalf_of_even _ hev0, c0_bioReadHalf_of_even _ hev2,
    show BitVec.ofNat 32 (2 * k) + 2#32 + 1#32 =
      BitVec.ofNat 32 (2 * k) + BitVec.ofNat 32 3 by wnf_omega,
    show BitVec.ofNat 32 (2 * k) + 2#32 = BitVec.ofNat 32 (2 * k) + BitVec.ofNat 32 2 from rfl,
    show BitVec.ofNat 32 (2 * k) + 1#32 = BitVec.ofNat 32 (2 * k) + BitVec.ofNat 32 1 from rfl,
    hrb 3 (by omega), hrb 2 (by omega), hrb 1 (by omega),
    show bioReadByte 0 sh (BitVec.ofNat 32 (2 * k)) =
      (byteAt c0TextBytes (2 * k)).toBitVec by simpa using hrb 0 (by omega)]
  have hcat : ∀ a b c d : BitVec 8, (a ++ b) ++ (c ++ d) = a ++ (b ++ (c ++ d)) :=
    fun _ _ _ _ => by wnf_bv
  rw [hcat]
  exact readU32LE_c0TextBytes hk

theorem c0BioDecode_at_of_checkHw {sh : BioSharedState}
    (hload : C0ImemLoaded (sh.imems.get 0)) {k sz : Nat} {op : Operation}
    (hchk : c0CheckBioDecodeHw k sz op = true) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf 0 sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32))
        (bioFetchWord32 0 sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32)) = some d ∧
      d.size = sz ∧ d.instr.op = op ∧ bioWellFormedInstr d = true ∧ bioInstrNoGpio d = true := by
  unfold c0CheckBioDecodeHw at hchk
  split at hchk
  · rename_i hk
    dsimp only at hchk
    cases hbd : bioDecode (c0TextHws[k]'(by omega))
        (c0TextHws[k + 1]'hk ++ c0TextHws[k]'(by omega)) with
    | none =>
      rw [hbd] at hchk
      cases hchk
    | some d =>
      rw [hbd, decide_eq_true_iff] at hchk
      rw [c0_bioFetchHalf_eq hload (by omega), c0_bioFetchWord32_eq hload hk]
      exact ⟨d, hbd, hchk⟩
  · cases hchk

theorem c0BioDecode_none_of_checkHw {sh : BioSharedState}
    (hload : C0ImemLoaded (sh.imems.get 0)) {k : Nat}
    (hchk : c0CheckBioDecodeNoneHw k = true) :
    bioDecode (bioFetchHalf 0 sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32))
      (bioFetchWord32 0 sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32)) = none := by
  unfold c0CheckBioDecodeNoneHw at hchk
  split at hchk
  · rename_i hk
    rw [c0_bioFetchHalf_eq hload (by omega), c0_bioFetchWord32_eq hload hk]
    exact Option.isNone_iff_eq_none.mp hchk
  · cases hchk

noncomputable def c0CheckWordZeroHw (k : Nat) : Bool :=
  if hk : k + 1 < c0TextHws.length then
    (c0TextHws[k + 1]'hk ++ c0TextHws[k]'(by omega)) == 0#32
  else false

theorem c0_bioFetchWord32_0a3c {sh : BioSharedState} (hload : C0ImemLoaded (sh.imems.get 0)) :
    bioFetchWord32 0 sh 0x0a3c#32 = 0#32 := by
  have hz : c0CheckWordZeroHw 1310 = true := by decide +kernel
  unfold c0CheckWordZeroHw at hz
  split at hz
  · rename_i hk
    have hfw := c0_bioFetchWord32_eq hload hk
    have hpc : BitVec.ofNat 32 (2 * 1310) &&& ~~~1#32 = 0x0a3c#32 := by decide
    rw [hpc, beq_iff_eq.mp hz] at hfw
    exact hfw
  · cases hz

/-- Single bundled kernel certificate for all 33 Core 0 startup, FIFO, event, clock & halt PCs. -/
theorem c0_io_hw_certs :
    c0CheckBioDecodeHw 0 4 (.LUI .x2 (.int64 1)) = true ∧
    c0CheckBioDecodeHw 2 2 (.JAL .x0 (.int64 2034)) = true ∧
    c0CheckBioDecodeHw 1019 4 (.ADDI .x2 .x2 (.int64 (-280))) = true ∧
    c0CheckBioDecodeHw 1021 2 (.ADD .x10 .x0 .x2) = true ∧
    c0CheckBioDecodeHw 1022 2 (.JAL .x1 (.int64 (-84))) = true ∧
    c0CheckBioDecodeHw 1023 2 (.ADD .x13 .x0 .x31) = true ∧
    c0CheckBioDecodeHw 980 2 (.ADDI .x12 .x0 (.int64 8)) = true ∧
    c0CheckBioDecodeHw 981 4 (.SW .x16 { base := .x10, offset := .int64 0 }) = true ∧
    c0CheckBioDecodeHw 983 2 (.ADDI .x10 .x10 (.int64 4)) = true ∧
    c0CheckBioDecodeHw 984 2 (.ADDI .x12 .x12 (.int64 (-1))) = true ∧
    c0CheckBioDecodeHw 985 2 (.BNE .x12 .x0 (.int64 (-8))) = true ∧
    c0CheckBioDecodeHw 986 2 (.JALR .x0 .x1 (.int64 0)) = true ∧
    c0CheckBioDecodeHw 987 2 (.ADDI .x12 .x0 (.int64 8)) = true ∧
    c0CheckBioDecodeHw 988 4 (.LW .x19 { base := .x10, offset := .int64 0 }) = true ∧
    c0CheckBioDecodeHw 990 2 (.ADDI .x10 .x10 (.int64 4)) = true ∧
    c0CheckBioDecodeHw 991 2 (.ADDI .x12 .x12 (.int64 (-1))) = true ∧
    c0CheckBioDecodeHw 992 2 (.BNE .x12 .x0 (.int64 (-8))) = true ∧
    c0CheckBioDecodeHw 993 2 (.JALR .x0 .x1 (.int64 0)) = true ∧
    c0CheckBioDecodeHw 994 2 (.ADD .x27 .x0 .x13) = true ∧
    c0CheckBioDecodeHw 995 2 (.ADD .x14 .x0 .x30) = true ∧
    c0CheckBioDecodeHw 996 2 (.ADD .x29 .x0 .x13) = true ∧
    c0CheckBioDecodeHw 997 2 (.JALR .x0 .x1 (.int64 0)) = true ∧
    c0CheckBioDecodeHw 1096 2 (.ADDI .x13 .x0 (.int64 16)) = true ∧
    c0CheckBioDecodeHw 1097 2 (.ADD .x28 .x0 .x13) = true ∧
    c0CheckBioDecodeHw 1166 2 (.ADDI .x13 .x0 (.int64 2)) = true ∧
    c0CheckBioDecodeHw 1167 2 (.ADD .x28 .x0 .x13) = true ∧
    c0CheckBioDecodeHw 1178 2 (.ADDI .x13 .x0 (.int64 2)) = true ∧
    c0CheckBioDecodeHw 1179 2 (.ADD .x28 .x0 .x13) = true ∧
    c0CheckBioDecodeHw 1232 2 (.ADDI .x13 .x0 (.int64 8)) = true ∧
    c0CheckBioDecodeHw 1233 2 (.ADD .x28 .x0 .x13) = true ∧
    c0CheckBioDecodeHw 1286 2 (.ADDI .x13 .x0 (.int64 4)) = true ∧
    c0CheckBioDecodeHw 1287 2 (.ADD .x28 .x0 .x13) = true ∧
    c0CheckBioDecodeNoneHw 1310 = true := by
  decide +kernel

/-! ## 2. Clean 1-Step Zero-Kraken `CoreIoExec` Primitives -/

private theorem c0_checkWriteBlock_lt16 (s : BioSharedState) (env : BioCoreEnv) {rd : Reg}
    (h : rd.toNat < 16) : checkWriteBlock s env rd = none := by
  cases rd <;> first | rfl | exact absurd h (by decide)

private theorem c0_applyDeviceWrite_lt16 (c : BioCoreState) (s : BioSharedState) {rd : Reg}
    (hrd0 : rd ≠ .x0) (h : rd.toNat < 16) (v : BitVec 32) :
    applyDeviceWrite c s rd v = ({ c with regs := c.regs.set rd v }, s) := by
  cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd h (by decide)

private theorem c0_bv32_zeroExtend64_setWidth (x : BitVec 32) :
    (x.zeroExtend 64).setWidth 32 = x := by wnf_bv

private theorem c0_bv32_mask_idem (x : BitVec 32) :
    (x &&& ~~~1#32) &&& ~~~1#32 = x &&& ~~~1#32 := by wnf_bv

private theorem c0_nextPc_roundtrip (pc : BitVec 32) (sz : Nat) :
    (Int64.ofBitVec (((pc &&& ~~~1#32) + BitVec.ofNat 32 sz &&& ~~~1#32).zeroExtend 64)
      ).toBitVec.setWidth 32 &&& ~~~1#32 =
    ((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
  rw [Int64.toBitVec_ofBitVec, c0_bv32_zeroExtend64_setWidth, c0_bv32_mask_idem]

private theorem c0_coreIoExec_of_step {cid : CoreId} {c c' : BioCoreState}
    {sh sh' : BioSharedState} {d : DecodedBioInstr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hng : bioInstrNoGpio d = true)
    (hstep : ∀ e : BioCoreEnv, stepCore cid c sh e = (c', sh', .stepped))
    (hcomm : SharedCommStateEq sh' sh) (hgp : sh'.gpio = sh.gpio)
    (him : ∀ o, o ≠ cid → sh'.imems.get o = sh.imems.get o) :
    CoreIoExec cid c sh [clk] c' sh' [] [c.pc] :=
  CoreIoExec.single
    (by
      rw [hstep]
      exact ⟨rfl, rfl⟩)
    hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by
        rw [hstep]
        intro h
        cases h)
      (by
        rw [hstep]
        intro h
        cases h))
    (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_bioInstr hnt hnp hdec hng))
    hcomm hgp him

theorem c0_coreIoExec_lui_step {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .LUI rd (.int64 imm)) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := (imm.toBitVec.setWidth 32) <<< 12
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd ((imm.toBitVec.setWidth 32) <<< 12) }, sh, .stepped) := by
    intro e
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hrb : checkArchReadBlock c sh (.LUI rd (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.LUI rd (.int64 imm)) = 0#4 from rfl,
        show firstEmptyFifo sh 0#4 = none from rfl,
        show archEventRd (.LUI rd (.int64 imm)) = false from rfl]
      rfl
    have hrd : opArchRd (.LUI rd (.int64 imm)) = some rd := by
      unfold opArchRd bioDestReg
      dsimp only
      cases rd with | x0 => exact absurd rfl hrd0 | _ => rfl
    have hdp : execBioDatapathOp cid sh (archEvalRegs cid c sh e (.LUI rd (.int64 imm)))
        (c.pc &&& ~~~1#32) (.LUI rd (.int64 imm)) d.size (some rd) =
        some (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
          some ((imm.toBitVec.setWidth 32) <<< 12), sh) := by
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
        Option.map, isFenceOp, Config.rv32imc, Config.bits, Xlen.bits, Bool.false_eq_true,
        ↓reduceIte]
      rw [RegFile.get_set_same _ hrd0, c0_nextPc_roundtrip]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.signExtend_eq]
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, show archFifoRdMask (.LUI rd (.int64 imm)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl, hrd, hdp]
    dsimp only
    rw [c0_checkWriteBlock_lt16 sh e hrd16]
    dsimp only
    rw [c0_applyDeviceWrite_lt16 c sh hrd0 hrd16]
  exact c0_coreIoExec_of_step clk hnt hnp hdec hng hstep (sharedCommStateEq_refl _) rfl
    (fun _ _ => rfl)

theorem c0_coreIoExec_addi_step {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .ADDI rd rs1 (.int64 imm))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs16 : rs1.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs1 + imm.toBitVec.setWidth 32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd (c.regs.get rs1 + imm.toBitVec.setWidth 32) },
         sh, .stepped) := by
    intro e
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have ham : archFifoRdMask (.ADDI rd rs1 (.int64 imm)) = 0#4 := by
      unfold archFifoRdMask
      dsimp only [opSrcRegs]
      cases rs1 <;> first | rfl | exact absurd hrs16 (by decide)
    have hev : archEventRd (.ADDI rd rs1 (.int64 imm)) = false := by
      unfold archEventRd
      dsimp only [opSrcRegs]
      cases rs1 <;> first | rfl | exact absurd hrs16 (by decide)
    have hrb : checkArchReadBlock c sh (.ADDI rd rs1 (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [ham, show firstEmptyFifo sh 0#4 = none from rfl, hev]
      rfl
    have hrd : opArchRd (.ADDI rd rs1 (.int64 imm)) = some rd := by
      unfold opArchRd bioDestReg
      dsimp only
      cases rd with | x0 => exact absurd rfl hrd0 | _ => rfl
    have hget : (archEvalRegs cid c sh e (.ADDI rd rs1 (.int64 imm))).get rs1 = c.regs.get rs1 := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (show ¬ rs1.toNat ≥ 16 by omega)]
      exact BioRegs.toRegFile_get_lt16 _ hrs16
    have hdp : execBioDatapathOp cid sh (archEvalRegs cid c sh e (.ADDI rd rs1 (.int64 imm)))
        (c.pc &&& ~~~1#32) (.ADDI rd rs1 (.int64 imm)) d.size (some rd) =
        some (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
          some (c.regs.get rs1 + imm.toBitVec.setWidth 32), sh) := by
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
        Option.map, isFenceOp, Config.rv32imc, Config.bits, Xlen.bits, Bool.false_eq_true,
        ↓reduceIte]
      rw [hget, RegFile.get_set_same _ hrd0, c0_nextPc_roundtrip]
      simp only [Bool.false_eq_true, ↓reduceIte]
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl, hrd, hdp]
    dsimp only
    rw [c0_checkWriteBlock_lt16 sh e hrd16]
    dsimp only
    rw [c0_applyDeviceWrite_lt16 c sh hrd0 hrd16]
  exact c0_coreIoExec_of_step clk hnt hnp hdec hng hstep (sharedCommStateEq_refl _) rfl
    (fun _ _ => rfl)

theorem c0_coreIoExec_add_pure_step {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 rs2 : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .ADD rd rs1 rs2)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16) (hrs2 : rs2.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs1 + c.regs.get rs2
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd (c.regs.get rs1 + c.regs.get rs2) }, sh, .stepped) := by
    intro e
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hm1 : fifoMaskOfReg rs1 = 0#4 := by
      cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
    have hm2 : fifoMaskOfReg rs2 = 0#4 := by
      cases rs2 <;> first | rfl | exact absurd hrs2 (by decide)
    have ham : archFifoRdMask (.ADD rd rs1 rs2) = 0#4 := by
      unfold archFifoRdMask
      dsimp only [opSrcRegs]
      rw [hm1, hm2]
      rfl
    have hev : archEventRd (.ADD rd rs1 rs2) = false := by
      unfold archEventRd
      dsimp only [opSrcRegs]
      have h1 : (some rs1 == some .x30) = false := by
        cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
      have h2 : (some rs2 == some .x30) = false := by
        cases rs2 <;> first | rfl | exact absurd hrs2 (by decide)
      rw [h1, h2]
      rfl
    have hrb : checkArchReadBlock c sh (.ADD rd rs1 rs2) = none := by
      unfold checkArchReadBlock
      rw [ham, show firstEmptyFifo sh 0#4 = none from rfl, hev]
      rfl
    have hrd : opArchRd (.ADD rd rs1 rs2) = some rd := by
      unfold opArchRd bioDestReg
      dsimp only
      cases rd with | x0 => exact absurd rfl hrd0 | _ => rfl
    have hEval : archEvalRegs cid c sh e (.ADD rd rs1 rs2) = c.regs.toRegFile := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (show ¬ rs1.toNat ≥ 16 by omega),
        ite_eq_right (show ¬ rs2.toNat ≥ 16 by omega)]
    have hdp : execBioDatapathOp cid sh c.regs.toRegFile (c.pc &&& ~~~1#32)
        (.ADD rd rs1 rs2) d.size (some rd) =
        some (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
          some (c.regs.get rs1 + c.regs.get rs2), sh) := by
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, Option.map, isFenceOp,
        Config.rv32imc, Config.bits, Xlen.bits, Bool.false_eq_true, ↓reduceIte]
      rw [BioRegs.toRegFile_get_lt16 _ hrs1, BioRegs.toRegFile_get_lt16 _ hrs2,
        RegFile.get_set_same _ hrd0, c0_nextPc_roundtrip]
      simp only [Bool.false_eq_true, ↓reduceIte]
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl, hrd, hEval, hdp]
    dsimp only
    rw [c0_checkWriteBlock_lt16 sh e hrd16]
    dsimp only
    rw [c0_applyDeviceWrite_lt16 c sh hrd0 hrd16]
  exact c0_coreIoExec_of_step clk hnt hnp hdec hng hstep (sharedCommStateEq_refl _) rfl
    (fun _ _ => rfl)

theorem c0_coreIoExec_jal_step {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .JAL rd (.int64 imm)) (hrd16 : rd.toNat < 16) :
    let pc0 := c.pc &&& ~~~1#32
    let link := (pc0 + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let tgt := ((Int64.ofBitVec (pc0.zeroExtend 64) + imm).toBitVec.setWidth 32) &&& ~~~1#32
    CoreIoExec cid c sh [clk]
      { c with pc := tgt, regs := if rd = .x0 then c.regs else c.regs.set rd link }
      sh [] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      let pc0 := c.pc &&& ~~~1#32
      let link := (pc0 + BitVec.ofNat 32 d.size) &&& ~~~1#32
      let tgt := ((Int64.ofBitVec (pc0.zeroExtend 64) + imm).toBitVec.setWidth 32) &&& ~~~1#32
      stepCore cid c sh e =
        ({ c with pc := tgt, regs := if rd = .x0 then c.regs else c.regs.set rd link },
         sh, .stepped) := by
    intro e
    dsimp only
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    let pc0 := c.pc &&& ~~~1#32
    let link := (pc0 + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let tgt := ((Int64.ofBitVec (pc0.zeroExtend 64) + imm).toBitVec.setWidth 32) &&& ~~~1#32
    have hrb : checkArchReadBlock c sh (.JAL rd (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.JAL rd (.int64 imm)) = 0#4 from rfl,
        show firstEmptyFifo sh 0#4 = none from rfl,
        show archEventRd (.JAL rd (.int64 imm)) = false from rfl]
      rfl
    have hdp0 : ∀ (ord : Option Reg),
        (match ord with | none => rd = .x0 | some r => r = rd ∧ rd ≠ .x0) →
        execBioDatapathOp cid sh (archEvalRegs cid c sh e (.JAL rd (.int64 imm)))
          pc0 (.JAL rd (.int64 imm)) d.size ord = some (tgt, ord.map fun _ => link, sh) := by
      intro ord hord
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!,
        MachineData.setReg, evalBioEffects, Option.map, isFenceOp, Config.rv32imc, Config.bits,
        Config.ialign, Xlen.bits, Bool.false_eq_true, ↓reduceIte]
      simp only [Int64.toBitVec_ofBitVec, c0_bv32_zeroExtend64_setWidth, c0_bv32_mask_idem]
      cases ord with
      | none => rfl
      | some r =>
        rcases hord with ⟨rfl, hne⟩
        simp only [Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hne]
        rfl
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, show archFifoRdMask (.JAL rd (.int64 imm)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl]
    by_cases hrd0 : rd = .x0
    · subst hrd0
      rw [show opArchRd (.JAL .x0 (.int64 imm)) = none from rfl, hdp0 none rfl]
      rfl
    · have hrd : opArchRd (.JAL rd (.int64 imm)) = some rd := by
        unfold opArchRd bioDestReg
        dsimp only
        cases rd with | x0 => exact absurd rfl hrd0 | _ => rfl
      rw [hrd, hdp0 (some rd) ⟨rfl, hrd0⟩]
      dsimp only [Option.map]
      rw [c0_checkWriteBlock_lt16 sh e hrd16]
      dsimp only
      rw [c0_applyDeviceWrite_lt16 c sh hrd0 hrd16, ite_eq_right hrd0]
  exact c0_coreIoExec_of_step clk hnt hnp hdec hng hstep (sharedCommStateEq_refl _) rfl
    (fun _ _ => rfl)

theorem c0_coreIoExec_jalr_ret_step {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .JALR .x0 .x1 (.int64 0)) :
    CoreIoExec cid c sh [clk] { c with pc := c.regs.get .x1 &&& ~~~1#32 } sh [] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e = ({ c with pc := c.regs.get .x1 &&& ~~~1#32 }, sh, .stepped) := by
    intro e
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hrb : checkArchReadBlock c sh (.JALR .x0 .x1 (.int64 0)) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.JALR .x0 .x1 (.int64 0)) = 0#4 from rfl,
        show firstEmptyFifo sh 0#4 = none from rfl,
        show archEventRd (.JALR .x0 .x1 (.int64 0)) = false from rfl]
      rfl
    have hget1 :
        (archEvalRegs cid c sh e (.JALR .x0 .x1 (.int64 0))).get .x1 = c.regs.get .x1 := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (by decide : ¬ Reg.toNat .x1 ≥ 16)]
      exact BioRegs.toRegFile_get_lt16 _ (by decide)
    have hdp : execBioDatapathOp cid sh (archEvalRegs cid c sh e (.JALR .x0 .x1 (.int64 0)))
        (c.pc &&& ~~~1#32) (.JALR .x0 .x1 (.int64 0)) d.size none =
        some (c.regs.get .x1 &&& ~~~1#32, none, sh) := by
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
        Option.map, isFenceOp, Config.rv32imc, Config.bits, Config.ialign, Xlen.bits]
      rw [hget1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      simp only [Int64.toBitVec_ofBitVec, c0_bv32_zeroExtend64_setWidth, c0_bv32_mask_idem]
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, show archFifoRdMask (.JALR .x0 .x1 (.int64 0)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl,
      show opArchRd (.JALR .x0 .x1 (.int64 0)) = none from rfl, hdp]
  exact c0_coreIoExec_of_step clk hnt hnp hdec hng hstep (sharedCommStateEq_refl _) rfl
    (fun _ _ => rfl)

theorem c0_coreIoExec_bne_zero_step {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs1 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .BNE rs1 .x0 (.int64 imm)) (hrs1 : rs1.toNat < 16) :
    let pc0 := c.pc &&& ~~~1#32
    let tgt := ((Int64.ofBitVec (pc0.zeroExtend 64) + imm).toBitVec.setWidth 32) &&& ~~~1#32
    let fall := (pc0 + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let nextPc := if c.regs.get rs1 != 0#32 then tgt else fall
    CoreIoExec cid c sh [clk] { c with pc := nextPc } sh [] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      let pc0 := c.pc &&& ~~~1#32
      let tgt := ((Int64.ofBitVec (pc0.zeroExtend 64) + imm).toBitVec.setWidth 32) &&& ~~~1#32
      let fall := (pc0 + BitVec.ofNat 32 d.size) &&& ~~~1#32
      let nextPc := if c.regs.get rs1 != 0#32 then tgt else fall
      stepCore cid c sh e = ({ c with pc := nextPc }, sh, .stepped) := by
    intro e
    dsimp only
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hm1 : fifoMaskOfReg rs1 = 0#4 := by
      cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
    have ham : archFifoRdMask (.BNE rs1 .x0 (.int64 imm)) = 0#4 := by
      unfold archFifoRdMask
      dsimp only [opSrcRegs]
      rw [hm1]
      rfl
    have hev : archEventRd (.BNE rs1 .x0 (.int64 imm)) = false := by
      unfold archEventRd
      dsimp only [opSrcRegs]
      have h1 : (some rs1 == some .x30) = false := by
        cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
      rw [h1]
      rfl
    have hrb : checkArchReadBlock c sh (.BNE rs1 .x0 (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [ham, show firstEmptyFifo sh 0#4 = none from rfl, hev]
      rfl
    have hEval : archEvalRegs cid c sh e (.BNE rs1 .x0 (.int64 imm)) = c.regs.toRegFile := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (show ¬ rs1.toNat ≥ 16 by omega), ite_eq_right (by decide)]
    have hdp : execBioDatapathOp cid sh c.regs.toRegFile (c.pc &&& ~~~1#32)
        (.BNE rs1 .x0 (.int64 imm)) d.size none =
        some (if c.regs.get rs1 != 0#32 then
          ((Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64) + imm).toBitVec.setWidth 32) &&&
            ~~~1#32
          else ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32, none, sh) := by
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!,
        evalBioEffects, Option.map, isFenceOp, Config.rv32imc, Config.bits, Config.ialign,
        Xlen.bits]
      rw [BioRegs.toRegFile_get_lt16 _ hrs1, show c.regs.toRegFile.get .x0 = 0#32 from rfl]
      cases hne : (c.regs.get rs1 != 0#32)
      · simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects, c0_nextPc_roundtrip]
      · simp only [↓reduceIte, evalBioEffects, Int64.toBitVec_ofBitVec,
          c0_bv32_zeroExtend64_setWidth, c0_bv32_mask_idem]
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl,
      show opArchRd (.BNE rs1 .x0 (.int64 imm)) = none from rfl, hEval, hdp]
  exact c0_coreIoExec_of_step clk hnt hnp hdec hng hstep (sharedCommStateEq_refl _) rfl
    (fun _ _ => rfl)

theorem c0_stepCore_add_evWait_blocked {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x30)
    (hm : c.eventMask ≠ 0#32) (he : (c.eventMask &&& sh.aggregatedEvents) = 0#32) :
    stepCore cid c sh env = (c, sh, .blocked .event) := by
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf, hop]
  unfold stepCoreCleanOp checkArchReadBlock
  rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
    show firstEmptyFifo sh 0#4 = none from rfl,
    show archEventRd (.ADD rd .x0 .x30) = true from rfl]
  simp [bne_iff_ne, hm, he]

/-! ## 3. Core 0 Local SRAM Word-Sequence Helpers -/

/-- Write a list of 32-bit words sequentially into `im` starting at byte address `dst`. -/
noncomputable def c0WriteWordsImem (im : Imem) (dst : BitVec 32) : List (BitVec 32) → Imem
  | [] => im
  | w :: ws =>
    c0WriteWordsImem (im.writeMasked (dst.extractLsb' 2 10) w 0xf#4) (dst + 4#32) ws

/-- Read `n` sequential 32-bit words from `im` starting at byte address `src`. -/
noncomputable def c0ReadWordsImem (im : Imem) (src : BitVec 32) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => im.readWord (src.extractLsb' 2 10) :: c0ReadWordsImem im (src + 4#32) n

theorem c0ReadWordsImem_length (im : Imem) (src : BitVec 32) (n : Nat) :
    (c0ReadWordsImem im src n).length = n := by
  induction n generalizing src with
  | zero => rfl
  | succ n ih =>
    simp only [c0ReadWordsImem, List.length_cons, ih]

private theorem c0_wordMem_readWord_writeMasked_full_same (im : Imem) (a : BitVec 10)
    (v : BitVec 32) : (im.writeMasked a v 0xf#4).readWord a = v := by
  unfold WordMem.writeMasked
  simp only [show (0xf#4 == 0#4) = false by decide, Bool.false_eq_true, ↓reduceIte,
    WordMem.readWord_writeWord_same]
  unfold mergeWordMask
  simp only [show (0xf#4 : BitVec 4).getLsbD 0 = true by decide,
    show (0xf#4 : BitVec 4).getLsbD 1 = true by decide,
    show (0xf#4 : BitVec 4).getLsbD 2 = true by decide,
    show (0xf#4 : BitVec 4).getLsbD 3 = true by decide, ↓reduceIte]
  wnf_bv

private theorem c0_wordMem_readWord_writeMasked_ne (im : Imem) {a₁ a₂ : BitVec 10}
    (hne : a₁ ≠ a₂) (v : BitVec 32) :
    (im.writeMasked a₁ v 0xf#4).readWord a₂ = im.readWord a₂ := by
  unfold WordMem.writeMasked
  simp only [show (0xf#4 == 0#4) = false by decide, Bool.false_eq_true, ↓reduceIte]
  exact WordMem.readWord_writeWord_ne im hne _

theorem c0ImemLoaded_writeMasked_hi {im : Imem} (hload : C0ImemLoaded im)
    {a : BitVec 32} (haLo : 0x0ec8 ≤ a.toNat) (haHi : a.toNat < 0x1000) (v : BitVec 32) :
    C0ImemLoaded (im.writeMasked (a.extractLsb' 2 10) v 0xf#4) := by
  intro idx hidx
  have hlen : c0ImageWords.length = 946 := c0ImageWords_length
  have hne : a.extractLsb' 2 10 ≠ BitVec.ofNat 10 idx := by
    intro heq
    have hnat := congrArg BitVec.toNat heq
    have h1 : (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat]
      omega
    have h2 : (BitVec.ofNat 10 idx).toNat = idx := by
      simp only [BitVec.toNat_ofNat]
      omega
    omega
  rw [c0_wordMem_readWord_writeMasked_ne im hne v]
  exact hload idx hidx

theorem c0WriteWordsImem_preserves_loaded {im : Imem} (hload : C0ImemLoaded im)
    (ws : List (BitVec 32)) {dst : BitVec 32}
    (hlo : 0x0ec8 ≤ dst.toNat) (hhi : dst.toNat + 4 * ws.length ≤ 0x1000) :
    C0ImemLoaded (c0WriteWordsImem im dst ws) := by
  induction ws generalizing im dst with
  | nil => exact hload
  | cons w rest ih =>
    simp only [List.length_cons] at hhi
    have hload1 := c0ImemLoaded_writeMasked_hi hload hlo (by omega) w
    have hadd : (dst + 4#32).toNat = dst.toNat + 4 := by wnf_omega
    exact ih hload1 (by omega) (by omega)

theorem c0WriteWordsImem_readWord_outside (im : Imem) (ws : List (BitVec 32))
    {dst : BitVec 32} (hhi : dst.toNat + 4 * ws.length ≤ 0x1000)
    {idx : BitVec 10} (hout : idx.toNat < dst.toNat / 4 ∨
      dst.toNat / 4 + ws.length ≤ idx.toNat) :
    (c0WriteWordsImem im dst ws).readWord idx = im.readWord idx := by
  induction ws generalizing im dst with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.length_cons] at hhi hout
    have hadd : (dst + 4#32).toNat = dst.toNat + 4 := by wnf_omega
    have hne : dst.extractLsb' 2 10 ≠ idx := by
      intro heq
      have hnat := congrArg BitVec.toNat heq
      have h1 : (dst.extractLsb' 2 10).toNat = dst.toNat / 4 := by
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat]
        omega
      omega
    rw [c0WriteWordsImem, ih _ (by omega) (by omega),
      c0_wordMem_readWord_writeMasked_ne im hne w]

theorem c0ReadWordsImem_c0WriteWordsImem (im : Imem) (ws : List (BitVec 32))
    {dst : BitVec 32} (hal : dst.toNat % 4 = 0)
    (hhi : dst.toNat + 4 * ws.length ≤ 0x1000) :
    c0ReadWordsImem (c0WriteWordsImem im dst ws) dst ws.length = ws := by
  induction ws generalizing im dst with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.length_cons] at hhi
    have hadd : (dst + 4#32).toNat = dst.toNat + 4 := by wnf_omega
    have h1 : (dst.extractLsb' 2 10).toNat = dst.toNat / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat]
      omega
    simp only [c0WriteWordsImem, List.length_cons, c0ReadWordsImem]
    rw [c0WriteWordsImem_readWord_outside _ rest (by omega) (Or.inl (by omega)),
      c0_wordMem_readWord_writeMasked_full_same, ih _ (by omega) (by omega)]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
