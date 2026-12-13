/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CompiledBytesLiteral
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xConcreteWitness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndCore
public import LeanQbe.T.Rv32.ByteSemBridge
public import LeanQbe.T.Logic.MemLemmas

import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xSumArrayDatapath
import LeanQbe.T.Rv32.Examples.SumArray32Spec
import LeanQbe.T.Rv32.Compile
import LeanQbe.T.Rv32.Assemble
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x Milestone 4 End-to-End Hardware & Silicon Bridge — `addMul32`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndAddMul`)

Proves the complete compiled `addMul32(a, b, c) = a * b + c` end-to-end refinement bridge across
all four Baochip-1x hardware tiers with **ZERO `CoreStepGuard`**, **ZERO `PipeGhost`**, **ZERO
`hNoEbreak`**, and **ZERO `Kraken.*` or compiler types** in any exported theorem statement:

1. `addMul32_vexCore_bridge`: 3-clock-domain `VexCoreBusStep` refinement.
2. `addMul32_quartz_bridge`: 11,548-FF whole-chip `QuartzChipClosedRun` refinement.
3. `addMul32_silicon_bridge`: synthesized gate-level `SiliconChipClosedRun` refinement.
4. `addMul32_silicon_cert_bridge`: 1-line corollary from `Baochip1xSiliconCorrectness`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Rv32.Examples
open LeanQbe.T.Examples.Quartz Elab Backend Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs
  DecodeSpecs CoreStageSpecs CacheSpecs DebugSpecs CsrMmuSpecs PipeArbFetchRegSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  Rv32IsaSpec CoreInv CoreBridge CoreInvConcrete Baochip1xRefinesRv32 Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

@[expose] public section

/-- RISC-V ILP32 callee-saved register indices `s0..s11` (`x8`, `x9`, `x18`–`x27`), unified with
`calleeSavedRegs`. -/
abbrev bao1xCalleeSavedIdx : List (Fin 32) := calleeSavedRegs

end

/-! ## 1. Static Kernel-Decidable Certificates for `addMul32Bytes ++ nopPad16` -/

public section

open Kraken.RISCV

@[expose] def addMul32Padded : ByteArray :=
  addMul32Bytes ++ nopPad16

private theorem addMul32Padded_size : addMul32Padded.size = 84 := rfl

set_option maxHeartbeats 500000 in
private theorem addMul32Padded_bareMMode :
    imgAllBareMModeBool addMul32Padded = true := by decide

set_option maxHeartbeats 500000 in
private theorem addMul32Padded_fullWord :
    imgAllStoresFullWordBool addMul32Padded = true := by decide

/-- Registers written by non-bypassed (`lw`/`mul`) instructions in `addMul32`: `{x1, x5, x6, x10}`.
Disjoint from every unused `rs1`/`rs2` field across all 21 words of `addMul32Bytes ++ nopPad16`. -/
private def isAddMulUnbypRd (r : BitVec 5) : Bool :=
  r == 1#5 || r == 5#5 || r == 6#5 || r == 10#5

private def wordUnusedRegSafeBool (w : BitVec 32) : Bool :=
  let d := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)
  let rd := w.extractLsb' 7 5
  let rs1 := w.extractLsb' 15 5
  let rs2 := w.extractLsb' 20 5
  let stageOk :=
    !(d.ctrl.rfWe == 1#1 && (d.ctrl.bypEx != 1#1 || d.ctrl.bypMem != 1#1)) || isAddMulUnbypRd rd
  let dec1Ok := !(d.rs1Use == 0#1) || !isAddMulUnbypRd rs1
  let dec2Ok := !(d.rs2Use == 0#1) || !isAddMulUnbypRd rs2
  stageOk && dec1Ok && dec2Ok

private def imgUnusedRegSafeLoop (img : ByteArray) : Nat → Bool
  | 0 => true
  | k + 1 => wordUnusedRegSafeBool (readU32LE img (4 * k)) && imgUnusedRegSafeLoop img k

private theorem imgUnusedRegSafeLoop_spec {img : ByteArray} :
    ∀ {m : Nat}, imgUnusedRegSafeLoop img m = true →
      ∀ i < m, wordUnusedRegSafeBool (readU32LE img (4 * i)) = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi => by
    simp only [imgUnusedRegSafeLoop, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact imgUnusedRegSafeLoop_spec h.2 i hlt
    · exact h.1

private def imgUnusedRegSafeRange (img : ByteArray) (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => wordUnusedRegSafeBool (readU32LE img (4 * (lo + k))) && imgUnusedRegSafeRange img lo k

private theorem imgUnusedRegSafeRange_spec {img : ByteArray} :
    ∀ {lo m : Nat}, imgUnusedRegSafeRange img lo m = true →
      ∀ i, lo ≤ i → i < lo + m → wordUnusedRegSafeBool (readU32LE img (4 * i)) = true
  | _, 0, _, _, hlo, hhi => by omega
  | lo, k + 1, h, i, hlo, hhi => by
    simp only [imgUnusedRegSafeRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hhi) with hlt | rfl
    · exact imgUnusedRegSafeRange_spec h.2 i hlo hlt
    · exact h.1

private theorem imgUnusedRegSafeLoop_of_forall {img : ByteArray} :
    ∀ {m : Nat}, (∀ i < m, wordUnusedRegSafeBool (readU32LE img (4 * i)) = true) →
      imgUnusedRegSafeLoop img m = true
  | 0, _ => rfl
  | k + 1, h => by
    simp only [imgUnusedRegSafeLoop, Bool.and_eq_true]
    exact ⟨h k (Nat.lt_succ_self k),
      imgUnusedRegSafeLoop_of_forall (fun i hi => h i (Nat.lt_succ_of_lt hi))⟩

private theorem addMul32Padded_unusedRegSafe_c0 :
    imgUnusedRegSafeRange addMul32Padded 0 11 = true := by decide

private theorem addMul32Padded_unusedRegSafe_c1 :
    imgUnusedRegSafeRange addMul32Padded 11 10 = true := by decide

private theorem addMul32Padded_unusedRegSafe :
    imgUnusedRegSafeLoop addMul32Padded 21 = true := by
  refine imgUnusedRegSafeLoop_of_forall fun i hi => ?_
  by_cases hlt : i < 11
  · exact imgUnusedRegSafeRange_spec addMul32Padded_unusedRegSafe_c0 i (Nat.zero_le _) hlt
  · exact imgUnusedRegSafeRange_spec addMul32Padded_unusedRegSafe_c1 i (by omega) hi

/-- Pure decidable checker: every word in `[0, 4*n)` is straight-line (`branchCtrl = inc` and
`predBranched = 0#1`). -/
private def isBranchCtrlInc : BranchCtrl → Bool
  | .inc => true
  | _ => false

private theorem branchCtrl_eq_inc_of_isInc {bc : BranchCtrl} (h : isBranchCtrlInc bc = true) :
    bc = BranchCtrl.inc := by
  cases bc <;> simp [isBranchCtrlInc] at h ⊢

private def imgPrefixIncLoop (img : ByteArray) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval (readU32LE img (4 * k)))).ctrl
    isBranchCtrlInc c.branchCtrl && (c.predBranched == 0#1) && imgPrefixIncLoop img k

private theorem imgPrefixIncLoop_spec {img : ByteArray} :
    ∀ {m : Nat}, imgPrefixIncLoop img m = true →
      ∀ i < m,
        let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval
          (readU32LE img (4 * i)))).ctrl
        c.branchCtrl = BranchCtrl.inc ∧ c.predBranched = 0#1
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi => by
    simp only [imgPrefixIncLoop, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact imgPrefixIncLoop_spec h.2 i hlt
    · exact ⟨branchCtrl_eq_inc_of_isInc h.1.1, h.1.2⟩

private theorem addMul32_prefix16_inc : imgPrefixIncLoop addMul32Padded 16 = true := by decide

private theorem addMul32_word60_eq : readU32LE addMul32Padded 60 = 0x02010113#32 := by decide
private theorem addMul32_word64_eq : readU32LE addMul32Padded 64 = 0x00008067#32 := by decide
private theorem addMul32_word68_eq : readU32LE addMul32Padded 68 = 0x00000013#32 := by decide
private theorem addMul32_word72_eq : readU32LE addMul32Padded 72 = 0x00000013#32 := by decide
private theorem decode_word60_noMem :
    (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x02010113#32)).ctrl.memEn = 0#1 := by
  decide
private theorem decode_word64_props :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x00008067#32)).ctrl
    c.branchCtrl = BranchCtrl.jalr ∧ c.predBranched = 0#1 ∧ c.memEn = 0#1 ∧ c.isDiv = 0#1 := by
  decide
private theorem decode_nop_props :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x00000013#32)).ctrl
    c.branchCtrl = BranchCtrl.inc ∧ c.predBranched = 0#1 ∧ c.memEn = 0#1 := by
  decide

/-! ## 2. Address, Word-Fetch, and Branch-Unit Helpers -/

private theorem bv8_append4_assoc_am (b3 b2 b1 b0 : BitVec 8) :
    b3 ++ (b2 ++ (b1 ++ b0)) = b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]; grind

private theorem readU32LE_eq_readWord32_am {codeMem : PhysMem} {baseAddr pc : BitVec 32}
    {img : ByteArray}
    (hImg : PhysMemHasBytes codeMem baseAddr img)
    (hM2 : InM2Aperture baseAddr img.size)
    (hGe : baseAddr.toNat ≤ pc.toNat)
    (h4 : (pc.toNat - baseAddr.toNat) + 4 ≤ img.size) :
    readU32LE img (pc.toNat - baseAddr.toNat) = codeMem.readWord32 pc := by
  let off := pc.toNat - baseAddr.toNat
  have hnw := hM2.no_wrap
  have hByte : ∀ k < 4, (byteAt img (off + k)).toBitVec = codeMem (pc + BitVec.ofNat 32 k) := by
    intro k hk
    have hlt : off + k < img.size := by omega
    have hAddr : pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 (off + k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hAddr, hImg (off + k) hlt]; simp [byteAt, hlt]
  unfold readU32LE PhysMem.readWord32
  have h0 := hByte 0 (by decide); simp only [Nat.add_zero, BitVec.add_zero] at h0
  rw [h0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
  exact bv8_append4_assoc_am _ _ _ _

private theorem pc_mod4_of_extract02_am {pc : BitVec 32} (h : pc.extractLsb' 0 2 = 0#2) :
    pc.toNat % 4 = 0 := by
  simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat h

private theorem addrInRange_weaken {baseAddr pc : BitVec 32} {n m : Nat}
    (h : AddrInRange baseAddr n pc) (hle : n ≤ m) : AddrInRange baseAddr m pc :=
  ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left hle _)⟩

private theorem addrInRange_of_eq_offset {baseAddr : BitVec 32} {len off : Nat}
    (hM2 : InM2Aperture baseAddr len) (hoff : off < len) :
    AddrInRange baseAddr len (baseAddr + BitVec.ofNat 32 off) := by
  have hnw := hM2.no_wrap
  have hNat : (baseAddr + BitVec.ofNat 32 off).toNat = baseAddr.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩

private theorem offset_sub_toNat {baseAddr : BitVec 32} {len off : Nat}
    (hM2 : InM2Aperture baseAddr len) (hoff : off < len) :
    (baseAddr + BitVec.ofNat 32 off).toNat - baseAddr.toNat = off := by
  have hnw := hM2.no_wrap
  have hNat : (baseAddr + BitVec.ofNat 32 off).toNat = baseAddr.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
  omega

theorem range64_of_range68_ne64 {baseAddr pc : BitVec 32}
    (hM2 : InM2Aperture baseAddr 84) (hBase4 : baseAddr.toNat % 4 = 0)
    (hAl : pc.extractLsb' 0 2 = 0#2) (h68 : AddrInRange baseAddr 68 pc)
    (hNe : pc ≠ baseAddr + 64#32) : AddrInRange baseAddr 64 pc := by
  have hnw := hM2.no_wrap
  have hPc4 := pc_mod4_of_extract02_am hAl
  have hLo := h68.1; have hHi := h68.2
  refine ⟨hLo, ?_⟩
  by_cases hLt : pc.toNat < baseAddr.toNat + 64
  · exact hLt
  · exfalso
    have hEq : pc = baseAddr + 64#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact hNe hEq

private theorem range68_add4_of_range64 {baseAddr pc : BitVec 32}
    (hM2 : InM2Aperture baseAddr 84) (h64 : AddrInRange baseAddr 64 pc) :
    AddrInRange baseAddr 68 (pc + 4#32) := by
  have hnw := hM2.no_wrap
  have hLo := h64.1; have hHi := h64.2
  have hNat : (pc + 4#32).toNat = pc.toNat + 4 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨by omega, by omega⟩

private theorem branchUnit_inc_branchDo_zero (rs1 : BitVec 32) (pcHi : BitVec 31)
    (instHi : BitVec 25) (srcOut : AluBranchShift.SrcOut.qtype.interp) :
    (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (BranchCtrl.inc.toQ, 0#1, 0#1, rs1, pcHi, instHi, srcOut, ()))).branchDo = 0#1 := by
  change (0#1 ^^^ 0#1) = 0#1; decide

private theorem branchUnit_jalr_branchDo_one (rs1 : BitVec 32) (pcHi : BitVec 31)
    (instHi : BitVec 25) (srcOut : AluBranchShift.SrcOut.qtype.interp) :
    (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (BranchCtrl.jalr.toQ, 0#1, 0#1, rs1, pcHi, instHi, srcOut, ()))).branchDo = 1#1 := by
  change (1#1 ^^^ 0#1) = 1#1; decide

private theorem prefix16_ctrl {codeMem : PhysMem} {baseAddr pc : BitVec 32}
    (hImg : PhysMemHasBytes codeMem baseAddr addMul32Padded)
    (hM2 : InM2Aperture baseAddr 84) (hBase4 : baseAddr.toNat % 4 = 0)
    (hAl : pc.extractLsb' 0 2 = 0#2) (h64 : AddrInRange baseAddr 64 pc) :
    let inst := codeMem.readWord32 pc
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    c.branchCtrl = BranchCtrl.inc ∧ c.predBranched = 0#1 := by
  have hPc4 := pc_mod4_of_extract02_am hAl
  have hLo := h64.1; have hHi := h64.2
  have hOff4 : (pc.toNat - baseAddr.toNat) % 4 = 0 := by omega
  have h4 : (pc.toNat - baseAddr.toNat) + 4 ≤ addMul32Padded.size := by
    rw [addMul32Padded_size]; omega
  have hW := readU32LE_eq_readWord32_am hImg (by rwa [addMul32Padded_size]) hLo h4
  have hIdx : (pc.toNat - baseAddr.toNat) / 4 < 16 := by omega
  have hMul : 4 * ((pc.toNat - baseAddr.toNat) / 4) = pc.toNat - baseAddr.toNat := by omega
  have hP := imgPrefixIncLoop_spec addMul32_prefix16_inc _ hIdx
  rw [hMul, hW] at hP
  exact hP

private theorem nextPc_eq_add4_of_inc {pc inst : BitVec 32} {regs : Fin 32 → BitVec 32}
    {mem mem' : PhysMem} {rd : Fin 32} {wbData nextPc : BitVec 32}
    (hExec : InstExecMatchesDatapath pc inst regs mem rd wbData nextPc mem')
    (hInc : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.branchCtrl =
      BranchCtrl.inc) :
    nextPc = pc + 4#32 := by
  have hEx := hExec.2
  dsimp only at hEx
  split at hEx
  · exact hEx.2.2.1
  · have hNp := hEx.2.2.1
    rw [hInc, branchUnit_inc_branchDo_zero] at hNp
    simpa using hNp

private theorem btfn_eq_add4_of_pred0 {pc inst : BitVec 32}
    (hPr0 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.predBranched = 0#1) :
    btfnPredNextPc pc inst = pc + 4#32 := by
  unfold btfnPredNextPc; dsimp only; rw [hPr0]; simp

theorem mem_branchDo_zero_of_range64
    {baseAddr : BitVec 32} {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    {m : StageGhostEntry}
    (hFull : FullCoreInv addMul32Padded baseAddr s env g)
    (hM2 : InM2Aperture baseAddr 84) (hBase4 : baseAddr.toNat % 4 = 0)
    (hMG : g.memG = some m) (h64 : AddrInRange baseAddr 64 m.pc) :
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1 ∧
    m.nextPc = m.pc + 4#32 := by
  have hMs := hFull.pipe.stageSpec.memSpec m hMG
  have hCtrl := prefix16_ctrl hFull.pipe.codeMemHasImg hM2 hBase4 hMs.pcAligned h64
  rw [hMs.fetchedCode] at hCtrl
  have hBd0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1 := by
    rw [hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    change (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (m.ctrl.branchCtrl.toQ, m.ctrl.predBranched, 0#1, _, _, _, _, ()))).branchDo = 0#1
    rw [show m.ctrl.branchCtrl = BranchCtrl.inc from hCtrl.1,
      show m.ctrl.predBranched = 0#1 from hCtrl.2]
    exact branchUnit_inc_branchDo_zero _ _ _ _
  exact ⟨hBd0, nextPc_eq_add4_of_inc hMs.execMatch hCtrl.1⟩

private theorem word_at_60_64 {codeMem : PhysMem} {baseAddr : BitVec 32}
    (hImg : PhysMemHasBytes codeMem baseAddr addMul32Padded)
    (hM2 : InM2Aperture baseAddr 84) :
    codeMem.readWord32 (baseAddr + 60#32) = 0x02010113#32 ∧
    codeMem.readWord32 (baseAddr + 64#32) = 0x00008067#32 := by
  have hM2P : InM2Aperture baseAddr addMul32Padded.size := by rwa [addMul32Padded_size]
  have h60R := addrInRange_of_eq_offset hM2 (show 60 < 84 by decide)
  have h60S := offset_sub_toNat hM2 (show 60 < 84 by decide)
  have h64R := addrInRange_of_eq_offset hM2 (show 64 < 84 by decide)
  have h64S := offset_sub_toNat hM2 (show 64 < 84 by decide)
  exact ⟨by rw [← readU32LE_eq_readWord32_am hImg hM2P h60R.1
              (by rw [addMul32Padded_size, h60S]; decide), h60S, addMul32_word60_eq],
         by rw [← readU32LE_eq_readWord32_am hImg hM2P h64R.1
              (by rw [addMul32Padded_size, h64S]; decide), h64S, addMul32_word64_eq]⟩

theorem mem_at64_props
    {baseAddr : BitVec 32} {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    {m : StageGhostEntry}
    (hFull : FullCoreInv addMul32Padded baseAddr s env g)
    (hM2 : InM2Aperture baseAddr 84)
    (hMG : g.memG = some m) (h64 : m.pc = baseAddr + 64#32) :
    m.inst = 0x00008067#32 ∧
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1 ∧
    m.ctrl.isDiv = 0#1 ∧
    btfnPredNextPc m.pc m.inst = baseAddr + 68#32 := by
  have hMs := hFull.pipe.stageSpec.memSpec m hMG
  have hInst : m.inst = 0x00008067#32 := by
    rw [← hMs.fetchedCode, h64]; exact (word_at_60_64 hFull.pipe.codeMemHasImg hM2).2
  have hD := decode_word64_props
  have hBd1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1 := by
    rw [hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    change (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (m.ctrl.branchCtrl.toQ, m.ctrl.predBranched, 0#1, _, _, _, _, ()))).branchDo = 1#1
    have hc1 : m.ctrl.branchCtrl = BranchCtrl.jalr := by
      change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.branchCtrl = _
      rw [hInst]; exact hD.1
    have hc2 : m.ctrl.predBranched = 0#1 := by
      change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.predBranched = _
      rw [hInst]; exact hD.2.1
    rw [hc1, hc2]; exact branchUnit_jalr_branchDo_one _ _ _ _
  have hDiv0 : m.ctrl.isDiv = 0#1 := by
    change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.isDiv = 0#1
    rw [hInst]; exact hD.2.2.2
  have hBtfn : btfnPredNextPc m.pc m.inst = baseAddr + 68#32 := by
    rw [h64, hInst, btfn_eq_add4_of_pred0 hD.2.1, BitVec.add_assoc]; rfl
  exact ⟨hInst, hBd1, hDiv0, hBtfn⟩

private theorem decAccessOk_nop (pc : BitVec 32) (g : PipeGhost) :
    let inst : BitVec 32 := 0x00000013#32
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    let rs1 := g.archReg3 ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩
    let rs2 := g.archReg3 ⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩
    let srcOut := evalQFns AluBranchShift.srcPluginFn
      (0#1, rs1, rs2, pc, inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
       c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
    let brOut := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
      (c.branchCtrl.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, inst.extractLsb' 7 25, srcOut, ()))
    (c.memEn = 1#1 →
      Lsu.lsuIsMisalignedMod.eval
        (srcOut.2.2.1.extractLsb' 0 2, inst.extractLsb' 12 2, ()) = 0#1 ∧
      InM2Addr srcOut.2.2.1) ∧
    (c.memEn = 0#1 → brOut.branchDo = 1#1 →
      (BitVec.cast (by decide : 31 + 1 = 32) (brOut.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2) := by
  have hN := decode_nop_props
  refine ⟨fun h => absurd (hN.2.2.symm.trans h) (by decide), fun _ hBd => ?_⟩
  rw [hN.1, branchUnit_inc_branchDo_zero] at hBd
  cases hBd

theorem word_at_nop {codeMem : PhysMem} {baseAddr : BitVec 32}
    (hImg : PhysMemHasBytes codeMem baseAddr addMul32Padded)
    (hM2 : InM2Aperture baseAddr 84) :
    codeMem.readWord32 (baseAddr + 68#32) = 0x00000013#32 ∧
    codeMem.readWord32 (baseAddr + 72#32) = 0x00000013#32 := by
  have h68R := addrInRange_of_eq_offset hM2 (show 68 < 84 by decide)
  have h68S := offset_sub_toNat hM2 (show 68 < 84 by decide)
  have h72R := addrInRange_of_eq_offset hM2 (show 72 < 84 by decide)
  have h72S := offset_sub_toNat hM2 (show 72 < 84 by decide)
  refine ⟨?_, ?_⟩
  · rw [← readU32LE_eq_readWord32_am hImg (by rwa [addMul32Padded_size]) h68R.1
      (by rw [addMul32Padded_size, h68S]; decide), h68S, addMul32_word68_eq]
  · rw [← readU32LE_eq_readWord32_am hImg (by rwa [addMul32Padded_size]) h72R.1
      (by rw [addMul32Padded_size, h72S]; decide), h72S, addMul32_word72_eq]

private theorem decUnusedReg_of_static
    {baseAddr : BitVec 32} {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    (hFull : FullCoreInv addMul32Padded baseAddr s env g)
    (hM2 : InM2Aperture baseAddr 84) (hBase4 : baseAddr.toNat % 4 = 0)
    (hDecFetch : env.codeMem.readWord32 (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc =
      qget((icDecode (cpuICache s.1)) .fetchData))
    (hDecIn : AddrInRange baseAddr 84 (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc)
    (hExIn : ∀ e, g.exG = some e → AddrInRange baseAddr 84 e.pc)
    (hMemIn : ∀ m, g.memG = some m → AddrInRange baseAddr 84 m.pc) :
    let inst := qget((icDecode (cpuICache s.1)) .fetchData)
    let d := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)
    let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex
    let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem
    (d.rs1Use = 0#1 →
      (ex.valid = 1#1 → ex.ctrl.mem.wb.rfWe = 1#1 →
        ex.inst.extractLsb' 7 5 = inst.extractLsb' 15 5 → ex.ctrl.bypEx = 1#1) ∧
      (mem.valid = 1#1 → mem.ctrl.wb.rfWe = 1#1 →
        mem.inst.rd = inst.extractLsb' 15 5 → mem.ctrl.bypMem = 1#1)) ∧
    (d.rs2Use = 0#1 →
      (ex.valid = 1#1 → ex.ctrl.mem.wb.rfWe = 1#1 →
        ex.inst.extractLsb' 7 5 = inst.extractLsb' 20 5 → ex.ctrl.bypEx = 1#1) ∧
      (mem.valid = 1#1 → mem.ctrl.wb.rfWe = 1#1 →
        mem.inst.rd = inst.extractLsb' 20 5 → mem.ctrl.bypMem = 1#1)) := by
  have hWordAt : ∀ pc : BitVec 32, pc.extractLsb' 0 2 = 0#2 → AddrInRange baseAddr 84 pc →
      ∃ idx < 21, env.codeMem.readWord32 pc = readU32LE addMul32Padded (4 * idx) := by
    intro pc hAl hR
    have hPc4 := pc_mod4_of_extract02_am hAl
    have hLo := hR.1; have hHi := hR.2
    have hIdx : (pc.toNat - baseAddr.toNat) / 4 < 21 := by omega
    have hMul : 4 * ((pc.toNat - baseAddr.toNat) / 4) = pc.toNat - baseAddr.toNat := by omega
    have h4 : (pc.toNat - baseAddr.toNat) + 4 ≤ addMul32Padded.size := by
      rw [addMul32Padded_size]; omega
    exact ⟨(pc.toNat - baseAddr.toNat) / 4, hIdx, by
      rw [hMul]; exact (readU32LE_eq_readWord32_am hFull.pipe.codeMemHasImg
        (by rwa [addMul32Padded_size]) hLo h4).symm⟩
  obtain ⟨jDec, hjDec, hDecW⟩ := hWordAt _ hFull.pipe.bareMMode.decodePcAligned hDecIn
  rw [hDecFetch] at hDecW
  have hDecSafe : wordUnusedRegSafeBool qget((icDecode (cpuICache s.1)) .fetchData) = true := by
    rw [hDecW]; exact imgUnusedRegSafeLoop_spec addMul32Padded_unusedRegSafe jDec hjDec
  simp only [wordUnusedRegSafeBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq] at hDecSafe
  have hStageSafe : ∀ wStage : BitVec 32,
      (∃ i < 21, wStage = readU32LE addMul32Padded (4 * i)) →
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval wStage)).ctrl.rfWe = 1#1 →
      isAddMulUnbypRd (wStage.extractLsb' 7 5) = false →
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval wStage)).ctrl.bypEx = 1#1 ∧
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval wStage)).ctrl.bypMem = 1#1 := by
    rintro wStage ⟨i, hi, rfl⟩ hRf hNotU
    have hS := imgUnusedRegSafeLoop_spec addMul32Padded_unusedRegSafe i hi
    simp only [wordUnusedRegSafeBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hS
    rcases hS.1.1 with (h1 | ⟨hEx1, hMem1⟩) | hU
    · exact absurd hRf h1
    · exact ⟨bne_eq_false_iff_eq.mp hEx1, bne_eq_false_iff_eq.mp hMem1⟩
    · exact absurd (hNotU.symm.trans hU) (by decide)
  have hExOne : ∀ (rs : BitVec 5), isAddMulUnbypRd rs = false →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.mem.wb.rfWe = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.inst.extractLsb' 7 5 = rs →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.bypEx = 1#1 := by
    intro rs hNotU hV hRf hRd
    obtain ⟨e, hEG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.exPresence.mpr hV)
    have hEs := hFull.pipe.stageSpec.exSpec e hEG
    obtain ⟨i, hi, hW⟩ := hWordAt e.pc hEs.pcAligned (hExIn e hEG)
    have hM := hEs.stageMatch
    rw [hM.2.2.2.1] at hRf ⊢; rw [hM.2.1] at hRd
    exact (hStageSafe e.inst ⟨i, hi, hEs.fetchedCode.symm.trans hW⟩ hRf (hRd ▸ hNotU)).1
  have hMemOne : ∀ (rs : BitVec 5), isAddMulUnbypRd rs = false →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.ctrl.wb.rfWe = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.inst.rd = rs →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.ctrl.bypMem = 1#1 := by
    intro rs hNotU hV hRf hRd
    obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hV)
    have hMs := hFull.pipe.stageSpec.memSpec m hMG
    obtain ⟨i, hi, hW⟩ := hWordAt m.pc hMs.pcAligned (hMemIn m hMG)
    have hM := hMs.stageMatch
    rw [hM.2.2.2.2.2.2.2.2.2.1] at hRf; rw [hM.2.2.1] at hRd; rw [hM.2.2.2.2.2.2.2.2.2.2.1]
    exact (hStageSafe m.inst ⟨i, hi, hMs.fetchedCode.symm.trans hW⟩ hRf (hRd ▸ hNotU)).2
  refine ⟨fun hU => ?_, fun hU => ?_⟩
  · have hF : isAddMulUnbypRd (qget((icDecode (cpuICache s.1)) .fetchData).extractLsb' 15 5) =
        false := hDecSafe.1.2.resolve_left (fun hNe => absurd hU hNe)
    exact ⟨hExOne _ hF, hMemOne _ hF⟩
  · have hF : isAddMulUnbypRd (qget((icDecode (cpuICache s.1)) .fetchData).extractLsb' 20 5) =
        false := hDecSafe.2.resolve_left (fun hNe => absurd hU hNe)
    exact ⟨hExOne _ hF, hMemOne _ hF⟩

/-! ## 3. `AddMulExtraInv` & `addMul32GuardPolicy` -/

@[expose] def AddMulExtraInv (baseAddr : BitVec 32)
    (s : CoreBridge.CoreWithRams) (_env : Bao1xBusEnvState) (g : PipeGhost) : Prop :=
  (∀ w, g.wbG = some w → AddrInRange baseAddr 68 w.pc) ∧
  (∀ m, g.memG = some m → AddrInRange baseAddr 68 m.pc) ∧
  (∀ e, g.exG = some e →
    AddrInRange baseAddr 68 e.pc ∨
    ((∃ m, g.memG = some m ∧ m.pc = baseAddr + 64#32) ∧ e.pc = baseAddr + 68#32)) ∧
  (∀ w, g.wbG = some w → w.pc = baseAddr + 64#32 →
    g.memG = none ∧ g.exG = none ∧ (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 0#1)

private theorem pcInImage_of_ev_ne {img : ByteArray} {baseAddr : BitVec 32}
    {ra : Int64} {P : Kraken.RISCV.MachineState 32 → Prop} {ks : Kraken.RISCV.MachineState 32}
    (hev : Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = ra ∧ P st) ks)
    (hne : ks.pc ≠ ra) : Kraken.RISCV.pcInImage baseAddr img.size ks.pc := by
  induction hev with
  | done s hp => exact absurd hp.1 hne
  | step s mid_p hs _ ih =>
    by_cases hin : Kraken.RISCV.pcInImage baseAddr img.size s.pc
    · exact hin
    · exfalso
      have hstut : mid_p s := by
        unfold Kraken.RISCV.byteStep1 Kraken.RISCV.stepB at hs
        simp only [hin, ↓reduceIte] at hs; exact hs
      exact hin (ih s hstut hne)

private theorem addrInRange_of_pcInImage_am {baseAddr pc : BitVec 32} {len : Nat}
    (h : Kraken.RISCV.pcInImage baseAddr len (Int64.ofBitVec (pc.zeroExtend 64))) :
    AddrInRange baseAddr len pc := by
  have hNat : (Int64.ofBitVec (pc.zeroExtend 64)).toUInt64.toNat = pc.toNat := by
    change (Int64.ofBitVec (pc.zeroExtend 64)).toBitVec.toNat = pc.toNat
    rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := pc.isLt; omega : pc.toNat < 2 ^ 64)]
  rcases h with ⟨_, hLo, hHi⟩; rw [hNat] at hLo hHi; exact ⟨hLo, hHi⟩

private theorem int64_ze_ne {a b : BitVec 32} (h : a ≠ b) :
    Int64.ofBitVec (a.zeroExtend 64) ≠ Int64.ofBitVec (b.zeroExtend 64) := by
  intro heq; apply h
  have h32 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) heq
  have hSW : ∀ x : BitVec 32, (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
    intro x; apply BitVec.eq_of_toNat_eq
    rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := x.isLt; omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt x.isLt]
  simpa [hSW] using h32

private theorem decodePc_range68_of_exNone {baseAddr ra : BitVec 32}
    {P : Kraken.RISCV.MachineState 32 → Prop}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    {ks : Kraken.RISCV.MachineState 32}
    (hFull : FullCoreInv addMul32Padded baseAddr s env g)
    (hM2Pad : InM2Aperture baseAddr 84) (hBase4 : baseAddr.toNat % 4 = 0)
    (hExt : AddMulExtraInv baseAddr s env g)
    (hRel : Bao1xKrakenRel s env g ks)
    (hev : Eventually (Kraken.RISCV.byteStep1 .rv32im addMul32Bytes baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks)
    (hNe : absPc s.1 ≠ ra) (hEG : g.exG = none)
    (hMemNot64 : ∀ m, g.memG = some m → m.pc ≠ baseAddr + 64#32)
    (hWbNot64 : ∀ w, g.wbG = some w → w.pc ≠ baseAddr + 64#32) :
    AddrInRange baseAddr 68 (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc := by
  cases hMG : g.memG with
  | some m =>
    have hm64 := range64_of_range68_ne64 hM2Pad hBase4
      (hFull.pipe.stageSpec.memSpec m hMG).pcAligned (hExt.2.1 m hMG) (hMemNot64 m hMG)
    have hmP := mem_branchDo_zero_of_range64 hFull hM2Pad hBase4 hMG hm64
    have hCh := hFull.pipe.stageSpec.pcChain.memToNext m hMG hmP.1
    simp only [hEG] at hCh; rw [hCh, hmP.2]
    exact range68_add4_of_range64 hM2Pad hm64
  | none =>
    cases hWG : g.wbG with
    | some w =>
      have hWs := hFull.pipe.stageSpec.wbSpec w hWG
      have hw64 := range64_of_range68_ne64 hM2Pad hBase4 hWs.pcAligned
        (hExt.1 w hWG) (hWbNot64 w hWG)
      have hCtrl := prefix16_ctrl hFull.pipe.codeMemHasImg hM2Pad hBase4 hWs.pcAligned hw64
      rw [hWs.fetchedCode] at hCtrl
      have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG
      simp only [hMG, hEG] at hCh
      rw [hCh, nextPc_eq_add4_of_inc hWs.execMatch hCtrl.1]
      exact range68_add4_of_range64 hM2Pad hw64
    | none =>
      have hPcOld : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = absPc s.1 := by
        rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, hEG]
      rw [hPcOld]
      exact addrInRange_of_pcInImage_am
        (hRel.pcEq ▸ pcInImage_of_ev_ne hev (hRel.pcEq ▸ int64_ze_ne hNe))

def addMul32GuardPolicy (baseAddr ra : BitVec 32)
    (ks0 : Kraken.RISCV.MachineState 32)
    (P : Kraken.RISCV.MachineState 32 → Prop)
    (hM2Pad : InM2Aperture baseAddr 84) (hBase4 : baseAddr.toNat % 4 = 0)
    (hRaOut : RaOutside32 baseAddr addMul32Bytes.size ra) :
    Bao1xProgGuardPolicy addMul32Bytes baseAddr baseAddr ra ks0 P where
  ExtraInv := AddMulExtraInv baseAddr
  init_extra _ _ _ _ _ _ hW0 hM0 hE0 _ _ :=
    ⟨fun _ h => by simp [hW0] at h, fun _ h => by simp [hM0] at h,
     fun _ h => by simp [hE0] at h, fun _ h => by simp [hW0] at h⟩
  guard_of_inv s env g ks hFull hLock hSpec hExt hRel hDom hev hNe := by
    change FullCoreInv addMul32Padded baseAddr s env g at hFull
    have hM2Img : InM2Aperture baseAddr addMul32Bytes.size :=
      ⟨hM2Pad.1, by have := hM2Pad.2; rw [addMul32Bytes_size]; omega⟩
    have hM2P : InM2Aperture baseAddr addMul32Padded.size := by rwa [addMul32Padded_size]
    have hExIn84 : ∀ e, g.exG = some e → AddrInRange baseAddr 84 e.pc := fun e hEG => by
      rcases hExt.2.2.1 e hEG with h68 | ⟨_, h68Eq⟩
      · exact addrInRange_weaken h68 (by decide)
      · rw [h68Eq]; exact addrInRange_of_eq_offset hM2Pad (by decide)
    have hMemIn84 : ∀ m, g.memG = some m → AddrInRange baseAddr 84 m.pc := fun m hMG =>
      addrInRange_weaken (hExt.2.1 m hMG) (by decide)
    have hWbIn84 : ∀ w, g.wbG = some w → w.isStore = true →
        AddrInRange baseAddr addMul32Padded.size w.pc := fun w hWG _ => by
      rw [addMul32Padded_size]; exact addrInRange_weaken (hExt.1 w hWG) (by decide)
    -- Classify decodePc when s2Valid = 1#1: either in [baseAddr, baseAddr + 68) (non-speculative)
    -- or in {baseAddr + 68, baseAddr + 72} (NOP pad).
    have hDecClassify : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
        (let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
         ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
           (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1) ∧
         (∀ e, g.exG = some e → AddrInRange baseAddr 68 e.pc ∧ e.nextPc = pc) ∧
         AddrInRange baseAddr 68 pc) ∨
        ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = baseAddr + 68#32 ∨
         (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = baseAddr + 72#32) := by
      intro hS2
      by_cases hMem64 : ∃ m, g.memG = some m ∧ m.pc = baseAddr + 64#32
      · right
        rcases hMem64 with ⟨m, hMG, hm64⟩
        have hmP := mem_at64_props hFull hM2Pad hMG hm64
        have hSp := hSpec m hMG hmP.2.1
        have hDec := hSp.2 hS2
        cases hEG : g.exG with
        | none => simp only [hEG] at hDec; exact Or.inl (hDec.trans hmP.2.2.2)
        | some e =>
          simp only [hEG] at hDec
          have hEPc : e.pc = baseAddr + 68#32 := (hSp.1 e hEG).trans hmP.2.2.2
          have hEInst : e.inst = 0x00000013#32 := by
            rw [← (hFull.pipe.stageSpec.exSpec e hEG).fetchedCode, hEPc]
            exact (word_at_nop hFull.pipe.codeMemHasImg hM2Pad).1
          rw [hEPc, hEInst, btfn_eq_add4_of_pred0 decode_nop_props.2.1, BitVec.add_assoc] at hDec
          exact Or.inr hDec
      · have hNoMB : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
            (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1 := by
          intro hMV1
          obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hMV1)
          have hmNe : m.pc ≠ baseAddr + 64#32 := fun heq => hMem64 ⟨m, hMG, heq⟩
          have hm64 := range64_of_range68_ne64 hM2Pad hBase4
            (hFull.pipe.stageSpec.memSpec m hMG).pcAligned (hExt.2.1 m hMG) hmNe
          exact (mem_branchDo_zero_of_range64 hFull hM2Pad hBase4 hMG hm64).1
        have hNotMB : ¬((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 ∧
            (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1) := fun h =>
          absurd ((hNoMB h.1).symm.trans h.2) (by decide)
        have hNonSpec : (((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid == 1#1) &&
            ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo == 1#1)) = false := by
          rcases bv1_cases (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid with h0 | h1
          · simp [h0]
          · simp [h1, hNoMB h1]
        cases hEG : g.exG with
        | some e =>
          have hE68 : AddrInRange baseAddr 68 e.pc := by
            rcases hExt.2.2.1 e hEG with h68 | ⟨hm, _⟩
            · exact h68
            · exact absurd hm hMem64
          have hDecEq := hFull.pipe.stageSpec.pcChain.exToDec e hEG hNotMB
          by_cases hE64 : e.pc = baseAddr + 64#32
          · right; left
            have hEInst : e.inst = 0x00008067#32 := by
              rw [← (hFull.pipe.stageSpec.exSpec e hEG).fetchedCode, hE64]
              exact (word_at_60_64 hFull.pipe.codeMemHasImg hM2Pad).2
            rw [hDecEq, hE64, hEInst, btfn_eq_add4_of_pred0 decode_word64_props.2.1,
              BitVec.add_assoc]; rfl
          · left
            have hEs := hFull.pipe.stageSpec.exSpec e hEG
            have hER64 := range64_of_range68_ne64 hM2Pad hBase4 hEs.pcAligned hE68 hE64
            have hCtrl := prefix16_ctrl hFull.pipe.codeMemHasImg hM2Pad hBase4 hEs.pcAligned hER64
            rw [hEs.fetchedCode] at hCtrl
            have hDecAdd4 : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = e.pc + 4#32 :=
              hDecEq.trans (btfn_eq_add4_of_pred0 hCtrl.2)
            have hENpc : e.nextPc = (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc := by
              rw [nextPc_eq_add4_of_inc (hEs.nonSpecMatch hNonSpec).2.2.2.2 hCtrl.1, hDecAdd4]
            refine ⟨hNoMB, fun e' hEG' => ?_,
              hDecAdd4 ▸ range68_add4_of_range64 hM2Pad hER64⟩
            cases hEG'; exact ⟨hE68, hENpc⟩
        | none =>
          left
          exact ⟨hNoMB, fun _ h => by simp at h,
            decodePc_range68_of_exNone hFull hM2Pad hBase4 hExt hRel hev hNe hEG
              (fun m hMG heq => hMem64 ⟨m, hMG, heq⟩)
              (fun w hWG heq => absurd ((hExt.2.2.2 w hWG heq).2.2.symm.trans hS2) (by decide))⟩
    have hDecIn84 : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
        AddrInRange baseAddr addMul32Padded.size
          (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc := fun hS2 => by
      rw [addMul32Padded_size]
      rcases hDecClassify hS2 with ⟨_, _, h68⟩ | (h68 | h72)
      · exact addrInRange_weaken h68 (by decide)
      · rw [h68]; exact addrInRange_of_eq_offset hM2Pad (by decide)
      · rw [h72]; exact addrInRange_of_eq_offset hM2Pad (by decide)
    have hDecWord : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
        qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
        let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
        let inst := qget((icDecode (cpuICache s.1)) .fetchData)
        pc.extractLsb' 0 2 = 0#2 ∧ env.codeMem.readWord32 pc = inst ∧
        IsBareMModeRv32imInst inst ∧ (btfnPredNextPc pc inst).extractLsb' 0 2 = 0#2 := by
      intro hS2 hHv
      have hW := decodeWord_eq_codeMem_of_fetchLockstep hFull hLock hM2P hBase4
        (by rw [addMul32Padded_size]) hS2 hHv (hDecIn84 hS2)
      have hB := imgAllBareMModeBool_word_ok hFull.pipe.codeMemHasImg hM2P hBase4
        addMul32Padded_bareMMode hW.1 (hDecIn84 hS2)
      rw [hW.2] at hB
      exact ⟨hW.1, hW.2, hB.1, hB.2⟩
    refine
      { decInImg := fun h1 h2 => ⟨(hDecWord h1 h2).1, (hDecWord h1 h2).2.1, (hDecWord h1 h2).2.2.1⟩
        decAccessOk := fun h1 h2 => by
          have hW := hDecWord h1 h2
          rcases hDecClassify h1 with ⟨hNoMB, hExIn, hDec68⟩ | (h68 | h72)
          · exact decAccessOk_of_nonSpec_lookahead hFull hM2Img hRaOut hRel hDom hev hNoMB
              (fun w hWG => hExt.1 w hWG) (fun m hMG => hExt.2.1 m hMG)
              hExIn hDec68 hW.2.1 hW.2.2.1
          · have hInst : qget((icDecode (cpuICache s.1)) .fetchData) = 0x00000013#32 := by
              rw [← hW.2.1, h68]; exact (word_at_nop hFull.pipe.codeMemHasImg hM2Pad).1
            dsimp only; rw [hInst]; exact decAccessOk_nop _ g
          · have hInst : qget((icDecode (cpuICache s.1)) .fetchData) = 0x00000013#32 := by
              rw [← hW.2.1, h72]; exact (word_at_nop hFull.pipe.codeMemHasImg hM2Pad).2
            dsimp only; rw [hInst]; exact decAccessOk_nop _ g
        decUnusedReg := fun h1 h2 =>
          decUnusedReg_of_static hFull hM2Pad hBase4 (hDecWord h1 h2).2.1
            (by simpa [addMul32Padded_size] using hDecIn84 h1) hExIn84 hMemIn84
        fullWord := fullWord_of_fullCoreInv_static hFull hM2P hBase4
          addMul32Padded_fullWord hWbIn84
        btfnAligned := fun h1 h2 => (hDecWord h1 h2).2.2.2 }
  preserve_extra s s' env env' inp g g' ks hFull hFull' hLock _ _ _ hExt hRel _ hev
      hStep hNoRst hDbgIdle hGuard hNe _ hCm hSt := by
    change FullCoreInv addMul32Padded baseAddr s env g at hFull
    change FullCoreInv addMul32Padded baseAddr s' env' g' at hFull'
    have hM2P : InM2Aperture baseAddr addMul32Padded.size := by rwa [addMul32Padded_size]
    have hLS := fetchLockstep_and_specBound_preserve hFull hFull' hLock hStep hNoRst hDbgIdle
      hGuard.decInImg hGuard.btfnAligned
    obtain ⟨_, _, hWbP, hMemP, hExP, hBrFl⟩ := hLS
    -- Case 1: wbG = some wb with wb.pc = baseAddr + 64#32 (ret in wb).
    -- Then memG = exG = none, s2Valid = 0, and wb commits so g'.wbG = g'.memG = g'.exG = none!
    by_cases hWb64 : ∃ w, g.wbG = some w ∧ w.pc = baseAddr + 64#32
    · rcases hWb64 with ⟨w, hWG, hw64⟩
      obtain ⟨hMG0, hEG0, hS20⟩ := hExt.2.2.2 w hWG hw64
      have hWInst : w.inst = 0x00008067#32 := by
        rw [← (hFull.pipe.stageSpec.wbSpec w hWG).fetchedCode, hw64]
        exact (word_at_60_64 hFull.pipe.codeMemHasImg hM2Pad).2
      have hWNoMem : w.ctrl.memEn = 0#1 := by
        change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.memEn = 0#1
        rw [hWInst]; exact decode_word64_props.2.2.1
      have hWG0' := wb_none_of_mem_none_and_wb_noMem_sa hFull hFull' hStep hNoRst hDbgIdle hGuard
        hWG hWNoMem hMG0
      have hMG0' : g'.memG = none := by
        cases h : g'.memG with
        | none => rfl
        | some m' =>
          rcases hMemP m' h with ⟨_, hE, _⟩ | ⟨_, hM, _⟩
          · simp [hEG0] at hE
          · simp [hMG0] at hM
      have hEG0' : g'.exG = none := by
        cases h : g'.exG with
        | none => rfl
        | some e' =>
          rcases hExP e' h with ⟨_, hS2, _⟩ | ⟨_, hE, _⟩
          · exact absurd (hS20.symm.trans hS2) (by decide)
          · simp [hEG0] at hE
      exact ⟨fun _ h => by simp [hWG0'] at h, fun _ h => by simp [hMG0'] at h,
             fun _ h => by simp [hEG0'] at h, fun _ h => by simp [hWG0'] at h⟩
    -- Case 2: every wb in g.wbG has wb.pc ≠ baseAddr + 64#32 (wb.pc ∈ [baseAddr, baseAddr + 64)).
    have hWbIn68' : ∀ w', g'.wbG = some w' → AddrInRange baseAddr 68 w'.pc := fun w' hWG' => by
      rcases hWbP w' hWG' with ⟨m, hMG, hEq⟩ | ⟨wb, hWG, hEq⟩
      · rw [hEq]; exact hExt.2.1 m hMG
      · rw [hEq]; exact hExt.1 wb hWG
    have hMemIn68' : ∀ m', g'.memG = some m' → AddrInRange baseAddr 68 m'.pc := fun m' hMG' => by
      rcases hMemP m' hMG' with ⟨e, hEG, hEq, hNoMB⟩ | ⟨m, hMG, hEq⟩
      · rw [hEq]
        rcases hExt.2.2.1 e hEG with h68 | ⟨⟨m, hMG, hm64⟩, _⟩
        · exact h68
        · have hmP := mem_at64_props hFull hM2Pad hMG hm64
          have hMV1 := hFull.pipe.memPresence.mp (by simp [hMG])
          exact absurd ((hNoMB hMV1).symm.trans hmP.2.1) (by decide)
      · rw [hEq]; exact hExt.2.1 m hMG
    have hExInv' : ∀ e', g'.exG = some e' →
        AddrInRange baseAddr 68 e'.pc ∨
        ((∃ m', g'.memG = some m' ∧ m'.pc = baseAddr + 64#32) ∧ e'.pc = baseAddr + 68#32) := by
      intro e' hEG'
      rcases hExP e' hEG' with ⟨hPcEq, hS2, _, hNoMB⟩ | ⟨e, hEG, hEq, hNoMB⟩
      · have hMemNot64 : ∀ m, g.memG = some m → m.pc ≠ baseAddr + 64#32 := fun m hMG hm64 => by
          have hmP := mem_at64_props hFull hM2Pad hMG hm64
          exact absurd ((hNoMB (hFull.pipe.memPresence.mp (by simp [hMG]))).symm.trans hmP.2.1)
            (by decide)
        have hNotMB : ¬((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 ∧
            (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1) := fun h =>
          absurd ((hNoMB h.1).symm.trans h.2) (by decide)
        cases hEG : g.exG with
        | some e =>
          have hE68 : AddrInRange baseAddr 68 e.pc := by
            rcases hExt.2.2.1 e hEG with h68 | ⟨⟨m, hMG, hm64⟩, _⟩
            · exact h68
            · exact absurd hm64 (hMemNot64 m hMG)
          have hDecEq := hFull.pipe.stageSpec.pcChain.exToDec e hEG hNotMB
          by_cases hE64 : e.pc = baseAddr + 64#32
          · right
            have hEInst : e.inst = 0x00008067#32 := by
              rw [← (hFull.pipe.stageSpec.exSpec e hEG).fetchedCode, hE64]
              exact (word_at_60_64 hFull.pipe.codeMemHasImg hM2Pad).2
            have hE'68 : e'.pc = baseAddr + 68#32 := by
              rw [hPcEq, hDecEq, hE64, hEInst, btfn_eq_add4_of_pred0 decode_word64_props.2.1,
                BitVec.add_assoc]; rfl
            refine ⟨?_, hE'68⟩
            cases hMG' : g'.memG with
            | some m' =>
              refine ⟨m', rfl, ?_⟩
              by_cases hmEq : m'.pc = baseAddr + 64#32
              · exact hmEq
              · exfalso
                have hm64' := range64_of_range68_ne64 hM2Pad hBase4
                  (hFull'.pipe.stageSpec.memSpec m' hMG').pcAligned (hMemIn68' m' hMG') hmEq
                have hmP' := mem_branchDo_zero_of_range64 hFull' hM2Pad hBase4 hMG' hm64'
                have hCh' := hFull'.pipe.stageSpec.pcChain.memToNext m' hMG' hmP'.1
                simp only [hEG'] at hCh'
                have hR68' := range68_add4_of_range64 hM2Pad hm64'
                rw [← hmP'.2, ← hCh', hE'68] at hR68'
                have hSub := offset_sub_toNat hM2Pad (show 68 < 84 by decide)
                have := hR68'.2; omega
            | none =>
              exfalso
              cases hWG' : g'.wbG with
              | some w' =>
                have hwNe' : w'.pc ≠ baseAddr + 64#32 := fun heq => by
                  rcases hWbP w' hWG' with ⟨m, hMG, hE⟩ | ⟨wb, hWG, hE⟩
                  · exact hMemNot64 m hMG (hE.symm.trans heq)
                  · exact hWb64 ⟨wb, hWG, hE.symm.trans heq⟩
                have hWs' := hFull'.pipe.stageSpec.wbSpec w' hWG'
                have hw64' := range64_of_range68_ne64 hM2Pad hBase4 hWs'.pcAligned
                  (hWbIn68' w' hWG') hwNe'
                have hCtrl' := prefix16_ctrl hFull'.pipe.codeMemHasImg hM2Pad hBase4
                  hWs'.pcAligned hw64'
                rw [hWs'.fetchedCode] at hCtrl'
                have hCh' := hFull'.pipe.stageSpec.pcChain.wbToNext w' hWG'
                simp only [hMG', hEG'] at hCh'
                have hR68' := range68_add4_of_range64 hM2Pad hw64'
                rw [← nextPc_eq_add4_of_inc hWs'.execMatch hCtrl'.1, ← hCh', hE'68] at hR68'
                have hSub := offset_sub_toNat hM2Pad (show 68 < 84 by decide)
                have := hR68'.2; omega
              | none =>
                have hAbs' : absPc s'.1 = baseAddr + 68#32 := by
                  rw [hFull'.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG', hMG', hEG', hE'68]
                rcases bv1_cases qget((coreWbCommit s.1) .fire) with hF0 | hF1
                · have hR68 : AddrInRange baseAddr 68 (absPc s.1) :=
                    addrInRange_of_pcInImage_am
                      (hRel.pcEq ▸ pcInImage_of_ev_ne hev (hRel.pcEq ▸ int64_ze_ne hNe))
                  rw [← (hSt hF0).2.2, hAbs'] at hR68
                  have hSub := offset_sub_toNat hM2Pad (show 68 < 84 by decide)
                  have := hR68.2; omega
                · obtain ⟨w, hWG, _, _, hAbsEq⟩ := hCm hF1
                  have hwNe : w.pc ≠ baseAddr + 64#32 := fun heq => hWb64 ⟨w, hWG, heq⟩
                  have hWs := hFull.pipe.stageSpec.wbSpec w hWG
                  have hw64 := range64_of_range68_ne64 hM2Pad hBase4 hWs.pcAligned
                    (hExt.1 w hWG) hwNe
                  have hCtrl := prefix16_ctrl hFull.pipe.codeMemHasImg hM2Pad hBase4
                    hWs.pcAligned hw64
                  rw [hWs.fetchedCode] at hCtrl
                  have hR68 := range68_add4_of_range64 hM2Pad hw64
                  rw [← nextPc_eq_add4_of_inc hWs.execMatch hCtrl.1, ← hAbsEq, hAbs'] at hR68
                  have hSub := offset_sub_toNat hM2Pad (show 68 < 84 by decide)
                  have := hR68.2; omega
          · left
            have hEs := hFull.pipe.stageSpec.exSpec e hEG
            have hER64 := range64_of_range68_ne64 hM2Pad hBase4 hEs.pcAligned hE68 hE64
            have hCtrl := prefix16_ctrl hFull.pipe.codeMemHasImg hM2Pad hBase4 hEs.pcAligned hER64
            rw [hEs.fetchedCode] at hCtrl
            rw [hPcEq, hDecEq, btfn_eq_add4_of_pred0 hCtrl.2]
            exact range68_add4_of_range64 hM2Pad hER64
        | none =>
          left; rw [hPcEq]
          exact decodePc_range68_of_exNone hFull hM2Pad hBase4 hExt hRel hev hNe hEG
            hMemNot64 (fun w hWG heq => hWb64 ⟨w, hWG, heq⟩)
      · left; rw [hEq]
        rcases hExt.2.2.1 e hEG with h68 | ⟨⟨m, hMG, hm64⟩, _⟩
        · exact h68
        · have hmP := mem_at64_props hFull hM2Pad hMG hm64
          exact absurd ((hNoMB (hFull.pipe.memPresence.mp (by simp [hMG]))).symm.trans hmP.2.1)
            (by decide)
    have hWb64Inv' : ∀ w', g'.wbG = some w' → w'.pc = baseAddr + 64#32 →
        g'.memG = none ∧ g'.exG = none ∧
        (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).s2Valid = 0#1 := by
      intro w' hWG' hw'64
      rcases hWbP w' hWG' with ⟨m, hMG, hEq⟩ | ⟨wb, hWG, hEq⟩
      · have hm64 : m.pc = baseAddr + 64#32 := hEq.symm.trans hw'64
        have hmP := mem_at64_props hFull hM2Pad hMG hm64
        have hFl := hBrFl m hMG hmP.2.1
        have hWbNoMem : ∀ wb, g.wbG = some wb → wb.ctrl.memEn = 0#1 := by
          intro wb hWG
          have hwNe : wb.pc ≠ baseAddr + 64#32 := fun heq => hWb64 ⟨wb, hWG, heq⟩
          have hWs := hFull.pipe.stageSpec.wbSpec wb hWG
          have hw64 := range64_of_range68_ne64 hM2Pad hBase4 hWs.pcAligned (hExt.1 wb hWG) hwNe
          have hCtrl := prefix16_ctrl hFull.pipe.codeMemHasImg hM2Pad hBase4 hWs.pcAligned hw64
          rw [hWs.fetchedCode] at hCtrl
          have hCh := hFull.pipe.stageSpec.pcChain.wbToNext wb hWG
          simp only [hMG] at hCh
          have hWAdd4 : wb.pc + 4#32 = baseAddr + 64#32 :=
            (nextPc_eq_add4_of_inc hWs.execMatch hCtrl.1).symm.trans (hCh.symm.trans hm64)
          have hW60 : wb.pc = baseAddr + 60#32 := by
            have := congrArg (· - 4#32) hWAdd4
            rw [BitVec.add_sub_cancel] at this
            rw [this, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
          have hInst60 : wb.inst = 0x02010113#32 := by
            rw [← hWs.fetchedCode, hW60]
            exact (word_at_60_64 hFull.pipe.codeMemHasImg hM2Pad).1
          change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval wb.inst)).ctrl.memEn = 0#1
          rw [hInst60]; exact decode_word60_noMem
        exact ⟨(hFl.2.2 hmP.2.2.1 hWbNoMem).1, hFl.1, hFl.2.1⟩
      · exact absurd ⟨wb, hWG, hEq.symm.trans hw'64⟩ hWb64
    exact ⟨hWbIn68', hMemIn68', hExInv', hWb64Inv'⟩

theorem addMul32GuardPolicy_extraInv
    {baseAddr ra : BitVec 32} {ks0 : Kraken.RISCV.MachineState 32}
    {P : Kraken.RISCV.MachineState 32 → Prop}
    {hM2Pad : InM2Aperture baseAddr 84} {hBase4 : baseAddr.toNat % 4 = 0}
    {hRaOut : RaOutside32 baseAddr addMul32Bytes.size ra} :
    (addMul32GuardPolicy baseAddr ra ks0 P hM2Pad hBase4 hRaOut).ExtraInv =
      AddMulExtraInv baseAddr := by
  unfold addMul32GuardPolicy; rfl

/-! ## 4. Shared Kraken `PhysMem`/`MemEmb` Helpers & Private `addMul32` Postcondition Bridge -/

open Std Std.ExtHashMap

@[expose] def regFileOfBao1x (r : Fin 32 → BitVec 32) : Kraken.RISCV.RegFile 32 where
  X1  := r 1;  X2  := r 2;  X3  := r 3;  X4  := r 4;  X5  := r 5;  X6  := r 6;  X7  := r 7
  X8  := r 8;  X9  := r 9;  X10 := r 10; X11 := r 11; X12 := r 12; X13 := r 13; X14 := r 14
  X15 := r 15; X16 := r 16; X17 := r 17; X18 := r 18; X19 := r 19; X20 := r 20; X21 := r 21
  X22 := r 22; X23 := r 23; X24 := r 24; X25 := r 25; X26 := r 26; X27 := r 27; X28 := r 28
  X29 := r 29; X30 := r 30; X31 := r 31

theorem regsAgree32_of_regFileOfBao1x {regs : Fin 32 → BitVec 32}
    (hx0 : regs ⟨0, by decide⟩ = 0#32) :
    regsAgree32 regs (regFileOfBao1x regs) := by
  intro r; cases r
  · exact hx0.symm
  all_goals rfl

@[expose] def physMemReadBytes (mem : PhysMem) (base : BitVec 32) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofBitVec (mem (base + BitVec.ofNat 32 i))

theorem physMemReadBytes_length (mem : PhysMem) (base : BitVec 32) (n : Nat) :
    (physMemReadBytes mem base n).length = n := by
  simp [physMemReadBytes]

theorem physMemReadBytes_At_eq (mem : PhysMem) (base : BitVec 32) (n : Nat)
    (hn : n ≤ 2 ^ 32) (a : BitVec 32) (b : UInt8)
    (h : ((physMemReadBytes mem base n).At base)[a]? = some b) :
    mem a = b.toBitVec := by
  have hlen : (physMemReadBytes mem base n).length ≤ 2 ^ 32 := by
    rw [physMemReadBytes_length]; exact hn
  rw [get?_At _ base a hlen] at h
  by_cases hlt : (a - base).toNat < n
  · have hlt' : (a - base).toNat < (physMemReadBytes mem base n).length := by
      rw [physMemReadBytes_length]; exact hlt
    rw [List.getElem?_eq_getElem hlt', Option.some.injEq] at h; subst h
    simp only [physMemReadBytes, List.getElem_map, List.getElem_range, UInt8.toBitVec_ofBitVec]
    have hself : BitVec.ofNat 32 (a - base).toNat = a - base :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a - base).isLt])
    rw [hself, BitVec.add_comm, BitVec.sub_add_cancel]
  · have hge : (physMemReadBytes mem base n).length ≤ (a - base).toNat := by
      rw [physMemReadBytes_length]; omega
    rw [List.getElem?_eq_none hge] at h; cases h

theorem physMemReadBytes_memAgrees32 (mem : PhysMem) (base : BitVec 32) (n : Nat)
    (hn : n ≤ 2 ^ 32) :
    memAgrees32 mem ((physMemReadBytes mem base n).At base) := fun a b hab => by
  rw [ExtHashMap.get?_eq_getElem?] at hab
  exact physMemReadBytes_At_eq mem base n hn a b hab

theorem memEmb_inj_left {m1 m2 : _root_.Mem 32} {n : _root_.Mem 64}
    (h1 : LeanQbe.T.Rv32.MemEmb m1 n) (h2 : LeanQbe.T.Rv32.MemEmb m2 n) : m1 = m2 := by
  apply ExtHashMap.ext_getElem?; intro a
  have hlt : (a.zeroExtend 64).toNat < 2 ^ 32 := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by have := a.isLt; omega)]; exact a.isLt
  have hsw : (a.zeroExtend 64).setWidth 32 = a := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by have := a.isLt; omega : a.toNat < 2 ^ 64), Nat.mod_eq_of_lt a.isLt]
  have e1 := LeanQbe.T.Rv32.memEmb_get?_lt h1 hlt
  have e2 := LeanQbe.T.Rv32.memEmb_get?_lt h2 hlt
  rw [hsw] at e1 e2; exact e1.symm.trans e2

theorem memEmb_At (a : BitVec 32) (bs : List UInt8)
    (hbound : a.toNat + bs.length ≤ 2 ^ 32) :
    LeanQbe.T.Rv32.MemEmb (bs.At a) (bs.At (a.zeroExtend 64)) := by
  have ha64 : (a.zeroExtend 64).toNat = a.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
  have hlen32 : bs.length ≤ 2 ^ 32 := by omega
  have hlen64 : bs.length ≤ 2 ^ 64 := by omega
  intro k
  by_cases hk : k.toNat < 2 ^ 32
  · simp only [hk, ↓reduceIte]
    rw [get?_At bs (a.zeroExtend 64) k hlen64, get?_At bs a (k.setWidth 32) hlen32]
    have hk32 : (k.setWidth 32).toNat = k.toNat := by
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hk]
    by_cases hak : a.toNat ≤ k.toNat
    · have h64 : (k - a.zeroExtend 64).toNat = k.toNat - a.toNat := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [ha64]; exact hak)), ha64]
      have h32 : (k.setWidth 32 - a).toNat = k.toNat - a.toNat := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hk32]; exact hak)), hk32]
      rw [h64, h32]
    · have h64 : bs.length ≤ (k - a.zeroExtend 64).toNat := by
        rw [BitVec.toNat_sub, ha64]; omega
      have h32 : bs.length ≤ (k.setWidth 32 - a).toNat := by
        rw [BitVec.toNat_sub, hk32]; omega
      rw [List.getElem?_eq_none h64, List.getElem?_eq_none h32]
  · simp only [hk, ↓reduceIte]
    apply ExtHashMap.getElem?_eq_none; intro hm
    rw [mem_At_iff] at hm; rcases hm with ⟨i, hi, rfl⟩
    have hadd : (a.zeroExtend 64 + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, ha64,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.toNat + i < 2 ^ 64)]
    omega

theorem memEmb_union {m1 m2 : _root_.Mem 32} {n1 n2 : _root_.Mem 64}
    (h1 : LeanQbe.T.Rv32.MemEmb m1 n1) (h2 : LeanQbe.T.Rv32.MemEmb m2 n2) :
    LeanQbe.T.Rv32.MemEmb (m1.union m2) (n1.union n2) := by
  intro k
  rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, h1 k, h2 k]
  by_cases hk : k.toNat < 2 ^ 32
  · simp only [hk, ↓reduceIte, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  · simp only [hk, ↓reduceIte, Option.none_or]

theorem mem32_union_empty (m : _root_.Mem 32) : m.union ∅ = m := by
  apply ExtHashMap.ext_getElem?; intro k
  rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  change ((∅ : _root_.Mem 32)[k]?.or m[k]?) = m[k]?
  rw [ExtHashMap.getElem?_empty]; rfl

theorem mem32_inter_empty (m : _root_.Mem 32) : m.inter ∅ = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
  exact absurd hk.2 (by simp)

theorem disjoint_At_of_ranges {a b : BitVec 32} {bs1 bs2 : List UInt8}
    (ha : a.toNat + bs1.length ≤ 2 ^ 32) (hb : b.toNat + bs2.length ≤ 2 ^ 32)
    (hdisj : a.toNat + bs1.length ≤ b.toNat ∨ b.toNat + bs2.length ≤ a.toNat) :
    (bs1.At a).inter (bs2.At b) = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff, mem_At_iff] at hk
  rcases hk with ⟨⟨i, hi, rfl⟩, ⟨j, hj, heq⟩⟩
  have hn := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega

theorem union_inter_empty {a b c : _root_.Mem 32}
    (hac : a.inter c = ∅) (hbc : b.inter c = ∅) : (a.union b).inter c = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk; rcases hk with ⟨hab, hc⟩
  have hSome := ExtHashMap.mem_iff_isSome_getElem?.mp hab
  rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hSome
  cases hkb : b[k]? with
  | some _ =>
    have hb : k ∈ b := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hkb])
    have h : k ∈ b.inter c := by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hb, hc⟩
    rw [hbc] at h; exact absurd h (by simp)
  | none =>
    rw [hkb, Option.none_or] at hSome
    have ha : k ∈ a := ExtHashMap.mem_iff_isSome_getElem?.mpr hSome
    have h : k ∈ a.inter c := by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨ha, hc⟩
    rw [hac] at h; exact absurd h (by simp)

theorem union_sep_left_of_agree {n : Nat} {a b : _root_.Mem n}
    (hAgree : ∀ (k : BitVec n) (v1 v2 : UInt8), a[k]? = some v1 → b[k]? = some v2 → v1 = v2) :
    ∃ R, (a.union b) =⋆ Eq a ⋆ R := by
  let rest : _root_.Mem n := b.filter (fun k _ => !a.contains k)
  refine ⟨Eq rest, LeanQbe.T.sep_iff.mpr ⟨a, rest, ?_, ?_, rfl, rfl⟩⟩
  · apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    by_cases hka : k ∈ a
    · have hca : a.contains k = true := ExtHashMap.contains_iff_mem.mpr hka
      have hrest : rest[k]? = none := by simp [rest, hca]
      rw [hrest, Option.none_or]
      obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hka)
      rw [hv1]
      cases hkb : b[k]? with
      | none => rfl
      | some v2 => rw [Option.some_or, hAgree k v1 v2 hv1 hkb]
    · have hca : a.contains k = false := by
        cases h : a.contains k with
        | false => rfl
        | true => exact absurd (ExtHashMap.contains_iff_mem.mp h) hka
      have hrest : rest[k]? = b[k]? := by
        cases hkb : b[k]? with
        | none => simp [rest, hkb]
        | some v2 => simp [rest, hkb, hca]
      rw [hrest]
  · rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    have hca : a.contains k = true := ExtHashMap.contains_iff_mem.mpr hk.1
    have hmem := ExtHashMap.mem_iff_isSome_getElem?.mp hk.2
    simp [rest, hca] at hmem

theorem union_sep_right_of_agree {n : Nat} {a b : _root_.Mem n}
    (hAgree : ∀ (k : BitVec n) (v1 v2 : UInt8), a[k]? = some v1 → b[k]? = some v2 → v1 = v2) :
    ∃ R, (a.union b) =⋆ Eq b ⋆ R := by
  have hComm : a.union b = b.union a := by
    apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    cases hka : a[k]? with
    | none => cases hkb : b[k]? <;> rfl
    | some v1 =>
      cases hkb : b[k]? with
      | none => rfl
      | some v2 => simp [hAgree k v1 v2 hka hkb]
  rw [hComm]
  exact union_sep_left_of_agree (fun k v1 v2 h1 h2 => (hAgree k v2 v1 h2 h1).symm)

theorem toBytes4_eq_extract (v : BitVec 32) :
    Int.toBytes 4 v.toInt =
      [ UInt8.ofBitVec (v.extractLsb' 0 8), UInt8.ofBitVec (v.extractLsb' 8 8),
        UInt8.ofBitVec (v.extractLsb' 16 8), UInt8.ofBitVec (v.extractLsb' 24 8) ] := by
  let b0 : UInt8 := UInt8.ofBitVec (v.extractLsb' 0 8)
  let b1 : UInt8 := UInt8.ofBitVec (v.extractLsb' 8 8)
  let b2 : UInt8 := UInt8.ofBitVec (v.extractLsb' 16 8)
  let b3 : UInt8 := UInt8.ofBitVec (v.extractLsb' 24 8)
  have hof : UInt32.ofBytes [b0, b1, b2, b3] = UInt32.ofBitVec v := by
    apply congrArg UInt32.ofBitVec; apply BitVec.eq_of_toNat_eq
    have hb0 : b0.toNat = v.toNat % 256 := by simp [b0, UInt8.toNat, BitVec.extractLsb'_toNat]
    have hb1 : b1.toNat = (v.toNat / 256) % 256 := by
      simp [b1, UInt8.toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hb2 : b2.toNat = (v.toNat / 65536) % 256 := by
      simp [b2, UInt8.toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hb3 : b3.toNat = (v.toNat / 16777216) % 256 := by
      simp [b3, UInt8.toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hvlt : v.toNat < 2 ^ 32 := v.isLt
    have hsum : Int.ofBytes [b0, b1, b2, b3] = (v.toNat : Int) := by
      simp only [Int.ofBytes, List.foldr, Int.zero_mul, Int.zero_add, hb0, hb1, hb2, hb3]; omega
    rw [hsum, BitVec.toNat_ofInt]
    have hmod : (v.toNat : Int) % ((2 ^ 32 : Nat) : Int) = (v.toNat : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod, Int.toNat_natCast]
  have htb := UInt32.toBytes_ofBytes [b0, b1, b2, b3] (by simp)
  rw [hof] at htb
  simpa [UInt32.toBytes, List.take] using htb

theorem readWord32_eq_iff_bytes (mem : PhysMem) (addr v : BitVec 32) :
    mem.readWord32 addr = v ↔
      mem addr = v.extractLsb' 0 8 ∧ mem (addr + 1#32) = v.extractLsb' 8 8 ∧
      mem (addr + 2#32) = v.extractLsb' 16 8 ∧ mem (addr + 3#32) = v.extractLsb' 24 8 := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (apply BitVec.eq_of_getLsbD_eq; intro i hi
       simp only [PhysMem.readWord32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; grind)
  · rintro ⟨h0, h1, h2, h3⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [PhysMem.readWord32, h0, h1, h2, h3, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']; grind

theorem physMemHasWords32_iff_bytesOf (mem : PhysMem) :
    ∀ (xs : List (BitVec 32)) (base : BitVec 32),
      base.toNat + 4 * xs.length < 2 ^ 32 →
      (PhysMemHasWords32 mem base xs ↔
        ∀ (a : BitVec 32) (b : UInt8),
          ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At base)[a]? = some b →
            mem a = b.toBitVec)
  | [], base, _ => by
    constructor
    · intro _ a b hab
      have hnot : a ∉ ([] : List UInt8).At base := by
        rw [mem_At_iff]; rintro ⟨_, hi, _⟩; cases hi
      change (([] : List UInt8).At base)[a]? = some b at hab
      rw [ExtHashMap.getElem?_eq_none hnot] at hab; cases hab
    · intro _ i hi; cases hi
  | x :: xs, base, hbound => by
    have hbytes : LeanQbe.T.bytesOf (t := LeanQbe.T.i32) (x :: xs) =
        Int.toBytes 4 x.toInt ++ LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs := rfl
    have hlen1 : (Int.toBytes 4 x.toInt).length = 4 := by simp [toBytes4_eq_extract]
    have hlen2 : (LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).length = 4 * xs.length := by
      have hb : LeanQbe.T.i32.bytes = 4 := rfl
      simpa [hb] using LeanQbe.T.bytesOf_length (t := LeanQbe.T.i32) xs
    have hAt : (LeanQbe.T.bytesOf (t := LeanQbe.T.i32) (x :: xs)).At base =
        ((Int.toBytes 4 x.toInt).At base).union
          ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (base + 4#32)) := by
      rw [hbytes, List.At_append _ _ _ (by rw [hlen1, hlen2]; simp at hbound; omega), hlen1]
    have hbase4 : (base + 4#32).toNat + 4 * xs.length < 2 ^ 32 := by
      simp only [List.length_cons] at hbound; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ih := physMemHasWords32_iff_bytesOf mem xs (base + 4#32) hbase4
    have hReadHead : mem.readWord32 base = x ↔
        ∀ (a : BitVec 32) (b : UInt8), ((Int.toBytes 4 x.toInt).At base)[a]? = some b →
          mem a = b.toBitVec := by
      rw [readWord32_eq_iff_bytes, toBytes4_eq_extract]
      let bs : List UInt8 :=
        [UInt8.ofBitVec (x.extractLsb' 0 8), UInt8.ofBitVec (x.extractLsb' 8 8),
         UInt8.ofBitVec (x.extractLsb' 16 8), UInt8.ofBitVec (x.extractLsb' 24 8)]
      constructor
      · rintro ⟨h0, h1, h2, h3⟩ a b hab
        rw [get?_At bs base a (by simp [bs])] at hab
        have hself : BitVec.ofNat 32 (a - base).toNat = a - base :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a - base).isLt])
        have haEq : base + BitVec.ofNat 32 (a - base).toNat = a := by
          rw [hself, BitVec.add_comm, BitVec.sub_add_cancel]
        rcases hcase : (a - base).toNat with _ | _ | _ | _ | k
        · rw [hcase] at hab haEq; simp [bs] at hab; subst hab; simpa [← haEq] using h0
        · rw [hcase] at hab haEq; simp [bs] at hab; subst hab; simpa [← haEq] using h1
        · rw [hcase] at hab haEq; simp [bs] at hab; subst hab; simpa [← haEq] using h2
        · rw [hcase] at hab haEq; simp [bs] at hab; subst hab; simpa [← haEq] using h3
        · rw [hcase] at hab; simp [bs] at hab
      · intro h
        have hget : ∀ (j : Nat) (hj : j < 4),
            mem (base + BitVec.ofNat 32 j) = (bs[j]'(by simpa [bs] using hj)).toBitVec := by
          intro j hj; apply h
          have hg := get?_At_idx bs base j (by omega) (by simp [bs])
          rw [ExtHashMap.get?_eq_getElem?] at hg
          rw [hg, List.getElem?_eq_getElem (by simpa [bs] using hj)]
        exact ⟨by simpa [bs, BitVec.add_zero] using hget 0 (by decide),
          by simpa [bs] using hget 1 (by decide),
          by simpa [bs] using hget 2 (by decide),
          by simpa [bs] using hget 3 (by decide)⟩
    have hConsIff : PhysMemHasWords32 mem base (x :: xs) ↔
        mem.readWord32 base = x ∧ PhysMemHasWords32 mem (base + 4#32) xs := by
      constructor
      · intro h; refine ⟨by simpa [BitVec.add_zero] using h 0 (Nat.zero_lt_succ _), fun i hi => ?_⟩
        have hEq : base + 4#32 + BitVec.ofNat 32 (4 * i) =
            base + BitVec.ofNat 32 (4 * (i + 1)) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hEq]; exact h (i + 1) (Nat.succ_lt_succ hi)
      · rintro ⟨h0, htl⟩ i hi
        cases i with
        | zero => simpa [BitVec.add_zero] using h0
        | succ k =>
          have hEq : base + BitVec.ofNat 32 (4 * (k + 1)) =
              base + 4#32 + BitVec.ofNat 32 (4 * k) := by
            rw [BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hEq]; exact htl k (Nat.lt_of_succ_lt_succ hi)
    rw [hConsIff, hReadHead, ih, hAt]
    constructor
    · rintro ⟨h1, h2⟩ a b hab
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hab
      cases hr : ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (base + 4#32))[a]? with
      | some b2 => rw [hr, Option.some_or, Option.some.injEq] at hab; subst hab; exact h2 a b2 hr
      | none => rw [hr, Option.none_or] at hab; exact h1 a b hab
    · intro hAll
      have hDisj : ((Int.toBytes 4 x.toInt).At base).inter
          ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (base + 4#32)) = ∅ :=
        disjoint_At_of_ranges (by rw [hlen1]; simp at hbound; omega) (by rw [hlen2]; omega)
          (Or.inl (by
            rw [hlen1, BitVec.toNat_add, BitVec.toNat_ofNat]
            simp only [List.length_cons] at hbound; omega))
      refine ⟨fun a b hab => hAll a b ?_, fun a b hab => hAll a b ?_⟩
      · rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
        have hNot : a ∉ (LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (base + 4#32) := by
          intro hm
          have hIn : a ∈ ((Int.toBytes 4 x.toInt).At base).inter
              ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (base + 4#32)) := by
            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
            exact ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hab]), hm⟩
          rw [hDisj] at hIn; exact absurd hIn (by simp)
        rw [ExtHashMap.getElem?_eq_none hNot, Option.none_or]; exact hab
      · rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hab, Option.some_or]

private theorem memEmb_empty_am :
    LeanQbe.T.Rv32.MemEmb (∅ : _root_.Mem 32) (∅ : _root_.Mem 64) := fun _ => by simp

private def addMul32KrakenPost (a b c : BitVec 32) (kregs0 : Kraken.RISCV.RegFile 32) :
    Kraken.RISCV.MachineState 32 → Prop :=
  fun ks =>
    ∃ (rets : LeanQbe.T.Tup LeanQbe.T.Val [LeanQbe.T.i32])
      (m32' : _root_.Mem 32) (m64' : _root_.Mem 64),
      LeanQbe.T.Rv32.MemEmb m32' m64' ∧
      ((fun (res, ()) m' => res = a * b + c ∧ m' = ∅) rets m64') ∧
      LeanQbe.T.Rv32.Rv32RetsIn (rs := [LeanQbe.T.i32]) ks.data.regs rets ∧
      LeanQbe.T.Rv32.Rv32Restored kregs0 ks.data.regs ∧
      (ks.data.dmem =⋆ Eq m32' ⋆
        Kraken.RISCV.Stack.Reserve addMul32StackBound (kregs0.get .sp) ⋆ Std.ExtHashMap.emp)

private def addMul32ModLocal : List LeanQbe.T.TFlatFn :=
  [⟨"addMul32", [LeanQbe.T.i32, LeanQbe.T.i32, LeanQbe.T.i32], [LeanQbe.T.i32], addMul32Flat⟩]
private def addMul32ProgLocal : Kraken.RISCV.Program :=
  (LeanQbe.T.Rv32.compileTFlatModule addMul32ModLocal).getD []
private def addMul32EntriesLocal : List (String × Nat) := [("addMul32", 0)]
private theorem addMul32_checkMod_local :
    LeanQbe.T.Rv32.checkTFlatModule addMul32ModLocal = true := rfl
private theorem addMul32_compile_ok_local :
    LeanQbe.T.Rv32.compileTFlatModule addMul32ModLocal = some addMul32ProgLocal := rfl
private theorem addMul32_entryOff_local :
    LeanQbe.T.Rv32.lookupOffset addMul32EntriesLocal "addMul32" = some addMul32EntryOff := rfl
private theorem addMul32_checkImage_local :
    LeanQbe.T.Rv32.checkRv32Image addMul32ProgLocal addMul32Bytes addMul32EntriesLocal = true := rfl
private theorem addMul32_stackBound_local :
    LeanQbe.T.Rv32.moduleStackBounds addMul32ModLocal = [("addMul32", addMul32StackBound)] := rfl

private theorem addMul32_kraken_setup
    (baseAddr ra sp0 a b c : BitVec 32) (regs0 : Fin 32 → BitVec 32) (mem0 : PhysMem)
    (hCodeM2 : InM2Aperture baseAddr (addMul32Bytes.size + 16))
    (hBase4 : baseAddr.toNat % 4 = 0) (hRa4 : ra.toNat % 4 = 0)
    (hRaOut : RaOutside32 baseAddr addMul32Bytes.size ra)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : addMul32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 addMul32StackBound) addMul32StackBound)
    (hX0 : regs0 ⟨0, by decide⟩ = 0#32) (hRa : regs0 ⟨1, by decide⟩ = ra)
    (hSp : regs0 ⟨2, by decide⟩ = sp0) (hA0 : regs0 ⟨10, by decide⟩ = a)
    (hA1 : regs0 ⟨11, by decide⟩ = b) (hA2 : regs0 ⟨12, by decide⟩ = c) :
    ∃ ks0 : Kraken.RISCV.MachineState 32,
      regsAgree32 regs0 ks0.data.regs ∧
      memAgrees32 mem0 ks0.data.dmem ∧
      ks0.pc = Int64.ofBitVec (baseAddr.zeroExtend 64) ∧
      KrakenDmemInM2 ks0 ∧
      Eventually (Kraken.RISCV.byteStep1 .rv32im addMul32Bytes baseAddr)
        (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
          addMul32KrakenPost a b c (regFileOfBao1x regs0) st) ks0 := by
  let stackBase : BitVec 32 := sp0 - BitVec.ofNat 32 addMul32StackBound
  let stackBs : List UInt8 := physMemReadBytes mem0 stackBase addMul32StackBound
  let kdmem : _root_.Mem 32 := stackBs.At stackBase
  let kregs : Kraken.RISCV.RegFile 32 := regFileOfBao1x regs0
  let kdata : Kraken.RISCV.MachineData 32 := { regs := kregs, dmem := kdmem }
  let ks0 : Kraken.RISCV.MachineState 32 := ⟨kdata, Int64.ofBitVec (baseAddr.zeroExtend 64)⟩
  have hStackLen : stackBs.length = addMul32StackBound :=
    physMemReadBytes_length mem0 stackBase addMul32StackBound
  have hDom0 : KrakenDmemInM2 ks0 := by
    intro addr hne
    have hMem : addr ∈ stackBs.At stackBase :=
      Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by
        rw [← Std.ExtHashMap.get?_eq_getElem?]; exact Option.isSome_iff_ne_none.mpr hne)
    rw [mem_At_iff] at hMem
    rcases hMem with ⟨i, hi, rfl⟩
    rw [hStackLen] at hi
    exact hStackM2.offset_inM2 hi
  have hkmem : kdata.dmem =⋆ Eq (∅ : _root_.Mem 32) ⋆
      Kraken.RISCV.Stack.Reserve addMul32StackBound (kdata.regs.get .sp) ⋆ Std.ExtHashMap.emp := by
    have hspK : kdata.regs.get .sp = sp0 := hSp
    have heqEmp : (Eq (∅ : _root_.Mem 32)) = Std.ExtHashMap.emp :=
      funext fun m => propext ⟨fun h => LeanQbe.T.emp_iff.mpr h.symm,
        fun h => (LeanQbe.T.emp_iff.mp h).symm⟩
    rw [hspK, Std.ExtHashMap.sep_emp, heqEmp, Std.ExtHashMap.emp_sep]
    exact ⟨stackBs, hStackLen, rfl⟩
  have hboundEq :
      addMul32StackBound =
        LeanQbe.T.Rv32.fnStackBound addMul32ModLocal
          ⟨addMul32Fn.name, addMul32Fn.as, addMul32Fn.rs, addMul32Flat⟩ :=
    LeanQbe.T.Rv32.fnStackBound_eq_of_lookup addMul32_checkMod_local List.mem_cons_self
      (by rw [addMul32_stackBound_local]; rfl)
  let Q : LeanQbe.T.Post [LeanQbe.T.i32] := fun (res, ()) m' => res = a * b + c ∧ m' = ∅
  have hbaseFit : baseAddr.toNat + addMul32Bytes.size < 2 ^ 32 := by
    have hnw := hCodeM2.no_wrap; omega
  have hev :=
    LeanQbe.T.Rv32.compileRv32_byteSem_sound_single_phoas_of_check
      (Γ := emptyEnv) (fn := addMul32Fn) (tf := addMul32Flat)
      (prog := addMul32ProgLocal) (img := addMul32Bytes) (entries := addMul32EntriesLocal)
      (entryOff := addMul32EntryOff) (bound := addMul32StackBound)
      (baseAddr := baseAddr) (ra := ra)
      (args := (a, b, c, ())) (m32 := ∅) (m64 := ∅) (Q := Q)
      (s := kdata) (R := Std.ExtHashMap.emp)
      addMul32Fn_wf addMul32_toTFlat addMul32_checkMod_local rfl
      addMul32_compile_ok_local addMul32_checkImage_local addMul32_entryOff_local hboundEq
      hBase4 hbaseFit hRa4 hRaOut memEmb_empty_am
      (addMul32_wp a b c ∅ Q _ ⟨rfl, rfl⟩)
      ⟨hA0, hA1, hA2, trivial⟩ hRa
      (by change (regs0 ⟨2, by decide⟩).toNat % 16 = 0; rw [hSp]; exact hSp16)
      (by change addMul32StackBound ≤ (regs0 ⟨2, by decide⟩).toNat; rw [hSp]; exact hSpBound)
      hkmem
  have hEntry0 : baseAddr + BitVec.ofNat 32 addMul32EntryOff = baseAddr := by
    change baseAddr + 0#32 = baseAddr; simp
  rw [hEntry0] at hev
  exact ⟨ks0, regsAgree32_of_regFileOfBao1x hX0,
    physMemReadBytes_memAgrees32 mem0 stackBase addMul32StackBound (by decide), rfl, hDom0, hev⟩

private theorem addMul32_extract_post
    {a b c sp0 : BitVec 32} {regs0 regsT : Fin 32 → BitVec 32}
    {ks_f : Kraken.RISCV.MachineState 32}
    (hSp : regs0 ⟨2, by decide⟩ = sp0)
    (hP : addMul32KrakenPost a b c (regFileOfBao1x regs0) ks_f)
    (hRegsT : regsAgree32 regsT ks_f.data.regs) :
    regsT ⟨10, by decide⟩ = a * b + c ∧
    regsT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ bao1xCalleeSavedIdx, regsT r = regs0 r) := by
  rcases hP with ⟨⟨res, ⟨⟩⟩, _, _, _, ⟨hres, _⟩, ⟨ha0K, _⟩, hrest, _⟩
  refine ⟨?_, ?_, ?_⟩
  · have h := hRegsT .a0
    change ks_f.data.regs.get .a0 = regsT ⟨10, by decide⟩ at h
    rw [← h, ha0K, hres]
  · have h := hRegsT .sp
    change ks_f.data.regs.get .sp = regsT ⟨2, by decide⟩ at h
    rw [← h, hrest.1]; exact hSp
  · intro r hr
    have hmap : bao1xCalleeSavedIdx = LeanQbe.T.Rv32.calleeSaved.map Kraken.RISCV.Reg.toFin := rfl
    rw [hmap, List.mem_map] at hr
    rcases hr with ⟨kr, hkr, rfl⟩
    have hT := hRegsT kr
    have hR := hrest.2 kr hkr
    have h0 : (regFileOfBao1x regs0).get kr = regs0 kr.toFin := by
      cases kr <;> first | rfl | simp [LeanQbe.T.Rv32.calleeSaved] at hkr
    rw [← hT, hR, h0]

end

/-! ## 5. Exported End-to-End Hardware & Silicon Theorems (ZERO `Kraken.*`, ZERO `CoreStepGuard`) -/

public section

/-- **Tier 1 (`VexCoreBusStep`) End-to-End Bridge — `addMul32` (`<= std3`):**
For ANY 4B-aligned code address `baseAddr` in M2 with 16-byte NOP pad, 4B-aligned return address
`ra` outside `addMul32Bytes`, 16B-aligned M2 stack `[sp0 - 32, sp0)`, arbitrary 32-bit inputs
`a b c`, and ANY clean 3-clock-domain `VexCoreBusStep` trace reaching `absPc = ra` for the first
time at cycle `t`, the live `VexRiscv` core returns **`a0 = a * b + c`**, preserves **`sp = sp0`**
and all 12 callee-saved registers **`s0..s11`**, keeps `x0 = 0`, `DebugAclkIdle`, and `codeMem`
intact — with ZERO `CoreStepGuard`, ZERO `PipeGhost`, ZERO `hNoEbreak`, and ZERO `Kraken.*`! -/
theorem addMul32_vexCore_bridge
    (baseAddr ra sp0 a b c : BitVec 32)
    (vs : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env : Nat → Bao1xBusEnvState) (inps : Nat → Core.VexCoreIn.interp) (t : Nat)
    (hClean0 : Bao1xCleanVexEntry (addMul32Bytes ++ nopPad16) baseAddr (vs 0) (env 0) baseAddr)
    (hInc0 : (Fetch.FetchStateRec.ofQ (cpuFetch qget((vs 0).1 .cpuAclk))).inc = 0#1)
    (hIcNoErr0 : ICacheNoTagError (qget((vs 0).1 .cpuAclk), (vs 0).2))
    (hCodeM2 : InM2Aperture baseAddr (addMul32Bytes.size + 16))
    (hBase4 : baseAddr.toNat % 4 = 0) (hRa4 : ra.toNat % 4 = 0)
    (hRaOut : RaOutside32 baseAddr addMul32Bytes.size ra)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : addMul32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 addMul32StackBound) addMul32StackBound)
    (hX0 : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0 : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨10, by decide⟩ = a)
    (hA1 : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨11, by decide⟩ = b)
    (hA2 : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨12, by decide⟩ = c)
    (hStepAll : ∀ k < t, VexCoreBusStep (vs k) (env k) (inps k) (vs (k + 1)) (env (k + 1)))
    (hTickAclkAll : ∀ k < t, qget((inps k) .ticks.tickAclkPos) = 1#1)
    (hNoRstAll : ∀ k < t, qget((inps k) .rst) = 0#1)
    (hFccAll : ∀ k < t,
      qget((vs k).1 .jtagTckPos.flowCcSrc.target) =
        qget((vs k).1 .debugAclk.jtagAclk.flowCcDst.buf0))
    (hBefore : ∀ k < t, absPc qget((vs k).1 .cpuAclk) ≠ ra)
    (hat : absPc qget((vs t).1 .cpuAclk) = ra) :
    let regs0 := qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1
    let regsT := qvecGet (cpuRegFile qget((vs t).1 .cpuAclk)).2.2.1
    DebugAclkIdle qget((vs t).1 .debugAclk) ∧
    (env t).codeMem = (env 0).codeMem ∧
    regsT ⟨0, by decide⟩ = 0#32 ∧
    regsT ⟨10, by decide⟩ = a * b + c ∧
    regsT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ bao1xCalleeSavedIdx, regsT r = regs0 r) := by
  let regs0 := qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1
  let mem0 := applyPendingDbusWrites (cpuDbusAxi qget((vs 0).1 .cpuAclk)) (env 0).extMem
  obtain ⟨ks0, hRegs0, hMem0, hPc0, hDom0, hev⟩ := addMul32_kraken_setup baseAddr ra sp0 a b c
    regs0 mem0 hCodeM2 hBase4 hRa4 hRaOut hSp16 hSpBound hStackM2 hX0 hRa hSp hA0 hA1 hA2
  have hM284 : InM2Aperture baseAddr 84 := by simpa [addMul32Bytes_size] using hCodeM2
  let pol := addMul32GuardPolicy baseAddr ra ks0 (addMul32KrakenPost a b c (regFileOfBao1x regs0))
    hM284 hBase4 hRaOut
  obtain ⟨hIdleT, hCodeT, hx0T, ks_f, hPf, hRegsT, _, _⟩ := bao1xVexCore_joint_sound
    addMul32Bytes baseAddr baseAddr ra (addMul32KrakenPost a b c (regFileOfBao1x regs0)) ks0 pol
    vs env inps t hClean0 hInc0 hIcNoErr0 ⟨hCodeM2.1, by have := hCodeM2.2; omega⟩ hRaOut
    hStepAll hTickAclkAll hNoRstAll hFccAll hRegs0 hMem0 hPc0 hDom0 hev hBefore hat
  obtain ⟨ha0T, hspT, hcsT⟩ := addMul32_extract_post hSp hPf hRegsT
  exact ⟨hIdleT, hCodeT, hx0T, ha0T, hspT, hcsT⟩

/-- **Tier 2 (`QuartzChipClosedRun`) Whole-Chip 11,548-FF Bridge — `addMul32` (`<= std3`):**
Lifts `addMul32_vexCore_bridge` to the full 5-clock-domain, 18-SRAM `qBaochip1xSiliconWrap`
SoC model under `QuartzChipClosedRun` + `ChipM2FabricCoupled` + `Bao1xCleanPinSchedule`. -/
theorem addMul32_quartz_bridge
    (baseAddr ra sp0 a b c : BitVec 32)
    (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18)
    (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat)
    (hClean0 : Bao1xCleanChipEntry (addMul32Bytes ++ nopPad16) baseAddr
      (q0, ramTrace 0) (envTrace 0) baseAddr)
    (hInc0 : (Fetch.FetchStateRec.ofQ (cpuFetch qget(q0.vexCore.cpuAclk))).inc = 0#1)
    (hIcNoErr0 : ICacheNoTagError (qget(q0.vexCore.cpuAclk), (ramTrace 0).cache))
    (hCodeM2 : InM2Aperture baseAddr (addMul32Bytes.size + 16))
    (hBase4 : baseAddr.toNat % 4 = 0) (hRa4 : ra.toNat % 4 = 0)
    (hRaOut : RaOutside32 baseAddr addMul32Bytes.size ra)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : addMul32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 addMul32StackBound) addMul32StackBound)
    (hX0 : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0 : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨10, by decide⟩ = a)
    (hA1 : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨11, by decide⟩ = b)
    (hA2 : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨12, by decide⟩ = c)
    (hPins : Bao1xCleanPinSchedule inputs t)
    (hRun : QuartzChipClosedRun q0 inputs ramTrace envTrace t)
    (hCoupled : ChipM2FabricCoupled q0 inputs ramTrace envTrace coreEnv t)
    (hFccAll : ∀ k < t,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      let _st := qBaochip1xSiliconWrap.stateAt q0 effIn k
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hBefore : ∀ k < t,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0 effIn k) .vexCore.cpuAclk) ≠ ra)
    (hat :
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0 effIn t) .vexCore.cpuAclk) = ra) :
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let _stT := qBaochip1xSiliconWrap.stateAt q0 effIn t
    let regs0 := qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1
    let regsT := qvecGet (cpuRegFile qget(_stT.vexCore.cpuAclk)).2.2.1
    DebugAclkIdle qget(_stT.vexCore.debugAclk) ∧
    qget(_stT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    regsT ⟨0, by decide⟩ = 0#32 ∧
    regsT ⟨10, by decide⟩ = a * b + c ∧
    regsT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ bao1xCalleeSavedIdx, regsT r = regs0 r) := by
  let regs0 := qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1
  let mem0 := applyPendingDbusWrites (cpuDbusAxi qget(q0.vexCore.cpuAclk)) (envTrace 0).extMem
  obtain ⟨ks0, hRegs0, hMem0, hPc0, hDom0, hev⟩ := addMul32_kraken_setup baseAddr ra sp0 a b c
    regs0 mem0 hCodeM2 hBase4 hRa4 hRaOut hSp16 hSpBound hStackM2 hX0 hRa hSp hA0 hA1 hA2
  have hM284 : InM2Aperture baseAddr 84 := by simpa [addMul32Bytes_size] using hCodeM2
  let pol := addMul32GuardPolicy baseAddr ra ks0 (addMul32KrakenPost a b c (regFileOfBao1x regs0))
    hM284 hBase4 hRaOut
  obtain ⟨hIdleT, hSyncT, hx0T, ks_f, hPf, hRegsT, _, _⟩ := bao1xQuartz_joint_sound
    addMul32Bytes baseAddr baseAddr ra (addMul32KrakenPost a b c (regFileOfBao1x regs0)) ks0 pol
    q0 inputs ramTrace envTrace coreEnv t hClean0 hInc0 hIcNoErr0
    ⟨hCodeM2.1, by have := hCodeM2.2; omega⟩ hRaOut
    hPins hRun hCoupled hFccAll hRegs0 hMem0 hPc0 hDom0 hev hBefore hat
  obtain ⟨ha0T, hspT, hcsT⟩ := addMul32_extract_post hSp hPf hRegsT
  exact ⟨hIdleT, hSyncT, hx0T, ha0T, hspT, hcsT⟩

/-- **Tier 3 (`SiliconChipClosedRun`) Gate-Level Netlist Bridge — `addMul32` (`<= std3`):**
Lifts `addMul32_quartz_bridge` across `(hBij, hStep)` directly onto the synthesized 11,548-FF
TSMC 22nm Baochip-1x gate-level netlist `siliconStep`. -/
theorem addMul32_silicon_bridge
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    (baseAddr ra sp0 a b c : BitVec 32)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18)
    (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat)
    (hClean0 : Bao1xCleanChipEntry (addMul32Bytes ++ nopPad16) baseAddr
      (unpackSiliconState hBij invBit a0, ramTrace 0) (envTrace 0) baseAddr)
    (hInc0 : (Fetch.FetchStateRec.ofQ
      (cpuFetch qget((unpackSiliconState hBij invBit a0) .vexCore.cpuAclk))).inc = 0#1)
    (hIcNoErr0 : ICacheNoTagError
      (qget((unpackSiliconState hBij invBit a0) .vexCore.cpuAclk), (ramTrace 0).cache))
    (hCodeM2 : InM2Aperture baseAddr (addMul32Bytes.size + 16))
    (hBase4 : baseAddr.toNat % 4 = 0) (hRa4 : ra.toNat % 4 = 0)
    (hRaOut : RaOutside32 baseAddr addMul32Bytes.size ra)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : addMul32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 addMul32StackBound) addMul32StackBound)
    (hX0 : siliconAbsReg hBij invBit a0 ⟨0, by decide⟩ = 0#32)
    (hRa : siliconAbsReg hBij invBit a0 ⟨1, by decide⟩ = ra)
    (hSp : siliconAbsReg hBij invBit a0 ⟨2, by decide⟩ = sp0)
    (hA0 : siliconAbsReg hBij invBit a0 ⟨10, by decide⟩ = a)
    (hA1 : siliconAbsReg hBij invBit a0 ⟨11, by decide⟩ = b)
    (hA2 : siliconAbsReg hBij invBit a0 ⟨12, by decide⟩ = c)
    (hPins : Bao1xCleanPinSchedule inputs t)
    (hSiRun : SiliconChipClosedRun siliconStep a0 inputs ramTrace envTrace t)
    (hCoupled : ChipM2FabricCoupled
      (unpackSiliconState hBij invBit a0) inputs ramTrace envTrace coreEnv t)
    (hFccAll : ∀ k < t,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      let _st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k)
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hBefore : ∀ k < t,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      siliconAbsPc hBij invBit (siliconStateAt siliconStep a0 effIn k) ≠ ra)
    (hat :
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      siliconAbsPc hBij invBit (siliconStateAt siliconStep a0 effIn t) = ra) :
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let aT := siliconStateAt siliconStep a0 effIn t
    let _qT := unpackSiliconState hBij invBit aT
    DebugAclkIdle qget(_qT.vexCore.debugAclk) ∧
    qget(_qT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    siliconAbsReg hBij invBit aT ⟨0, by decide⟩ = 0#32 ∧
    siliconAbsReg hBij invBit aT ⟨10, by decide⟩ = a * b + c ∧
    siliconAbsReg hBij invBit aT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ bao1xCalleeSavedIdx,
      siliconAbsReg hBij invBit aT r = siliconAbsReg hBij invBit a0 r) := by
  let regs0 := siliconAbsReg hBij invBit a0
  let mem0 := applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0) (envTrace 0).extMem
  obtain ⟨ks0, hRegs0, hMem0, hPc0, hDom0, hev⟩ := addMul32_kraken_setup baseAddr ra sp0 a b c
    regs0 mem0 hCodeM2 hBase4 hRa4 hRaOut hSp16 hSpBound hStackM2 hX0 hRa hSp hA0 hA1 hA2
  have hM284 : InM2Aperture baseAddr 84 := by simpa [addMul32Bytes_size] using hCodeM2
  let pol := addMul32GuardPolicy baseAddr ra ks0 (addMul32KrakenPost a b c (regFileOfBao1x regs0))
    hM284 hBase4 hRaOut
  obtain ⟨hIdleT, hSyncT, hx0T, ks_f, hPf, hRegsT, _, _⟩ := bao1xSilicon_joint_sound
    hBij invBit hStep addMul32Bytes baseAddr baseAddr ra
    (addMul32KrakenPost a b c (regFileOfBao1x regs0)) ks0 pol
    a0 inputs ramTrace envTrace coreEnv t hClean0 hInc0 hIcNoErr0
    ⟨hCodeM2.1, by have := hCodeM2.2; omega⟩ hRaOut
    hPins hSiRun hCoupled hFccAll hRegs0 hMem0 hPc0 hDom0 hev hBefore hat
  obtain ⟨ha0T, hspT, hcsT⟩ := addMul32_extract_post hSp hPf hRegsT
  exact ⟨hIdleT, hSyncT, hx0T, ha0T, hspT, hcsT⟩

/-- **Tier 4 (`Baochip1xSiliconCorrectness`) Certificate Corollary — `addMul32` (`<= std3`):**
1-line instantiation of `addMul32_silicon_bridge` directly from the master auditor-facing
`Baochip1xSiliconCorrectness` certificate! -/
theorem addMul32_silicon_cert_bridge
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (baseAddr ra sp0 a b c : BitVec 32)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18)
    (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat) :
    let hBij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let aT := siliconStateAt siliconStep a0 effIn t
    let _qT := unpackSiliconState hBij invBit aT
    Bao1xCleanChipEntry (addMul32Bytes ++ nopPad16) baseAddr
      (unpackSiliconState hBij invBit a0, ramTrace 0) (envTrace 0) baseAddr →
    (Fetch.FetchStateRec.ofQ
      (cpuFetch qget((unpackSiliconState hBij invBit a0) .vexCore.cpuAclk))).inc = 0#1 →
    ICacheNoTagError
      (qget((unpackSiliconState hBij invBit a0) .vexCore.cpuAclk), (ramTrace 0).cache) →
    InM2Aperture baseAddr (addMul32Bytes.size + 16) → baseAddr.toNat % 4 = 0 → ra.toNat % 4 = 0 →
    RaOutside32 baseAddr addMul32Bytes.size ra →
    sp0.toNat % 16 = 0 → addMul32StackBound ≤ sp0.toNat →
    InM2Aperture (sp0 - BitVec.ofNat 32 addMul32StackBound) addMul32StackBound →
    siliconAbsReg hBij invBit a0 ⟨0, by decide⟩ = 0#32 →
    siliconAbsReg hBij invBit a0 ⟨1, by decide⟩ = ra →
    siliconAbsReg hBij invBit a0 ⟨2, by decide⟩ = sp0 →
    siliconAbsReg hBij invBit a0 ⟨10, by decide⟩ = a →
    siliconAbsReg hBij invBit a0 ⟨11, by decide⟩ = b →
    siliconAbsReg hBij invBit a0 ⟨12, by decide⟩ = c →
    Bao1xCleanPinSchedule inputs t →
    SiliconChipClosedRun siliconStep a0 inputs ramTrace envTrace t →
    ChipM2FabricCoupled (unpackSiliconState hBij invBit a0) inputs ramTrace envTrace coreEnv t →
    (∀ k < t,
      let _st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k)
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0)) →
    (∀ k < t, siliconAbsPc hBij invBit (siliconStateAt siliconStep a0 effIn k) ≠ ra) →
    siliconAbsPc hBij invBit aT = ra →
    DebugAclkIdle qget(_qT.vexCore.debugAclk) ∧
    qget(_qT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    siliconAbsReg hBij invBit aT ⟨0, by decide⟩ = 0#32 ∧
    siliconAbsReg hBij invBit aT ⟨10, by decide⟩ = a * b + c ∧
    siliconAbsReg hBij invBit aT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ bao1xCalleeSavedIdx,
      siliconAbsReg hBij invBit aT r = siliconAbsReg hBij invBit a0 r) :=
  addMul32_silicon_bridge (Classical.choice hCert.bijection.2.2) invBit
    (siliconStepEquiv_of_cert hCert) baseAddr ra sp0 a b c a0
    inputs ramTrace envTrace coreEnv t

/-! ## 6. Strict Axiom Hygiene Audit (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.addMul32_vexCore_bridge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms addMul32_vexCore_bridge

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.addMul32_quartz_bridge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms addMul32_quartz_bridge

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.addMul32_silicon_bridge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms addMul32_silicon_bridge

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.addMul32_silicon_cert_bridge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms addMul32_silicon_cert_bridge

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
