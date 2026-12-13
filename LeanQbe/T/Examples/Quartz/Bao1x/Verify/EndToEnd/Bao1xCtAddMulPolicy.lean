/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CompiledBytesLiteral
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndAddMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtCoreRefinesBase
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x CT-3 `addMul32` Guard Policy & Speculative-Shadow Safety
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtAddMulPolicy`)

Internal bridge module for `Bao1xCtEndToEndBridge.lean` exporting:
1. `AddMulCtExtraInv` & `addMul32CtGuardPolicy`: `Bao1xProgGuardPolicy` for `addMul32Bytes`
   (68 bytes / 17 RV32IM instructions + 16-byte NOP pad), reusing `Bao1xEndToEndAddMul` to
   discharge all 5 `CoreStepGuard` fields and `execEbreak = 0#1` unconditionally.
2. `addMul32_specExCtSafe_of_extraInv`: proves `SpecExCtSafe addMul32Bytes baseAddr ra s`
   unconditionally from `FullCoreInv` + `SpecDecodeBoundInv` + `AddMulCtExtraInv` (the only
   speculative shadow in `addMul32` is the `nop` at `baseAddr + 68`, which has `memEn = 0` and
   `branchCtrl = inc`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Rv32.Examples
open LeanQbe.T.Examples.Quartz Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  Rv32IsaSpec CoreInv CoreBridge CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

public section

abbrev AddMulCtExtraInv := AddMulExtraInv

abbrev addMul32CtGuardPolicy := addMul32GuardPolicy

/-- **Speculative-Shadow Safety for `addMul32Bytes` (`<= std3`):**
Every speculative or post-image `Ex`-stage instruction in `addMul32Bytes` is the `nop`
(`0x00000013`) at `baseAddr + 68`, so `SpecExCtSafe addMul32Bytes baseAddr ra s` holds
unconditionally! -/
theorem addMul32_specExCtSafe_of_extraInv
    {baseAddr ra : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    (hFull : FullCoreInv (addMul32Bytes ++ nopPad16) baseAddr s env g)
    (hSpec : SpecDecodeBoundInv s g)
    (hExt : AddMulCtExtraInv baseAddr s env g)
    (hM2Pad : InM2Aperture baseAddr 84) (hBase4 : baseAddr.toNat % 4 = 0)
    (hRaOut : RaOutside32 baseAddr addMul32Bytes.size ra) :
    SpecExCtSafe addMul32Bytes baseAddr ra s := by
  intro hExV hCond
  obtain ⟨e, hEG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.exPresence.mpr hExV)
  have hEs := hFull.pipe.stageSpec.exSpec e hEG
  have hEx68 : e.pc = baseAddr + 68#32 := by
    rcases hCond with ⟨hMemV, hBD | hMemRa⟩ | hNotIn
    · obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hMemV)
      have hM64 : m.pc = baseAddr + 64#32 :=
        Classical.byContradiction fun hNe => by
          have hm64 := range64_of_range68_ne64 hM2Pad hBase4
            (hFull.pipe.stageSpec.memSpec m hMG).pcAligned (hExt.2.1 m hMG) hNe
          have hBD0 := (mem_branchDo_zero_of_range64 hFull hM2Pad hBase4 hMG hm64).1
          exact absurd (hBD0.symm.trans hBD) (by decide)
      have hmP := mem_at64_props hFull hM2Pad hMG hM64
      exact ((hSpec m hMG hBD).1 e hEG).trans hmP.2.2.2
    · exfalso
      obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hMemV)
      have hMIn := hExt.2.1 m hMG
      have hMPcEq : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.pc = m.pc :=
        (hFull.pipe.stageSpec.memSpec m hMG).stageMatch.1
      rw [hMPcEq] at hMemRa
      rw [hMemRa] at hMIn
      rw [addMul32Bytes_size] at hRaOut
      rcases hRaOut with hLt | hGe
      · exact absurd hMIn.1 (by omega)
      · exact absurd hMIn.2 (by omega)
    · rcases hExt.2.2.1 e hEG with hIn68 | ⟨_, h68⟩
      · exfalso
        have hEPcEq : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.pc = e.pc :=
          hEs.stageMatch.1
        rw [hEPcEq, addMul32Bytes_size] at hNotIn
        exact hNotIn hIn68
      · exact h68
  have hEInst : e.inst = 0x00000013#32 := by
    rw [← hEs.fetchedCode, hEx68]
    exact (word_at_nop hFull.pipe.codeMemHasImg hM2Pad).1
  have hCtrlEq := hEs.stageMatch.2.2.2.1
  have hMem0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.mem.wb.memEn = 0#1 := by
    rw [hCtrlEq, hEInst]; rfl
  have hBrInc : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.branchCtrl =
      BranchCtrl.inc.toQ := by
    rw [hCtrlEq, hEInst]; rfl
  exact ⟨hMem0, hBrInc⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
