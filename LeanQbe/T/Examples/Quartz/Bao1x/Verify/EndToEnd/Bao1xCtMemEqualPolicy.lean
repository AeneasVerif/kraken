/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CtMemEqual32BytesLiteral
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xConcreteWitness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndCore
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndAddMul
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtMemEqualDatapath
import LeanQbe.T.Rv32.Examples.CtMemEqual32Spec
import LeanQbe.T.Rv32.Examples.CtMemEqual32Bytes
import LeanQbe.T.Rv32.ByteSemBridge
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x CT-3 `ctMemEqual32` Guard Policy & End-to-End Hardware Bridges
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtMemEqualPolicy`)

1. Exports **`ctMemEqual32GuardPolicy : Bao1xProgGuardPolicy ctMemEqual32Bytes baseAddr baseAddr ra
   ks0 P`**, discharging ALL 5 `CoreStepGuard` fields and `execEbreak = 0#1` unconditionally (ZERO
   `CoreStepGuard`, ZERO `PipeGhost`, ZERO `hNoEbreak` hypotheses!) for `ctMemEqual32Bytes`
   (`ct.pdf` §8.1, 408 bytes / 102 RV32IM instructions, 96-byte stack frame).
2. Proves the complete functional end-to-end correctness bridges for `ctMemEqual32Bytes` across all
   four Baochip-1x hardware tiers (supporting arbitrary aliasing between `xs` and `ys`):
   - `ctMemEqual32_vexCore_bridge`: 3-clock-domain `VexCoreBusStep` + 16 cache SRAMs + M2 bus.
   - `ctMemEqual32_quartz_bridge`: whole-chip 11,548-FF `QuartzChipClosedRun` + 18 SRAMs.
   - `ctMemEqual32_silicon_bridge`: synthesized silicon netlist `SiliconChipClosedRun`
     (`hBij, hStep`).
   - `ctMemEqual32_silicon_cert_bridge`: 1-line corollary from `Baochip1xSiliconCorrectness`.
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

public section

/-- RISC-V ILP32 callee-saved register indices `s0..s11` (`x8`, `x9`, `x18`–`x27`). -/
abbrev ctMemEqualCalleeSavedRegs : List (Fin 32) := calleeSavedRegs

end

/-! ## 1. `CtMemEqualExtraInv` & Factored Guard/Preservation Lemmas -/

section GuardPolicy

open Kraken.RISCV

private theorem addrInRange_weaken_ct {baseAddr pc : BitVec 32} {n m : Nat}
    (h : AddrInRange baseAddr n pc) (hle : n ≤ m) : AddrInRange baseAddr m pc :=
  ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left hle _)⟩

private theorem ctMemEqual32_decUnusedReg
    {baseAddr sp0 ra : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    (hFull : FullCoreInv ctMemEqualPadded baseAddr s env g)
    (hSpec : SpecDecodeBoundInv s g)
    (hExt : CtMemEqualExtraInv baseAddr sp0 ra s env g)
    (hM2P : InM2Aperture baseAddr ctMemEqualPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hDecIn408 : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      AddrInRange baseAddr 408 (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc)
    (hDecEqCode : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      env.codeMem.readWord32 (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc =
        qget((icDecode (cpuICache s.1)) .fetchData)) :
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
    qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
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
  intro hS2 hHv
  have hAl := hFull.pipe.bareMMode.decodePcAligned
  obtain ⟨hjLt, hPcJ, hWJ⟩ :=
    readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2P hBase4 hAl (hDecIn408 hS2)
  have hInstJ : qget((icDecode (cpuICache s.1)) .fetchData) =
      ctMemEqualWord (((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.toNat -
        baseAddr.toNat) / 4) := (hDecEqCode hS2 hHv).symm.trans hWJ
  have hExOk : ∀ (hExV : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.valid = 1#1),
      let eInst := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.inst
      ∃ i < 102, eInst = ctMemEqualWord i ∧
        (i = 38 → ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.toNat -
          baseAddr.toNat) / 4 = 39) ∧
        (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.mem.wb.rfWe =
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval eInst)).ctrl.rfWe ∧
        (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.bypEx =
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval eInst)).ctrl.bypEx := by
    intro hExV
    obtain ⟨e, hEG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.exPresence.mpr hExV)
    have hEs := hFull.pipe.stageSpec.exSpec e hEG
    obtain ⟨hiE, hPcE, hWE⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2P hBase4
      hEs.pcAligned (hExt.2.2.1 e hEG)
    have hInstEq : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.inst = e.inst :=
      hEs.stageMatch.2.1
    have hCtrlEq := hEs.stageMatch.2.2.2.1
    have hIf38 : (e.pc.toNat - baseAddr.toNat) / 4 = 38 →
        ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.toNat - baseAddr.toNat) / 4 = 39 := by
      intro h38
      have hDecBt : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc =
          btfnPredNextPc e.pc e.inst := by
        by_cases hMB : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 ∧
            (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1
        · obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hMB.1)
          have hSp := (hSpec m hMG hMB.2).2 hS2; simp only [hEG] at hSp; exact hSp
        · exact hFull.pipe.stageSpec.pcChain.exToDec e hEG hMB
      have hD156 : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = baseAddr + 156#32 := by
        rw [hDecBt, hPcE, ← hEs.fetchedCode, hWE, h38]
        exact (btfn_ctMemEqual_closed (i := 38) (by decide) hM2P).1 (by decide)
      have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcJ.symm.trans hD156); omega
    refine ⟨_, hiE, hInstEq.trans (hEs.fetchedCode.symm.trans hWE), hIf38, ?_, ?_⟩
    · rw [hCtrlEq, hInstEq]; rfl
    · rw [hCtrlEq, hInstEq]; rfl
  have hMemOk : ∀ (hMV : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1),
      ∃ i < 102,
        (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.inst.rd =
          (ctMemEqualWord i).extractLsb' 7 5 ∧
        (i = 38 →
          ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.toNat - baseAddr.toNat) / 4 = 39 ∨
          ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.toNat - baseAddr.toNat) / 4 = 40) ∧
        (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.ctrl.wb.rfWe =
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.rfWe ∧
        (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.ctrl.bypMem =
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.bypMem :=
      by
    intro hMV
    obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hMV)
    have hMs := hFull.pipe.stageSpec.memSpec m hMG
    obtain ⟨hiM, hPcM, hWM⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2P hBase4
      hMs.pcAligned (hExt.2.1 m hMG)
    have hMInst : m.inst = ctMemEqualWord ((m.pc.toNat - baseAddr.toNat) / 4) :=
      hMs.fetchedCode.symm.trans hWM
    have hIf38 : (m.pc.toNat - baseAddr.toNat) / 4 = 38 →
        ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.toNat - baseAddr.toNat) / 4 = 39 ∨
        ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.toNat - baseAddr.toNat) / 4 = 40 := by
      intro h38
      have hBD0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1 := by
        rcases bv1_cases (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo with
          h0 | h1
        · exact h0
        · exfalso
          have hM152 : m.pc = baseAddr + 152#32 := by simpa [h38] using hPcM
          rcases mem_branchDo_one_implies_23_or_40 hFull hM2P hBase4 hMG (hExt.2.1 m hMG) h1
            with h92 | h160
          · have := (offset_eq_iff_ct hM2P (by decide) (by decide)).mp (hM152.symm.trans h92); omega
          · have := (offset_eq_iff_ct hM2P (by decide) (by decide)).mp (hM152.symm.trans h160)
            omega
      have hCh := hFull.pipe.stageSpec.pcChain.memToNext m hMG hBD0
      have hExM := hMs.execMatch; rw [hPcM, hMInst] at hExM
      have hMNpc : m.nextPc = baseAddr + 156#32 := by
        have h1 := (exec_nextPc_range_ct hiM (by omega) hM2P hBase4 hExM).1 (by omega)
        rw [h1, h38]; exact (btfn_ctMemEqual_closed (i := 38) (by decide) hM2P).1 (by decide)
      cases hEG : g.exG with
      | none =>
        left; simp only [hEG] at hCh
        have hD156 : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = baseAddr + 156#32 :=
          hCh.trans hMNpc
        have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcJ.symm.trans hD156); omega
      | some e =>
        right; simp only [hEG] at hCh
        have hE156 : e.pc = baseAddr + 156#32 := hCh.trans hMNpc
        have hEs := hFull.pipe.stageSpec.exSpec e hEG
        obtain ⟨hiE, hPcE, hWE⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2P hBase4
          hEs.pcAligned (hExt.2.2.1 e hEG)
        have hi39 : (e.pc.toNat - baseAddr.toNat) / 4 = 39 := by
          have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcE.symm.trans hE156); omega
        have hDecBt := hFull.pipe.stageSpec.pcChain.exToDec e hEG
          (fun h => absurd (hBD0.symm.trans h.2) (by decide))
        have hD160 : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = baseAddr + 160#32 := by
          rw [hDecBt, hPcE, ← hEs.fetchedCode, hWE, hi39]
          exact (btfn_ctMemEqual_closed (i := 39) (by decide) hM2P).1 (by decide)
        have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcJ.symm.trans hD160); omega
    refine ⟨_, hiM, ?_, hIf38, ?_, ?_⟩
    · rw [← hMInst]; exact hMs.stageMatch.2.2.1
    · rw [hMs.stageMatch.2.2.2.2.2.2.2.2.2.1, ← hMInst]; rfl
    · rw [hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.1, ← hMInst]; rfl
  dsimp only
  constructor
  · intro hR1
    constructor
    · intro hExV hWe hRd
      obtain ⟨i, hi, hIEq, hIf38, hWeEq, hBypEq⟩ := hExOk hExV
      have hUnb := ctMemEqualUnbyp_all i hi _ hjLt
        (if h38 : i = 38 then Or.inr (Or.inl (hIf38 h38)) else Or.inl h38)
      simp only [noUnbypPairBoolCt, noUnbypPairBool, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hUnb
      rw [hInstJ] at hR1 hRd; rw [hIEq] at hRd hWeEq hBypEq; rw [hWeEq] at hWe; rw [hBypEq]
      rcases hUnb.1 with ((h1 | h2) | h3) | h4
      · exact absurd hR1 h1
      · exact absurd hWe h2
      · exact absurd hRd h3
      · exact h4.1
    · intro hMV hWe hRd
      obtain ⟨i, hi, hRdEq, hIf38, hWeEq, hBypEq⟩ := hMemOk hMV
      have hUnb := ctMemEqualUnbyp_all i hi _ hjLt
        (if h38 : i = 38 then Or.inr (hIf38 h38) else Or.inl h38)
      simp only [noUnbypPairBoolCt, noUnbypPairBool, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hUnb
      rw [hInstJ] at hR1 hRd; rw [hRdEq] at hRd; rw [hWeEq] at hWe; rw [hBypEq]
      rcases hUnb.1 with ((h1 | h2) | h3) | h4
      · exact absurd hR1 h1
      · exact absurd hWe h2
      · exact absurd hRd h3
      · exact h4.2
  · intro hR2
    constructor
    · intro hExV hWe hRd
      obtain ⟨i, hi, hIEq, hIf38, hWeEq, hBypEq⟩ := hExOk hExV
      have hUnb := ctMemEqualUnbyp_all i hi _ hjLt
        (if h38 : i = 38 then Or.inr (Or.inl (hIf38 h38)) else Or.inl h38)
      simp only [noUnbypPairBoolCt, noUnbypPairBool, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hUnb
      rw [hInstJ] at hR2 hRd; rw [hIEq] at hRd hWeEq hBypEq; rw [hWeEq] at hWe; rw [hBypEq]
      rcases hUnb.2 with ((h1 | h2) | h3) | h4
      · exact absurd hR2 h1
      · exact absurd hWe h2
      · exact absurd hRd h3
      · exact h4.1
    · intro hMV hWe hRd
      obtain ⟨i, hi, hRdEq, hIf38, hWeEq, hBypEq⟩ := hMemOk hMV
      have hUnb := ctMemEqualUnbyp_all i hi _ hjLt
        (if h38 : i = 38 then Or.inr (hIf38 h38) else Or.inl h38)
      simp only [noUnbypPairBoolCt, noUnbypPairBool, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hUnb
      rw [hInstJ] at hR2 hRd; rw [hRdEq] at hRd; rw [hWeEq] at hWe; rw [hBypEq]
      rcases hUnb.2 with ((h1 | h2) | h3) | h4
      · exact absurd hR2 h1
      · exact absurd hWe h2
      · exact absurd hRd h3
      · exact h4.2

private theorem ctMemEqual32_preserve_spRa
    {baseAddr ra sp0 : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g g' : PipeGhost}
    (hFull : FullCoreInv ctMemEqualPadded baseAddr s env g)
    (hExt : CtMemEqualExtraInv baseAddr sp0 ra s env g)
    (hM2P : InM2Aperture baseAddr ctMemEqualPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hRa4 : ra.toNat % 4 = 0) (hSp16 : sp0.toNat % 16 = 0)
    (hSpBound : ctMemEqual32StackBound ≤ sp0.toNat)
    (hNe' : absPc s'.1 ≠ ra)
    (hCm : qget((coreWbCommit s.1) .fire) = 1#1 →
      ∃ w, g.wbG = some w ∧ g'.archReg0 = w.applyRegs g.archReg0 ∧
        g'.archMem0 = w.applyMem g.archMem0 ∧ absPc s'.1 = w.nextPc)
    (hSt : qget((coreWbCommit s.1) .fire) = 0#1 →
      g'.archReg0 = g.archReg0 ∧ g'.archMem0 = g.archMem0 ∧ absPc s'.1 = absPc s.1) :
    ((absPc s'.1 = baseAddr ∨ absPc s'.1 = baseAddr + 160#32) →
      g'.archReg0 ⟨2, by decide⟩ = sp0 ∧ g'.archReg0 ⟨1, by decide⟩ = ra) ∧
    ((absPc s'.1 = baseAddr + 4#32 ∨ absPc s'.1 = baseAddr + 156#32) →
      g'.archReg0 ⟨2, by decide⟩ = sp0 - 96#32 ∧ g'.archReg0 ⟨1, by decide⟩ = ra) ∧
    (absPc s'.1 ≠ baseAddr → absPc s'.1 ≠ baseAddr + 4#32 →
     absPc s'.1 ≠ baseAddr + 156#32 → absPc s'.1 ≠ baseAddr + 160#32 →
      g'.archReg0 ⟨2, by decide⟩ = sp0 - 96#32 ∧ g'.archMem0.readWord32 (sp0 - 16#32) = ra) := by
  rcases bv1_cases qget((coreWbCommit s.1) .fire) with hF0 | hF1
  · obtain ⟨hR, hM, hP⟩ := hSt hF0
    rw [hR, hM, hP]; exact ⟨hExt.2.2.2.2.1, hExt.2.2.2.2.2.1, hExt.2.2.2.2.2.2⟩
  · obtain ⟨w, hWG, hR, hM, hP⟩ := hCm hF1
    have hAbs0 : absPc s.1 = w.pc := by
      rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG]
    have hWs := hFull.pipe.stageSpec.wbSpec w hWG
    obtain ⟨hiW, hPcW, hWW⟩ :=
      readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2P hBase4 hWs.pcAligned (hExt.1 w hWG)
    let iw := (w.pc.toNat - baseAddr.toNat) / 4
    have hWInst : w.inst = ctMemEqualWord iw := hWs.fetchedCode.symm.trans hWW
    have hEx := hWs.execMatch; rw [hPcW, hWInst] at hEx
    have hSp96Mod4 : (sp0 - 96#32).toNat % 4 = 0 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ sp0.toNat; exact hSpBound))]
      change (sp0.toNat - 96) % 4 = 0; omega
    have hSp16Eq : (sp0 - 96#32) + 80#32 = sp0 - 16#32 := by bv_omega
    have hRegWrEq : ∀ (regs : Fin 32 → BitVec 32) (r : Fin 32) (v : BitVec 32),
        r ≠ ⟨0, by decide⟩ → regFileWrite regs r v r = v := by
      intro regs r v hne; unfold regFileWrite
      split
      · rfl
      · rename_i hc; exact absurd ⟨rfl, fun h0 => hne (Fin.ext h0)⟩ hc
    have hRegWrNe : ∀ (regs : Fin 32 → BitVec 32) (r r' : Fin 32) (v : BitVec 32),
        r ≠ r' → regFileWrite regs r v r' = regs r' := by
      intro regs r r' v hne; unfold regFileWrite
      split
      · rename_i hc; exact absurd hc.1 hne.symm
      · rfl
    by_cases h0 : iw = 0
    · have hW0 : w.pc = baseAddr := by simpa [iw, h0] using hPcW
      obtain ⟨hSpOld, hRaOld⟩ := hExt.2.2.2.2.1 (Or.inl (hAbs0.trans hW0))
      have hEx0 : InstExecMatchesDatapath (baseAddr + BitVec.ofNat 32 (4 * iw)) 0xfa010113#32
          g.archReg0 g.archMem0 w.rd w.wbData w.nextPc (w.applyMem g.archMem0) := by
        rw [← ctMemEqualWord_0, ← h0]; exact hEx
      obtain ⟨hRd2, hWbV, _⟩ := exec_ct_word0_effect hEx0
      have hNpc4 : w.nextPc = baseAddr + 4#32 := by
        have h1 := (exec_nextPc_range_ct hiW (by omega) hM2P hBase4 hEx).1 (by omega)
        rw [h1, show (w.pc.toNat - baseAddr.toNat) / 4 = 0 from h0]
        exact (btfn_ctMemEqual_closed (i := 0) (by decide) hM2P).1 (by decide)
      have hSpNew : g'.archReg0 ⟨2, by decide⟩ = sp0 - 96#32 := by
        rw [hR]; unfold StageGhostEntry.applyRegs
        rw [hRd2, hRegWrEq _ _ _ (by decide), hWbV, hSpOld]
      have hRaNew : g'.archReg0 ⟨1, by decide⟩ = ra := by
        rw [hR]; unfold StageGhostEntry.applyRegs; rw [hRd2, hRegWrNe _ _ _ _ (by decide), hRaOld]
      rw [hP, hNpc4]
      refine ⟨fun h => by
          exfalso; rcases h with h1 | h2
          · exact offset_ne_zero_ct hM2P (a := 4) (by decide) (by decide) h1
          · exact offset_ne_ct hM2P (a := 4) (b := 160) (by decide) (by decide) (by decide) h2,
        fun _ => ⟨hSpNew, hRaNew⟩, fun _ hne4 _ _ => absurd rfl hne4⟩
    · by_cases h1 : iw = 1
      · have hW4 : w.pc = baseAddr + 4#32 := by simpa [iw, h1] using hPcW
        obtain ⟨hSpOld, hRaOld⟩ := hExt.2.2.2.2.2.1 (Or.inl (hAbs0.trans hW4))
        have hEx1 : InstExecMatchesDatapath (baseAddr + BitVec.ofNat 32 (4 * iw)) 0x04112823#32
            g.archReg0 g.archMem0 w.rd w.wbData w.nextPc (w.applyMem g.archMem0) := by
          rw [← ctMemEqualWord_1, ← h1]; exact hEx
        obtain ⟨hRd0, hMem80⟩ := exec_ct_word1_effect (by rw [hSpOld]; exact hSp96Mod4) hEx1
        have hNpc8 : w.nextPc = baseAddr + 8#32 := by
          have h1' := (exec_nextPc_range_ct hiW (by omega) hM2P hBase4 hEx).1 (by omega)
          rw [h1', show (w.pc.toNat - baseAddr.toNat) / 4 = 1 from h1]
          exact (btfn_ctMemEqual_closed (i := 1) (by decide) hM2P).1 (by decide)
        have hSpNew : g'.archReg0 ⟨2, by decide⟩ = sp0 - 96#32 := by
          rw [hR]; unfold StageGhostEntry.applyRegs; rw [hRd0, hRegWrNe _ _ _ _ (by decide), hSpOld]
        have hMemNew : g'.archMem0.readWord32 (sp0 - 16#32) = ra := by
          rw [hM, ← hSp16Eq, ← hSpOld, hMem80, hRaOld]
        rw [hP, hNpc8]
        refine ⟨fun h => by
            exfalso; rcases h with ha | hb
            · exact offset_ne_zero_ct hM2P (a := 8) (by decide) (by decide) ha
            · exact offset_ne_ct hM2P (a := 8) (b := 160) (by decide) (by decide) (by decide) hb,
          fun h => by
            exfalso; rcases h with ha | hb
            · exact offset_ne_ct hM2P (a := 8) (b := 4) (by decide) (by decide) (by decide) ha
            · exact offset_ne_ct hM2P (a := 8) (b := 156) (by decide) (by decide) (by decide) hb,
          fun _ _ _ _ => ⟨hSpNew, hMemNew⟩⟩
      · by_cases h38 : iw = 38
        · have hW152 : w.pc = baseAddr + 152#32 := by simpa [iw, h38] using hPcW
          have hAbs152 : absPc s.1 = baseAddr + 152#32 := hAbs0.trans hW152
          obtain ⟨hSpOld, hMemOld⟩ := hExt.2.2.2.2.2.2
            (hAbs152 ▸ offset_ne_zero_ct hM2P (a := 152) (by decide) (by decide))
            (hAbs152 ▸ offset_ne_ct hM2P (a := 152) (b := 4) (by decide) (by decide) (by decide))
            (hAbs152 ▸ offset_ne_ct hM2P (a := 152) (b := 156) (by decide) (by decide) (by decide))
            (hAbs152 ▸ offset_ne_ct hM2P (a := 152) (b := 160) (by decide) (by decide) (by decide))
          have hEx38 : InstExecMatchesDatapath (baseAddr + BitVec.ofNat 32 (4 * iw)) 0x05012083#32
              g.archReg0 g.archMem0 w.rd w.wbData w.nextPc (w.applyMem g.archMem0) := by
            rw [← ctMemEqualWord_38, ← h38]; exact hEx
          obtain ⟨hRd1, hWbRa, _⟩ := exec_ct_word38_effect (by rw [hSpOld]; exact hSp96Mod4) hEx38
          have hNpc156 : w.nextPc = baseAddr + 156#32 := by
            have h1' := (exec_nextPc_range_ct hiW (by omega) hM2P hBase4 hEx).1 (by omega)
            rw [h1', show (w.pc.toNat - baseAddr.toNat) / 4 = 38 from h38]
            exact (btfn_ctMemEqual_closed (i := 38) (by decide) hM2P).1 (by decide)
          have hSpNew : g'.archReg0 ⟨2, by decide⟩ = sp0 - 96#32 := by
            rw [hR]; unfold StageGhostEntry.applyRegs
            rw [hRd1, hRegWrNe _ _ _ _ (by decide), hSpOld]
          have hRaNew : g'.archReg0 ⟨1, by decide⟩ = ra := by
            rw [hR]; unfold StageGhostEntry.applyRegs
            rw [hRd1, hRegWrEq _ _ _ (by decide), hWbRa, hSpOld, hSp16Eq, hMemOld]
          rw [hP, hNpc156]
          refine ⟨fun h => by
              exfalso; rcases h with ha | hb
              · exact offset_ne_zero_ct hM2P (a := 156) (by decide) (by decide) ha
              · exact offset_ne_ct hM2P (a := 156) (b := 160)
                  (by decide) (by decide) (by decide) hb,
            fun _ => ⟨hSpNew, hRaNew⟩, fun _ _ hne156 _ => absurd rfl hne156⟩
        · by_cases h39 : iw = 39
          · have hW156 : w.pc = baseAddr + 156#32 := by simpa [iw, h39] using hPcW
            obtain ⟨hSpOld, hRaOld⟩ := hExt.2.2.2.2.2.1 (Or.inr (hAbs0.trans hW156))
            have hEx39 : InstExecMatchesDatapath (baseAddr + BitVec.ofNat 32 (4 * iw))
                0x06010113#32 g.archReg0 g.archMem0 w.rd w.wbData w.nextPc
                (w.applyMem g.archMem0) := by rw [← ctMemEqualWord_39, ← h39]; exact hEx
            obtain ⟨hRd2, hWbV, _⟩ := exec_ct_word39_effect hEx39
            have hNpc160 : w.nextPc = baseAddr + 160#32 := by
              have h1' := (exec_nextPc_range_ct hiW (by omega) hM2P hBase4 hEx).1 (by omega)
              rw [h1', show (w.pc.toNat - baseAddr.toNat) / 4 = 39 from h39]
              exact (btfn_ctMemEqual_closed (i := 39) (by decide) hM2P).1 (by decide)
            have hSpNew : g'.archReg0 ⟨2, by decide⟩ = sp0 := by
              rw [hR]; unfold StageGhostEntry.applyRegs
              rw [hRd2, hRegWrEq _ _ _ (by decide), hWbV, hSpOld]; bv_omega
            have hRaNew : g'.archReg0 ⟨1, by decide⟩ = ra := by
              rw [hR]; unfold StageGhostEntry.applyRegs
              rw [hRd2, hRegWrNe _ _ _ _ (by decide), hRaOld]
            rw [hP, hNpc160]
            refine ⟨fun _ => ⟨hSpNew, hRaNew⟩, fun h => by
                exfalso; rcases h with ha | hb
                · exact offset_ne_ct hM2P (a := 160) (b := 4)
                    (by decide) (by decide) (by decide) ha
                · exact offset_ne_ct hM2P (a := 160) (b := 156)
                    (by decide) (by decide) (by decide) hb,
              fun _ _ _ hne160 => absurd rfl hne160⟩
          · by_cases h40 : iw = 40
            · exfalso
              have hW160 : w.pc = baseAddr + 160#32 := by simpa [iw, h40] using hPcW
              obtain ⟨_, hRaOld⟩ := hExt.2.2.2.2.1 (Or.inr (hAbs0.trans hW160))
              have hEx40 : InstExecMatchesDatapath (baseAddr + BitVec.ofNat 32 (4 * iw))
                  0x00008067#32 g.archReg0 g.archMem0 w.rd w.wbData w.nextPc
                  (w.applyMem g.archMem0) := by rw [← ctMemEqualWord_40, ← h40]; exact hEx
              have hNpcRa := exec_ct_word40_nextPc (by rw [hRaOld]; exact hRa4) hEx40
              rw [hRaOld] at hNpcRa; exact hNe' (hP.trans hNpcRa)
            · have hAbsW : absPc s.1 = baseAddr + BitVec.ofNat 32 (4 * iw) := hAbs0.trans hPcW
              obtain ⟨hSpOld, hMemOld⟩ := hExt.2.2.2.2.2.2
                (hAbsW ▸ offset_ne_zero_ct hM2P (a := 4 * iw) (by omega) (by omega))
                (hAbsW ▸ offset_ne_ct hM2P (a := 4 * iw) (b := 4) (by omega) (by decide) (by omega))
                (hAbsW ▸ offset_ne_ct hM2P (a := 4 * iw) (b := 156)
                  (by omega) (by decide) (by omega))
                (hAbsW ▸ offset_ne_ct hM2P (a := 4 * iw) (b := 160)
                  (by omega) (by decide) (by omega))
              obtain ⟨hRdNe2, hMem80⟩ := exec_body_preserves_sp_and_raSlot_ct hiW h0 h1 h39
                (by rw [hSpOld]; exact hSp96Mod4) hEx
              have hSpNew : g'.archReg0 ⟨2, by decide⟩ = sp0 - 96#32 := by
                rw [hR]; unfold StageGhostEntry.applyRegs
                rw [hRegWrNe _ _ _ _ hRdNe2, hSpOld]
              have hMemNew : g'.archMem0.readWord32 (sp0 - 16#32) = ra := by
                rw [hM, ← hSp16Eq, ← hSpOld, hMem80, hSpOld, hSp16Eq, hMemOld]
              have hNpcNe : w.nextPc ≠ baseAddr ∧ w.nextPc ≠ baseAddr + 4#32 ∧
                  w.nextPc ≠ baseAddr + 156#32 ∧ w.nextPc ≠ baseAddr + 160#32 := by
                have hNp := exec_nextPc_range_ct hiW h40 hM2P hBase4 hEx
                have hBt := btfn_ctMemEqual_closed hiW hM2P
                by_cases h23 : iw = 23
                · rcases hNp.2.1 h23 with h96 | h164
                  · rw [h96]; refine ⟨offset_ne_zero_ct hM2P (a := 96) (by decide) (by decide),
                      offset_ne_ct hM2P (a := 96) (b := 4) (by decide) (by decide) (by decide),
                      offset_ne_ct hM2P (a := 96) (b := 156) (by decide) (by decide) (by decide),
                      offset_ne_ct hM2P (a := 96) (b := 160) (by decide) (by decide) (by decide)⟩
                  · rw [h164]; refine ⟨offset_ne_zero_ct hM2P (a := 164) (by decide) (by decide),
                      offset_ne_ct hM2P (a := 164) (b := 4) (by decide) (by decide) (by decide),
                      offset_ne_ct hM2P (a := 164) (b := 156) (by decide) (by decide) (by decide),
                      offset_ne_ct hM2P (a := 164) (b := 160) (by decide) (by decide) (by decide)⟩
                · rw [hNp.1 h23]
                  by_cases h101 : iw = 101
                  · rw [hBt.2.1 h101]
                    refine ⟨offset_ne_zero_ct hM2P (a := 72) (by decide) (by decide),
                      offset_ne_ct hM2P (a := 72) (b := 4) (by decide) (by decide) (by decide),
                      offset_ne_ct hM2P (a := 72) (b := 156) (by decide) (by decide) (by decide),
                      offset_ne_ct hM2P (a := 72) (b := 160) (by decide) (by decide) (by decide)⟩
                  · rw [hBt.1 (by omega)]
                    refine ⟨offset_ne_zero_ct hM2P (a := 4 * (iw + 1)) (by omega) (by omega),
                      offset_ne_ct hM2P (a := 4 * (iw + 1)) (b := 4)
                        (by omega) (by decide) (by omega),
                      offset_ne_ct hM2P (a := 4 * (iw + 1)) (b := 156)
                        (by omega) (by decide) (by omega),
                      offset_ne_ct hM2P (a := 4 * (iw + 1)) (b := 160)
                        (by omega) (by decide) (by omega)⟩
              rw [hP]
              exact ⟨fun h => h.elim (fun ha => absurd ha hNpcNe.1)
                  (fun hb => absurd hb hNpcNe.2.2.2),
                fun h => h.elim (fun ha => absurd ha hNpcNe.2.1)
                  (fun hb => absurd hb hNpcNe.2.2.1),
                fun _ _ _ _ => ⟨hSpNew, hMemNew⟩⟩

public section

/-- **CT-3 Guard Policy for `ctMemEqual32Bytes` (`<= std3`):**
Discharges ALL 5 `CoreStepGuard` fields (`decInImg`, `decAccessOk`, `decUnusedReg`, `fullWord`,
`btfnAligned`) and `execEbreak = 0#1` unconditionally across every cycle of `ctMemEqual32Bytes`
under M2 code aperture `[baseAddr, baseAddr + 424)` and M2 stack + 32B caller-headroom aperture
`[sp0 - 96, sp0 + 32)`. Ready for direct composition with
`bao1x{Core,VexCore,Quartz,Silicon}_joint_sound` and `Bao1xCtRefinesKraken`. -/
def ctMemEqual32GuardPolicy (baseAddr ra sp0 : BitVec 32)
    (ks0 : MachineState 32) (P : MachineState 32 → Prop)
    (hM2Pad : InM2Aperture baseAddr 424) (hBase4 : baseAddr.toNat % 4 = 0)
    (hRa4 : ra.toNat % 4 = 0) (hRaOut : RaOutside32 baseAddr ctMemEqual32Bytes.size ra)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : ctMemEqual32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128)
    (hSp0 : ks0.data.regs.get .sp = sp0) (hRa0 : ks0.data.regs.get .ra = ra) :
    Bao1xProgGuardPolicy ctMemEqual32Bytes baseAddr baseAddr ra ks0 P where
  ExtraInv := CtMemEqualExtraInv baseAddr sp0 ra
  init_extra s env g _ _ _ hW0 hM0 hE0 hAbs0 hRel0 := by
    have hM2P : InM2Aperture baseAddr ctMemEqualPadded.size := by rwa [ctMemEqualPadded_size]
    refine ⟨fun _ h => by simp [hW0] at h, fun _ h => by simp [hM0] at h,
      fun _ h => by simp [hE0] at h, fun _ h => by simp [hW0] at h,
      fun _ => ⟨(hRel0.regsEq .sp).symm.trans hSp0, (hRel0.regsEq .ra).symm.trans hRa0⟩,
      fun h => by
        exfalso; rcases h with h4 | h156
        · exact offset_ne_zero_ct hM2P (a := 4) (by decide) (by decide) (h4.symm.trans hAbs0)
        · exact offset_ne_zero_ct hM2P (a := 156) (by decide) (by decide) (h156.symm.trans hAbs0),
      fun h0 _ _ _ => absurd hAbs0 h0⟩
  guard_of_inv s env g ks hFull hLock hSpec hExt hRel hDom hev hNe := by
    change FullCoreInv ctMemEqualPadded baseAddr s env g at hFull
    have hM2P : InM2Aperture baseAddr ctMemEqualPadded.size := by rwa [ctMemEqualPadded_size]
    have hM2Img : InM2Aperture baseAddr ctMemEqual32Bytes.size :=
      ⟨hM2Pad.1, by have := hM2Pad.2; rw [ctMemEqual32Bytes_size]; omega⟩
    have hDecIn408 : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
        AddrInRange baseAddr 408 (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc :=
      decodePc_in408_of_stageIn408 hFull hSpec ⟨hExt.1, hExt.2.1, hExt.2.2.1, hExt.2.2.2.1⟩
        hM2P hBase4 hRel hev hNe
    have hDecWord : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
        qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
        let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
        let inst := qget((icDecode (cpuICache s.1)) .fetchData)
        pc.extractLsb' 0 2 = 0#2 ∧ env.codeMem.readWord32 pc = inst ∧
        IsBareMModeRv32imInst inst ∧ (btfnPredNextPc pc inst).extractLsb' 0 2 = 0#2 := by
      intro hS2 hHv
      have hInPad : AddrInRange baseAddr ctMemEqualPadded.size
          (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc := by
        rw [ctMemEqualPadded_size]; exact addrInRange_weaken_ct (hDecIn408 hS2) (by decide)
      have hW := decodeWord_eq_codeMem_of_fetchLockstep hFull hLock hM2P hBase4
        (by rw [ctMemEqualPadded_size]) hS2 hHv hInPad
      have hB := imgAllBareMModeBool_word_ok hFull.pipe.codeMemHasImg hM2P hBase4
        ctMemEqual32_padded_bareMMode hW.1 hInPad
      rw [hW.2] at hB
      exact ⟨hW.1, hW.2, hB.1, hB.2⟩
    have hSp20M2 : InM2Addr (sp0 + 20#32) := by
      have h116 : (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) + BitVec.ofNat 32 116 =
          sp0 + 20#32 := by
        change (sp0 - 96#32) + 116#32 = sp0 + 20#32; bv_omega
      rw [← h116]; exact hStackM2.offset_inM2 (by decide)
    exact
      { decInImg := fun h1 h2 => ⟨(hDecWord h1 h2).1, (hDecWord h1 h2).2.1, (hDecWord h1 h2).2.2.1⟩
        decAccessOk := by
          intro hS2 hHv
          have hW := hDecWord hS2 hHv
          have hAl := hFull.pipe.bareMMode.decodePcAligned
          obtain ⟨hjLt, hPcJ, hWJ⟩ :=
            readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2P hBase4 hAl (hDecIn408 hS2)
          have hInstJ : qget((icDecode (cpuICache s.1)) .fetchData) =
              ctMemEqualWord (((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.toNat -
                baseAddr.toNat) / 4) := hW.2.1.symm.trans hWJ
          by_cases hMB : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 ∧
              (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1
          · obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hMB.1)
            have hM2340 :=
              mem_branchDo_one_implies_23_or_40 hFull hM2P hBase4 hMG (hExt.2.1 m hMG) hMB.2
            have hSpEqs :=
              ctMemEqual_archReg3_sp_of_mem_branchDo1 hFull hSpec hExt hM2P hBase4 hMG hMB.2
            have hSpSt := hSpec m hMG hMB.2
            have hMs := hFull.pipe.stageSpec.memSpec m hMG
            obtain ⟨hiM, hPcM, hWM⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2P
              hBase4 hMs.pcAligned (hExt.2.1 m hMG)
            rcases hM2340 with h92 | h160
            · have hSp96 := hSpEqs.1 h92
              have hSp96Mod4 : (g.archReg3 ⟨2, by decide⟩).toNat % 4 = 0 := by
                rw [hSp96, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                  change 96 ≤ sp0.toNat; exact hSpBound))]
                change (sp0.toNat - 96) % 4 = 0; omega
              have hi23 : (m.pc.toNat - baseAddr.toNat) / 4 = 23 := by
                have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcM.symm.trans h92)
                omega
              have hSpDec := hSpSt.2 hS2
              cases hEG : g.exG with
              | none =>
                simp only [hEG] at hSpDec
                have hD96 : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc =
                    baseAddr + 96#32 := by
                  rw [hSpDec, hPcM, ← hMs.fetchedCode, hWM, hi23]
                  exact (btfn_ctMemEqual_closed (i := 23) (by decide) hM2P).1 (by decide)
                have hj24 : ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.toNat -
                    baseAddr.toNat) / 4 = 24 := by
                  have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcJ.symm.trans hD96)
                  omega
                dsimp only; rw [hInstJ, hj24, ctMemEqualWord_24]
                exact decAccessOk_spec_lw_ct 0x01812283#32 24#32 (Or.inl ⟨rfl, rfl⟩) hSp96Mod4
                  (by rw [hSp96]; exact hStackM2.offset_inM2 (by decide))
              | some e =>
                simp only [hEG] at hSpDec
                have hE96 : e.pc = baseAddr + 96#32 := by
                  rw [hSpSt.1 e hEG, hPcM, ← hMs.fetchedCode, hWM, hi23]
                  exact (btfn_ctMemEqual_closed (i := 23) (by decide) hM2P).1 (by decide)
                have hEs := hFull.pipe.stageSpec.exSpec e hEG
                obtain ⟨hiE, hPcE, hWE⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2P
                  hBase4 hEs.pcAligned (hExt.2.2.1 e hEG)
                have hi24 : (e.pc.toNat - baseAddr.toNat) / 4 = 24 := by
                  have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcE.symm.trans hE96)
                  omega
                have hD100 : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc =
                    baseAddr + 100#32 := by
                  rw [hSpDec, hPcE, ← hEs.fetchedCode, hWE, hi24]
                  exact (btfn_ctMemEqual_closed (i := 24) (by decide) hM2P).1 (by decide)
                have hj25 : ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.toNat -
                    baseAddr.toNat) / 4 = 25 := by
                  have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcJ.symm.trans hD100)
                  omega
                dsimp only; rw [hInstJ, hj25, ctMemEqualWord_25]
                exact decAccessOk_spec_addi_ct _ _ _ (Or.inl rfl)
            · have hSpCur := hSpEqs.2 h160
              have hSpMod4 : (g.archReg3 ⟨2, by decide⟩).toNat % 4 = 0 := by rw [hSpCur]; omega
              have hi40 : (m.pc.toNat - baseAddr.toNat) / 4 = 40 := by
                have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcM.symm.trans h160)
                omega
              have hSpDec := hSpSt.2 hS2
              cases hEG : g.exG with
              | none =>
                simp only [hEG] at hSpDec
                have hD164 : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc =
                    baseAddr + 164#32 := by
                  rw [hSpDec, hPcM, ← hMs.fetchedCode, hWM, hi40]
                  exact (btfn_ctMemEqual_closed (i := 40) (by decide) hM2P).1 (by decide)
                have hj41 : ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.toNat -
                    baseAddr.toNat) / 4 = 41 := by
                  have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcJ.symm.trans hD164)
                  omega
                dsimp only; rw [hInstJ, hj41, ctMemEqualWord_41]
                exact decAccessOk_spec_lw_ct 0x01412283#32 20#32 (Or.inr ⟨rfl, rfl⟩) hSpMod4
                  (by rw [hSpCur]; exact hSp20M2)
              | some e =>
                simp only [hEG] at hSpDec
                have hE164 : e.pc = baseAddr + 164#32 := by
                  rw [hSpSt.1 e hEG, hPcM, ← hMs.fetchedCode, hWM, hi40]
                  exact (btfn_ctMemEqual_closed (i := 40) (by decide) hM2P).1 (by decide)
                have hEs := hFull.pipe.stageSpec.exSpec e hEG
                obtain ⟨hiE, hPcE, hWE⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2P
                  hBase4 hEs.pcAligned (hExt.2.2.1 e hEG)
                have hi41 : (e.pc.toNat - baseAddr.toNat) / 4 = 41 := by
                  have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcE.symm.trans hE164)
                  omega
                have hD168 : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc =
                    baseAddr + 168#32 := by
                  rw [hSpDec, hPcE, ← hEs.fetchedCode, hWE, hi41]
                  exact (btfn_ctMemEqual_closed (i := 41) (by decide) hM2P).1 (by decide)
                have hj42 : ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.toNat -
                    baseAddr.toNat) / 4 = 42 := by
                  have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcJ.symm.trans hD168)
                  omega
                dsimp only; rw [hInstJ, hj42, ctMemEqualWord_42]
                exact decAccessOk_spec_addi_ct _ _ _ (Or.inr rfl)
          · have hNonSpec : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
                (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1 :=
              fun hV => by
              rcases bv1_cases (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo with
                h0 | h1
              · exact h0
              · exact absurd ⟨hV, h1⟩ hMB
            by_cases hEx2340 : ∃ e, g.exG = some e ∧
                (e.pc = baseAddr + 92#32 ∨ e.pc = baseAddr + 160#32)
            · rcases hEx2340 with ⟨e, hEG, hE2340⟩
              have hSpEqs :=
                ctMemEqual_archReg3_sp_of_ex_23_or_40 hFull hExt hM2P hBase4 hEG hNonSpec
              have hDecBt := hFull.pipe.stageSpec.pcChain.exToDec e hEG hMB
              have hEs := hFull.pipe.stageSpec.exSpec e hEG
              obtain ⟨hiE, hPcE, hWE⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2P
                hBase4 hEs.pcAligned (hExt.2.2.1 e hEG)
              rcases hE2340 with h92 | h160
              · have hSp96 := hSpEqs.1 h92
                have hSp96Mod4 : (g.archReg3 ⟨2, by decide⟩).toNat % 4 = 0 := by
                  rw [hSp96, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                    change 96 ≤ sp0.toNat; exact hSpBound))]
                  change (sp0.toNat - 96) % 4 = 0; omega
                have hi23 : (e.pc.toNat - baseAddr.toNat) / 4 = 23 := by
                  have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcE.symm.trans h92)
                  omega
                have hD96 : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc =
                    baseAddr + 96#32 := by
                  rw [hDecBt, hPcE, ← hEs.fetchedCode, hWE, hi23]
                  exact (btfn_ctMemEqual_closed (i := 23) (by decide) hM2P).1 (by decide)
                have hj24 : ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.toNat -
                    baseAddr.toNat) / 4 = 24 := by
                  have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcJ.symm.trans hD96)
                  omega
                dsimp only; rw [hInstJ, hj24, ctMemEqualWord_24]
                exact decAccessOk_spec_lw_ct 0x01812283#32 24#32 (Or.inl ⟨rfl, rfl⟩) hSp96Mod4
                  (by rw [hSp96]; exact hStackM2.offset_inM2 (by decide))
              · have hSpCur := hSpEqs.2 h160
                have hSpMod4 : (g.archReg3 ⟨2, by decide⟩).toNat % 4 = 0 := by rw [hSpCur]; omega
                have hi40 : (e.pc.toNat - baseAddr.toNat) / 4 = 40 := by
                  have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcE.symm.trans h160)
                  omega
                have hD164 : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc =
                    baseAddr + 164#32 := by
                  rw [hDecBt, hPcE, ← hEs.fetchedCode, hWE, hi40]
                  exact (btfn_ctMemEqual_closed (i := 40) (by decide) hM2P).1 (by decide)
                have hj41 : ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.toNat -
                    baseAddr.toNat) / 4 = 41 := by
                  have := (offset_eq_iff_ct hM2P (by omega) (by decide)).mp (hPcJ.symm.trans hD164)
                  omega
                dsimp only; rw [hInstJ, hj41, ctMemEqualWord_41]
                exact decAccessOk_spec_lw_ct 0x01412283#32 20#32 (Or.inr ⟨rfl, rfl⟩) hSpMod4
                  (by rw [hSpCur]; exact hSp20M2)
            · exact decAccessOk_of_nonSpec_lookahead hFull hM2Img hRaOut hRel hDom hev hNonSpec
                (by simpa [ctMemEqual32Bytes_size] using hExt.1)
                (by simpa [ctMemEqual32Bytes_size] using hExt.2.1)
                (fun e hEG => by
                  refine ⟨by simpa [ctMemEqual32Bytes_size] using hExt.2.2.1 e hEG, ?_⟩
                  have hEs := hFull.pipe.stageSpec.exSpec e hEG
                  have hNonSpecB :
                      ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid == 1#1 &&
                       (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo == 1#1) =
                        false := by
                    rcases bv1_cases (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid
                      with hv0 | hv1
                    · simp [hv0]
                    · simp [hv1, hNonSpec hv1]
                  have hNS := hEs.nonSpecMatch hNonSpecB
                  obtain ⟨hiE, hPcE, hWE⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2P
                    hBase4 hEs.pcAligned (hExt.2.2.1 e hEG)
                  have hDecEq := hFull.pipe.stageSpec.pcChain.exToDec e hEG hMB
                  have hNot23 : (e.pc.toNat - baseAddr.toNat) / 4 ≠ 23 := fun h23 =>
                    hEx2340 ⟨e, hEG, Or.inl (by simpa [h23] using hPcE)⟩
                  have hNot40 : (e.pc.toNat - baseAddr.toNat) / 4 ≠ 40 := fun h40 =>
                    hEx2340 ⟨e, hEG, Or.inr (by simpa [h40] using hPcE)⟩
                  have hEx := hNS.2.2.2.2; rw [hPcE, ← hEs.fetchedCode, hWE] at hEx
                  have hNp := (exec_nextPc_range_ct hiE hNot40 hM2P hBase4 hEx).1 hNot23
                  rw [hDecEq, hPcE, ← hEs.fetchedCode, hWE]; exact hNp)
                (by simpa [ctMemEqual32Bytes_size] using hDecIn408 hS2) hW.2.1 hW.2.2.1
        decUnusedReg := ctMemEqual32_decUnusedReg hFull hSpec hExt hM2P hBase4 hDecIn408
          (fun h1 h2 => (hDecWord h1 h2).2.1)
        fullWord := fullWord_of_fullCoreInv_static hFull hM2P hBase4 ctMemEqual32_padded_fullWord
          (fun w hWG _ => by
            rw [ctMemEqualPadded_size]; exact addrInRange_weaken_ct (hExt.1 w hWG) (by decide))
        btfnAligned := fun h1 h2 => (hDecWord h1 h2).2.2.2 }
  preserve_extra s s' env env' inp g g' ks hFull hFull' hLock _ hSpec _ hExt hRel _ hev
      hStep hNoRst hDbgIdle hGuard hNe hNe' hCm hSt := by
    change FullCoreInv ctMemEqualPadded baseAddr s env g at hFull
    change FullCoreInv ctMemEqualPadded baseAddr s' env' g' at hFull'
    have hM2P : InM2Aperture baseAddr ctMemEqualPadded.size := by rwa [ctMemEqualPadded_size]
    have hSpRa' :=
      ctMemEqual32_preserve_spRa hFull hExt hM2P hBase4 hRa4 hSp16 hSpBound hNe' hCm hSt
    obtain ⟨hWbIn408', hMemIn408', hExIn408', hWb160Inv'⟩ :=
      stageIn408_preserve hM2P hBase4 hFull hFull' hLock hSpec
        ⟨hExt.1, hExt.2.1, hExt.2.2.1, hExt.2.2.2.1⟩ hRel hev hStep hNoRst hDbgIdle hGuard hNe
    exact ⟨hWbIn408', hMemIn408', hExIn408', hWb160Inv', hSpRa'.1, hSpRa'.2.1, hSpRa'.2.2⟩

end

end GuardPolicy

/-! ## 2. Private Kraken `ctMemEqual32` Compilation & Postcondition Bridge -/

section PrivateCtMemEqualHelpers

open Kraken.RISCV
open Std Std.ExtHashMap

private abbrev ctMemEqual32KrakenPost (xPtr yPtr : BitVec 32) (xs ys : List (BitVec 32))
    (kregs0 : RegFile 32) (st : MachineState 32) : Prop :=
  let xBs := LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs
  let yBs := LeanQbe.T.bytesOf (t := LeanQbe.T.i32) ys
  let m64 : _root_.Mem 64 := (xBs.At (xPtr.zeroExtend 64)).union (yBs.At (yPtr.zeroExtend 64))
  ∃ (rets : LeanQbe.T.Tup LeanQbe.T.Val [LeanQbe.T.i32]) (m32' : _root_.Mem 32)
    (m64' : _root_.Mem 64),
    LeanQbe.T.Rv32.MemEmb m32' m64' ∧
    (rets.1 = (if xs == ys then 1#32 else 0#32) ∧ m64' = m64) ∧
    LeanQbe.T.Rv32.Rv32RetsIn st.data.regs rets ∧
    LeanQbe.T.Rv32.Rv32Restored kregs0 st.data.regs ∧
    (st.data.dmem =⋆ Eq m32' ⋆
      Stack.Reserve ctMemEqual32StackBound (kregs0.get .sp) ⋆ Std.ExtHashMap.emp)

private theorem ctMemEqual32_kraken_setup
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (xs ys : List (BitVec 32))
    (regs0 : Fin 32 → BitVec 32) (mem0 : PhysMem)
    (hCodeM2 : InM2Aperture baseAddr (ctMemEqual32Bytes.size + 16))
    (hBase4 : baseAddr.toNat % 4 = 0) (hRa4 : ra.toNat % 4 = 0)
    (hRaOut : RaOutside32 baseAddr ctMemEqual32Bytes.size ra)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : ctMemEqual32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128)
    (hLen : xs.length = ys.length)
    (hXM2 : InM2Aperture xPtr (4 * xs.length))
    (hYM2 : InM2Aperture yPtr (4 * ys.length))
    (hXDisj : xPtr.toNat + 4 * xs.length ≤ sp0.toNat - ctMemEqual32StackBound ∨
              sp0.toNat ≤ xPtr.toNat)
    (hYDisj : yPtr.toNat + 4 * ys.length ≤ sp0.toNat - ctMemEqual32StackBound ∨
              sp0.toNat ≤ yPtr.toNat)
    (hXMem0 : PhysMemHasWords32 mem0 xPtr xs)
    (hYMem0 : PhysMemHasWords32 mem0 yPtr ys)
    (hX0 : regs0 ⟨0, by decide⟩ = 0#32)
    (hRa : regs0 ⟨1, by decide⟩ = ra) (hSp : regs0 ⟨2, by decide⟩ = sp0)
    (hA0 : regs0 ⟨10, by decide⟩ = xPtr)
    (hA1 : regs0 ⟨11, by decide⟩ = yPtr)
    (hA2 : regs0 ⟨12, by decide⟩ = BitVec.ofNat 32 xs.length) :
    ∃ ks0 : MachineState 32,
      regsAgree32 regs0 ks0.data.regs ∧
      memAgrees32 mem0 ks0.data.dmem ∧
      ks0.pc = Int64.ofBitVec (baseAddr.zeroExtend 64) ∧
      ks0.data.regs.get .sp = sp0 ∧
      ks0.data.regs.get .ra = ra ∧
      KrakenDmemInM2 ks0 ∧
      Eventually (byteStep1 .rv32im ctMemEqual32Bytes baseAddr)
        (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
          ctMemEqual32KrakenPost xPtr yPtr xs ys (regFileOfBao1x regs0) st) ks0 := by
  let xBs : List UInt8 := LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs
  let yBs : List UInt8 := LeanQbe.T.bytesOf (t := LeanQbe.T.i32) ys
  let xMem32 : _root_.Mem 32 := xBs.At xPtr
  let yMem32 : _root_.Mem 32 := yBs.At yPtr
  let m32 : _root_.Mem 32 := xMem32.union yMem32
  let xMem64 : _root_.Mem 64 := xBs.At (xPtr.zeroExtend 64)
  let yMem64 : _root_.Mem 64 := yBs.At (yPtr.zeroExtend 64)
  let m64 : _root_.Mem 64 := xMem64.union yMem64
  let stackBase : BitVec 32 := sp0 - BitVec.ofNat 32 ctMemEqual32StackBound
  let stackBs : List UInt8 := physMemReadBytes mem0 stackBase ctMemEqual32StackBound
  let stackMem : _root_.Mem 32 := stackBs.At stackBase
  let kdmem : _root_.Mem 32 := m32.union stackMem
  let kdata : MachineData 32 := { regs := regFileOfBao1x regs0, dmem := kdmem }
  let ks0 : MachineState 32 := ⟨kdata, Int64.ofBitVec (baseAddr.zeroExtend 64)⟩
  have hXBsLen : xBs.length = 4 * xs.length := by
    have hb : LeanQbe.T.i32.bytes = 4 := rfl
    simpa [xBs, hb] using LeanQbe.T.bytesOf_length (t := LeanQbe.T.i32) xs
  have hYBsLen : yBs.length = 4 * ys.length := by
    have hb : LeanQbe.T.i32.bytes = 4 := rfl
    simpa [yBs, hb] using LeanQbe.T.bytesOf_length (t := LeanQbe.T.i32) ys
  have hStackLen : stackBs.length = ctMemEqual32StackBound :=
    physMemReadBytes_length mem0 stackBase ctMemEqual32StackBound
  have hStackBaseNat : stackBase.toNat = sp0.toNat - ctMemEqual32StackBound := by
    have hle : BitVec.ofNat 32 ctMemEqual32StackBound ≤ sp0 := by
      rw [BitVec.le_def, BitVec.toNat_ofNat]; exact hSpBound
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat]; rfl
  have hXNw := hXM2.no_wrap
  have hYNw := hYM2.no_wrap
  have hStackNw := hStackM2.no_wrap
  have hDisjX : xMem32.inter stackMem = ∅ :=
    disjoint_At_of_ranges (by rw [hXBsLen]; omega) (by rw [hStackLen]; omega)
      (by rw [hXBsLen, hStackLen, hStackBaseNat]
          exact hXDisj.elim Or.inl (fun h => Or.inr (by omega)))
  have hDisjY : yMem32.inter stackMem = ∅ :=
    disjoint_At_of_ranges (by rw [hYBsLen]; omega) (by rw [hStackLen]; omega)
      (by rw [hYBsLen, hStackLen, hStackBaseNat]
          exact hYDisj.elim Or.inl (fun h => Or.inr (by omega)))
  have hDisj : m32.inter stackMem = ∅ := union_inter_empty hDisjX hDisjY
  have hxMem0 : ∀ (a : BitVec 32) (b : UInt8), xMem32[a]? = some b → mem0 a = b.toBitVec :=
    (physMemHasWords32_iff_bytesOf mem0 xs xPtr (by omega)).mp hXMem0
  have hyMem0 : ∀ (a : BitVec 32) (b : UInt8), yMem32[a]? = some b → mem0 a = b.toBitVec :=
    (physMemHasWords32_iff_bytesOf mem0 ys yPtr (by omega)).mp hYMem0
  have hMem0 : memAgrees32 mem0 kdmem := by
    intro a b hab
    rw [ExtHashMap.get?_eq_getElem?] at hab
    change (m32.union stackMem)[a]? = some b at hab
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hab
    cases h2 : stackMem[a]? with
    | some b2 =>
      rw [h2, Option.some_or, Option.some.injEq] at hab; subst hab
      exact physMemReadBytes_At_eq mem0 stackBase ctMemEqual32StackBound (by decide) a b2 h2
    | none =>
      rw [h2, Option.none_or] at hab
      change (xMem32.union yMem32)[a]? = some b at hab
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hab
      cases hy : yMem32[a]? with
      | some by_ =>
        rw [hy, Option.some_or, Option.some.injEq] at hab; subst hab; exact hyMem0 a by_ hy
      | none => rw [hy, Option.none_or] at hab; exact hxMem0 a b hab
  have hDom0 : KrakenDmemInM2 ks0 := by
    intro a ha
    rw [ExtHashMap.get?_eq_getElem?] at ha
    change (m32.union stackMem)[a]? ≠ none at ha
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at ha
    cases h2 : stackMem[a]? with
    | some _ =>
      have hm2 : a ∈ stackMem := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [h2])
      rw [mem_At_iff] at hm2; rcases hm2 with ⟨i, hi, rfl⟩
      rw [hStackLen] at hi
      exact hStackM2.offset_inM2 (by change i < 96 at hi; omega)
    | none =>
      rw [h2, Option.none_or] at ha
      change (xMem32.union yMem32)[a]? ≠ none at ha
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at ha
      cases hy : yMem32[a]? with
      | some _ =>
        have hmY : a ∈ yMem32 := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hy])
        rw [mem_At_iff] at hmY; rcases hmY with ⟨i, hi, rfl⟩
        rw [hYBsLen] at hi; exact hYM2.offset_inM2 hi
      | none =>
        rw [hy, Option.none_or] at ha
        have hmX : a ∈ xMem32 :=
          ExtHashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_ne_none.mpr ha)
        rw [mem_At_iff] at hmX; rcases hmX with ⟨i, hi, rfl⟩
        rw [hXBsLen] at hi; exact hXM2.offset_inM2 hi
  have hembX : LeanQbe.T.Rv32.MemEmb xMem32 xMem64 :=
    memEmb_At xPtr xBs (by rw [hXBsLen]; omega)
  have hembY : LeanQbe.T.Rv32.MemEmb yMem32 yMem64 :=
    memEmb_At yPtr yBs (by rw [hYBsLen]; omega)
  have hemb0 : LeanQbe.T.Rv32.MemEmb m32 m64 := memEmb_union hembX hembY
  have hAgree64 : ∀ (k : BitVec 64) (v1 v2 : UInt8),
      xMem64[k]? = some v1 → yMem64[k]? = some v2 → v1 = v2 := by
    intro k v1 v2 h1 h2
    by_cases hk : k.toNat < 2 ^ 32
    · have e1 := LeanQbe.T.Rv32.memEmb_get?_lt hembX hk
      have e2 := LeanQbe.T.Rv32.memEmb_get?_lt hembY hk
      rw [h1] at e1; rw [h2] at e2
      have hb1 := hxMem0 (k.setWidth 32) v1 e1.symm
      have hb2 := hyMem0 (k.setWidth 32) v2 e2.symm
      exact UInt8.toBitVec_inj.mp (hb1.symm.trans hb2)
    · have e1 := hembX k; simp only [hk, ↓reduceIte] at e1; rw [e1] at h1; cases h1
  have hxSep : ∃ Rx, m64 =⋆ LeanQbe.T.array (t := LeanQbe.T.i32) (xPtr.zeroExtend 64) xs ⋆ Rx := by
    obtain ⟨Rx, hRx⟩ := union_sep_left_of_agree hAgree64
    obtain ⟨m1, m2, hmEq, hDisjM, hm1, hm2⟩ := LeanQbe.T.sep_iff.mp hRx
    subst hm1
    exact ⟨Rx, LeanQbe.T.sep_iff.mpr ⟨xMem64, m2, hmEq, hDisjM,
      LeanQbe.T.array_bytes (t := LeanQbe.T.i32) (xPtr.zeroExtend 64) xs (by
        show 4 * xs.length ≤ 2 ^ 64; omega), hm2⟩⟩
  have hySep : ∃ Ry, m64 =⋆ LeanQbe.T.array (t := LeanQbe.T.i32) (yPtr.zeroExtend 64) ys ⋆ Ry := by
    obtain ⟨Ry, hRy⟩ := union_sep_right_of_agree hAgree64
    obtain ⟨m1, m2, hmEq, hDisjM, hm1, hm2⟩ := LeanQbe.T.sep_iff.mp hRy
    subst hm1
    exact ⟨Ry, LeanQbe.T.sep_iff.mpr ⟨yMem64, m2, hmEq, hDisjM,
      LeanQbe.T.array_bytes (t := LeanQbe.T.i32) (yPtr.zeroExtend 64) ys (by
        show 4 * ys.length ≤ 2 ^ 64; omega), hm2⟩⟩
  have hkmem : kdata.dmem =⋆ Eq m32 ⋆
      Stack.Reserve ctMemEqual32StackBound (kdata.regs.get .sp) ⋆ Std.ExtHashMap.emp := by
    have hspK : kdata.regs.get .sp = sp0 := hSp
    rw [hspK, Std.ExtHashMap.sep_emp]
    exact LeanQbe.T.sep_iff.mpr ⟨m32, stackMem, rfl, hDisj, rfl, ⟨stackBs, hStackLen, rfl⟩⟩
  have hboundEq :
      ctMemEqual32StackBound =
        LeanQbe.T.Rv32.fnStackBound ctMemEqual32Mod
          ⟨ctMemEqual32Fn.name, ctMemEqual32Fn.as, ctMemEqual32Fn.rs, ctMemEqual32Flat⟩ :=
    LeanQbe.T.Rv32.fnStackBound_eq_of_lookup ctMemEqual32_checkMod List.mem_cons_self
      (by rw [ctMemEqual32_stackBound_eq]; rfl)
  let Q : LeanQbe.T.Post [LeanQbe.T.i32] :=
    fun (res, ()) m' => res = (if xs == ys then 1#32 else 0#32) ∧ m' = m64
  have hbaseFit : baseAddr.toNat + ctMemEqual32Bytes.size < 2 ^ 32 := by
    have hnw := hCodeM2.no_wrap; omega
  have hxBound64 : (xPtr.zeroExtend 64).toNat + 4 * xs.length < 2 ^ 32 := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := xPtr.isLt; omega : xPtr.toNat < 2 ^ 64)]; exact hXNw
  have hyBound64 : (yPtr.zeroExtend 64).toNat + 4 * ys.length < 2 ^ 32 := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := yPtr.isLt; omega : yPtr.toNat < 2 ^ 64)]; exact hYNw
  let Γ₀ : LeanQbe.T.Env := fun _ _ _ _ _ _ _ => False
  have hev :=
    LeanQbe.T.Rv32.compileRv32_byteSem_sound_single_phoas_of_check
      (Γ := Γ₀) (fn := ctMemEqual32Fn) (tf := ctMemEqual32Flat)
      (prog := ctMemEqual32Prog) (img := ctMemEqual32Bytes) (entries := ctMemEqual32Entries)
      (entryOff := ctMemEqual32EntryOff) (bound := ctMemEqual32StackBound)
      (baseAddr := baseAddr) (ra := ra)
      (args := (xPtr.zeroExtend 64, yPtr.zeroExtend 64, BitVec.ofNat 32 xs.length, ()))
      (m32 := m32) (m64 := m64) (Q := Q) (s := kdata) (R := Std.ExtHashMap.emp)
      ctMemEqual32Fn_wf ctMemEqual32_toTFlat ctMemEqual32_checkMod rfl
      ctMemEqual32_compile_ok ctMemEqual32_checkImage ctMemEqual32_entryOff hboundEq
      hBase4 hbaseFit hRa4 hRaOut hemb0
      (ctMemEqual32_wp Γ₀ (xPtr.zeroExtend 64) (yPtr.zeroExtend 64) xs ys m64
        hLen hxBound64 hyBound64 hxSep hySep)
      ⟨congrArg (fun x : BitVec 32 => x.zeroExtend 64) hA0.symm,
       congrArg (fun x : BitVec 32 => x.zeroExtend 64) hA1.symm, hA2, trivial⟩ hRa
      (by change (regs0 ⟨2, by decide⟩).toNat % 16 = 0; rw [hSp]; exact hSp16)
      (by change ctMemEqual32StackBound ≤ (regs0 ⟨2, by decide⟩).toNat; rw [hSp]; exact hSpBound)
      hkmem
  have hEntry0 : baseAddr + BitVec.ofNat 32 ctMemEqual32EntryOff = baseAddr := by
    change baseAddr + 0#32 = baseAddr; simp
  rw [hEntry0] at hev
  exact ⟨ks0, regsAgree32_of_regFileOfBao1x hX0, hMem0, rfl, hSp, hRa, hDom0, hev⟩

private theorem ctMemEqual32_extract_post
    {xPtr yPtr sp0 : BitVec 32} {xs ys : List (BitVec 32)}
    {regs0 regsT : Fin 32 → BitVec 32} {mem0 memT : PhysMem}
    {ks_f : MachineState 32}
    (hXM2 : InM2Aperture xPtr (4 * xs.length))
    (hYM2 : InM2Aperture yPtr (4 * ys.length))
    (hXMem0 : PhysMemHasWords32 mem0 xPtr xs)
    (hYMem0 : PhysMemHasWords32 mem0 yPtr ys)
    (hSp : regs0 ⟨2, by decide⟩ = sp0)
    (hP : ctMemEqual32KrakenPost xPtr yPtr xs ys (regFileOfBao1x regs0) ks_f)
    (hRegsT : regsAgree32 regsT ks_f.data.regs)
    (hMemT : memAgrees32 memT ks_f.data.dmem) :
    regsT ⟨10, by decide⟩ = (if xs == ys then 1#32 else 0#32) ∧
    regsT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ ctMemEqualCalleeSavedRegs, regsT r = regs0 r) ∧
    PhysMemHasWords32 memT xPtr xs ∧
    PhysMemHasWords32 memT yPtr ys := by
  rcases hP with ⟨⟨res, ⟨⟩⟩, m32', m64', hemb', ⟨hres, hm64Eq⟩, ⟨ha0K, _⟩, hrest, hdmemN⟩
  subst hm64Eq
  let xBs := LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs
  let yBs := LeanQbe.T.bytesOf (t := LeanQbe.T.i32) ys
  have hXBsLen : xBs.length = 4 * xs.length := by
    have hb : LeanQbe.T.i32.bytes = 4 := rfl
    simpa [xBs, hb] using LeanQbe.T.bytesOf_length (t := LeanQbe.T.i32) xs
  have hYBsLen : yBs.length = 4 * ys.length := by
    have hb : LeanQbe.T.i32.bytes = 4 := rfl
    simpa [yBs, hb] using LeanQbe.T.bytesOf_length (t := LeanQbe.T.i32) ys
  have hXNw := hXM2.no_wrap
  have hYNw := hYM2.no_wrap
  have hemb0 : LeanQbe.T.Rv32.MemEmb ((xBs.At xPtr).union (yBs.At yPtr))
      ((xBs.At (xPtr.zeroExtend 64)).union (yBs.At (yPtr.zeroExtend 64))) :=
    memEmb_union (memEmb_At xPtr xBs (by rw [hXBsLen]; omega))
      (memEmb_At yPtr yBs (by rw [hYBsLen]; omega))
  have hm32Eq : m32' = (xBs.At xPtr).union (yBs.At yPtr) := memEmb_inj_left hemb' hemb0
  subst hm32Eq
  have hxMem0 := (physMemHasWords32_iff_bytesOf mem0 xs xPtr (by omega)).mp hXMem0
  have hyMem0 := (physMemHasWords32_iff_bytesOf mem0 ys yPtr (by omega)).mp hYMem0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hRegsT .a0; change ks_f.data.regs.get .a0 = regsT ⟨10, by decide⟩ at h
    rw [← h, ha0K]; exact hres
  · have h := hRegsT .sp; change ks_f.data.regs.get .sp = regsT ⟨2, by decide⟩ at h
    rw [← h, hrest.1]; exact hSp
  · intro r hr
    have hmap : ctMemEqualCalleeSavedRegs = LeanQbe.T.Rv32.calleeSaved.map Reg.toFin := rfl
    rw [hmap, List.mem_map] at hr
    rcases hr with ⟨kr, hkr, rfl⟩
    have hT := hRegsT kr
    have hR := hrest.2 kr hkr
    have h0 : (regFileOfBao1x regs0).get kr = regs0 kr.toFin := by
      cases kr <;> first | rfl | simp [LeanQbe.T.Rv32.calleeSaved] at hkr
    rw [← hT, hR, h0]
  · rw [physMemHasWords32_iff_bytesOf memT xs xPtr (by omega)]
    intro a b hab
    have hm : ((xBs.At xPtr).union (yBs.At yPtr))[a]? = some b := by
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
      cases hy : (yBs.At yPtr)[a]? with
      | none => rw [Option.none_or]; exact hab
      | some by_ =>
        rw [Option.some_or]
        have hEq : by_ = b := UInt8.toBitVec_inj.mp ((hyMem0 a by_ hy).symm.trans (hxMem0 a b hab))
        rw [hEq]
    rw [Std.ExtHashMap.sep_emp] at hdmemN
    have hkd : ks_f.data.dmem[a]? = some b := LeanQbe.T.Rv32.mem32_get?_of_union hm hdmemN
    rw [← ExtHashMap.get?_eq_getElem?] at hkd
    exact hMemT a b hkd
  · rw [physMemHasWords32_iff_bytesOf memT ys yPtr (by omega)]
    intro a b hab
    have hm : ((xBs.At xPtr).union (yBs.At yPtr))[a]? = some b := by
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hab, Option.some_or]
    rw [Std.ExtHashMap.sep_emp] at hdmemN
    have hkd : ks_f.data.dmem[a]? = some b := LeanQbe.T.Rv32.mem32_get?_of_union hm hdmemN
    rw [← ExtHashMap.get?_eq_getElem?] at hkd
    exact hMemT a b hkd

end PrivateCtMemEqualHelpers

/-! ## 3. Exported End-to-End Hardware & Silicon Theorems (ZERO `Kraken.*`, ZERO `CoreStepGuard`) -/

public section

/-- **Tier 1 (`VexCoreBusStep`) End-to-End Bridge — `ctMemEqual32` (`<= std3`):**
For ANY 4B-aligned code address `baseAddr` in M2 with 16-byte NOP pad, 4B-aligned return address
`ra` outside `ctMemEqual32Bytes`, 16B-aligned M2 stack + 32B headroom `[sp0 - 96, sp0 + 32)`,
stack-disjoint M2 arrays `xs` at `xPtr` and `ys` at `yPtr` (allowing arbitrary aliasing between
`xs` and `ys`), and ANY clean 3-clock-domain `VexCoreBusStep` trace reaching `absPc = ra` for the
first time at cycle `t`, the live `VexRiscv` core returns
**`a0 = if xs == ys then 1#32 else 0#32`**, preserves **`sp = sp0`**, all 12 callee-saved
registers **`s0..s11`**, `x0 = 0`, `DebugAclkIdle`, `codeMem`, AND `PhysMemHasWords32` on BOTH
`xs` and `ys`! -/
theorem ctMemEqual32_vexCore_bridge
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (xs ys : List (BitVec 32))
    (vs : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env : Nat → Bao1xBusEnvState) (inps : Nat → Core.VexCoreIn.interp) (t : Nat)
    (hClean0 : Bao1xCleanVexEntry (ctMemEqual32Bytes ++ nopPad16) baseAddr (vs 0) (env 0) baseAddr)
    (hInc0 : (Fetch.FetchStateRec.ofQ (cpuFetch qget((vs 0).1 .cpuAclk))).inc = 0#1)
    (hIcNoErr0 : ICacheNoTagError (qget((vs 0).1 .cpuAclk), (vs 0).2))
    (hCodeM2 : InM2Aperture baseAddr (ctMemEqual32Bytes.size + 16))
    (hBase4 : baseAddr.toNat % 4 = 0) (hRa4 : ra.toNat % 4 = 0)
    (hRaOut : RaOutside32 baseAddr ctMemEqual32Bytes.size ra)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : ctMemEqual32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128)
    (hLen : xs.length = ys.length)
    (hXM2 : InM2Aperture xPtr (4 * xs.length))
    (hYM2 : InM2Aperture yPtr (4 * ys.length))
    (hXDisj : xPtr.toNat + 4 * xs.length ≤ sp0.toNat - ctMemEqual32StackBound ∨
              sp0.toNat ≤ xPtr.toNat)
    (hYDisj : yPtr.toNat + 4 * ys.length ≤ sp0.toNat - ctMemEqual32StackBound ∨
              sp0.toNat ≤ yPtr.toNat)
    (hXMem0 : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs 0).1 .cpuAclk)) (env 0).extMem) xPtr xs)
    (hYMem0 : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs 0).1 .cpuAclk)) (env 0).extMem) yPtr ys)
    (hX0 : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0 : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨10, by decide⟩ = xPtr)
    (hA1 : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨11, by decide⟩ = yPtr)
    (hA2 : (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ⟨12, by decide⟩ =
      BitVec.ofNat 32 xs.length)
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
    let memT  := applyPendingDbusWrites (cpuDbusAxi qget((vs t).1 .cpuAclk)) (env t).extMem
    DebugAclkIdle qget((vs t).1 .debugAclk) ∧
    (env t).codeMem = (env 0).codeMem ∧
    regsT ⟨0, by decide⟩ = 0#32 ∧
    regsT ⟨10, by decide⟩ = (if xs == ys then 1#32 else 0#32) ∧
    regsT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ ctMemEqualCalleeSavedRegs, regsT r = regs0 r) ∧
    PhysMemHasWords32 memT xPtr xs ∧
    PhysMemHasWords32 memT yPtr ys := by
  let regs0 := qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1
  let mem0 := applyPendingDbusWrites (cpuDbusAxi qget((vs 0).1 .cpuAclk)) (env 0).extMem
  obtain ⟨ks0, hRegs0, hMem0, hPc0, hKSp0, hKRa0, hDom0, hev⟩ := ctMemEqual32_kraken_setup
    baseAddr ra sp0 xPtr yPtr xs ys regs0 mem0 hCodeM2 hBase4 hRa4 hRaOut hSp16 hSpBound hStackM2
    hLen hXM2 hYM2 hXDisj hYDisj hXMem0 hYMem0 hX0 hRa hSp hA0 hA1 hA2
  have hM2424 : InM2Aperture baseAddr 424 := by simpa [ctMemEqual32Bytes_size] using hCodeM2
  let pol := ctMemEqual32GuardPolicy baseAddr ra sp0 ks0
    (ctMemEqual32KrakenPost xPtr yPtr xs ys (regFileOfBao1x regs0))
    hM2424 hBase4 hRa4 hRaOut hSp16 hSpBound hStackM2 hKSp0 hKRa0
  obtain ⟨hIdleT, hCodeT, hx0T, ks_f, hPf, hRegsT, hMemT, _⟩ := bao1xVexCore_joint_sound
    ctMemEqual32Bytes baseAddr baseAddr ra
    (ctMemEqual32KrakenPost xPtr yPtr xs ys (regFileOfBao1x regs0)) ks0 pol
    vs env inps t hClean0 hInc0 hIcNoErr0 ⟨hCodeM2.1, by have := hCodeM2.2; omega⟩ hRaOut
    hStepAll hTickAclkAll hNoRstAll hFccAll hRegs0 hMem0 hPc0 hDom0 hev hBefore hat
  obtain ⟨ha0T, hspT, hcsT, hxT, hyT⟩ :=
    ctMemEqual32_extract_post hXM2 hYM2 hXMem0 hYMem0 hSp hPf hRegsT hMemT
  exact ⟨hIdleT, hCodeT, hx0T, ha0T, hspT, hcsT, hxT, hyT⟩

/-- **Tier 2 (`QuartzChipClosedRun`) Whole-Chip 11,548-FF Bridge — `ctMemEqual32` (`<= std3`):**
Lifts `ctMemEqual32_vexCore_bridge` to the full 5-clock-domain, 18-SRAM `qBaochip1xSiliconWrap`
SoC model under `QuartzChipClosedRun` + `ChipM2FabricCoupled` + `Bao1xCleanPinSchedule`. -/
theorem ctMemEqual32_quartz_bridge
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (xs ys : List (BitVec 32))
    (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18)
    (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat)
    (hClean0 : Bao1xCleanChipEntry (ctMemEqual32Bytes ++ nopPad16) baseAddr
      (q0, ramTrace 0) (envTrace 0) baseAddr)
    (hInc0 : (Fetch.FetchStateRec.ofQ (cpuFetch qget(q0.vexCore.cpuAclk))).inc = 0#1)
    (hIcNoErr0 : ICacheNoTagError (qget(q0.vexCore.cpuAclk), (ramTrace 0).cache))
    (hCodeM2 : InM2Aperture baseAddr (ctMemEqual32Bytes.size + 16))
    (hBase4 : baseAddr.toNat % 4 = 0) (hRa4 : ra.toNat % 4 = 0)
    (hRaOut : RaOutside32 baseAddr ctMemEqual32Bytes.size ra)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : ctMemEqual32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128)
    (hLen : xs.length = ys.length)
    (hXM2 : InM2Aperture xPtr (4 * xs.length))
    (hYM2 : InM2Aperture yPtr (4 * ys.length))
    (hXDisj : xPtr.toNat + 4 * xs.length ≤ sp0.toNat - ctMemEqual32StackBound ∨
              sp0.toNat ≤ xPtr.toNat)
    (hYDisj : yPtr.toNat + 4 * ys.length ≤ sp0.toNat - ctMemEqual32StackBound ∨
              sp0.toNat ≤ yPtr.toNat)
    (hXMem0 : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0.vexCore.cpuAclk)) (envTrace 0).extMem) xPtr xs)
    (hYMem0 : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0.vexCore.cpuAclk)) (envTrace 0).extMem) yPtr ys)
    (hX0 : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0 : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨10, by decide⟩ = xPtr)
    (hA1 : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨11, by decide⟩ = yPtr)
    (hA2 : (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ⟨12, by decide⟩ =
      BitVec.ofNat 32 xs.length)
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
    let memT  := applyPendingDbusWrites (cpuDbusAxi qget(_stT.vexCore.cpuAclk)) (envTrace t).extMem
    DebugAclkIdle qget(_stT.vexCore.debugAclk) ∧
    qget(_stT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    regsT ⟨0, by decide⟩ = 0#32 ∧
    regsT ⟨10, by decide⟩ = (if xs == ys then 1#32 else 0#32) ∧
    regsT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ ctMemEqualCalleeSavedRegs, regsT r = regs0 r) ∧
    PhysMemHasWords32 memT xPtr xs ∧
    PhysMemHasWords32 memT yPtr ys := by
  let regs0 := qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1
  let mem0 := applyPendingDbusWrites (cpuDbusAxi qget(q0.vexCore.cpuAclk)) (envTrace 0).extMem
  obtain ⟨ks0, hRegs0, hMem0, hPc0, hKSp0, hKRa0, hDom0, hev⟩ := ctMemEqual32_kraken_setup
    baseAddr ra sp0 xPtr yPtr xs ys regs0 mem0 hCodeM2 hBase4 hRa4 hRaOut hSp16 hSpBound hStackM2
    hLen hXM2 hYM2 hXDisj hYDisj hXMem0 hYMem0 hX0 hRa hSp hA0 hA1 hA2
  have hM2424 : InM2Aperture baseAddr 424 := by simpa [ctMemEqual32Bytes_size] using hCodeM2
  let pol := ctMemEqual32GuardPolicy baseAddr ra sp0 ks0
    (ctMemEqual32KrakenPost xPtr yPtr xs ys (regFileOfBao1x regs0))
    hM2424 hBase4 hRa4 hRaOut hSp16 hSpBound hStackM2 hKSp0 hKRa0
  obtain ⟨hIdleT, hSyncT, hx0T, ks_f, hPf, hRegsT, hMemT, _⟩ := bao1xQuartz_joint_sound
    ctMemEqual32Bytes baseAddr baseAddr ra
    (ctMemEqual32KrakenPost xPtr yPtr xs ys (regFileOfBao1x regs0)) ks0 pol
    q0 inputs ramTrace envTrace coreEnv t hClean0 hInc0 hIcNoErr0
    ⟨hCodeM2.1, by have := hCodeM2.2; omega⟩ hRaOut
    hPins hRun hCoupled hFccAll hRegs0 hMem0 hPc0 hDom0 hev hBefore hat
  obtain ⟨ha0T, hspT, hcsT, hxT, hyT⟩ :=
    ctMemEqual32_extract_post hXM2 hYM2 hXMem0 hYMem0 hSp hPf hRegsT hMemT
  exact ⟨hIdleT, hSyncT, hx0T, ha0T, hspT, hcsT, hxT, hyT⟩

/-- **Tier 3 (`SiliconChipClosedRun`) Gate-Level Netlist Bridge — `ctMemEqual32` (`<= std3`):**
Lifts `ctMemEqual32_quartz_bridge` across `(hBij, hStep)` directly onto the synthesized 11,548-FF
TSMC 22nm Baochip-1x gate-level netlist `siliconStep`. -/
theorem ctMemEqual32_silicon_bridge
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (xs ys : List (BitVec 32))
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18)
    (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat)
    (hClean0 : Bao1xCleanChipEntry (ctMemEqual32Bytes ++ nopPad16) baseAddr
      (unpackSiliconState hBij invBit a0, ramTrace 0) (envTrace 0) baseAddr)
    (hInc0 : (Fetch.FetchStateRec.ofQ
      (cpuFetch qget((unpackSiliconState hBij invBit a0) .vexCore.cpuAclk))).inc = 0#1)
    (hIcNoErr0 : ICacheNoTagError
      (qget((unpackSiliconState hBij invBit a0) .vexCore.cpuAclk), (ramTrace 0).cache))
    (hCodeM2 : InM2Aperture baseAddr (ctMemEqual32Bytes.size + 16))
    (hBase4 : baseAddr.toNat % 4 = 0) (hRa4 : ra.toNat % 4 = 0)
    (hRaOut : RaOutside32 baseAddr ctMemEqual32Bytes.size ra)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : ctMemEqual32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128)
    (hLen : xs.length = ys.length)
    (hXM2 : InM2Aperture xPtr (4 * xs.length))
    (hYM2 : InM2Aperture yPtr (4 * ys.length))
    (hXDisj : xPtr.toNat + 4 * xs.length ≤ sp0.toNat - ctMemEqual32StackBound ∨
              sp0.toNat ≤ xPtr.toNat)
    (hYDisj : yPtr.toNat + 4 * ys.length ≤ sp0.toNat - ctMemEqual32StackBound ∨
              sp0.toNat ≤ yPtr.toNat)
    (hXMem0 : PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0) (envTrace 0).extMem) xPtr xs)
    (hYMem0 : PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0) (envTrace 0).extMem) yPtr ys)
    (hX0 : siliconAbsReg hBij invBit a0 ⟨0, by decide⟩ = 0#32)
    (hRa : siliconAbsReg hBij invBit a0 ⟨1, by decide⟩ = ra)
    (hSp : siliconAbsReg hBij invBit a0 ⟨2, by decide⟩ = sp0)
    (hA0 : siliconAbsReg hBij invBit a0 ⟨10, by decide⟩ = xPtr)
    (hA1 : siliconAbsReg hBij invBit a0 ⟨11, by decide⟩ = yPtr)
    (hA2 : siliconAbsReg hBij invBit a0 ⟨12, by decide⟩ = BitVec.ofNat 32 xs.length)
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
    let memT := applyPendingDbusWrites (siliconDbusAxiState hBij invBit aT) (envTrace t).extMem
    DebugAclkIdle qget(_qT.vexCore.debugAclk) ∧
    qget(_qT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    siliconAbsReg hBij invBit aT ⟨0, by decide⟩ = 0#32 ∧
    siliconAbsReg hBij invBit aT ⟨10, by decide⟩ = (if xs == ys then 1#32 else 0#32) ∧
    siliconAbsReg hBij invBit aT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ ctMemEqualCalleeSavedRegs,
      siliconAbsReg hBij invBit aT r = siliconAbsReg hBij invBit a0 r) ∧
    PhysMemHasWords32 memT xPtr xs ∧
    PhysMemHasWords32 memT yPtr ys := by
  let regs0 := siliconAbsReg hBij invBit a0
  let mem0 := applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0) (envTrace 0).extMem
  obtain ⟨ks0, hRegs0, hMem0, hPc0, hKSp0, hKRa0, hDom0, hev⟩ := ctMemEqual32_kraken_setup
    baseAddr ra sp0 xPtr yPtr xs ys regs0 mem0 hCodeM2 hBase4 hRa4 hRaOut hSp16 hSpBound hStackM2
    hLen hXM2 hYM2 hXDisj hYDisj hXMem0 hYMem0 hX0 hRa hSp hA0 hA1 hA2
  have hM2424 : InM2Aperture baseAddr 424 := by simpa [ctMemEqual32Bytes_size] using hCodeM2
  let pol := ctMemEqual32GuardPolicy baseAddr ra sp0 ks0
    (ctMemEqual32KrakenPost xPtr yPtr xs ys (regFileOfBao1x regs0))
    hM2424 hBase4 hRa4 hRaOut hSp16 hSpBound hStackM2 hKSp0 hKRa0
  obtain ⟨hIdleT, hSyncT, hx0T, ks_f, hPf, hRegsT, hMemT, _⟩ := bao1xSilicon_joint_sound
    hBij invBit hStep ctMemEqual32Bytes baseAddr baseAddr ra
    (ctMemEqual32KrakenPost xPtr yPtr xs ys (regFileOfBao1x regs0)) ks0 pol
    a0 inputs ramTrace envTrace coreEnv t hClean0 hInc0 hIcNoErr0
    ⟨hCodeM2.1, by have := hCodeM2.2; omega⟩ hRaOut
    hPins hSiRun hCoupled hFccAll hRegs0 hMem0 hPc0 hDom0 hev hBefore hat
  obtain ⟨ha0T, hspT, hcsT, hxT, hyT⟩ :=
    ctMemEqual32_extract_post hXM2 hYM2 hXMem0 hYMem0 hSp hPf hRegsT hMemT
  exact ⟨hIdleT, hSyncT, hx0T, ha0T, hspT, hcsT, hxT, hyT⟩

/-- **Tier 4 (`Baochip1xSiliconCorrectness`) Certificate Corollary — `ctMemEqual32` (`<= std3`):**
1-line instantiation of `ctMemEqual32_silicon_bridge` directly from the master auditor-facing
`Baochip1xSiliconCorrectness` certificate! -/
theorem ctMemEqual32_silicon_cert_bridge
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (xs ys : List (BitVec 32))
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18)
    (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat) :
    let hBij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let aT := siliconStateAt siliconStep a0 effIn t
    let _qT := unpackSiliconState hBij invBit aT
    let memT := applyPendingDbusWrites (siliconDbusAxiState hBij invBit aT) (envTrace t).extMem
    Bao1xCleanChipEntry (ctMemEqual32Bytes ++ nopPad16) baseAddr
      (unpackSiliconState hBij invBit a0, ramTrace 0) (envTrace 0) baseAddr →
    (Fetch.FetchStateRec.ofQ
      (cpuFetch qget((unpackSiliconState hBij invBit a0) .vexCore.cpuAclk))).inc = 0#1 →
    ICacheNoTagError
      (qget((unpackSiliconState hBij invBit a0) .vexCore.cpuAclk), (ramTrace 0).cache) →
    InM2Aperture baseAddr (ctMemEqual32Bytes.size + 16) →
    baseAddr.toNat % 4 = 0 → ra.toNat % 4 = 0 →
    RaOutside32 baseAddr ctMemEqual32Bytes.size ra →
    sp0.toNat % 16 = 0 → ctMemEqual32StackBound ≤ sp0.toNat →
    InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128 →
    xs.length = ys.length →
    InM2Aperture xPtr (4 * xs.length) → InM2Aperture yPtr (4 * ys.length) →
    (xPtr.toNat + 4 * xs.length ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ xPtr.toNat) →
    (yPtr.toNat + 4 * ys.length ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ yPtr.toNat) →
    PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0) (envTrace 0).extMem) xPtr xs →
    PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0) (envTrace 0).extMem) yPtr ys →
    siliconAbsReg hBij invBit a0 ⟨0, by decide⟩ = 0#32 →
    siliconAbsReg hBij invBit a0 ⟨1, by decide⟩ = ra →
    siliconAbsReg hBij invBit a0 ⟨2, by decide⟩ = sp0 →
    siliconAbsReg hBij invBit a0 ⟨10, by decide⟩ = xPtr →
    siliconAbsReg hBij invBit a0 ⟨11, by decide⟩ = yPtr →
    siliconAbsReg hBij invBit a0 ⟨12, by decide⟩ = BitVec.ofNat 32 xs.length →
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
    siliconAbsReg hBij invBit aT ⟨10, by decide⟩ = (if xs == ys then 1#32 else 0#32) ∧
    siliconAbsReg hBij invBit aT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ ctMemEqualCalleeSavedRegs,
      siliconAbsReg hBij invBit aT r = siliconAbsReg hBij invBit a0 r) ∧
    PhysMemHasWords32 memT xPtr xs ∧
    PhysMemHasWords32 memT yPtr ys :=
  ctMemEqual32_silicon_bridge (Classical.choice hCert.bijection.2.2) invBit
    (siliconStepEquiv_of_cert hCert) baseAddr ra sp0 xPtr yPtr xs ys a0
    inputs ramTrace envTrace coreEnv t

/-! ## 4. Strict Axiom Hygiene Audit (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.ctMemEqual32GuardPolicy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ctMemEqual32GuardPolicy

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.ctMemEqual32_vexCore_bridge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ctMemEqual32_vexCore_bridge

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.ctMemEqual32_quartz_bridge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ctMemEqual32_quartz_bridge

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.ctMemEqual32_silicon_bridge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ctMemEqual32_silicon_bridge

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.ctMemEqual32_silicon_cert_bridge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ctMemEqual32_silicon_cert_bridge

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
