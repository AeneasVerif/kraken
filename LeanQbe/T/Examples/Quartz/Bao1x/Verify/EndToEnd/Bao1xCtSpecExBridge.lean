/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtRefinesKraken
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtMemEqualDatapath
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x CT-3 Speculative-Shadow Pair Invariant & Joint-Lockstep Drivers
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtSpecExBridge`)

Internal bridge module for `Bao1xCtEndToEndBridge.lean`:
1. `StageIn408`, `CtMemPairSpecInv`, & `ctMemEqual32_specEx_of_pairInv`: discharges
   `SpecExLeakAgree` for `ctMemEqual32Bytes` unconditionally without exposing
   `ctMemEqual32GuardPolicy.ExtraInv` (both speculative shadows in `ctMemEqual32` are
   `lw x5, imm(sp)` with identical `sp` across both lockstep runs!).
2. `bao1xVexCore_ct_joint_lockstep_specInv`, `baochip1xQuartz_ct_joint_lockstep_specInv`, and
   `baochip1xSilicon_ct_joint_lockstep_specInv`: joint-induction CT lockstep drivers threading a
   pair invariant `PairInv` and discharging `SpecExLeakAgree` inside the lockstep induction!
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Rv32.Examples
open LeanQbe.T.Examples.Quartz Elab Backend Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc AddrMap AxiTypes AxiFabric CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs
  DecodeSpecs CoreStageSpecs CacheSpecs DebugSpecs CsrMmuSpecs PipeArbFetchRegSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  Rv32IsaSpec CoreInv CoreBridge CoreInvConcrete Baochip1xRefinesRv32 Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

/-! ## 1. `StageIn408`, `CtMemPairSpecInv` & Unconditional `SpecExLeakAgree` for `ctMemEqual32` -/

/-- Single-run in-image PC invariant for `ctMemEqual32Bytes` (408 bytes). -/
def StageIn408 (baseAddr : BitVec 32) (s : CoreBridge.CoreWithRams) (g : PipeGhost) : Prop :=
  (∀ w, g.wbG = some w → AddrInRange baseAddr 408 w.pc) ∧
  (∀ m, g.memG = some m → AddrInRange baseAddr 408 m.pc) ∧
  (∀ e, g.exG = some e → AddrInRange baseAddr 408 e.pc) ∧
  (∀ w, g.wbG = some w → w.pc = baseAddr + 160#32 →
    g.memG = none ∧ g.exG = none ∧ (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 0#1)

/-- Two-run lockstep speculative-shadow invariant for `ctMemEqual32Bytes`:
both runs stay inside `[baseAddr, baseAddr + 408)`, agree on `sp` (`x2`), and agree on `ex.rs1`
whenever `ex` is in the speculative shadow of `mem` (`mem.valid = 1 ∧ mem.branchDo = 1`). -/
def CtMemPairSpecInv (baseAddr : BitVec 32)
    (s₁ s₂ : CoreBridge.CoreWithRams) (g₁ g₂ : PipeGhost) : Prop :=
  StageIn408 baseAddr s₁ g₁ ∧
  StageIn408 baseAddr s₂ g₂ ∧
  g₁.archReg0 ⟨2, by decide⟩ = g₂.archReg0 ⟨2, by decide⟩ ∧
  ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.valid = 1#1 →
   (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid = 1#1 →
   (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.branchDo = 1#1 →
   (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.rs1 =
     (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).ex.rs1)

private theorem lsuByteMask_ne_zero_ct (vaLo2 sz : BitVec 2) :
    Lsu.lsuByteMaskMod.eval (vaLo2, sz, ()) ≠ 0#4 := by
  revert vaLo2 sz; decide

private theorem bv1_and_eq_one_ct {a b : BitVec 1} : (a &&& b) = 1#1 ↔ a = 1#1 ∧ b = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem bv1_or_eq_zero_ct {a b : BitVec 1} : (a ||| b) = 0#1 ↔ a = 0#1 ∧ b = 0#1 := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem pcInImage_of_ev_ne_sp {baseAddr : BitVec 32} {ra : Int64}
    {P : MachineState 32 → Prop} {ks : MachineState 32}
    (hev : Eventually (byteStep1 .rv32im ctMemEqual32Bytes baseAddr)
      (fun st => st.pc = ra ∧ P st) ks) (hne : ks.pc ≠ ra) :
    pcInImage baseAddr ctMemEqual32Bytes.size ks.pc := by
  induction hev with
  | done s hp => exact absurd hp.1 hne
  | step s mid_p hs _ ih =>
    by_cases hin : pcInImage baseAddr ctMemEqual32Bytes.size s.pc
    · exact hin
    · exfalso
      have hstut : mid_p s := by
        unfold byteStep1 stepB at hs; simp only [hin, ↓reduceIte] at hs; exact hs
      exact hin (ih s hstut hne)

private theorem stageIn408_preserve
    {baseAddr ra : BitVec 32} {P : MachineState 32 → Prop}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {g g' : PipeGhost} {ks : MachineState 32}
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hFull : FullCoreInv ctMemEqualPadded baseAddr s env g)
    (hFull' : FullCoreInv ctMemEqualPadded baseAddr s' env' g')
    (hLock : FetchPcLockstepInv s) (hSpec : SpecDecodeBoundInv s g)
    (hIn : StageIn408 baseAddr s g) (hRel : Bao1xKrakenRel s env g ks)
    (hev : Eventually (byteStep1 .rv32im ctMemEqual32Bytes baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks)
    (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hGuard : CoreStepGuard ctMemEqualPadded baseAddr s env g)
    (hNe : absPc s.1 ≠ ra) :
    StageIn408 baseAddr s' g' := by
  have hLS := fetchLockstep_and_specBound_preserve hFull hFull' hLock hStep hNoRst hDbgIdle
    hGuard.decInImg hGuard.btfnAligned
  obtain ⟨_, _, hWbP, hMemP, hExP, hBrFl⟩ := hLS
  have hDec408 : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      AddrInRange baseAddr 408 (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc := by
    intro hS2
    by_cases hMB : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 ∧
        (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1
    · obtain ⟨m, hMG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.memPresence.mpr hMB.1)
      have hSp := (hSpec m hMG hMB.2).2 hS2
      cases hEG : g.exG with
      | none =>
        simp only [hEG] at hSp
        have hMs := hFull.pipe.stageSpec.memSpec m hMG
        obtain ⟨hiLt, hPcEq, hWord⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2
          hBase4 hMs.pcAligned (hIn.2.1 m hMG)
        rw [hSp, hPcEq, ← hMs.fetchedCode, hWord]; exact (btfn_ctMemEqual_closed hiLt hM2).2.2
      | some e =>
        simp only [hEG] at hSp
        have hEs := hFull.pipe.stageSpec.exSpec e hEG
        obtain ⟨hiLt, hPcEq, hWord⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2
          hBase4 hEs.pcAligned (hIn.2.2.1 e hEG)
        rw [hSp, hPcEq, ← hEs.fetchedCode, hWord]; exact (btfn_ctMemEqual_closed hiLt hM2).2.2
    · cases hEG : g.exG with
      | some e =>
        have hDecEq := hFull.pipe.stageSpec.pcChain.exToDec e hEG hMB
        have hEs := hFull.pipe.stageSpec.exSpec e hEG
        obtain ⟨hiLt, hPcEq, hWord⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2
          hBase4 hEs.pcAligned (hIn.2.2.1 e hEG)
        rw [hDecEq, hPcEq, ← hEs.fetchedCode, hWord]; exact (btfn_ctMemEqual_closed hiLt hM2).2.2
      | none =>
        cases hMG : g.memG with
        | some m =>
          have hBD0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1 := by
            rcases bv1_cases (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo with
              h0 | h1; exact h0
            exact absurd ⟨hFull.pipe.memPresence.mp (by simp [hMG]), h1⟩ hMB
          have hCh := hFull.pipe.stageSpec.pcChain.memToNext m hMG hBD0
          simp only [hEG] at hCh
          have hMs := hFull.pipe.stageSpec.memSpec m hMG
          obtain ⟨hiLt, hPcEq, hWord⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2
            hBase4 hMs.pcAligned (hIn.2.1 m hMG)
          have hNot40 : (m.pc.toNat - baseAddr.toNat) / 4 ≠ 40 := by
            intro h40
            have hMInst : m.inst = 0x00008067#32 := by
              rw [← hMs.fetchedCode, hWord, h40]; exact ctMemEqualWord_40
            have hEq := hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            rw [hBD0] at hEq
            have hCtrlEq : m.ctrl = (Decode.Rv32DecodedRec.ofQ
                (DecodeSpecs.rv32DecodeEval m.inst)).ctrl := rfl
            rw [hCtrlEq, hMInst] at hEq
            exact absurd (hEq.trans (branchDo_one_of_jalr_ct m.pc m.rs1Val _)) (by decide)
          rw [hCh]
          have hEx := hMs.execMatch; rw [hPcEq, ← hMs.fetchedCode, hWord] at hEx
          exact (exec_nextPc_range_ct hiLt hNot40 hM2 hBase4 hEx).2.2
        | none =>
          cases hWG : g.wbG with
          | some w =>
            have hCh := hFull.pipe.stageSpec.pcChain.wbToNext w hWG
            simp only [hMG, hEG] at hCh
            have hWs := hFull.pipe.stageSpec.wbSpec w hWG
            obtain ⟨hiLt, hPcEq, hWord⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2
              hBase4 hWs.pcAligned (hIn.1 w hWG)
            have hNot40 : (w.pc.toNat - baseAddr.toNat) / 4 ≠ 40 := by
              intro h40
              have hW160 : w.pc = baseAddr + 160#32 := by simpa [h40] using hPcEq
              exact absurd ((hIn.2.2.2 w hWG hW160).2.2.symm.trans hS2) (by decide)
            rw [hCh]
            have hEx := hWs.execMatch; rw [hPcEq, ← hWs.fetchedCode, hWord] at hEx
            exact (exec_nextPc_range_ct hiLt hNot40 hM2 hBase4 hEx).2.2
          | none =>
            have hPcOld : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = absPc s.1 := by
              rw [hFull.pipe.absPcEq]; unfold ghostOldestPc; simp [hWG, hMG, hEG]
            rw [hPcOld]
            have hPcIn := pcInImage_of_ev_ne_sp hev (hRel.pcEq ▸ int64_zeroExtend_ne_ct hNe)
            have hRng := addrInRange_of_pcInImage_ct (hRel.pcEq ▸ hPcIn)
            simpa [ctMemEqual32Bytes_size] using hRng
  by_cases hWb160 : ∃ w, g.wbG = some w ∧ w.pc = baseAddr + 160#32
  · rcases hWb160 with ⟨w, hWG, hw160⟩
    obtain ⟨hMG0, hEG0, hS20⟩ := hIn.2.2.2 w hWG hw160
    have hWs := hFull.pipe.stageSpec.wbSpec w hWG
    obtain ⟨hiW, hPcW, hWW⟩ :=
      readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned (hIn.1 w hWG)
    have hi40 : (w.pc.toNat - baseAddr.toNat) / 4 = 40 := by
      have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcW.symm.trans hw160); omega
    have hWNoMem : w.ctrl.memEn = 0#1 := by
      change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w.inst)).ctrl.memEn = 0#1
      rw [← hWs.fetchedCode, hWW, hi40, ctMemEqualWord_40]; decide
    have hWG0' := wb_none_of_mem_none_and_wb_noMem_ct hFull hFull' hStep hNoRst hDbgIdle hGuard
      hWG hWNoMem hMG0
    have hMG0' : g'.memG = none := by
      cases h : g'.memG with
      | none => rfl
      | some m' => rcases hMemP m' h with ⟨_, hE, _⟩ | ⟨_, hM, _⟩ <;> simp [hEG0, hMG0] at *
    have hEG0' : g'.exG = none := by
      cases h : g'.exG with
      | none => rfl
      | some e' =>
        rcases hExP e' h with ⟨_, hS2, _⟩ | ⟨_, hE, _⟩
        · exact absurd (hS20.symm.trans hS2) (by decide)
        · simp [hEG0] at hE
    exact ⟨fun _ h => by simp [hWG0'] at h, fun _ h => by simp [hMG0'] at h,
           fun _ h => by simp [hEG0'] at h, fun _ h => by simp [hWG0'] at h⟩
  · refine ⟨fun w' hWG' => ?_, fun m' hMG' => ?_, fun e' hEG' => ?_, fun w' hWG' hw160 => ?_⟩
    · rcases hWbP w' hWG' with ⟨m, hMG, hEq⟩ | ⟨w, hWG, hEq⟩
      · rw [hEq]; exact hIn.2.1 m hMG
      · rw [hEq]; exact hIn.1 w hWG
    · rcases hMemP m' hMG' with ⟨e, hEG, hEq, _⟩ | ⟨m, hMG, hEq⟩
      · rw [hEq]; exact hIn.2.2.1 e hEG
      · rw [hEq]; exact hIn.2.1 m hMG
    · rcases hExP e' hEG' with ⟨hPcEq, hS2, _⟩ | ⟨e, hEG, hEq, _⟩
      · rw [hPcEq]; exact hDec408 hS2
      · rw [hEq]; exact hIn.2.2.1 e hEG
    · rcases hWbP w' hWG' with ⟨m, hMG, hEq⟩ | ⟨w, hWG, hEq⟩
      · have hm160 : m.pc = baseAddr + 160#32 := hEq.symm.trans hw160
        have hMs := hFull.pipe.stageSpec.memSpec m hMG
        obtain ⟨hiM, hPcM, hWM⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
          hMs.pcAligned (hIn.2.1 m hMG)
        have hi40 : (m.pc.toNat - baseAddr.toNat) / 4 = 40 := by
          have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcM.symm.trans hm160); omega
        have hMInst : m.inst = 0x00008067#32 := by
          rw [← hMs.fetchedCode, hWM, hi40]; exact ctMemEqualWord_40
        have hBD1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 1#1 := by
          rw [hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          have hCtrlEq : m.ctrl = (Decode.Rv32DecodedRec.ofQ
              (DecodeSpecs.rv32DecodeEval m.inst)).ctrl := rfl
          rw [hCtrlEq, hMInst]; exact branchDo_one_of_jalr_ct m.pc m.rs1Val _
        have hDiv0 : m.ctrl.isDiv = 0#1 := by
          change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.isDiv = 0#1
          rw [hMInst]; decide
        have hWbNoMem : ∀ wb, g.wbG = some wb → wb.ctrl.memEn = 0#1 := by
          intro wb hWG
          have hWs := hFull.pipe.stageSpec.wbSpec wb hWG
          have hCh := hFull.pipe.stageSpec.pcChain.wbToNext wb hWG; simp only [hMG] at hCh
          have hNot40 : (wb.pc.toNat - baseAddr.toNat) / 4 ≠ 40 := by
            intro h40
            obtain ⟨_, hPcW, _⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
              hWs.pcAligned (hIn.1 wb hWG)
            exact hWb160 ⟨wb, hWG, by simpa [h40] using hPcW⟩
          have hi39 := pred_idx_of_nextPc_ct hFull.pipe.codeMemHasImg hM2 hBase4 hWs.pcAligned
            (hIn.1 wb hWG) hWs.fetchedCode hNot40 hWs.execMatch
            (Or.inr (Or.inr (Or.inr rfl))) (hCh.symm.trans hm160)
          obtain ⟨_, _, hWW⟩ := readWord32_ctMemEqualWord hFull.pipe.codeMemHasImg hM2 hBase4
            hWs.pcAligned (hIn.1 wb hWG)
          change (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval wb.inst)).ctrl.memEn = 0#1
          rw [← hWs.fetchedCode, hWW, hi39, ctMemEqualWord_39]; decide
        have hFl := hBrFl m hMG hBD1
        exact ⟨(hFl.2.2 hDiv0 hWbNoMem).1, hFl.1, hFl.2.1⟩
      · exact absurd ⟨w, hWG, hEq.symm.trans hw160⟩ hWb160

private theorem applyRegs_sp_eq_ct
    {baseAddr : BitVec 32} {codeMem₁ codeMem₂ : PhysMem}
    (hImg₁ : PhysMemHasBytes codeMem₁ baseAddr ctMemEqualPadded)
    (hImg₂ : PhysMemHasBytes codeMem₂ baseAddr ctMemEqualPadded)
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    {regs₁ regs₂ : Fin 32 → BitVec 32} {mem₁ mem₂ : PhysMem}
    {e₁ e₂ : StageGhostEntry}
    (hSp : regs₁ ⟨2, by decide⟩ = regs₂ ⟨2, by decide⟩)
    (hPcEq : e₁.pc = e₂.pc)
    (hAl₁ : e₁.pc.extractLsb' 0 2 = 0#2) (hIn₁ : AddrInRange baseAddr 408 e₁.pc)
    (hFc₁ : codeMem₁.readWord32 e₁.pc = e₁.inst) (hFc₂ : codeMem₂.readWord32 e₂.pc = e₂.inst)
    (hEx₁ : InstExecMatchesDatapath e₁.pc e₁.inst regs₁ mem₁ e₁.rd e₁.wbData e₁.nextPc
      (e₁.applyMem mem₁))
    (hEx₂ : InstExecMatchesDatapath e₂.pc e₂.inst regs₂ mem₂ e₂.rd e₂.wbData e₂.nextPc
      (e₂.applyMem mem₂)) :
    e₁.applyRegs regs₁ ⟨2, by decide⟩ = e₂.applyRegs regs₂ ⟨2, by decide⟩ := by
  obtain ⟨hi, _, hW₁⟩ := readWord32_ctMemEqualWord hImg₁ hM2 hBase4 hAl₁ hIn₁
  obtain ⟨_, _, hW₂⟩ :=
    readWord32_ctMemEqualWord hImg₂ hM2 hBase4 (hPcEq ▸ hAl₁) (hPcEq ▸ hIn₁)
  let i := (e₁.pc.toNat - baseAddr.toNat) / 4
  have hI₁ : e₁.inst = ctMemEqualWord i := hFc₁.symm.trans hW₁
  have hI₂ : e₂.inst = ctMemEqualWord i := by rw [← hFc₂, hW₂, ← hPcEq]
  have hRegWrEq : ∀ (regs : Fin 32 → BitVec 32) (v : BitVec 32),
      regFileWrite regs ⟨2, by decide⟩ v ⟨2, by decide⟩ = v := by
    intro regs v; unfold regFileWrite; split; rfl; rename_i hc; exact absurd ⟨rfl, by decide⟩ hc
  have hRegWrNe : ∀ (regs : Fin 32 → BitVec 32) (r : Fin 32) (v : BitVec 32),
      r ≠ ⟨2, by decide⟩ → regFileWrite regs r v ⟨2, by decide⟩ = regs ⟨2, by decide⟩ := by
    intro regs r v hne; unfold regFileWrite; split
    · rename_i hc; exact absurd hc.1 hne.symm
    · rfl
  by_cases h0 : i = 0
  · rw [hI₁, h0, ctMemEqualWord_0] at hEx₁; rw [hI₂, h0, ctMemEqualWord_0] at hEx₂
    obtain ⟨hRd₁, hWb₁, _⟩ := exec_ct_word0_effect hEx₁
    obtain ⟨hRd₂, hWb₂, _⟩ := exec_ct_word0_effect hEx₂
    unfold StageGhostEntry.applyRegs
    rw [hRd₁, hRd₂, hRegWrEq, hRegWrEq, hWb₁, hWb₂, hSp]
  · by_cases h39 : i = 39
    · rw [hI₁, h39, ctMemEqualWord_39] at hEx₁; rw [hI₂, h39, ctMemEqualWord_39] at hEx₂
      obtain ⟨hRd₁, hWb₁, _⟩ := exec_ct_word39_effect hEx₁
      obtain ⟨hRd₂, hWb₂, _⟩ := exec_ct_word39_effect hEx₂
      unfold StageGhostEntry.applyRegs
      rw [hRd₁, hRd₂, hRegWrEq, hRegWrEq, hWb₁, hWb₂, hSp]
    · have hOk := ctMemEqualInstOk_all i hi
      simp only [ctMemEqualInstOkBool, ctMemEqualInstOkWordBool, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at hOk
      have hSpOk : (Decode.Rv32DecodedRec.ofQ
          (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.rfWe = 0#1 ∨
          (ctMemEqualWord i).extractLsb' 7 5 ≠ 2#5 := by
        rcases hOk.1.2 with ((h0' | h39') | hNoWe) | hRdNe
        · exact absurd h0' h0
        · exact absurd h39' h39
        · left
          rcases bv1_cases (Decode.Rv32DecodedRec.ofQ
            (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.rfWe with h | h; exact h
          rw [h] at hNoWe; cases hNoWe
        · right; exact hRdNe
      have hRdNe : ∀ {e : StageGhostEntry} {regs : Fin 32 → BitVec 32} {mem : PhysMem},
          e.inst = ctMemEqualWord i →
          InstExecMatchesDatapath e.pc e.inst regs mem e.rd e.wbData e.nextPc (e.applyMem mem) →
          e.rd ≠ ⟨2, by decide⟩ := by
        intro e regs mem hIe hEx heq
        have hEx2 := hEx.2; rw [hIe] at hEx2; dsimp only at hEx2
        have hCheck : e.rd = (if (Decode.Rv32DecodedRec.ofQ
            (DecodeSpecs.rv32DecodeEval (ctMemEqualWord i))).ctrl.rfWe = 1#1 then
            ⟨((ctMemEqualWord i).extractLsb' 7 5).toNat,
              ((ctMemEqualWord i).extractLsb' 7 5).isLt⟩ else ⟨0, by decide⟩) → False := by
          intro hRdEq; rw [hRdEq] at heq
          rcases hSpOk with hWe0 | hNe2
          · simp [hWe0] at heq
          · split at heq
            · apply hNe2; apply BitVec.eq_of_toNat_eq
              have := congrArg Fin.val heq; simpa using this
            · simp at heq
        split at hEx2
        · have hM := hEx2.2.2.2
          split at hM
          · rw [hM.1] at heq; cases heq
          · exact hCheck hM.1
        · exact hCheck hEx2.1
      unfold StageGhostEntry.applyRegs
      rw [hRegWrNe _ _ _ (hRdNe hI₁ hEx₁), hRegWrNe _ _ _ (hRdNe hI₂ hEx₂), hSp]

private theorem archReg3_sp_eq_ct
    {baseAddr : BitVec 32}
    {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ env₂ : Bao1xBusEnvState} {g₁ g₂ : PipeGhost}
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hStgEq : StageRegsPubEq (cpuStages s₁.1) (cpuStages s₂.1))
    (hF₁ : FullCoreInv ctMemEqualPadded baseAddr s₁ env₁ g₁)
    (hF₂ : FullCoreInv ctMemEqualPadded baseAddr s₂ env₂ g₂)
    (hIn₁ : StageIn408 baseAddr s₁ g₁)
    (hSp0 : g₁.archReg0 ⟨2, by decide⟩ = g₂.archReg0 ⟨2, by decide⟩)
    (hNoMB₁ : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.branchDo = 0#1) :
    g₁.archReg3 ⟨2, by decide⟩ = g₂.archReg3 ⟨2, by decide⟩ := by
  have hR1 : g₁.archReg1 ⟨2, by decide⟩ = g₂.archReg1 ⟨2, by decide⟩ := by
    cases hW₁ : g₁.wbG with
    | none =>
      have hW₂ : g₂.wbG = none := by
        cases h : g₂.wbG with
        | none => rfl
        | some _ =>
          have h1 := hStgEq.2.2.1.1.trans (hF₂.pipe.wbPresence.mp (by simp [h]))
          have := hF₁.pipe.wbPresence.mpr h1; simp [hW₁] at this
      simp only [PipeGhost.archReg1, hW₁, hW₂, Option.elim]; exact hSp0
    | some w₁ =>
      have hV₂ := hStgEq.2.2.1.1.symm.trans (hF₁.pipe.wbPresence.mp (by simp [hW₁]))
      obtain ⟨w₂, hW₂⟩ := Option.isSome_iff_exists.mp (hF₂.pipe.wbPresence.mpr hV₂)
      simp only [PipeGhost.archReg1, hW₁, hW₂, Option.elim]
      have hWs₁ := hF₁.pipe.stageSpec.wbSpec w₁ hW₁
      have hWs₂ := hF₂.pipe.stageSpec.wbSpec w₂ hW₂
      exact applyRegs_sp_eq_ct hF₁.pipe.codeMemHasImg hF₂.pipe.codeMemHasImg hM2 hBase4 hSp0
        (hWs₁.pcMatch.symm.trans (hStgEq.2.2.1.2.1.trans hWs₂.pcMatch))
        hWs₁.pcAligned (hIn₁.1 w₁ hW₁) hWs₁.fetchedCode hWs₂.fetchedCode
        hWs₁.execMatch hWs₂.execMatch
  have hR2 : g₁.archReg2 ⟨2, by decide⟩ = g₂.archReg2 ⟨2, by decide⟩ := by
    cases hM₁ : g₁.memG with
    | none =>
      have hM₂ : g₂.memG = none := by
        cases h : g₂.memG with
        | none => rfl
        | some _ =>
          have h1 := hStgEq.2.1.1.trans (hF₂.pipe.memPresence.mp (by simp [h]))
          have := hF₁.pipe.memPresence.mpr h1; simp [hM₁] at this
      simp only [PipeGhost.archReg2, hM₁, hM₂, Option.elim]; exact hR1
    | some m₁ =>
      have hV₂ := hStgEq.2.1.1.symm.trans (hF₁.pipe.memPresence.mp (by simp [hM₁]))
      obtain ⟨m₂, hM₂⟩ := Option.isSome_iff_exists.mp (hF₂.pipe.memPresence.mpr hV₂)
      simp only [PipeGhost.archReg2, hM₁, hM₂, Option.elim]
      have hMs₁ := hF₁.pipe.stageSpec.memSpec m₁ hM₁
      have hMs₂ := hF₂.pipe.stageSpec.memSpec m₂ hM₂
      exact applyRegs_sp_eq_ct hF₁.pipe.codeMemHasImg hF₂.pipe.codeMemHasImg hM2 hBase4 hR1
        (hMs₁.stageMatch.1.symm.trans (hStgEq.2.1.2.1.trans hMs₂.stageMatch.1))
        hMs₁.pcAligned (hIn₁.2.1 m₁ hM₁) hMs₁.fetchedCode hMs₂.fetchedCode
        hMs₁.execMatch hMs₂.execMatch
  cases hE₁ : g₁.exG with
  | none =>
    have hE₂ : g₂.exG = none := by
      cases h : g₂.exG with
      | none => rfl
      | some _ =>
        have h1 := hStgEq.1.1.trans (hF₂.pipe.exPresence.mp (by simp [h]))
        have := hF₁.pipe.exPresence.mpr h1; simp [hE₁] at this
    simp only [PipeGhost.archReg3, hE₁, hE₂, Option.elim]; exact hR2
  | some e₁ =>
    have hV₂ := hStgEq.1.1.symm.trans (hF₁.pipe.exPresence.mp (by simp [hE₁]))
    obtain ⟨e₂, hE₂⟩ := Option.isSome_iff_exists.mp (hF₂.pipe.exPresence.mpr hV₂)
    simp only [PipeGhost.archReg3, hE₁, hE₂, Option.elim]
    have hEs₁ := hF₁.pipe.stageSpec.exSpec e₁ hE₁
    have hEs₂ := hF₂.pipe.stageSpec.exSpec e₂ hE₂
    have hNS₁ : (((StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid == 1#1) &&
        ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.branchDo == 1#1)) = false := by
      rcases bv1_cases (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid with h0 | h1
      · simp [h0]
      · simp [h1, hNoMB₁ h1]
    have hNS₂ : (((StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).mem.valid == 1#1) &&
        ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).mem.branchDo == 1#1)) = false := by
      rcases bv1_cases (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid with h0 | h1
      · rw [← hStgEq.2.1.1, h0]; simp
      · have hB := (hStgEq.2.1.2.2.2.2.1 h1).1.symm.trans (hNoMB₁ h1)
        rw [← hStgEq.2.1.1, h1, hB]; decide
    exact applyRegs_sp_eq_ct hF₁.pipe.codeMemHasImg hF₂.pipe.codeMemHasImg hM2 hBase4 hR2
      (hEs₁.stageMatch.1.symm.trans (hStgEq.1.2.1.trans hEs₂.stageMatch.1))
      hEs₁.pcAligned (hIn₁.2.2.1 e₁ hE₁) hEs₁.fetchedCode hEs₂.fetchedCode
      (hEs₁.nonSpecMatch hNS₁).2.2.2.2 (hEs₂.nonSpecMatch hNS₂).2.2.2.2

private theorem ex_rs1_of_decode_step {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {g g' : PipeGhost}
    (hFull : FullCoreInv img baseAddr s env g) (hFull' : FullCoreInv img baseAddr s' env' g')
    (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hGuard : CoreStepGuard img baseAddr s env g)
    (hExV' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).ex.valid = 1#1)
    (hMemV' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.valid = 1#1)
    (hMemBD' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.branchDo = 1#1) :
    ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1) ∧
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).ex.rs1 =
      let r1 := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).ex.inst.extractLsb' 15 5
      g.archReg3 ⟨r1.toNat, r1.isLt⟩ := by
  have hSide : PipeStepSideConds s env g :=
    { decInImg := hGuard.decInImg
      decAccessOk := hGuard.decAccessOk
      decUnusedRegNoUnbypConflict := hGuard.decUnusedReg
      noSubwordStoreLoadAlias := fun w hWG hEn1 hWr1 => by
        have hSt : w.isStore = true := by
          rw [(hFull.pipe.stageSpec.wbSpec w hWG).isStoreDef, hEn1, hWr1]; decide
        have hMaskF : w.storeMask = 0xF#4 := (hGuard.fullWord w hWG hSt).2
        rw [hMaskF]
        have hAndF : ∀ x : BitVec 4, (x &&& 0xF#4) = x := by decide
        exact ⟨fun m _ _ _ _ hc =>
            lsuByteMask_ne_zero_ct (m.storeAddr.extractLsb' 0 2) (m.inst.extractLsb' 12 2)
              (by simpa [StageGhostEntry.storeMask, hAndF] using hc),
          fun e _ _ _ _ hc =>
            lsuByteMask_ne_zero_ct (e.storeAddr.extractLsb' 0 2) (e.inst.extractLsb' 12 2)
              (by simpa [StageGhostEntry.storeMask, hAndF] using hc)⟩
      dcacheUniqueTag := fun set w1 w2 hv1 hv2 ha =>
        hFull.dcBus.tagUniq set _ w1 w2 hv1 rfl hv2 ha.symm }
  let effIn := feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)
  obtain ⟨v0⟩ := stepCpuAclk_fullView s.1 effIn
  have v : PipeFullViewAt s.1 effIn s'.1 (cpuAclkStepFn s.1 effIn).2 := hStep.1.1 ▸ v0
  have hW := pipeGhostInv_fullWave123 hFull.pipe hFull.aux hNoRst hDbgIdle hSide v
  have hWbExc0 : (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
      ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)) = 0#1 := by
    have hE0 : (cpuCsrTrap s.1).2.1.2.2.1.1 = 0#4 := hFull.pipe.bareMMode.excValidsZero
    rw [hE0, hW.wbBusExc0]; simp
  let arbT : StageRegs.StageArbCtrl.interp :=
    (v.stitch.2.2.2.2.2.1, v.arbOut.1.2.2.2.2.1, v.arbOut.2.1.2.2.2.1,
      v.arbOut.2.1.2.2.2.2.1, v.arbOut.2.1.2.1, v.arbOut.2.2.1.2.2.2.1,
      v.arbOut.2.2.1.2.2.2.2.1, v.arbOut.2.2.1.2.1, v.arbOut.2.2.2.1.2.2.2.1,
      v.arbOut.2.2.2.1.2.1, (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
        ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)), ())
  have hStg := stageRegsNext_full_vals (cpuStages s.1) arbT v.stgDp hWbExc0
    (v.hStages.2.2.2.2.2.2.2.2.2.2.2.2.2 hW.mmuBypass.2)
  have hStgEq : StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1) =
      StageRegs.PipeStagesStateRec.ofQ (StageRegs.qStageRegsStep.stepFn (cpuStages s.1)
        (0#1, arbT, v.stgDp, ())).1 := by rw [v.hStages.1, hW.effRst0]
  have hExRem0 : v.arbOut.2.1.2.1 = 0#1 := by
    rcases bv1_cases v.arbOut.2.1.2.1 with h0 | h1
    · exact h0
    · exfalso
      have hV := hStg.1; rw [← hStgEq] at hV
      rcases bv1_cases v.arbOut.2.1.2.2.2.1 with hES0 | hES1
      · have hDM0 : v.arbOut.1.2.2.2.2.1 = 0#1 :=
          hW.decMovProps.2.2 (by rw [hW.decRemEq]; rw [hW.exRemEq] at h1; exact h1)
        have hV0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).ex.valid = 0#1 := by
          rw [hV]; simp [StageRegs.StageArbCtrlRec.ofQ, arbT, hES0, hDM0]
        exact absurd (hV0.symm.trans hExV') (by decide)
      · have hV0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).ex.valid = 0#1 := by
          rw [hV]; simp [StageRegs.StageArbCtrlRec.ofQ, arbT, hES1, h1]
        exact absurd (hV0.symm.trans hExV') (by decide)
  have hNoMB : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1 := by
    intro hMV1
    rw [hW.exRemEq] at hExRem0
    have hAnd0 := (bv1_or_eq_zero_ct.mp hExRem0).2
    change ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid &&&
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo) = 0#1 at hAnd0
    rw [hMV1] at hAnd0
    rcases bv1_cases (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo with h0 | h1
    · exact h0
    · rw [h1] at hAnd0; cases hAnd0
  have hExStuck0 : v.arbOut.2.1.2.2.2.1 = 0#1 := by
    rcases bv1_cases v.arbOut.2.1.2.2.2.1 with h0 | h1
    · exact h0
    · exfalso
      have hExMov0 : v.arbOut.2.1.2.2.2.2.1 = 0#1 := by rw [hW.exMovEq, h1]; simp
      have hMV := hStg.2.2.2.1; rw [← hStgEq] at hMV
      rcases bv1_cases v.arbOut.2.2.1.2.2.2.1 with hMS0 | hMS1
      · have hMV0' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.valid = 0#1 := by
          rw [hMV]; simp [StageRegs.StageArbCtrlRec.ofQ, arbT, hMS0, hExMov0]
        exact absurd (hMV0'.symm.trans hMemV') (by decide)
      · have hMHold := hStg.2.2.2.2.2.1 hMS1; rw [← hStgEq] at hMHold
        have hMR0 : v.arbOut.2.2.1.2.1 = 0#1 := by
          rcases bv1_cases v.arbOut.2.2.1.2.1 with h0 | h1'; exact h0
          have hMV0' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.valid = 0#1 := by
            rw [hMV]; simp [StageRegs.StageArbCtrlRec.ofQ, arbT, hMS1, h1']
          exact absurd (hMV0'.symm.trans hMemV') (by decide)
        have hMV1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 := by
          rw [hMV] at hMemV'
          simp [StageRegs.StageArbCtrlRec.ofQ, arbT, hMS1, hMR0] at hMemV'
          exact (bv1_and_eq_one_ct.mp hMemV').2
        exact absurd ((hNoMB hMV1).symm.trans (hMHold.2.2.2.2.1.symm.trans hMemBD')) (by decide)
  have hDM : v.stitch.2.2.2.2.2.1 = 1#1 ∧ v.arbOut.1.2.2.2.2.1 = 1#1 := by
    have hV := hStg.1; rw [← hStgEq] at hV; rw [hV] at hExV'
    simp [StageRegs.StageArbCtrlRec.ofQ, arbT, hExStuck0] at hExV'
    exact bv1_and_eq_one_ct.mp hExV'
  have hCodeEq : env'.codeMem = env.codeMem := by rw [hStep.2]; rfl
  have hExSpec' := exStageSpec_preserve hFull.pipe hFull.aux hStep hNoRst hDbgIdle hSide
    hFull'.pipe.bareMMode hCodeEq v hW
  let eNew := mkDecodeGhostEntry (cpuDecomp s.1).1 v.stitch.2.2.2.2.2.2.2.1 g.archReg3 g.archMem3
  have hEGNew : (nextPipeGhost v g).exG = some eNew := by
    simp [nextPipeGhost, hExStuck0, hDM.1, hDM.2, eNew]
  have hSm := (hExSpec' eNew hEGNew).stageMatch
  exact ⟨hNoMB, by rw [hSm.2.2.2.2.1, hSm.2.1]; rfl⟩

theorem ctMemPairSpecInv_init {baseAddr pc0 : BitVec 32}
    {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ env₂ : Bao1xBusEnvState} {g₁ g₂ : PipeGhost}
    (hC₁ : Bao1xCleanCoreEntry ctMemEqualPadded baseAddr s₁ env₁ pc0)
    (hF₁ : FullCoreInv ctMemEqualPadded baseAddr s₁ env₁ g₁)
    (hF₂ : FullCoreInv ctMemEqualPadded baseAddr s₂ env₂ g₂)
    (hW₁ : g₁.wbG = none) (hM₁ : g₁.memG = none) (hE₁ : g₁.exG = none)
    (hW₂ : g₂.wbG = none) (hM₂ : g₂.memG = none) (hE₂ : g₂.exG = none)
    (hSpEq : (qvecGet (cpuRegFile s₁.1).2.2.1) ⟨2, by decide⟩ =
      (qvecGet (cpuRegFile s₂.1).2.2.1) ⟨2, by decide⟩) :
    CtMemPairSpecInv baseAddr s₁ s₂ g₁ g₂ :=
  ⟨⟨fun _ h => by simp [hW₁] at h, fun _ h => by simp [hM₁] at h,
    fun _ h => by simp [hE₁] at h, fun _ h => by simp [hW₁] at h⟩,
   ⟨fun _ h => by simp [hW₂] at h, fun _ h => by simp [hM₂] at h,
    fun _ h => by simp [hE₂] at h, fun _ h => by simp [hW₂] at h⟩,
   by rw [hF₁.pipe.archReg0Eq, hF₂.pipe.archReg0Eq]; exact hSpEq,
   fun hExV => absurd (hC₁.exInvalid.symm.trans hExV) (by decide)⟩

theorem ctMemPairSpecInv_preserve
    {baseAddr ra : BitVec 32} {P₁ P₂ : MachineState 32 → Prop}
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams} {env₁ env₁' env₂ env₂' : Bao1xBusEnvState}
    {inp₁ inp₂ : Core.CpuAclkIn.interp} {g₁ g₁' g₂ g₂' : PipeGhost}
    {ks₁ ks₂ : MachineState 32}
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hStgEq : StageRegsPubEq (cpuStages s₁.1) (cpuStages s₂.1))
    (hStgEq' : StageRegsPubEq (cpuStages s₁'.1) (cpuStages s₂'.1))
    (hFireEq : qget((coreWbCommit s₁.1) .fire) = qget((coreWbCommit s₂.1) .fire))
    (hF₁ : FullCoreInv ctMemEqualPadded baseAddr s₁ env₁ g₁)
    (hF₁' : FullCoreInv ctMemEqualPadded baseAddr s₁' env₁' g₁')
    (hF₂ : FullCoreInv ctMemEqualPadded baseAddr s₂ env₂ g₂)
    (hF₂' : FullCoreInv ctMemEqualPadded baseAddr s₂' env₂' g₂')
    (hLk₁ : FetchPcLockstepInv s₁) (hLk₂ : FetchPcLockstepInv s₂)
    (hSp₁ : SpecDecodeBoundInv s₁ g₁) (hSp₂ : SpecDecodeBoundInv s₂ g₂)
    (hSp₁' : SpecDecodeBoundInv s₁' g₁')
    (hPair : CtMemPairSpecInv baseAddr s₁ s₂ g₁ g₂)
    (hR₁ : Bao1xKrakenRel s₁ env₁ g₁ ks₁) (hR₂ : Bao1xKrakenRel s₂ env₂ g₂ ks₂)
    (hev₁ : Eventually (byteStep1 .rv32im ctMemEqual32Bytes baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P₁ st) ks₁)
    (hev₂ : Eventually (byteStep1 .rv32im ctMemEqual32Bytes baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P₂ st) ks₂)
    (hStep₁ : CoreBusStep s₁ env₁ inp₁ s₁' env₁') (hStep₂ : CoreBusStep s₂ env₂ inp₂ s₂' env₂')
    (hNR₁ : qget(inp₁.rst) = 0#1) (hNR₂ : qget(inp₂.rst) = 0#1)
    (hDI₁ : DebugMooreQuiescent qget(inp₁.dbgMoore))
    (hDI₂ : DebugMooreQuiescent qget(inp₂.dbgMoore))
    (hG₁ : CoreStepGuard ctMemEqualPadded baseAddr s₁ env₁ g₁)
    (hG₂ : CoreStepGuard ctMemEqualPadded baseAddr s₂ env₂ g₂)
    (hNe₁ : absPc s₁.1 ≠ ra) (hNe₂ : absPc s₂.1 ≠ ra)
    (hCm₁ : qget((coreWbCommit s₁.1) .fire) = 1#1 →
      ∃ w, g₁.wbG = some w ∧ g₁'.archReg0 = w.applyRegs g₁.archReg0 ∧
        g₁'.archMem0 = w.applyMem g₁.archMem0 ∧ absPc s₁'.1 = w.nextPc)
    (hSt₁ : qget((coreWbCommit s₁.1) .fire) = 0#1 →
      g₁'.archReg0 = g₁.archReg0 ∧ g₁'.archMem0 = g₁.archMem0 ∧ absPc s₁'.1 = absPc s₁.1)
    (hCm₂ : qget((coreWbCommit s₂.1) .fire) = 1#1 →
      ∃ w, g₂.wbG = some w ∧ g₂'.archReg0 = w.applyRegs g₂.archReg0 ∧
        g₂'.archMem0 = w.applyMem g₂.archMem0 ∧ absPc s₂'.1 = w.nextPc)
    (hSt₂ : qget((coreWbCommit s₂.1) .fire) = 0#1 →
      g₂'.archReg0 = g₂.archReg0 ∧ g₂'.archMem0 = g₂.archMem0 ∧ absPc s₂'.1 = absPc s₂.1) :
    CtMemPairSpecInv baseAddr s₁' s₂' g₁' g₂' := by
  have hIn₁' := stageIn408_preserve hM2 hBase4 hF₁ hF₁' hLk₁ hSp₁ hPair.1 hR₁ hev₁
    hStep₁ hNR₁ hDI₁ hG₁ hNe₁
  have hIn₂' := stageIn408_preserve hM2 hBase4 hF₂ hF₂' hLk₂ hSp₂ hPair.2.1 hR₂ hev₂
    hStep₂ hNR₂ hDI₂ hG₂ hNe₂
  have hSp' : g₁'.archReg0 ⟨2, by decide⟩ = g₂'.archReg0 ⟨2, by decide⟩ := by
    rcases bv1_cases qget((coreWbCommit s₁.1) .fire) with hF0 | hF1
    · rw [(hSt₁ hF0).1, (hSt₂ (hFireEq.symm.trans hF0)).1]; exact hPair.2.2.1
    · obtain ⟨w₁, hW₁, hRg₁, _, _⟩ := hCm₁ hF1
      obtain ⟨w₂, hW₂, hRg₂, _, _⟩ := hCm₂ (hFireEq.symm.trans hF1)
      rw [hRg₁, hRg₂]
      have hWs₁ := hF₁.pipe.stageSpec.wbSpec w₁ hW₁
      have hWs₂ := hF₂.pipe.stageSpec.wbSpec w₂ hW₂
      exact applyRegs_sp_eq_ct hF₁.pipe.codeMemHasImg hF₂.pipe.codeMemHasImg hM2 hBase4
        hPair.2.2.1 (hWs₁.pcMatch.symm.trans (hStgEq.2.2.1.2.1.trans hWs₂.pcMatch))
        hWs₁.pcAligned (hPair.1.1 w₁ hW₁) hWs₁.fetchedCode hWs₂.fetchedCode
        hWs₁.execMatch hWs₂.execMatch
  refine ⟨hIn₁', hIn₂', hSp', fun hExV₁' hMemV₁' hBD₁' => ?_⟩
  have hExV₂' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂'.1)).ex.valid = 1#1 :=
    hStgEq'.1.1.symm.trans hExV₁'
  have hMemV₂' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂'.1)).mem.valid = 1#1 :=
    hStgEq'.2.1.1.symm.trans hMemV₁'
  have hBD₂' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂'.1)).mem.branchDo = 1#1 :=
    (hStgEq'.2.1.2.2.2.2.1 hMemV₁').1.symm.trans hBD₁'
  obtain ⟨hNoMB₁, hRs1₁⟩ := ex_rs1_of_decode_step hF₁ hF₁' hStep₁ hNR₁ hDI₁ hG₁ hExV₁' hMemV₁' hBD₁'
  obtain ⟨_, hRs1₂⟩ := ex_rs1_of_decode_step hF₂ hF₂' hStep₂ hNR₂ hDI₂ hG₂ hExV₂' hMemV₂' hBD₂'
  obtain ⟨m₁', hMG₁'⟩ := Option.isSome_iff_exists.mp (hF₁'.pipe.memPresence.mpr hMemV₁')
  obtain ⟨e₁', hEG₁'⟩ := Option.isSome_iff_exists.mp (hF₁'.pipe.exPresence.mpr hExV₁')
  have hMs₁' := hF₁'.pipe.stageSpec.memSpec m₁' hMG₁'
  have hEs₁' := hF₁'.pipe.stageSpec.exSpec e₁' hEG₁'
  obtain ⟨hiM, hPcM, hWM⟩ :=
    readWord32_ctMemEqualWord hF₁'.pipe.codeMemHasImg hM2 hBase4 hMs₁'.pcAligned
      (hIn₁'.2.1 m₁' hMG₁')
  obtain ⟨hiE, hPcE, hWE⟩ :=
    readWord32_ctMemEqualWord hF₁'.pipe.codeMemHasImg hM2 hBase4 hEs₁'.pcAligned
      (hIn₁'.2.2.1 e₁' hEG₁')
  have hEPc' := (hSp₁' m₁' hMG₁' hBD₁').1 e₁' hEG₁'
  have hInstRs1 : ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁'.1)).ex.inst.extractLsb' 15 5) =
      2#5 := by
    rcases mem_branchDo_one_implies_23_or_40 hF₁' hM2 hBase4 hMG₁' (hIn₁'.2.1 m₁' hMG₁') hBD₁' with
      h92 | h160
    · have hi23 : (m₁'.pc.toNat - baseAddr.toNat) / 4 = 23 := by
        have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcM.symm.trans h92); omega
      have hE96 : e₁'.pc = baseAddr + 96#32 := by
        rw [hEPc', hPcM, ← hMs₁'.fetchedCode, hWM, hi23]
        exact (btfn_ctMemEqual_closed (i := 23) (by decide) hM2).1 (by decide)
      have hi24 : (e₁'.pc.toNat - baseAddr.toNat) / 4 = 24 := by
        have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcE.symm.trans hE96); omega
      rw [hEs₁'.stageMatch.2.1, ← hEs₁'.fetchedCode, hWE, hi24]; decide
    · have hi40 : (m₁'.pc.toNat - baseAddr.toNat) / 4 = 40 := by
        have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcM.symm.trans h160); omega
      have hE164 : e₁'.pc = baseAddr + 164#32 := by
        rw [hEPc', hPcM, ← hMs₁'.fetchedCode, hWM, hi40]
        exact (btfn_ctMemEqual_closed (i := 40) (by decide) hM2).1 (by decide)
      have hi41 : (e₁'.pc.toNat - baseAddr.toNat) / 4 = 41 := by
        have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcE.symm.trans hE164); omega
      rw [hEs₁'.stageMatch.2.1, ← hEs₁'.fetchedCode, hWE, hi41]; decide
  have hInstEq' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂'.1)).ex.inst =
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁'.1)).ex.inst := hStgEq'.1.2.2.1.symm
  have hSp3 := archReg3_sp_eq_ct hM2 hBase4 hStgEq hF₁ hF₂ hPair.1 hPair.2.2.1 hNoMB₁
  rw [hRs1₁, hRs1₂, hInstEq']
  let r1' := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁'.1)).ex.inst.extractLsb' 15 5
  have hIdx : (⟨r1'.toNat, r1'.isLt⟩ : Fin 32) = ⟨2, by decide⟩ :=
    Fin.ext (by dsimp only [r1']; rw [hInstRs1]; rfl)
  dsimp only [r1'] at hIdx ⊢
  rw [hIdx]; exact hSp3

private theorem lw_ctrl_01812283 :
    let c := StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp)
      (fn := QType.interpFn) (.const (DecodeSpecs.rv32DecodeEval 0x01812283#32).2.2.2.1)
      (.const 0#1)).interp
    c.src1Ctrl = Src1Ctrl.rs1.toQ ∧ c.src2Ctrl = Src2Ctrl.imi.toQ ∧
    c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.branchCtrl = BranchCtrl.inc.toQ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem lw_ctrl_01412283 :
    let c := StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp)
      (fn := QType.interpFn) (.const (DecodeSpecs.rv32DecodeEval 0x01412283#32).2.2.2.1)
      (.const 0#1)).interp
    c.src1Ctrl = Src1Ctrl.rs1.toQ ∧ c.src2Ctrl = Src2Ctrl.imi.toQ ∧
    c.src2ForceZero = 0#1 ∧ c.srcUseSubLess = 0#1 ∧
    c.branchCtrl = BranchCtrl.inc.toQ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem lw_src_indep_rs2 (inst : BitVec 32)
    (hInst : inst = 0x01812283#32 ∨ inst = 0x01412283#32)
    (pc rs1 rs2₁ rs2₂ : BitVec 32) :
    let c := StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp)
      (fn := QType.interpFn) (.const (DecodeSpecs.rv32DecodeEval inst).2.2.2.1) (.const 0#1)).interp
    (evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2₁, pc, inst.extractLsb' 7 25,
      c.src1Ctrl, c.src2Ctrl, c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())).2.2.1 =
    (evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2₂, pc, inst.extractLsb' 7 25,
      c.src1Ctrl, c.src2Ctrl, c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())).2.2.1 ∧
    c.branchCtrl = BranchCtrl.inc.toQ := by
  rcases hInst with rfl | rfl
  · obtain ⟨h1, h2, h3, h4, h5⟩ := lw_ctrl_01812283
    dsimp only; rw [h1, h2, h3, h4, h5]; exact ⟨rfl, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := lw_ctrl_01412283
    dsimp only; rw [h1, h2, h3, h4, h5]; exact ⟨rfl, rfl⟩

/-- **Unconditional `SpecExLeakAgree` for `ctMemEqual32Bytes` (`<= std3`):**
Discharges `SpecExLeakAgree ctMemEqual32Bytes baseAddr ra s₁ s₂` directly from `StageRegsPubEq`
+ `FullCoreInv` + `SpecDecodeBoundInv` + `CtMemPairSpecInv`! -/
theorem ctMemEqual32_specEx_of_pairInv
    {baseAddr ra : BitVec 32}
    {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ : Bao1xBusEnvState} {g₁ g₂ : PipeGhost}
    (hM2 : InM2Aperture baseAddr ctMemEqualPadded.size) (hBase4 : baseAddr.toNat % 4 = 0)
    (hRaOut : RaOutside32 baseAddr ctMemEqual32Bytes.size ra)
    (hStgEq : StageRegsPubEq (cpuStages s₁.1) (cpuStages s₂.1))
    (hF₁ : FullCoreInv ctMemEqualPadded baseAddr s₁ env₁ g₁)
    (hSp₁ : SpecDecodeBoundInv s₁ g₁)
    (hPair : CtMemPairSpecInv baseAddr s₁ s₂ g₁ g₂) :
    SpecExLeakAgree ctMemEqual32Bytes baseAddr ra s₁ s₂ := by
  intro hExV₁ hCond
  obtain ⟨e₁, hEG₁⟩ := Option.isSome_iff_exists.mp (hF₁.pipe.exPresence.mpr hExV₁)
  have hEs₁ := hF₁.pipe.stageSpec.exSpec e₁ hEG₁
  have hMB₁ : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid = 1#1 ∧
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.branchDo = 1#1 := by
    rcases hCond with ⟨hMV₁, hBD₁ | hMRa⟩ | hNotIn
    · exact ⟨hMV₁, hBD₁⟩
    · exfalso
      obtain ⟨m₁, hMG₁⟩ := Option.isSome_iff_exists.mp (hF₁.pipe.memPresence.mpr hMV₁)
      have hMIn := hPair.1.2.1 m₁ hMG₁
      have hMPc := (hF₁.pipe.stageSpec.memSpec m₁ hMG₁).stageMatch.1
      rw [hMPc] at hMRa; rw [hMRa] at hMIn; rw [ctMemEqual32Bytes_size] at hRaOut
      have hLo := hMIn.1; have hHi := hMIn.2
      rcases hRaOut with hLt | hGe <;> omega
    · exfalso
      have hEPc := hEs₁.stageMatch.1
      rw [hEPc, ctMemEqual32Bytes_size] at hNotIn
      exact hNotIn (hPair.1.2.2.1 e₁ hEG₁)
  obtain ⟨m₁, hMG₁⟩ := Option.isSome_iff_exists.mp (hF₁.pipe.memPresence.mpr hMB₁.1)
  have hMs₁ := hF₁.pipe.stageSpec.memSpec m₁ hMG₁
  have hRs1Eq := hPair.2.2.2 hExV₁ hMB₁.1 hMB₁.2
  obtain ⟨hiM₁, hPcM₁, hWM₁⟩ :=
    readWord32_ctMemEqualWord hF₁.pipe.codeMemHasImg hM2 hBase4 hMs₁.pcAligned (hPair.1.2.1 m₁ hMG₁)
  obtain ⟨hiE₁, hPcE₁, hWE₁⟩ :=
    readWord32_ctMemEqualWord hF₁.pipe.codeMemHasImg hM2 hBase4 hEs₁.pcAligned
      (hPair.1.2.2.1 e₁ hEG₁)
  have hEPc₁ := (hSp₁ m₁ hMG₁ hMB₁.2).1 e₁ hEG₁
  have hInst : e₁.inst = 0x01812283#32 ∨ e₁.inst = 0x01412283#32 := by
    rcases mem_branchDo_one_implies_23_or_40 hF₁ hM2 hBase4 hMG₁ (hPair.1.2.1 m₁ hMG₁) hMB₁.2 with
      h92 | h160
    · have hi23 : (m₁.pc.toNat - baseAddr.toNat) / 4 = 23 := by
        have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcM₁.symm.trans h92); omega
      have hE96 : e₁.pc = baseAddr + 96#32 := by
        rw [hEPc₁, hPcM₁, ← hMs₁.fetchedCode, hWM₁, hi23]
        exact (btfn_ctMemEqual_closed (i := 23) (by decide) hM2).1 (by decide)
      have hi24 : (e₁.pc.toNat - baseAddr.toNat) / 4 = 24 := by
        have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcE₁.symm.trans hE96); omega
      exact Or.inl (by rw [← hEs₁.fetchedCode, hWE₁, hi24]; decide)
    · have hi40 : (m₁.pc.toNat - baseAddr.toNat) / 4 = 40 := by
        have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcM₁.symm.trans h160); omega
      have hE164 : e₁.pc = baseAddr + 164#32 := by
        rw [hEPc₁, hPcM₁, ← hMs₁.fetchedCode, hWM₁, hi40]
        exact (btfn_ctMemEqual_closed (i := 40) (by decide) hM2).1 (by decide)
      have hi41 : (e₁.pc.toNat - baseAddr.toNat) / 4 = 41 := by
        have := (offset_eq_iff_ct hM2 (by omega) (by decide)).mp (hPcE₁.symm.trans hE164); omega
      exact Or.inr (by rw [← hEs₁.fetchedCode, hWE₁, hi41]; decide)
  have hLw := lw_src_indep_rs2 e₁.inst hInst
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.pc
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.rs1
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.rs2
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).ex.rs2
  dsimp only
  rw [← hStgEq.1.2.1, ← hStgEq.1.2.2.1, ← hStgEq.1.2.2.2.1, ← hStgEq.1.2.2.2.2, ← hRs1Eq]
  rw [hEs₁.stageMatch.2.1, hEs₁.stageMatch.2.2.1, hEs₁.stageMatch.2.2.2.1]
  exact ⟨fun _ => hLw.1, fun hNe => absurd hLw.2 hNe⟩

/-! ## 2. Joint-Induction Lockstep Drivers with Inductive `PairInv` -/

private theorem coreTimingTrace_eq_of_pw
    {st₁ st₂ : Nat → CpuAclkState.interp} {o₁ o₂ : Nat → VexCoreOut.interp} {t : Nat}
    (h : ∀ k < t, coreTimingObsOfCoreOut (st₁ k) (o₁ k) = coreTimingObsOfCoreOut (st₂ k) (o₂ k)) :
    coreTimingTrace st₁ o₁ t = coreTimingTrace st₂ o₂ t := by
  unfold coreTimingTrace
  exact List.map_congr_left fun k hk => h k (List.mem_range.mp hk)

private theorem qVexRiscvCore_stepFn_jtagPos_proj
    (cpuSt : Core.CpuAclkState.interp) (dbgSt : Debug.DebugAclkState.interp)
    (tpSt : Debug.JtagTckPosState.interp) (tnSt : Debug.JtagTckNegState.interp)
    (tkP tkN r dr : BitVec 1) (rv irq : BitVec 32) (jt : Debug.JtagDataPinsIn.interp)
    (ib : IBusMemRspIn.interp) (db : DBusAxiRspIn.interp) (sr : CacheSramRdIn.interp) :
    let _st' := (Core.qVexRiscvCore.stepFn (cpuSt, dbgSt, tpSt, tnSt, ())
      ((tkP, tkN, 1#1, ()), r, dr, rv, irq, jt, ib, db, sr, ())).1
    let dbgM := Core.combEval Debug.debugAclkMooreOut dbgSt
    qget(_st'.jtagTckPos) =
      (if (tkP != 0#1) = true then
         Core.combEval Debug.stepJtagTckPos (tpSt, (jt, dbgM.2.2.2.2.2.1, ()))
       else tpSt) := by
  dsimp only [QSeqModule.stepFn, Core.qVexRiscvCore, mkSeq, Core.combEval]
  repeat rw [FastWf.bindQFns_interp]
  generalize (Debug.debugAclkMooreOut.body QType.interp QType.interpFn).interp = fDbgM
  generalize (Core.stepCpuAclk.body QType.interp QType.interpFn).interp = fCpu
  generalize (Debug.stepDebugAclk.body QType.interp QType.interpFn).interp = fDbgA
  generalize (Debug.stepJtagTckPos.body QType.interp QType.interpFn).interp = fTckP
  generalize (Debug.stepJtagTckNeg.body QType.interp QType.interpFn).interp = fTckN
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QExpr.btrue, QExpr.bfalse]
  rfl

private theorem qVexRiscvCore_stepFn_jtagPos_eq
    (st₁ st₂ : Core.VexCoreState.interp) (inp₁ inp₂ : Core.VexCoreIn.interp)
    (hDbg : DebugAclkPubEq qget(st₁.debugAclk) qget(st₂.debugAclk))
    (hPos : qget(st₁.jtagTckPos) = qget(st₂.jtagTckPos))
    (hTicks : qget(inp₁.ticks) = qget(inp₂.ticks))
    (hTick₁ : qget(inp₁.ticks.tickAclkPos) = 1#1)
    (hJtag : qget(inp₁.jtag) = qget(inp₂.jtag)) :
    qget((Core.qVexRiscvCore.stepFn st₁ inp₁).1 .jtagTckPos) =
      qget((Core.qVexRiscvCore.stepFn st₂ inp₂).1 .jtagTckPos) := by
  rcases st₁ with ⟨c1, d1, tp1, tn1, ⟨⟩⟩
  rcases st₂ with ⟨c2, d2, tp2, tn2, ⟨⟩⟩
  rcases inp₁ with ⟨⟨tkP1, tkN1, tkA1, ⟨⟩⟩, r1, dr1, rv1, ir1, j1, ib1, db1, sr1, ⟨⟩⟩
  rcases inp₂ with ⟨⟨tkP2, tkN2, tkA2, ⟨⟩⟩, r2, dr2, rv2, ir2, j2, ib2, db2, sr2, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hDbg hPos hTicks hTick₁ hJtag
  injection hTicks with hTkP hTicks; injection hTicks with hTkN hTicks
  injection hTicks with hTkA _
  subst hPos hTkP hTkN hTkA hTick₁ hJtag
  rw [qVexRiscvCore_stepFn_jtagPos_proj, qVexRiscvCore_stepFn_jtagPos_proj]
  have hM : Core.combEval Debug.debugAclkMooreOut d1 = Core.combEval Debug.debugAclkMooreOut d2 :=
    hDbg.moore_eq
  rw [congrArg (fun m : Debug.DebugAclkMooreOut.interp => m.2.2.2.2.2.1) hM]

private theorem debugAclkPubEq_of_vexStep
    {s₁ s₁' s₂ s₂' : CoreInv.CoreWithRams Core.VexCoreState.interp}
    {env₁ env₁' env₂ env₂' : Bao1xBusEnvState} {inp₁ inp₂ : Core.VexCoreIn.interp}
    (hIdle₁ : DebugAclkIdle qget(s₁.1 .debugAclk))
    (hDbgPub : DebugAclkPubEq qget(s₁.1 .debugAclk) qget(s₂.1 .debugAclk))
    (hJtp : qget(s₁.1 .jtagTckPos) = qget(s₂.1 .jtagTckPos))
    (hCorePub : CorePubStateEq (qget(s₁.1 .cpuAclk), s₁.2) env₁ (qget(s₂.1 .cpuAclk), s₂.2) env₂)
    (hStep₁ : VexCoreBusStep s₁ env₁ inp₁ s₁' env₁')
    (hStep₂ : VexCoreBusStep s₂ env₂ inp₂ s₂' env₂')
    (hTick₁ : qget(inp₁.ticks.tickAclkPos) = 1#1) (hTick₂ : qget(inp₂.ticks.tickAclkPos) = 1#1)
    (hRst₁ : qget(inp₁.rst) = 0#1) (hRst₂ : qget(inp₂.rst) = 0#1)
    (hDbgRst : qget(inp₁.debugReset) = qget(inp₂.debugReset)) :
    DebugAclkPubEq qget(s₁'.1 .debugAclk) qget(s₂'.1 .debugAclk) := by
  let cIn₁ : Core.CpuAclkIn.interp :=
    let dm := Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)
    let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := inp₁
    (rst, rv, irq, ib, db, sr, dm, qget(s₁.1 .jtagTckNeg.tdoReg), ())
  let cIn₂ : Core.CpuAclkIn.interp :=
    let dm := Core.combEval Debug.debugAclkMooreOut qget(s₂.1 .debugAclk)
    let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := inp₂
    (rst, rv, irq, ib, db, sr, dm, qget(s₂.1 .jtagTckNeg.tdoReg), ())
  let eIn₁ := feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ cIn₁)
  let eIn₂ := feedRamsToCpuAclk s₂.2 (feedCoreBusEnv env₂ cIn₂)
  have hTap := stepCpuAclk_dbgTap_pub_eq hCorePub.toNS eIn₁ eIn₂
  have hD₁Eq : qget(s₁'.1 .debugAclk) =
      (Debug.stepDebugAclk.eval (qget(s₁.1 .debugAclk),
        (qget(inp₁.rst), qget(inp₁.debugReset), qget(s₁.1 .jtagTckPos.flowCcSrc),
         (Core.combEval Core.stepCpuAclk (qget(s₁.1 .cpuAclk), eIn₁)).2.2.1,
         (Core.combEval Core.stepCpuAclk (qget(s₁.1 .cpuAclk), eIn₁)).2.2.2.1,
         (Core.combEval Core.stepCpuAclk (qget(s₁.1 .cpuAclk), eIn₁)).2.2.2.2.1, ()))).1 := by
    rw [hStep₁.1.1, qVexRiscvCore_stepFn_eq]
    change (if (qget(inp₁.ticks.tickAclkPos) != 0#1) = true then _ else _) = _
    rw [hTick₁]; rfl
  have hD₂Eq : qget(s₂'.1 .debugAclk) =
      (Debug.stepDebugAclk.eval (qget(s₂.1 .debugAclk),
        (qget(inp₂.rst), qget(inp₂.debugReset), qget(s₂.1 .jtagTckPos.flowCcSrc),
         (Core.combEval Core.stepCpuAclk (qget(s₂.1 .cpuAclk), eIn₂)).2.2.1,
         (Core.combEval Core.stepCpuAclk (qget(s₂.1 .cpuAclk), eIn₂)).2.2.2.1,
         (Core.combEval Core.stepCpuAclk (qget(s₂.1 .cpuAclk), eIn₂)).2.2.2.2.1, ()))).1 := by
    rw [hStep₂.1.1, qVexRiscvCore_stepFn_eq]
    change (if (qget(inp₂.ticks.tickAclkPos) != 0#1) = true then _ else _) = _
    rw [hTick₂]; rfl
  rw [hD₁Eq, hD₂Eq, hRst₁, hRst₂, ← hDbgRst,
    show qget(s₂.1 .jtagTckPos.flowCcSrc) = qget(s₁.1 .jtagTckPos.flowCcSrc) from
      congrArg (fun x : Debug.JtagTckPosState.interp => qget(x.flowCcSrc)) hJtp.symm]
  rcases hC1 : (Core.combEval Core.stepCpuAclk (qget(s₁.1 .cpuAclk), eIn₁)).2.2.1
    with ⟨f1, p1, w1, ⟨⟩⟩
  rcases hC2 : (Core.combEval Core.stepCpuAclk (qget(s₂.1 .cpuAclk), eIn₂)).2.2.1
    with ⟨f2, p2, w2, ⟨⟩⟩
  dsimp only at hTap
  have hTap' : f1 = f2 ∧ p1 = p2 := by
    have h1 := hTap.1; have h2 := hTap.2
    rw [hC1, hC2] at h1 h2; exact ⟨h1, h2⟩
  rcases hTap' with ⟨rfl, rfl⟩
  exact stepDebugAclk_pubEq hDbgPub hIdle₁ 0#1 qget(inp₁.debugReset) _ f1 p1 w1 w2 _ _ _ _

/-- **3-Clock-Domain `VexCoreBusStep` Joint-Induction CT Lockstep with Inductive `PairInv`:** -/
theorem bao1xVexCore_ct_joint_lockstep_specInv
    {Pub Sec : Type} {prof : CtProfile} (hRef : prof.Refines .bao1x)
    (img : ByteArray) (baseAddr : BitVec 32)
    (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState 32 → Prop)
    (hCt : ByteIsConstantTimeAt .rv32im prof img baseAddr
      (fun pub => Int64.ofBitVec ((ra pub).zeroExtend 64)) mkInit valid funcPost)
    (pub : Pub) (sec₁ sec₂ : Sec) (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (pol₁ : Bao1xProgGuardPolicy img baseAddr (pc0 pub) (ra pub) (mkInit pub sec₁)
      (funcPost pub sec₁))
    (pol₂ : Bao1xProgGuardPolicy img baseAddr (pc0 pub) (ra pub) (mkInit pub sec₂)
      (funcPost pub sec₂))
    (PairInv : CoreBridge.CoreWithRams → CoreBridge.CoreWithRams → PipeGhost → PipeGhost → Prop)
    (hPairInit : ∀ s₁ s₂ env₁ env₂ g₁ g₂,
      Bao1xCleanCoreEntry (img ++ nopPad16) baseAddr s₁ env₁ (pc0 pub) →
      Bao1xCleanCoreEntry (img ++ nopPad16) baseAddr s₂ env₂ (pc0 pub) →
      FullCoreInv (img ++ nopPad16) baseAddr s₁ env₁ g₁ →
      FullCoreInv (img ++ nopPad16) baseAddr s₂ env₂ g₂ →
      g₁.wbG = none → g₁.memG = none → g₁.exG = none →
      g₂.wbG = none → g₂.memG = none → g₂.exG = none →
      regsAgree32 (qvecGet (cpuRegFile s₁.1).2.2.1) (mkInit pub sec₁).data.regs →
      regsAgree32 (qvecGet (cpuRegFile s₂.1).2.2.1) (mkInit pub sec₂).data.regs →
      PairInv s₁ s₂ g₁ g₂)
    (hPairPres : ∀ (s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams)
      (env₁ env₁' env₂ env₂' : Bao1xBusEnvState) (inp₁ inp₂ : Core.CpuAclkIn.interp)
      (g₁ g₁' g₂ g₂' : PipeGhost) (ks₁ ks₂ : MachineState 32),
      StageRegsPubEq (cpuStages s₁.1) (cpuStages s₂.1) →
      StageRegsPubEq (cpuStages s₁'.1) (cpuStages s₂'.1) →
      qget((coreWbCommit s₁.1) .fire) = qget((coreWbCommit s₂.1) .fire) →
      FullCoreInv (img ++ nopPad16) baseAddr s₁ env₁ g₁ →
      FullCoreInv (img ++ nopPad16) baseAddr s₁' env₁' g₁' →
      FullCoreInv (img ++ nopPad16) baseAddr s₂ env₂ g₂ →
      FullCoreInv (img ++ nopPad16) baseAddr s₂' env₂' g₂' →
      FetchPcLockstepInv s₁ → FetchPcLockstepInv s₂ →
      SpecDecodeBoundInv s₁ g₁ → SpecDecodeBoundInv s₂ g₂ →
      SpecDecodeBoundInv s₁' g₁' →
      PairInv s₁ s₂ g₁ g₂ →
      Bao1xKrakenRel s₁ env₁ g₁ ks₁ → Bao1xKrakenRel s₂ env₂ g₂ ks₂ →
      Eventually (byteStep1 .rv32im img baseAddr)
        (fun st => st.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) ∧ funcPost pub sec₁ st) ks₁ →
      Eventually (byteStep1 .rv32im img baseAddr)
        (fun st => st.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) ∧ funcPost pub sec₂ st) ks₂ →
      CoreBusStep s₁ env₁ inp₁ s₁' env₁' → CoreBusStep s₂ env₂ inp₂ s₂' env₂' →
      qget(inp₁.rst) = 0#1 → qget(inp₂.rst) = 0#1 →
      DebugMooreQuiescent qget(inp₁.dbgMoore) → DebugMooreQuiescent qget(inp₂.dbgMoore) →
      CoreStepGuard (img ++ nopPad16) baseAddr s₁ env₁ g₁ →
      CoreStepGuard (img ++ nopPad16) baseAddr s₂ env₂ g₂ →
      absPc s₁.1 ≠ ra pub → absPc s₂.1 ≠ ra pub →
      (qget((coreWbCommit s₁.1) .fire) = 1#1 →
        ∃ w, g₁.wbG = some w ∧ g₁'.archReg0 = w.applyRegs g₁.archReg0 ∧
          g₁'.archMem0 = w.applyMem g₁.archMem0 ∧ absPc s₁'.1 = w.nextPc) →
      (qget((coreWbCommit s₁.1) .fire) = 0#1 →
        g₁'.archReg0 = g₁.archReg0 ∧ g₁'.archMem0 = g₁.archMem0 ∧ absPc s₁'.1 = absPc s₁.1) →
      (qget((coreWbCommit s₂.1) .fire) = 1#1 →
        ∃ w, g₂.wbG = some w ∧ g₂'.archReg0 = w.applyRegs g₂.archReg0 ∧
          g₂'.archMem0 = w.applyMem g₂.archMem0 ∧ absPc s₂'.1 = w.nextPc) →
      (qget((coreWbCommit s₂.1) .fire) = 0#1 →
        g₂'.archReg0 = g₂.archReg0 ∧ g₂'.archMem0 = g₂.archMem0 ∧ absPc s₂'.1 = absPc s₂.1) →
      PairInv s₁' s₂' g₁' g₂')
    (hSpecExOf : ∀ s₁ s₂ env₁ g₁ g₂,
      StageRegsPubEq (cpuStages s₁.1) (cpuStages s₂.1) →
      FullCoreInv (img ++ nopPad16) baseAddr s₁ env₁ g₁ →
      SpecDecodeBoundInv s₁ g₁ →
      pol₁.ExtraInv s₁ env₁ g₁ → PairInv s₁ s₂ g₁ g₂ →
      SpecExLeakAgree img baseAddr (ra pub) s₁ s₂)
    (vs₁ vs₂ : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env₁ env₂ : Nat → Bao1xBusEnvState)
    (inps₁ inps₂ : Nat → Core.VexCoreIn.interp)
    (t₁ t₂ : Nat)
    (hClean₁ : Bao1xCleanVexEntry (img ++ nopPad16) baseAddr (vs₁ 0) (env₁ 0) (pc0 pub))
    (hClean₂ : Bao1xCleanVexEntry (img ++ nopPad16) baseAddr (vs₂ 0) (env₂ 0) (pc0 pub))
    (hInc₁ : (Fetch.FetchStateRec.ofQ (cpuFetch qget((vs₁ 0).1 .cpuAclk))).inc = 0#1)
    (hInc₂ : (Fetch.FetchStateRec.ofQ (cpuFetch qget((vs₂ 0).1 .cpuAclk))).inc = 0#1)
    (hIcNoErr₁ : ICacheNoTagError (qget((vs₁ 0).1 .cpuAclk), (vs₁ 0).2))
    (hIcNoErr₂ : ICacheNoTagError (qget((vs₂ 0).1 .cpuAclk), (vs₂ 0).2))
    (hPub0 : Bao1xCtVexPubInit (vs₁ 0) (vs₂ 0) (env₁ 0) (env₂ 0))
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size (ra pub))
    (hStep₁ : ∀ k < t₁, VexCoreBusStep (vs₁ k) (env₁ k) (inps₁ k) (vs₁ (k + 1)) (env₁ (k + 1)))
    (hStep₂ : ∀ k < t₂, VexCoreBusStep (vs₂ k) (env₂ k) (inps₂ k) (vs₂ (k + 1)) (env₂ (k + 1)))
    (hTick₁ : ∀ k < t₁, qget((inps₁ k) .ticks.tickAclkPos) = 1#1)
    (hTick₂ : ∀ k < t₂, qget((inps₂ k) .ticks.tickAclkPos) = 1#1)
    (hNoRst₁ : ∀ k < t₁, qget((inps₁ k) .rst) = 0#1)
    (hNoRst₂ : ∀ k < t₂, qget((inps₂ k) .rst) = 0#1)
    (hFcc₁ : ∀ k < t₁,
      qget((vs₁ k).1 .jtagTckPos.flowCcSrc.target) =
        qget((vs₁ k).1 .debugAclk.jtagAclk.flowCcDst.buf0))
    (hFcc₂ : ∀ k < t₂,
      qget((vs₂ k).1 .jtagTckPos.flowCcSrc.target) =
        qget((vs₂ k).1 .debugAclk.jtagAclk.flowCcDst.buf0))
    (hPubIn : Bao1xCtVexPubInputsEq vs₁ vs₂ env₁ env₂ inps₁ inps₂ (min t₁ t₂))
    (hDbgRstEq : ∀ k < min t₁ t₂, qget((inps₁ k) .debugReset) = qget((inps₂ k) .debugReset))
    (hRegs₁ : regsAgree32 (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1)
      (mkInit pub sec₁).data.regs)
    (hMem₁ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₁ 0).1 .cpuAclk)) (env₁ 0).extMem)
      (mkInit pub sec₁).data.dmem)
    (hPc₁ : (mkInit pub sec₁).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hDom₁ : KrakenDmemInM2 (mkInit pub sec₁))
    (hRegs₂ : regsAgree32 (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1)
      (mkInit pub sec₂).data.regs)
    (hMem₂ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₂ 0).1 .cpuAclk)) (env₂ 0).extMem)
      (mkInit pub sec₂).data.dmem)
    (hPc₂ : (mkInit pub sec₂).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hDom₂ : KrakenDmemInM2 (mkInit pub sec₂))
    (hBefore₁ : ∀ k < t₁, absPc qget((vs₁ k).1 .cpuAclk) ≠ ra pub)
    (hat₁ : absPc qget((vs₁ t₁).1 .cpuAclk) = ra pub)
    (hBefore₂ : ∀ k < t₂, absPc qget((vs₂ k).1 .cpuAclk) ≠ ra pub)
    (hat₂ : absPc qget((vs₂ t₂).1 .cpuAclk) = ra pub) :
    let out₁ : Nat → VexCoreOut.interp := fun k =>
      (Core.qVexRiscvCore.stepFn (vs₁ k).1
        (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k)))).2
    let out₂ : Nat → VexCoreOut.interp := fun k =>
      (Core.qVexRiscvCore.stepFn (vs₂ k).1
        (feedRamsToVexCore (vs₂ k).2 (feedVexCoreBusEnv (env₂ k) (inps₂ k)))).2
    t₁ = t₂ ∧
    DebugAclkIdle qget((vs₁ t₁).1 .debugAclk) ∧ DebugAclkIdle qget((vs₂ t₂).1 .debugAclk) ∧
    (env₁ t₁).codeMem = (env₁ 0).codeMem ∧ (env₂ t₂).codeMem = (env₂ 0).codeMem ∧
    coreTimingTrace (fun k => qget((vs₁ k).1 .cpuAclk)) out₁ t₁ =
      coreTimingTrace (fun k => qget((vs₂ k).1 .cpuAclk)) out₂ t₂ ∧
    (∃ ks₁_f ks₂_f,
      funcPost pub sec₁ ks₁_f ∧ funcPost pub sec₂ ks₂_f ∧
      regsAgree32 (qvecGet (cpuRegFile qget((vs₁ t₁).1 .cpuAclk)).2.2.1) ks₁_f.data.regs ∧
      memAgrees32 (applyPendingDbusWrites (cpuDbusAxi qget((vs₁ t₁).1 .cpuAclk)) (env₁ t₁).extMem)
        ks₁_f.data.dmem ∧
      ks₁_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) ∧
      regsAgree32 (qvecGet (cpuRegFile qget((vs₂ t₂).1 .cpuAclk)).2.2.1) ks₂_f.data.regs ∧
      memAgrees32 (applyPendingDbusWrites (cpuDbusAxi qget((vs₂ t₂).1 .cpuAclk)) (env₂ t₂).extMem)
        ks₂_f.data.dmem ∧
      ks₂_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64)) := by
  let ra64 : Int64 := Int64.ofBitVec ((ra pub).zeroExtend 64)
  have hCtBao := ByteIsConstantTimeAt.of_refines hRef hCt
  obtain ⟨pubLeak, _, hPubLeak⟩ := hCtBao
  have hev₁₀ := hPubLeak pub sec₁ [] hv₁
  have hev₂₀ := hPubLeak pub sec₂ [] hv₂
  simp only [List.nil_append] at hev₁₀ hev₂₀
  let s₁ : Nat → CoreBridge.CoreWithRams := fun k => (qget((vs₁ k).1 .cpuAclk), (vs₁ k).2)
  let s₂ : Nat → CoreBridge.CoreWithRams := fun k => (qget((vs₂ k).1 .cpuAclk), (vs₂ k).2)
  let cpuInps₁ : Nat → Core.CpuAclkIn.interp := fun k =>
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs₁ k).1 .debugAclk)
    let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := inps₁ k
    (rst, rv, irq, ib, db, sr, dbgMoore, qget((vs₁ k).1 .jtagTckNeg.tdoReg), ())
  let cpuInps₂ : Nat → Core.CpuAclkIn.interp := fun k =>
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs₂ k).1 .debugAclk)
    let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := inps₂ k
    (rst, rv, irq, ib, db, sr, dbgMoore, qget((vs₂ k).1 .jtagTckNeg.tdoReg), ())
  let out₁ : Nat → VexCoreOut.interp := fun k =>
    (Core.qVexRiscvCore.stepFn (vs₁ k).1
      (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k)))).2
  let out₂ : Nat → VexCoreOut.interp := fun k =>
    (Core.qVexRiscvCore.stepFn (vs₂ k).1
      (feedRamsToVexCore (vs₂ k).2 (feedVexCoreBusEnv (env₂ k) (inps₂ k)))).2
  let m := min t₁ t₂
  have hInv : ∀ k ≤ m,
      ∃ g₁ g₂ ks₁ ks₂ kPref,
        DebugAclkIdle qget((vs₁ k).1 .debugAclk) ∧
        DebugAclkIdle qget((vs₂ k).1 .debugAclk) ∧
        DebugAclkPubEq qget((vs₁ k).1 .debugAclk) qget((vs₂ k).1 .debugAclk) ∧
        qget((vs₁ k).1 .jtagTckPos) = qget((vs₂ k).1 .jtagTckPos) ∧
        (env₁ k).codeMem = (env₁ 0).codeMem ∧ (env₂ k).codeMem = (env₂ 0).codeMem ∧
        FullCoreInv (img ++ nopPad16) baseAddr (s₁ k) (env₁ k) g₁ ∧
        FullCoreInv (img ++ nopPad16) baseAddr (s₂ k) (env₂ k) g₂ ∧
        FetchPcLockstepInv (s₁ k) ∧ FetchPcLockstepInv (s₂ k) ∧
        SpecDecodeBoundInv (s₁ k) g₁ ∧ SpecDecodeBoundInv (s₂ k) g₂ ∧
        (k < t₁ → pol₁.ExtraInv (s₁ k) (env₁ k) g₁) ∧
        (k < t₂ → pol₂.ExtraInv (s₂ k) (env₂ k) g₂) ∧
        PairInv (s₁ k) (s₂ k) g₁ g₂ ∧
        ExBareInv (s₁ k) ∧
        qget((cpuMmu (s₁ k).1) .ptw.rsp.valid) = 0#1 ∧
        CorePubStateEq (s₁ k) (env₁ k) (s₂ k) (env₂ k) ∧
        Bao1xKrakenRel (s₁ k) (env₁ k) g₁ ks₁ ∧
        Bao1xKrakenRel (s₂ k) (env₂ k) g₂ ks₂ ∧
        KrakenDmemInM2 ks₁ ∧ KrakenDmemInM2 ks₂ ∧
        Eventually (byteStepCT .rv32im .bao1x img baseAddr)
          (fun st => st.ms.pc = ra64 ∧ funcPost pub sec₁ st.ms ∧ st.leak = pubLeak pub)
          ⟨ks₁, kPref⟩ ∧
        Eventually (byteStepCT .rv32im .bao1x img baseAddr)
          (fun st => st.ms.pc = ra64 ∧ funcPost pub sec₂ st.ms ∧ st.leak = pubLeak pub)
          ⟨ks₂, kPref⟩ ∧
        (∀ j < k, coreTimingObsOfCoreOut (s₁ j).1 (out₁ j) =
          coreTimingObsOfCoreOut (s₂ j).1 (out₂ j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨g₁₀, hF₁₀, hWb₁, hMm₁, hEx₁, hA₁₀⟩ :=
        fullCoreInv_of_cleanEntry (img ++ nopPad16) baseAddr (s₁ 0) (env₁ 0) (pc0 pub)
          hClean₁.coreClean hIcNoErr₁
      obtain ⟨g₂₀, hF₂₀, hWb₂, hMm₂, hEx₂, hA₂₀⟩ :=
        fullCoreInv_of_cleanEntry (img ++ nopPad16) baseAddr (s₂ 0) (env₂ 0) (pc0 pub)
          hClean₂.coreClean hIcNoErr₂
      have hR₁₀ : Bao1xKrakenRel (s₁ 0) (env₁ 0) g₁₀ (mkInit pub sec₁) :=
        { regsEq := hF₁₀.pipe.archReg0Eq.symm ▸ hRegs₁
          memEq  := hF₁₀.pipe.archMem0Eq.symm ▸ hMem₁
          pcEq   := hA₁₀.symm ▸ hPc₁
          x0Zero := regsAgree32_x0_ct (hF₁₀.pipe.archReg0Eq.symm ▸ hRegs₁) }
      have hR₂₀ : Bao1xKrakenRel (s₂ 0) (env₂ 0) g₂₀ (mkInit pub sec₂) :=
        { regsEq := hF₂₀.pipe.archReg0Eq.symm ▸ hRegs₂
          memEq  := hF₂₀.pipe.archMem0Eq.symm ▸ hMem₂
          pcEq   := hA₂₀.symm ▸ hPc₂
          x0Zero := regsAgree32_x0_ct (hF₂₀.pipe.archReg0Eq.symm ▸ hRegs₂) }
      exact ⟨g₁₀, g₂₀, mkInit pub sec₁, mkInit pub sec₂, [],
        hClean₁.debugIdle, hClean₂.debugIdle, DebugAclkPubEq.of_eq hPub0.vexPub.debugAclkEq,
        hPub0.vexPub.jtagTckPosEq, rfl, rfl, hF₁₀, hF₂₀,
        fetchPcLockstepInv_of_cleanEntry hClean₁.coreClean hInc₁,
        fetchPcLockstepInv_of_cleanEntry hClean₂.coreClean hInc₂,
        specDecodeBoundInv_of_cleanEntry hMm₁, specDecodeBoundInv_of_cleanEntry hMm₂,
        fun _ => pol₁.init_extra (s₁ 0) (env₁ 0) g₁₀ hClean₁.coreClean hInc₁ hF₁₀
          hWb₁ hMm₁ hEx₁ hA₁₀ hR₁₀,
        fun _ => pol₂.init_extra (s₂ 0) (env₂ 0) g₂₀ hClean₂.coreClean hInc₂ hF₂₀
          hWb₂ hMm₂ hEx₂ hA₂₀ hR₂₀,
        hPairInit (s₁ 0) (s₂ 0) (env₁ 0) (env₂ 0) g₁₀ g₂₀ hClean₁.coreClean hClean₂.coreClean
          hF₁₀ hF₂₀ hWb₁ hMm₁ hEx₁ hWb₂ hMm₂ hEx₂ hRegs₁ hRegs₂,
        exBareInv_of_cleanEntry hClean₁.coreClean, hPub0.ptwRsp0, hPub0.vexPub.corePub,
        hR₁₀, hR₂₀, hDom₁, hDom₂, hev₁₀, hev₂₀, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hle
      have hlt : k < m := Nat.lt_of_succ_le hle
      have hlt₁ : k < t₁ := Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
      have hlt₂ : k < t₂ := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
      obtain ⟨g₁, g₂, ks₁, ks₂, kPref, hIdle₁, hIdle₂, hDbgPubK, hJtpK, hCode₁, hCode₂,
        hF₁, hF₂, hLk₁, hLk₂, hSp₁, hSp₂, hExt₁, hExt₂, hPairK,
        hExB₁, hRsp0, hPubK, hR₁, hR₂, hD₁, hD₂, hev₁K, hev₂K, hObsPrev⟩ :=
        ih (Nat.le_of_lt hlt)
      have hDec₁ := vexCoreBusStep_to_coreBusStep_noEbOn (vs₁ k) (vs₁ (k + 1)) (env₁ k)
        (env₁ (k + 1)) (inps₁ k) hIdle₁ (hTick₁ k hlt₁) (hFcc₁ k hlt₁)
        hF₁.pipe.bareMMode.coreInv.2.2.2.2.2.2.2.2.2 (hStep₁ k hlt₁)
      have hDec₂ := vexCoreBusStep_to_coreBusStep_noEbOn (vs₂ k) (vs₂ (k + 1)) (env₂ k)
        (env₂ (k + 1)) (inps₂ k) hIdle₂ (hTick₂ k hlt₂) (hFcc₂ k hlt₂)
        hF₂.pipe.bareMMode.coreInv.2.2.2.2.2.2.2.2.2 (hStep₂ k hlt₂)
      have hev1₁ : Eventually (byteStep1 .rv32im img baseAddr)
          (fun st => st.pc = ra64 ∧ funcPost pub sec₁ st) ks₁ := by
        rw [← eventually_byteStepCT_erasure_iff .rv32im .bao1x img baseAddr ks₁ kPref]
        exact eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩) hev₁K
      have hev1₂ : Eventually (byteStep1 .rv32im img baseAddr)
          (fun st => st.pc = ra64 ∧ funcPost pub sec₂ st) ks₂ := by
        rw [← eventually_byteStepCT_erasure_iff .rv32im .bao1x img baseAddr ks₂ kPref]
        exact eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩) hev₂K
      have hG₁ := pol₁.guard_of_inv (s₁ k) (env₁ k) g₁ ks₁ hF₁ hLk₁ hSp₁ (hExt₁ hlt₁)
        hR₁ hD₁ hev1₁ (hBefore₁ k hlt₁)
      have hG₂ := pol₂.guard_of_inv (s₂ k) (env₂ k) g₂ ks₂ hF₂ hLk₂ hSp₂ (hExt₂ hlt₂)
        hR₂ hD₂ hev1₂ (hBefore₂ k hlt₂)
      obtain ⟨g₁', hF₁', hCm₁, hSt₁⟩ := fullCoreInv_preserve (img ++ nopPad16) baseAddr
        (s₁ k) (s₁ (k + 1)) (env₁ k) (env₁ (k + 1)) (cpuInps₁ k) g₁ hF₁ hDec₁.2.2
        (hNoRst₁ k hlt₁) hDec₁.2.1 hG₁.decInImg hG₁.decAccessOk hG₁.decUnusedReg
        hG₁.fullWord hG₁.btfnAligned
      obtain ⟨g₂', hF₂', hCm₂, hSt₂⟩ := fullCoreInv_preserve (img ++ nopPad16) baseAddr
        (s₂ k) (s₂ (k + 1)) (env₂ k) (env₂ (k + 1)) (cpuInps₂ k) g₂ hF₂ hDec₂.2.2
        (hNoRst₂ k hlt₂) hDec₂.2.1 hG₂.decInImg hG₂.decAccessOk hG₂.decUnusedReg
        hG₂.fullWord hG₂.btfnAligned
      have hLS₁ := fetchLockstep_and_specBound_preserve hF₁ hF₁' hLk₁ hDec₁.2.2
        (hNoRst₁ k hlt₁) hDec₁.2.1 hG₁.decInImg hG₁.btfnAligned
      have hLS₂ := fetchLockstep_and_specBound_preserve hF₂ hF₂' hLk₂ hDec₂.2.2
        (hNoRst₂ k hlt₂) hDec₂.2.1 hG₂.decInImg hG₂.btfnAligned
      have hExB₁' := exBareInv_preserve hExB₁ hF₁.pipe.bareMMode hDec₁.2.2 (hNoRst₁ k hlt₁)
        hDec₁.2.1 (fun h1 h2 => (hG₁.decInImg h1 h2).2.2)
      have hRsp0' := ptwRspValid_zero_preserve hF₁.pipe.bareMMode hRsp0 hDec₁.2.2
        (hNoRst₁ k hlt₁) hDec₁.2.1
      have hJtpNext : qget((vs₁ (k + 1)).1 .jtagTckPos) = qget((vs₂ (k + 1)).1 .jtagTckPos) := by
        rw [(hStep₁ k hlt₁).1.1, (hStep₂ k hlt₂).1.1]
        exact qVexRiscvCore_stepFn_jtagPos_eq _ _ _ _ hDbgPubK hJtpK (hPubIn.ticksEq k hlt)
          (hTick₁ k hlt₁) (hPubIn.jtagEq k hlt)
      have hDbgPubNext := debugAclkPubEq_of_vexStep hIdle₁ hDbgPubK hJtpK hPubK
        (hStep₁ k hlt₁) (hStep₂ k hlt₂) (hTick₁ k hlt₁) (hTick₂ k hlt₂)
        (hNoRst₁ k hlt₁) (hNoRst₂ k hlt₂) (hDbgRstEq k hlt)
      have hOutEq₁ : out₁ k = (cpuAclkStepFn (s₁ k).1 (feedRamsToCpuAclk (s₁ k).2
          (feedCoreBusEnv (env₁ k) (cpuInps₁ k)))).2 := by
        dsimp only [out₁, s₁, cpuInps₁]; rw [qVexRiscvCore_stepFn_eq]; rfl
      have hOutEq₂ : out₂ k = (cpuAclkStepFn (s₂ k).1 (feedRamsToCpuAclk (s₂ k).2
          (feedCoreBusEnv (env₂ k) (cpuInps₂ k)))).2 := by
        dsimp only [out₂, s₂, cpuInps₂]; rw [qVexRiscvCore_stepFn_eq]; rfl
      have hGod0 : (cpuInps₁ k).2.2.2.2.2.2.1.1.2.2.1 = 0#1 := by
        have hZ := hDec₁.2.1.1
        change (cpuInps₁ k).2.2.2.2.2.2.1.1 = (0#1, 0#1, 0#1, 0#1, 0#1, ()) at hZ; rw [hZ]
      have hSpecExK := hSpecExOf (s₁ k) (s₂ k) (env₁ k) g₁ g₂
        hPubK.stagesEq hF₁ hSp₁ (hExt₁ hlt₁) hPairK
      have hExLeak := exLeak_of_ct_pipeline hM2 hRaOut hPubK
        (pipeGhostInv_append_left hF₁.pipe) (pipeGhostInv_append_left hF₂.pipe)
        hR₁ hR₂ hev₁K hev₂K (hBefore₁ k hlt₁) hSpecExK
      obtain ⟨hPubNext, hObsCoreK⟩ := coreBusStep_pubStateEq_lockstep hPubK hF₁.pipe.bareMMode
        hF₂.pipe.bareMMode hRsp0 (hNoRst₁ k hlt₁) (hNoRst₂ k hlt₂)
        (hPubIn.rvEq k hlt) (hPubIn.irqEq k hlt) hDbgPubK.moore_eq hGod0
        (by rw [← hOutEq₁]; exact hPubIn.rdwEq k hlt)
        hExB₁ (memBare_of_fullCoreInv hF₁) hExLeak hDec₁.2.2 hDec₂.2.2
      have hObsK : coreTimingObsOfCoreOut (s₁ k).1 (out₁ k) =
          coreTimingObsOfCoreOut (s₂ k).1 (out₂ k) := by
        rw [hOutEq₁, hOutEq₂]; exact hObsCoreK
      have hObsAll : ∀ j < k + 1, coreTimingObsOfCoreOut (s₁ j).1 (out₁ j) =
          coreTimingObsOfCoreOut (s₂ j).1 (out₂ j) := fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
        · exact hObsPrev j hjlt
        · exact hObsK
      have hFireEq : qget((coreWbCommit (s₁ k).1) .fire) = qget((coreWbCommit (s₂ k).1) .fire) :=
        congrArg CoreTimingObs.wbFire hObsCoreK
      have hExt₁' : k + 1 < t₁ → pol₁.ExtraInv (s₁ (k + 1)) (env₁ (k + 1)) g₁' := fun hlt' =>
        pol₁.preserve_extra (s₁ k) (s₁ (k + 1)) (env₁ k) (env₁ (k + 1)) (cpuInps₁ k) g₁ g₁' ks₁
          hF₁ hF₁' hLk₁ hLS₁.1 hSp₁ hLS₁.2.1 (hExt₁ hlt₁) hR₁ hD₁ hev1₁ hDec₁.2.2
          (hNoRst₁ k hlt₁) hDec₁.2.1 hG₁ (hBefore₁ k hlt₁) (hBefore₁ (k + 1) hlt') hCm₁ hSt₁
      have hExt₂' : k + 1 < t₂ → pol₂.ExtraInv (s₂ (k + 1)) (env₂ (k + 1)) g₂' := fun hlt' =>
        pol₂.preserve_extra (s₂ k) (s₂ (k + 1)) (env₂ k) (env₂ (k + 1)) (cpuInps₂ k) g₂ g₂' ks₂
          hF₂ hF₂' hLk₂ hLS₂.1 hSp₂ hLS₂.2.1 (hExt₂ hlt₂) hR₂ hD₂ hev1₂ hDec₂.2.2
          (hNoRst₂ k hlt₂) hDec₂.2.1 hG₂ (hBefore₂ k hlt₂) (hBefore₂ (k + 1) hlt') hCm₂ hSt₂
      have hPairNext := hPairPres (s₁ k) (s₁ (k + 1)) (s₂ k) (s₂ (k + 1)) (env₁ k) (env₁ (k + 1))
        (env₂ k) (env₂ (k + 1)) (cpuInps₁ k) (cpuInps₂ k) g₁ g₁' g₂ g₂' ks₁ ks₂
        hPubK.stagesEq hPubNext.stagesEq hFireEq hF₁ hF₁' hF₂ hF₂' hLk₁ hLk₂ hSp₁ hSp₂ hLS₁.2.1
        hPairK hR₁ hR₂ hev1₁ hev1₂ hDec₁.2.2 hDec₂.2.2 (hNoRst₁ k hlt₁) (hNoRst₂ k hlt₂)
        hDec₁.2.1 hDec₂.2.1 hG₁ hG₂ (hBefore₁ k hlt₁) (hBefore₂ k hlt₂) hCm₁ hSt₁ hCm₂ hSt₂
      have hCode₁' : (env₁ (k + 1)).codeMem = (env₁ 0).codeMem := by
        rw [hDec₁.2.2.2]; exact hCode₁
      have hCode₂' : (env₂ (k + 1)).codeMem = (env₂ 0).codeMem := by
        rw [hDec₂.2.2.2]; exact hCode₂
      have hDecNoExc₁ : (Fetch.FetchStateRec.ofQ (cpuFetch (s₁ k).1)).s2Valid = 1#1 →
          qget((icDecode (cpuICache (s₁ k).1)) .hitValid) = 1#1 →
          IsBareMModeRv32imInst qget((icDecode (cpuICache (s₁ k).1)) .fetchData) :=
        fun h1 h2 => (hG₁.decInImg h1 h2).2.2
      have hDecNoExc₂ : (Fetch.FetchStateRec.ofQ (cpuFetch (s₂ k).1)).s2Valid = 1#1 →
          qget((icDecode (cpuICache (s₂ k).1)) .hitValid) = 1#1 →
          IsBareMModeRv32imInst qget((icDecode (cpuICache (s₂ k).1)) .fetchData) :=
        fun h1 h2 => (hG₂.decInImg h1 h2).2.2
      rcases bv1_cases qget((coreWbCommit (s₁ k).1) .fire) with hF0 | hF1
      · have hR₁' := coreBusStep_stutter_preserves_kraken_rel img baseAddr (s₁ k) (s₁ (k + 1))
          (env₁ k) (env₁ (k + 1)) (cpuInps₁ k) g₁ g₁' ks₁
          (pipeGhostInv_append_left hF₁.pipe) (pipeGhostInv_append_left hF₁'.pipe)
          hDec₁.2.2 (hNoRst₁ k hlt₁) hDec₁.2.1 hF0 hDecNoExc₁
          hF₁'.pipe.bareMMode.hadExcZero hF₁'.pipe.bareMMode.excValidsZero hR₁
        have hR₂' := coreBusStep_stutter_preserves_kraken_rel img baseAddr (s₂ k) (s₂ (k + 1))
          (env₂ k) (env₂ (k + 1)) (cpuInps₂ k) g₂ g₂' ks₂
          (pipeGhostInv_append_left hF₂.pipe) (pipeGhostInv_append_left hF₂'.pipe)
          hDec₂.2.2 (hNoRst₂ k hlt₂) hDec₂.2.1 (hFireEq.symm.trans hF0) hDecNoExc₂
          hF₂'.pipe.bareMMode.hadExcZero hF₂'.pipe.bareMMode.excValidsZero hR₂
        exact ⟨g₁', g₂', ks₁, ks₂, kPref, hDec₁.1, hDec₂.1, hDbgPubNext, hJtpNext,
          hCode₁', hCode₂', hF₁', hF₂', hLS₁.1, hLS₂.1, hLS₁.2.1, hLS₂.2.1,
          hExt₁', hExt₂', hPairNext, hExB₁', hRsp0', hPubNext,
          hR₁', hR₂', hD₁, hD₂, hev₁K, hev₂K, hObsAll⟩
      · have hKs₁Ne : ks₁.pc ≠ ra64 := hR₁.pcEq ▸ int64_zeroExtend_ne_ct (hBefore₁ k hlt₁)
        have hKs₂Ne : ks₂.pc ≠ ra64 := hR₂.pcEq ▸ int64_zeroExtend_ne_ct (hBefore₂ k hlt₂)
        have hRng₁ : AddrInRange baseAddr img.size (absPc (s₁ k).1) :=
          addrInRange_of_pcInImage_ct (hR₁.pcEq ▸ pcInImage_of_eventually_ct_ne hev₁K hKs₁Ne)
        have hRng₂ : AddrInRange baseAddr img.size (absPc (s₂ k).1) :=
          addrInRange_of_pcInImage_ct (hR₂.pcEq ▸ pcInImage_of_eventually_ct_ne hev₂K hKs₂Ne)
        have hΔ := byteStepDelta_eq_of_eventually_ct hev₁K hev₂K hKs₁Ne
        obtain ⟨mid₁, hSt₁CT, hCont₁⟩ := step_of_eventually_ct_ne hev₁K hKs₁Ne
        obtain ⟨mid₂, hSt₂CT, hCont₂⟩ := step_of_eventually_ct_ne hev₂K hKs₂Ne
        obtain ⟨ks₁', ⟨hMid₁, hD₁'⟩, hR₁'⟩ := coreBusStep_commit_refines_kraken_byteStep1
          img baseAddr (s₁ k) (s₁ (k + 1)) (env₁ k) (env₁ (k + 1)) (cpuInps₁ k) g₁ g₁' ks₁
          (fun ms' => mid₁ ⟨ms', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks₁⟩ ∧
            KrakenDmemInM2 ms')
          hM2 (pipeGhostInv_append_left hF₁.pipe) (pipeGhostInv_append_left hF₁'.pipe)
          hDec₁.2.2 (hNoRst₁ k hlt₁) hDec₁.2.1 hF1 hDecNoExc₁
          hF₁'.pipe.bareMMode.hadExcZero hF₁'.pipe.bareMMode.excValidsZero hRng₁ hR₁
          (byteStep1_preserves_dmemInM2 hD₁
            ((byteStepCT_iff_byteStep1_delta .rv32im .bao1x img baseAddr ⟨ks₁, kPref⟩ mid₁).mp
              hSt₁CT))
        obtain ⟨ks₂', ⟨hMid₂, hD₂'⟩, hR₂'⟩ := coreBusStep_commit_refines_kraken_byteStep1
          img baseAddr (s₂ k) (s₂ (k + 1)) (env₂ k) (env₂ (k + 1)) (cpuInps₂ k) g₂ g₂' ks₂
          (fun ms' => mid₂ ⟨ms', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks₂⟩ ∧
            KrakenDmemInM2 ms')
          hM2 (pipeGhostInv_append_left hF₂.pipe) (pipeGhostInv_append_left hF₂'.pipe)
          hDec₂.2.2 (hNoRst₂ k hlt₂) hDec₂.2.1 (hFireEq.symm.trans hF1) hDecNoExc₂
          hF₂'.pipe.bareMMode.hadExcZero hF₂'.pipe.bareMMode.excValidsZero hRng₂ hR₂
          (byteStep1_preserves_dmemInM2 hD₂
            ((byteStepCT_iff_byteStep1_delta .rv32im .bao1x img baseAddr ⟨ks₂, kPref⟩ mid₂).mp
              hSt₂CT))
        have hev₂' := hCont₂ _ hMid₂
        rw [← hΔ] at hev₂'
        exact ⟨g₁', g₂', ks₁', ks₂', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks₁,
          hDec₁.1, hDec₂.1, hDbgPubNext, hJtpNext, hCode₁', hCode₂',
          hF₁', hF₂', hLS₁.1, hLS₂.1, hLS₁.2.1, hLS₂.2.1,
          hExt₁', hExt₂', hPairNext, hExB₁', hRsp0', hPubNext,
          hR₁', hR₂', hD₁', hD₂', hCont₁ _ hMid₁, hev₂', hObsAll⟩
  have hTeq : t₁ = t₂ :=
    Classical.byContradiction fun hne => by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPubM, _⟩ :=
          hInv t₁ (by omega)
        exact hBefore₂ t₁ hlt ((absPc_eq_of_corePubStateEq hPubM).symm.trans hat₁)
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPubM, _⟩ :=
          hInv t₂ (by omega)
        exact hBefore₁ t₂ hgt ((absPc_eq_of_corePubStateEq hPubM).trans hat₂)
  subst hTeq
  obtain ⟨g₁T, g₂T, ks₁F, ks₂F, kPrefT, hId₁T, hId₂T, _, _, hCode₁T, hCode₂T,
    hF₁T, hF₂T, _, _, _, _, _, _, _, _, _, _, hR₁T, hR₂T, _, _, hev₁T, hev₂T, hObsT⟩ :=
    hInv t₁ (by omega)
  have hPc₁F : ks₁F.pc = ra64 := by rw [hR₁T.pcEq, hat₁]
  have hPc₂F : ks₂F.pc = ra64 := by rw [hR₂T.pcEq, hat₂]
  have hOut := not_pcInImage_of_raOutside32_ct hRaOut
  have hPost₁ : funcPost pub sec₁ ks₁F :=
    (byte_eventually_ct_sound_at_ra (cfg := .rv32im)
      (P := fun st => funcPost pub sec₁ st.ms ∧ st.leak = pubLeak pub)
      hOut hev₁T (.refl _) hPc₁F).1
  have hPost₂ : funcPost pub sec₂ ks₂F :=
    (byte_eventually_ct_sound_at_ra (cfg := .rv32im)
      (P := fun st => funcPost pub sec₂ st.ms ∧ st.leak = pubLeak pub)
      hOut hev₂T (.refl _) hPc₂F).1
  exact ⟨rfl, hId₁T, hId₂T, hCode₁T, hCode₂T, coreTimingTrace_eq_of_pw hObsT,
    ⟨ks₁F, ks₂F, hPost₁, hPost₂,
     hF₁T.pipe.archReg0Eq ▸ hR₁T.regsEq, hF₁T.pipe.archMem0Eq ▸ hR₁T.memEq, hPc₁F,
     hF₂T.pipe.archReg0Eq ▸ hR₂T.regsEq, hF₂T.pipe.archMem0Eq ▸ hR₂T.memEq, hPc₂F⟩⟩

set_option maxHeartbeats 600000 in
/-- **Whole-Chip `11,548`-FF `QuartzChipClosedRun` Joint-Induction CT Lockstep with `PairInv`:** -/
theorem baochip1xQuartz_ct_joint_lockstep_specInv
    {Pub Sec : Type} {prof : CtProfile} (hRef : prof.Refines .bao1x)
    (img : ByteArray) (baseAddr : BitVec 32)
    (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState 32 → Prop)
    (hCt : ByteIsConstantTimeAt .rv32im prof img baseAddr
      (fun pub => Int64.ofBitVec ((ra pub).zeroExtend 64)) mkInit valid funcPost)
    (pub : Pub) (sec₁ sec₂ : Sec) (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (pol₁ : Bao1xProgGuardPolicy img baseAddr (pc0 pub) (ra pub) (mkInit pub sec₁)
      (funcPost pub sec₁))
    (pol₂ : Bao1xProgGuardPolicy img baseAddr (pc0 pub) (ra pub) (mkInit pub sec₂)
      (funcPost pub sec₂))
    (PairInv : CoreBridge.CoreWithRams → CoreBridge.CoreWithRams → PipeGhost → PipeGhost → Prop)
    (hPairInit : ∀ s₁ s₂ env₁ env₂ g₁ g₂,
      Bao1xCleanCoreEntry (img ++ nopPad16) baseAddr s₁ env₁ (pc0 pub) →
      Bao1xCleanCoreEntry (img ++ nopPad16) baseAddr s₂ env₂ (pc0 pub) →
      FullCoreInv (img ++ nopPad16) baseAddr s₁ env₁ g₁ →
      FullCoreInv (img ++ nopPad16) baseAddr s₂ env₂ g₂ →
      g₁.wbG = none → g₁.memG = none → g₁.exG = none →
      g₂.wbG = none → g₂.memG = none → g₂.exG = none →
      regsAgree32 (qvecGet (cpuRegFile s₁.1).2.2.1) (mkInit pub sec₁).data.regs →
      regsAgree32 (qvecGet (cpuRegFile s₂.1).2.2.1) (mkInit pub sec₂).data.regs →
      PairInv s₁ s₂ g₁ g₂)
    (hPairPres : ∀ (s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams)
      (env₁ env₁' env₂ env₂' : Bao1xBusEnvState) (inp₁ inp₂ : Core.CpuAclkIn.interp)
      (g₁ g₁' g₂ g₂' : PipeGhost) (ks₁ ks₂ : MachineState 32),
      StageRegsPubEq (cpuStages s₁.1) (cpuStages s₂.1) →
      StageRegsPubEq (cpuStages s₁'.1) (cpuStages s₂'.1) →
      qget((coreWbCommit s₁.1) .fire) = qget((coreWbCommit s₂.1) .fire) →
      FullCoreInv (img ++ nopPad16) baseAddr s₁ env₁ g₁ →
      FullCoreInv (img ++ nopPad16) baseAddr s₁' env₁' g₁' →
      FullCoreInv (img ++ nopPad16) baseAddr s₂ env₂ g₂ →
      FullCoreInv (img ++ nopPad16) baseAddr s₂' env₂' g₂' →
      FetchPcLockstepInv s₁ → FetchPcLockstepInv s₂ →
      SpecDecodeBoundInv s₁ g₁ → SpecDecodeBoundInv s₂ g₂ →
      SpecDecodeBoundInv s₁' g₁' →
      PairInv s₁ s₂ g₁ g₂ →
      Bao1xKrakenRel s₁ env₁ g₁ ks₁ → Bao1xKrakenRel s₂ env₂ g₂ ks₂ →
      Eventually (byteStep1 .rv32im img baseAddr)
        (fun st => st.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) ∧ funcPost pub sec₁ st) ks₁ →
      Eventually (byteStep1 .rv32im img baseAddr)
        (fun st => st.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) ∧ funcPost pub sec₂ st) ks₂ →
      CoreBusStep s₁ env₁ inp₁ s₁' env₁' → CoreBusStep s₂ env₂ inp₂ s₂' env₂' →
      qget(inp₁.rst) = 0#1 → qget(inp₂.rst) = 0#1 →
      DebugMooreQuiescent qget(inp₁.dbgMoore) → DebugMooreQuiescent qget(inp₂.dbgMoore) →
      CoreStepGuard (img ++ nopPad16) baseAddr s₁ env₁ g₁ →
      CoreStepGuard (img ++ nopPad16) baseAddr s₂ env₂ g₂ →
      absPc s₁.1 ≠ ra pub → absPc s₂.1 ≠ ra pub →
      (qget((coreWbCommit s₁.1) .fire) = 1#1 →
        ∃ w, g₁.wbG = some w ∧ g₁'.archReg0 = w.applyRegs g₁.archReg0 ∧
          g₁'.archMem0 = w.applyMem g₁.archMem0 ∧ absPc s₁'.1 = w.nextPc) →
      (qget((coreWbCommit s₁.1) .fire) = 0#1 →
        g₁'.archReg0 = g₁.archReg0 ∧ g₁'.archMem0 = g₁.archMem0 ∧ absPc s₁'.1 = absPc s₁.1) →
      (qget((coreWbCommit s₂.1) .fire) = 1#1 →
        ∃ w, g₂.wbG = some w ∧ g₂'.archReg0 = w.applyRegs g₂.archReg0 ∧
          g₂'.archMem0 = w.applyMem g₂.archMem0 ∧ absPc s₂'.1 = w.nextPc) →
      (qget((coreWbCommit s₂.1) .fire) = 0#1 →
        g₂'.archReg0 = g₂.archReg0 ∧ g₂'.archMem0 = g₂.archMem0 ∧ absPc s₂'.1 = absPc s₂.1) →
      PairInv s₁' s₂' g₁' g₂')
    (hSpecExOf : ∀ s₁ s₂ env₁ g₁ g₂,
      StageRegsPubEq (cpuStages s₁.1) (cpuStages s₂.1) →
      FullCoreInv (img ++ nopPad16) baseAddr s₁ env₁ g₁ →
      SpecDecodeBoundInv s₁ g₁ →
      pol₁.ExtraInv s₁ env₁ g₁ → PairInv s₁ s₂ g₁ g₂ →
      SpecExLeakAgree img baseAddr (ra pub) s₁ s₂)
    (q0₁ q0₂ : Baochip1xState.interp)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState)
    (t₁ t₂ : Nat)
    (hClean₁ : Bao1xCleanChipEntry (img ++ nopPad16) baseAddr
      (q0₁, ramTrace₁ 0) (envTrace₁ 0) (pc0 pub))
    (hClean₂ : Bao1xCleanChipEntry (img ++ nopPad16) baseAddr
      (q0₂, ramTrace₂ 0) (envTrace₂ 0) (pc0 pub))
    (hInc₁ : (Fetch.FetchStateRec.ofQ (cpuFetch qget(q0₁.vexCore.cpuAclk))).inc = 0#1)
    (hInc₂ : (Fetch.FetchStateRec.ofQ (cpuFetch qget(q0₂.vexCore.cpuAclk))).inc = 0#1)
    (hIcNoErr₁ : ICacheNoTagError (qget(q0₁.vexCore.cpuAclk), (ramTrace₁ 0).cache))
    (hIcNoErr₂ : ICacheNoTagError (qget(q0₂.vexCore.cpuAclk), (ramTrace₂ 0).cache))
    (hPub0 : Bao1xCtChipPubInit (q0₁, ramTrace₁ 0) (q0₂, ramTrace₂ 0) (envTrace₁ 0) (envTrace₂ 0))
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size (ra pub))
    (hPins₁ : Bao1xCleanPinSchedule inputs₁ t₁)
    (hPins₂ : Bao1xCleanPinSchedule inputs₂ t₂)
    (hRun₁ : QuartzChipClosedRun q0₁ inputs₁ ramTrace₁ envTrace₁ t₁)
    (hRun₂ : QuartzChipClosedRun q0₂ inputs₂ ramTrace₂ envTrace₂ t₂)
    (hCoup₁ : ChipM2FabricCoupled q0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ t₁)
    (hCoup₂ : ChipM2FabricCoupled q0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ t₂)
    (hPubIn : Bao1xCtChipPubInputsEq q0₁ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂))
    (hFcc₁ : ∀ k < t₁,
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _st := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hFcc₂ : ∀ k < t₂,
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      let _st := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hRegs₁ : regsAgree32 (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1)
      (mkInit pub sec₁).data.regs)
    (hMem₁ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₁.vexCore.cpuAclk)) (envTrace₁ 0).extMem)
      (mkInit pub sec₁).data.dmem)
    (hPc₁ : (mkInit pub sec₁).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hDom₁ : KrakenDmemInM2 (mkInit pub sec₁))
    (hRegs₂ : regsAgree32 (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1)
      (mkInit pub sec₂).data.regs)
    (hMem₂ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₂.vexCore.cpuAclk)) (envTrace₂ 0).extMem)
      (mkInit pub sec₂).data.dmem)
    (hPc₂ : (mkInit pub sec₂).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hDom₂ : KrakenDmemInM2 (mkInit pub sec₂))
    (hBefore₁ : ∀ k < t₁,
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k) .vexCore.cpuAclk) ≠ ra pub)
    (hat₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t₁) .vexCore.cpuAclk) = ra pub)
    (hBefore₂ : ∀ k < t₂,
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k) .vexCore.cpuAclk) ≠ ra pub)
    (hat₂ :
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t₂) .vexCore.cpuAclk) = ra pub) :
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let _st₁T := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t₁
    let _st₂T := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t₂
    t₁ = t₂ ∧
    DebugAclkIdle qget(_st₁T.vexCore.debugAclk) ∧
    DebugAclkIdle qget(_st₂T.vexCore.debugAclk) ∧
    qget(_st₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    qget(_st₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    quartzChipTimingTrace q0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      quartzChipTimingTrace q0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (∃ ks₁_f ks₂_f,
      funcPost pub sec₁ ks₁_f ∧ funcPost pub sec₂ ks₂_f ∧
      regsAgree32 (qvecGet (cpuRegFile qget(_st₁T.vexCore.cpuAclk)).2.2.1) ks₁_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (cpuDbusAxi qget(_st₁T.vexCore.cpuAclk)) (envTrace₁ t₁).extMem)
        ks₁_f.data.dmem ∧
      ks₁_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) ∧
      regsAgree32 (qvecGet (cpuRegFile qget(_st₂T.vexCore.cpuAclk)).2.2.1) ks₂_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (cpuDbusAxi qget(_st₂T.vexCore.cpuAclk)) (envTrace₂ t₂).extMem)
        ks₂_f.data.dmem ∧
      ks₂_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64)) := by
  extract_lets eff₁ eff₂ _st₁T _st₂T
  let ra64 : Int64 := Int64.ofBitVec ((ra pub).zeroExtend 64)
  have hCtBao := ByteIsConstantTimeAt.of_refines hRef hCt
  obtain ⟨pubLeak, _, hPubLeak⟩ := hCtBao
  have hev₁₀ := hPubLeak pub sec₁ [] hv₁
  have hev₂₀ := hPubLeak pub sec₂ [] hv₂
  simp only [List.nil_append] at hev₁₀ hev₂₀
  let st₁ : Nat → Baochip1xState.interp := fun j => qBaochip1xSiliconWrap.stateAt q0₁ eff₁ j
  let st₂ : Nat → Baochip1xState.interp := fun j => qBaochip1xSiliconWrap.stateAt q0₂ eff₂ j
  let vs₁ : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp :=
    fun j => (qget((st₁ j) .vexCore), (ramTrace₁ j).cache)
  let vs₂ : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp :=
    fun j => (qget((st₂ j) .vexCore), (ramTrace₂ j).cache)
  let s₁ : Nat → CoreBridge.CoreWithRams := fun j => (qget((vs₁ j).1 .cpuAclk), (vs₁ j).2)
  let s₂ : Nat → CoreBridge.CoreWithRams := fun j => (qget((vs₂ j).1 .cpuAclk), (vs₂ j).2)
  let vexIn₁ : Nat → Core.VexCoreIn.interp := fun j => vexInOfBaochip1x (st₁ j) (eff₁ j)
  let vexIn₂ : Nat → Core.VexCoreIn.interp := fun j => vexInOfBaochip1x (st₂ j) (eff₂ j)
  let cpuInps₁ : Nat → Core.CpuAclkIn.interp := fun k =>
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs₁ k).1 .debugAclk)
    let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := vexIn₁ k
    (rst, rv, irq, ib, db, sr, dbgMoore, qget((vs₁ k).1 .jtagTckNeg.tdoReg), ())
  let cpuInps₂ : Nat → Core.CpuAclkIn.interp := fun k =>
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs₂ k).1 .debugAclk)
    let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := vexIn₂ k
    (rst, rv, irq, ib, db, sr, dbgMoore, qget((vs₂ k).1 .jtagTckNeg.tdoReg), ())
  have hVexStep₁ : ∀ k < t₁,
      VexCoreBusStep (vs₁ k) (coreEnv₁ k) (vexIn₁ k) (vs₁ (k + 1)) (coreEnv₁ (k + 1)) := by
    intro k hk
    have hEx := quartzChipClosedRun_extract_vexStep q0₁ inputs₁ ramTrace₁ envTrace₁ t₁
      hRun₁ hPins₁ k hk
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change qget((st₁ (k + 1)) .vexCore) = _; rw [hCoup₁.coreStepEquiv k hk]; exact hEx.2.1
    · change CacheRams16Step _ _ _; rw [hCoup₁.coreStepEquiv k hk]; exact hEx.2.2.1
    · change Bao1xBusEnvStep _ _ _; rw [hCoup₁.coreStepEquiv k hk]; exact hCoup₁.coreEnvStep k hk
  have hVexStep₂ : ∀ k < t₂,
      VexCoreBusStep (vs₂ k) (coreEnv₂ k) (vexIn₂ k) (vs₂ (k + 1)) (coreEnv₂ (k + 1)) := by
    intro k hk
    have hEx := quartzChipClosedRun_extract_vexStep q0₂ inputs₂ ramTrace₂ envTrace₂ t₂
      hRun₂ hPins₂ k hk
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change qget((st₂ (k + 1)) .vexCore) = _; rw [hCoup₂.coreStepEquiv k hk]; exact hEx.2.1
    · change CacheRams16Step _ _ _; rw [hCoup₂.coreStepEquiv k hk]; exact hEx.2.2.1
    · change Bao1xBusEnvStep _ _ _; rw [hCoup₂.coreStepEquiv k hk]; exact hCoup₂.coreEnvStep k hk
  let m := min t₁ t₂
  have hInv : ∀ k ≤ m,
      ∃ g₁ g₂ ks₁ ks₂ kPref,
        DebugAclkIdle qget((st₁ k) .vexCore.debugAclk) ∧
        DebugAclkIdle qget((st₂ k) .vexCore.debugAclk) ∧
        qget((st₁ k) .soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
        qget((st₂ k) .soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
        FullCoreInv (img ++ nopPad16) baseAddr (s₁ k) (coreEnv₁ k) g₁ ∧
        FullCoreInv (img ++ nopPad16) baseAddr (s₂ k) (coreEnv₂ k) g₂ ∧
        FetchPcLockstepInv (s₁ k) ∧ FetchPcLockstepInv (s₂ k) ∧
        SpecDecodeBoundInv (s₁ k) g₁ ∧ SpecDecodeBoundInv (s₂ k) g₂ ∧
        (k < t₁ → pol₁.ExtraInv (s₁ k) (coreEnv₁ k) g₁) ∧
        (k < t₂ → pol₂.ExtraInv (s₂ k) (coreEnv₂ k) g₂) ∧
        PairInv (s₁ k) (s₂ k) g₁ g₂ ∧
        ExBareInv (s₁ k) ∧
        qget((st₁ k) .vexCore.cpuAclk.mmu.ptw.rsp.valid) = 0#1 ∧
        CrossbarChipInv qget((st₁ k) .vexCore.cpuAclk.dbusAxi) qget((st₁ k) .soc.crossbar) ∧
        ChipPubStateEqNS (st₁ k, ramTrace₁ k) (envTrace₁ k) (coreEnv₁ k)
                         (st₂ k, ramTrace₂ k) (envTrace₂ k) (coreEnv₂ k) ∧
        Bao1xKrakenRel (s₁ k) (coreEnv₁ k) g₁ ks₁ ∧
        Bao1xKrakenRel (s₂ k) (coreEnv₂ k) g₂ ks₂ ∧
        KrakenDmemInM2 ks₁ ∧ KrakenDmemInM2 ks₂ ∧
        Eventually (byteStepCT .rv32im .bao1x img baseAddr)
          (fun st => st.ms.pc = ra64 ∧ funcPost pub sec₁ st.ms ∧ st.leak = pubLeak pub)
          ⟨ks₁, kPref⟩ ∧
        Eventually (byteStepCT .rv32im .bao1x img baseAddr)
          (fun st => st.ms.pc = ra64 ∧ funcPost pub sec₂ st.ms ∧ st.leak = pubLeak pub)
          ⟨ks₂, kPref⟩ ∧
        (∀ j < k,
          chipTimingObsOfChipOut (qBaochip1xSiliconWrap.outAt q0₁ eff₁ j) =
          chipTimingObsOfChipOut (qBaochip1xSiliconWrap.outAt q0₂ eff₂ j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hCleanCore₁ :
          Bao1xCleanCoreEntry (img ++ nopPad16) baseAddr (s₁ 0) (coreEnv₁ 0) (pc0 pub) := by
        rw [hCoup₁.initEq]; exact hClean₁.vexClean.coreClean
      have hCleanCore₂ :
          Bao1xCleanCoreEntry (img ++ nopPad16) baseAddr (s₂ 0) (coreEnv₂ 0) (pc0 pub) := by
        rw [hCoup₂.initEq]; exact hClean₂.vexClean.coreClean
      obtain ⟨g₁₀, hF₁₀, hWb₁, hMm₁, hEx₁, hA₁₀⟩ :=
        fullCoreInv_of_cleanEntry (img ++ nopPad16) baseAddr (s₁ 0) (coreEnv₁ 0) (pc0 pub)
          hCleanCore₁ hIcNoErr₁
      obtain ⟨g₂₀, hF₂₀, hWb₂, hMm₂, hEx₂, hA₂₀⟩ :=
        fullCoreInv_of_cleanEntry (img ++ nopPad16) baseAddr (s₂ 0) (coreEnv₂ 0) (pc0 pub)
          hCleanCore₂ hIcNoErr₂
      have hMemCore₁ : memAgrees32
          (applyPendingDbusWrites (cpuDbusAxi (s₁ 0).1) (coreEnv₁ 0).extMem)
          (mkInit pub sec₁).data.dmem := by rw [hCoup₁.initEq]; exact hMem₁
      have hMemCore₂ : memAgrees32
          (applyPendingDbusWrites (cpuDbusAxi (s₂ 0).1) (coreEnv₂ 0).extMem)
          (mkInit pub sec₂).data.dmem := by rw [hCoup₂.initEq]; exact hMem₂
      have hR₁₀ : Bao1xKrakenRel (s₁ 0) (coreEnv₁ 0) g₁₀ (mkInit pub sec₁) :=
        { regsEq := hF₁₀.pipe.archReg0Eq.symm ▸ hRegs₁
          memEq  := hF₁₀.pipe.archMem0Eq.symm ▸ hMemCore₁
          pcEq   := hA₁₀.symm ▸ hPc₁
          x0Zero := regsAgree32_x0_ct (hF₁₀.pipe.archReg0Eq.symm ▸ hRegs₁) }
      have hR₂₀ : Bao1xKrakenRel (s₂ 0) (coreEnv₂ 0) g₂₀ (mkInit pub sec₂) :=
        { regsEq := hF₂₀.pipe.archReg0Eq.symm ▸ hRegs₂
          memEq  := hF₂₀.pipe.archMem0Eq.symm ▸ hMemCore₂
          pcEq   := hA₂₀.symm ▸ hPc₂
          x0Zero := regsAgree32_x0_ct (hF₂₀.pipe.archReg0Eq.symm ▸ hRegs₂) }
      have hPub0NS : ChipPubStateEqNS (st₁ 0, ramTrace₁ 0) (envTrace₁ 0) (coreEnv₁ 0)
                                      (st₂ 0, ramTrace₂ 0) (envTrace₂ 0) (coreEnv₂ 0) := by
        rw [hCoup₁.initEq, hCoup₂.initEq]; exact hPub0.toNS
      exact ⟨g₁₀, g₂₀, mkInit pub sec₁, mkInit pub sec₂, [],
        hClean₁.vexClean.debugIdle, hClean₂.vexClean.debugIdle,
        hClean₁.debugResetSyncIdle, hClean₂.debugResetSyncIdle, hF₁₀, hF₂₀,
        fetchPcLockstepInv_of_cleanEntry hCleanCore₁ hInc₁,
        fetchPcLockstepInv_of_cleanEntry hCleanCore₂ hInc₂,
        specDecodeBoundInv_of_cleanEntry hMm₁, specDecodeBoundInv_of_cleanEntry hMm₂,
        fun _ => pol₁.init_extra (s₁ 0) (coreEnv₁ 0) g₁₀ hCleanCore₁ hInc₁ hF₁₀
          hWb₁ hMm₁ hEx₁ hA₁₀ hR₁₀,
        fun _ => pol₂.init_extra (s₂ 0) (coreEnv₂ 0) g₂₀ hCleanCore₂ hInc₂ hF₂₀
          hWb₂ hMm₂ hEx₂ hA₂₀ hR₂₀,
        hPairInit (s₁ 0) (s₂ 0) (coreEnv₁ 0) (coreEnv₂ 0) g₁₀ g₂₀ hCleanCore₁ hCleanCore₂
          hF₁₀ hF₂₀ hWb₁ hMm₁ hEx₁ hWb₂ hMm₂ hEx₂ hRegs₁ hRegs₂,
        exBareInv_of_cleanEntry hCleanCore₁, hPub0.ptwRsp0, hPub0.cbInv₁, hPub0NS, hR₁₀, hR₂₀,
        hDom₁, hDom₂, hev₁₀, hev₂₀, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hle
      have hlt : k < m := Nat.lt_of_succ_le hle
      have hlt₁ : k < t₁ := Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
      have hlt₂ : k < t₂ := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
      obtain ⟨g₁, g₂, ks₁, ks₂, kPref, hId₁, hId₂, hSy₁, hSy₂, hF₁, hF₂, hLk₁, hLk₂, hSp₁, hSp₂,
        hExt₁, hExt₂, hPairK, hExB₁, hRsp0, hCb₁, hPubK, hR₁, hR₂, hD₁, hD₂,
        hev₁K, hev₂K, hObsPrev⟩ := ih (Nat.le_of_lt hlt)
      have hEx₁ := quartzChipClosedRun_extract_vexStep q0₁ inputs₁ ramTrace₁ envTrace₁ t₁
        hRun₁ hPins₁ k hlt₁
      have hEx₂ := quartzChipClosedRun_extract_vexStep q0₂ inputs₂ ramTrace₂ envTrace₂ t₂
        hRun₂ hPins₂ k hlt₂
      obtain ⟨hRst₁K, _⟩ := hEx₁.2.2.2.2.2.2.2.2 hSy₁ hId₁
      obtain ⟨hRst₂K, _⟩ := hEx₂.2.2.2.2.2.2.2.2 hSy₂ hId₂
      have hDec₁ := vexCoreBusStep_to_coreBusStep_noEbOn (vs₁ k) (vs₁ (k + 1)) (coreEnv₁ k)
        (coreEnv₁ (k + 1)) (vexIn₁ k) hId₁ hEx₁.2.2.2.2.1 (hFcc₁ k hlt₁)
        hF₁.pipe.bareMMode.coreInv.2.2.2.2.2.2.2.2.2 (hVexStep₁ k hlt₁)
      have hDec₂ := vexCoreBusStep_to_coreBusStep_noEbOn (vs₂ k) (vs₂ (k + 1)) (coreEnv₂ k)
        (coreEnv₂ (k + 1)) (vexIn₂ k) hId₂ hEx₂.2.2.2.2.1 (hFcc₂ k hlt₂)
        hF₂.pipe.bareMMode.coreInv.2.2.2.2.2.2.2.2.2 (hVexStep₂ k hlt₂)
      have hev1₁ : Eventually (byteStep1 .rv32im img baseAddr)
          (fun st => st.pc = ra64 ∧ funcPost pub sec₁ st) ks₁ := by
        rw [← eventually_byteStepCT_erasure_iff .rv32im .bao1x img baseAddr ks₁ kPref]
        exact eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩) hev₁K
      have hev1₂ : Eventually (byteStep1 .rv32im img baseAddr)
          (fun st => st.pc = ra64 ∧ funcPost pub sec₂ st) ks₂ := by
        rw [← eventually_byteStepCT_erasure_iff .rv32im .bao1x img baseAddr ks₂ kPref]
        exact eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩) hev₂K
      have hG₁ := pol₁.guard_of_inv (s₁ k) (coreEnv₁ k) g₁ ks₁ hF₁ hLk₁ hSp₁ (hExt₁ hlt₁)
        hR₁ hD₁ hev1₁ (hBefore₁ k hlt₁)
      have hG₂ := pol₂.guard_of_inv (s₂ k) (coreEnv₂ k) g₂ ks₂ hF₂ hLk₂ hSp₂ (hExt₂ hlt₂)
        hR₂ hD₂ hev1₂ (hBefore₂ k hlt₂)
      obtain ⟨g₁', hF₁', hCm₁, hSt₁⟩ := fullCoreInv_preserve (img ++ nopPad16) baseAddr
        (s₁ k) (s₁ (k + 1)) (coreEnv₁ k) (coreEnv₁ (k + 1)) (cpuInps₁ k) g₁ hF₁ hDec₁.2.2
        hRst₁K hDec₁.2.1 hG₁.decInImg hG₁.decAccessOk hG₁.decUnusedReg hG₁.fullWord hG₁.btfnAligned
      obtain ⟨g₂', hF₂', hCm₂, hSt₂⟩ := fullCoreInv_preserve (img ++ nopPad16) baseAddr
        (s₂ k) (s₂ (k + 1)) (coreEnv₂ k) (coreEnv₂ (k + 1)) (cpuInps₂ k) g₂ hF₂ hDec₂.2.2
        hRst₂K hDec₂.2.1 hG₂.decInImg hG₂.decAccessOk hG₂.decUnusedReg hG₂.fullWord hG₂.btfnAligned
      have hLS₁ := fetchLockstep_and_specBound_preserve hF₁ hF₁' hLk₁ hDec₁.2.2
        hRst₁K hDec₁.2.1 hG₁.decInImg hG₁.btfnAligned
      have hLS₂ := fetchLockstep_and_specBound_preserve hF₂ hF₂' hLk₂ hDec₂.2.2
        hRst₂K hDec₂.2.1 hG₂.decInImg hG₂.btfnAligned
      have hExB₁' := exBareInv_preserve hExB₁ hF₁.pipe.bareMMode hDec₁.2.2 hRst₁K hDec₁.2.1
        (fun h1 h2 => (hG₁.decInImg h1 h2).2.2)
      have hSpecExK := hSpecExOf (s₁ k) (s₂ k) (coreEnv₁ k) g₁ g₂
        hPubK.vexPub.corePub.stagesEq hF₁ hSp₁ (hExt₁ hlt₁) hPairK
      have hExLeakNS := exLeakNS_of_ct_pipeline hM2 hRaOut hPubK.vexPub.corePub
        (pipeGhostInv_append_left hF₁.pipe) (pipeGhostInv_append_left hF₂.pipe)
        hR₁ hR₂ hev₁K hev₂K (hBefore₁ k hlt₁) hSpecExK
      obtain ⟨hPubNext, hCbNext, hId₁', hId₂', hSy₁', hSy₂', hRsp0', hObsK, hFireEq⟩ :=
        quartzChipStep_pubStateEq_lockstep_2k hlt₁ hlt₂ hRun₁ hRun₂ hPins₁ hPins₂ hCoup₁ hCoup₂
          hPubK hCb₁ hId₁ hSy₁ hSy₂ hF₁.pipe.bareMMode hF₂.pipe.bareMMode hRsp0
          (hPubIn.pinsEq k hlt) (hPubIn.rdwEq k hlt) (hFcc₁ k hlt₁)
          hF₁.pipe.bareMMode.coreInv.2.2.2.2.2.2.2.2.2 (awInM2_of_fullCoreInv hF₁)
          hExB₁ (memBare_of_fullCoreInv hF₁) hExLeakNS
      have hObsAll : ∀ j < k + 1,
          chipTimingObsOfChipOut (qBaochip1xSiliconWrap.outAt q0₁ eff₁ j) =
          chipTimingObsOfChipOut (qBaochip1xSiliconWrap.outAt q0₂ eff₂ j) := fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
        · exact hObsPrev j hjlt
        · exact hObsK
      have hExt₁' : k + 1 < t₁ → pol₁.ExtraInv (s₁ (k + 1)) (coreEnv₁ (k + 1)) g₁' := fun hlt' =>
        pol₁.preserve_extra (s₁ k) (s₁ (k + 1)) (coreEnv₁ k) (coreEnv₁ (k + 1)) (cpuInps₁ k)
          g₁ g₁' ks₁ hF₁ hF₁' hLk₁ hLS₁.1 hSp₁ hLS₁.2.1 (hExt₁ hlt₁) hR₁ hD₁ hev1₁ hDec₁.2.2
          hRst₁K hDec₁.2.1 hG₁ (hBefore₁ k hlt₁) (hBefore₁ (k + 1) hlt') hCm₁ hSt₁
      have hExt₂' : k + 1 < t₂ → pol₂.ExtraInv (s₂ (k + 1)) (coreEnv₂ (k + 1)) g₂' := fun hlt' =>
        pol₂.preserve_extra (s₂ k) (s₂ (k + 1)) (coreEnv₂ k) (coreEnv₂ (k + 1)) (cpuInps₂ k)
          g₂ g₂' ks₂ hF₂ hF₂' hLk₂ hLS₂.1 hSp₂ hLS₂.2.1 (hExt₂ hlt₂) hR₂ hD₂ hev1₂ hDec₂.2.2
          hRst₂K hDec₂.2.1 hG₂ (hBefore₂ k hlt₂) (hBefore₂ (k + 1) hlt') hCm₂ hSt₂
      have hPairNext := hPairPres (s₁ k) (s₁ (k + 1)) (s₂ k) (s₂ (k + 1)) (coreEnv₁ k)
        (coreEnv₁ (k + 1)) (coreEnv₂ k) (coreEnv₂ (k + 1)) (cpuInps₁ k) (cpuInps₂ k)
        g₁ g₁' g₂ g₂' ks₁ ks₂
        hPubK.vexPub.corePub.stagesEq hPubNext.vexPub.corePub.stagesEq hFireEq
        hF₁ hF₁' hF₂ hF₂' hLk₁ hLk₂ hSp₁ hSp₂ hLS₁.2.1 hPairK hR₁ hR₂ hev1₁ hev1₂
        hDec₁.2.2 hDec₂.2.2 hRst₁K hRst₂K hDec₁.2.1 hDec₂.2.1 hG₁ hG₂
        (hBefore₁ k hlt₁) (hBefore₂ k hlt₂) hCm₁ hSt₁ hCm₂ hSt₂
      have hDecNoExc₁ : (Fetch.FetchStateRec.ofQ (cpuFetch (s₁ k).1)).s2Valid = 1#1 →
          qget((icDecode (cpuICache (s₁ k).1)) .hitValid) = 1#1 →
          IsBareMModeRv32imInst qget((icDecode (cpuICache (s₁ k).1)) .fetchData) :=
        fun h1 h2 => (hG₁.decInImg h1 h2).2.2
      have hDecNoExc₂ : (Fetch.FetchStateRec.ofQ (cpuFetch (s₂ k).1)).s2Valid = 1#1 →
          qget((icDecode (cpuICache (s₂ k).1)) .hitValid) = 1#1 →
          IsBareMModeRv32imInst qget((icDecode (cpuICache (s₂ k).1)) .fetchData) :=
        fun h1 h2 => (hG₂.decInImg h1 h2).2.2
      rcases bv1_cases qget((coreWbCommit (s₁ k).1) .fire) with hF0 | hF1
      · have hR₁' := coreBusStep_stutter_preserves_kraken_rel img baseAddr (s₁ k) (s₁ (k + 1))
          (coreEnv₁ k) (coreEnv₁ (k + 1)) (cpuInps₁ k) g₁ g₁' ks₁
          (pipeGhostInv_append_left hF₁.pipe) (pipeGhostInv_append_left hF₁'.pipe)
          hDec₁.2.2 hRst₁K hDec₁.2.1 hF0 hDecNoExc₁ hF₁'.pipe.bareMMode.hadExcZero
          hF₁'.pipe.bareMMode.excValidsZero hR₁
        have hR₂' := coreBusStep_stutter_preserves_kraken_rel img baseAddr (s₂ k) (s₂ (k + 1))
          (coreEnv₂ k) (coreEnv₂ (k + 1)) (cpuInps₂ k) g₂ g₂' ks₂
          (pipeGhostInv_append_left hF₂.pipe) (pipeGhostInv_append_left hF₂'.pipe)
          hDec₂.2.2 hRst₂K hDec₂.2.1 (hFireEq.symm.trans hF0) hDecNoExc₂
          hF₂'.pipe.bareMMode.hadExcZero hF₂'.pipe.bareMMode.excValidsZero hR₂
        exact ⟨g₁', g₂', ks₁, ks₂, kPref, hId₁', hId₂', hSy₁', hSy₂', hF₁', hF₂',
          hLS₁.1, hLS₂.1, hLS₁.2.1, hLS₂.2.1, hExt₁', hExt₂', hPairNext,
          hExB₁', hRsp0', hCbNext, hPubNext, hR₁', hR₂', hD₁, hD₂, hev₁K, hev₂K, hObsAll⟩
      · have hKs₁Ne : ks₁.pc ≠ ra64 := hR₁.pcEq ▸ int64_zeroExtend_ne_ct (hBefore₁ k hlt₁)
        have hKs₂Ne : ks₂.pc ≠ ra64 := hR₂.pcEq ▸ int64_zeroExtend_ne_ct (hBefore₂ k hlt₂)
        have hRng₁ : AddrInRange baseAddr img.size (absPc (s₁ k).1) :=
          addrInRange_of_pcInImage_ct (hR₁.pcEq ▸ pcInImage_of_eventually_ct_ne hev₁K hKs₁Ne)
        have hRng₂ : AddrInRange baseAddr img.size (absPc (s₂ k).1) :=
          addrInRange_of_pcInImage_ct (hR₂.pcEq ▸ pcInImage_of_eventually_ct_ne hev₂K hKs₂Ne)
        have hΔ := byteStepDelta_eq_of_eventually_ct hev₁K hev₂K hKs₁Ne
        obtain ⟨mid₁, hSt₁CT, hCont₁⟩ := step_of_eventually_ct_ne hev₁K hKs₁Ne
        obtain ⟨mid₂, hSt₂CT, hCont₂⟩ := step_of_eventually_ct_ne hev₂K hKs₂Ne
        obtain ⟨ks₁', ⟨hMid₁, hD₁'⟩, hR₁'⟩ := coreBusStep_commit_refines_kraken_byteStep1
          img baseAddr (s₁ k) (s₁ (k + 1)) (coreEnv₁ k) (coreEnv₁ (k + 1)) (cpuInps₁ k) g₁ g₁' ks₁
          (fun ms' => mid₁ ⟨ms', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks₁⟩ ∧
            KrakenDmemInM2 ms')
          hM2 (pipeGhostInv_append_left hF₁.pipe) (pipeGhostInv_append_left hF₁'.pipe)
          hDec₁.2.2 hRst₁K hDec₁.2.1 hF1 hDecNoExc₁ hF₁'.pipe.bareMMode.hadExcZero
          hF₁'.pipe.bareMMode.excValidsZero hRng₁ hR₁
          (byteStep1_preserves_dmemInM2 hD₁
            ((byteStepCT_iff_byteStep1_delta .rv32im .bao1x img baseAddr ⟨ks₁, kPref⟩ mid₁).mp
              hSt₁CT))
        obtain ⟨ks₂', ⟨hMid₂, hD₂'⟩, hR₂'⟩ := coreBusStep_commit_refines_kraken_byteStep1
          img baseAddr (s₂ k) (s₂ (k + 1)) (coreEnv₂ k) (coreEnv₂ (k + 1)) (cpuInps₂ k) g₂ g₂' ks₂
          (fun ms' => mid₂ ⟨ms', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks₂⟩ ∧
            KrakenDmemInM2 ms')
          hM2 (pipeGhostInv_append_left hF₂.pipe) (pipeGhostInv_append_left hF₂'.pipe)
          hDec₂.2.2 hRst₂K hDec₂.2.1 (hFireEq.symm.trans hF1) hDecNoExc₂
          hF₂'.pipe.bareMMode.hadExcZero hF₂'.pipe.bareMMode.excValidsZero hRng₂ hR₂
          (byteStep1_preserves_dmemInM2 hD₂
            ((byteStepCT_iff_byteStep1_delta .rv32im .bao1x img baseAddr ⟨ks₂, kPref⟩ mid₂).mp
              hSt₂CT))
        have hev₂' := hCont₂ _ hMid₂
        rw [← hΔ] at hev₂'
        exact ⟨g₁', g₂', ks₁', ks₂', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks₁,
          hId₁', hId₂', hSy₁', hSy₂', hF₁', hF₂', hLS₁.1, hLS₂.1, hLS₁.2.1, hLS₂.2.1,
          hExt₁', hExt₂', hPairNext, hExB₁', hRsp0', hCbNext, hPubNext,
          hR₁', hR₂', hD₁', hD₂', hCont₁ _ hMid₁, hev₂', hObsAll⟩
  have hTeq : t₁ = t₂ :=
    Classical.byContradiction fun hne => by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPubM, _⟩ :=
          hInv t₁ (by omega)
        exact hBefore₂ t₁ hlt (hPubM.vexPub.corePub.absPc_eq.symm.trans hat₁)
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPubM, _⟩ :=
          hInv t₂ (by omega)
        exact hBefore₁ t₂ hgt (hPubM.vexPub.corePub.absPc_eq.trans hat₂)
  subst hTeq
  obtain ⟨g₁T, g₂T, ks₁F, ks₂F, kPrefT, hId₁T, hId₂T, hSy₁T, hSy₂T, hF₁T, hF₂T,
    _, _, _, _, _, _, _, _, _, _, _, hR₁T, hR₂T, _, _, hev₁T, hev₂T, hObsT⟩ :=
    hInv t₁ (by omega)
  have hat₁S : absPc (s₁ t₁).1 = ra pub := hat₁
  have hat₂S : absPc (s₂ t₁).1 = ra pub := hat₂
  have hPc₁F : ks₁F.pc = ra64 := by rw [hR₁T.pcEq, hat₁S]
  have hPc₂F : ks₂F.pc = ra64 := by rw [hR₂T.pcEq, hat₂S]
  have hOut := not_pcInImage_of_raOutside32_ct hRaOut
  have hPost₁ : funcPost pub sec₁ ks₁F :=
    (byte_eventually_ct_sound_at_ra (cfg := .rv32im)
      (P := fun st => funcPost pub sec₁ st.ms ∧ st.leak = pubLeak pub)
      hOut hev₁T (.refl _) hPc₁F).1
  have hPost₂ : funcPost pub sec₂ ks₂F :=
    (byte_eventually_ct_sound_at_ra (cfg := .rv32im)
      (P := fun st => funcPost pub sec₂ st.ms ∧ st.leak = pubLeak pub)
      hOut hev₂T (.refl _) hPc₂F).1
  have hMemChip₁ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(_st₁T.vexCore.cpuAclk)) (envTrace₁ t₁).extMem)
      ks₁F.data.dmem := by
    rw [← hCoup₁.finalMemEq]; exact hF₁T.pipe.archMem0Eq ▸ hR₁T.memEq
  have hMemChip₂ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(_st₂T.vexCore.cpuAclk)) (envTrace₂ t₁).extMem)
      ks₂F.data.dmem := by
    rw [← hCoup₂.finalMemEq]; exact hF₂T.pipe.archMem0Eq ▸ hR₂T.memEq
  exact ⟨rfl, hId₁T, hId₂T, hSy₁T, hSy₂T, quartzChipTimingTrace_eq_of_pointwise hObsT,
    ⟨ks₁F, ks₂F, hPost₁, hPost₂,
     hF₁T.pipe.archReg0Eq ▸ hR₁T.regsEq, hMemChip₁, hPc₁F,
     hF₂T.pipe.archReg0Eq ▸ hR₂T.regsEq, hMemChip₂, hPc₂F⟩⟩

/-- **Gate-Level `11,548`-FF Silicon Netlist Joint-Induction CT Lockstep with `PairInv`:** -/
theorem baochip1xSilicon_ct_joint_lockstep_specInv
    {Pub Sec : Type} {prof : CtProfile} (hRef : prof.Refines .bao1x)
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    (img : ByteArray) (baseAddr : BitVec 32)
    (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState 32 → Prop)
    (hCt : ByteIsConstantTimeAt .rv32im prof img baseAddr
      (fun pub => Int64.ofBitVec ((ra pub).zeroExtend 64)) mkInit valid funcPost)
    (pub : Pub) (sec₁ sec₂ : Sec) (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (pol₁ : Bao1xProgGuardPolicy img baseAddr (pc0 pub) (ra pub) (mkInit pub sec₁)
      (funcPost pub sec₁))
    (pol₂ : Bao1xProgGuardPolicy img baseAddr (pc0 pub) (ra pub) (mkInit pub sec₂)
      (funcPost pub sec₂))
    (PairInv : CoreBridge.CoreWithRams → CoreBridge.CoreWithRams → PipeGhost → PipeGhost → Prop)
    (hPairInit : ∀ s₁ s₂ env₁ env₂ g₁ g₂,
      Bao1xCleanCoreEntry (img ++ nopPad16) baseAddr s₁ env₁ (pc0 pub) →
      Bao1xCleanCoreEntry (img ++ nopPad16) baseAddr s₂ env₂ (pc0 pub) →
      FullCoreInv (img ++ nopPad16) baseAddr s₁ env₁ g₁ →
      FullCoreInv (img ++ nopPad16) baseAddr s₂ env₂ g₂ →
      g₁.wbG = none → g₁.memG = none → g₁.exG = none →
      g₂.wbG = none → g₂.memG = none → g₂.exG = none →
      regsAgree32 (qvecGet (cpuRegFile s₁.1).2.2.1) (mkInit pub sec₁).data.regs →
      regsAgree32 (qvecGet (cpuRegFile s₂.1).2.2.1) (mkInit pub sec₂).data.regs →
      PairInv s₁ s₂ g₁ g₂)
    (hPairPres : ∀ (s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams)
      (env₁ env₁' env₂ env₂' : Bao1xBusEnvState) (inp₁ inp₂ : Core.CpuAclkIn.interp)
      (g₁ g₁' g₂ g₂' : PipeGhost) (ks₁ ks₂ : MachineState 32),
      StageRegsPubEq (cpuStages s₁.1) (cpuStages s₂.1) →
      StageRegsPubEq (cpuStages s₁'.1) (cpuStages s₂'.1) →
      qget((coreWbCommit s₁.1) .fire) = qget((coreWbCommit s₂.1) .fire) →
      FullCoreInv (img ++ nopPad16) baseAddr s₁ env₁ g₁ →
      FullCoreInv (img ++ nopPad16) baseAddr s₁' env₁' g₁' →
      FullCoreInv (img ++ nopPad16) baseAddr s₂ env₂ g₂ →
      FullCoreInv (img ++ nopPad16) baseAddr s₂' env₂' g₂' →
      FetchPcLockstepInv s₁ → FetchPcLockstepInv s₂ →
      SpecDecodeBoundInv s₁ g₁ → SpecDecodeBoundInv s₂ g₂ →
      SpecDecodeBoundInv s₁' g₁' →
      PairInv s₁ s₂ g₁ g₂ →
      Bao1xKrakenRel s₁ env₁ g₁ ks₁ → Bao1xKrakenRel s₂ env₂ g₂ ks₂ →
      Eventually (byteStep1 .rv32im img baseAddr)
        (fun st => st.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) ∧ funcPost pub sec₁ st) ks₁ →
      Eventually (byteStep1 .rv32im img baseAddr)
        (fun st => st.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) ∧ funcPost pub sec₂ st) ks₂ →
      CoreBusStep s₁ env₁ inp₁ s₁' env₁' → CoreBusStep s₂ env₂ inp₂ s₂' env₂' →
      qget(inp₁.rst) = 0#1 → qget(inp₂.rst) = 0#1 →
      DebugMooreQuiescent qget(inp₁.dbgMoore) → DebugMooreQuiescent qget(inp₂.dbgMoore) →
      CoreStepGuard (img ++ nopPad16) baseAddr s₁ env₁ g₁ →
      CoreStepGuard (img ++ nopPad16) baseAddr s₂ env₂ g₂ →
      absPc s₁.1 ≠ ra pub → absPc s₂.1 ≠ ra pub →
      (qget((coreWbCommit s₁.1) .fire) = 1#1 →
        ∃ w, g₁.wbG = some w ∧ g₁'.archReg0 = w.applyRegs g₁.archReg0 ∧
          g₁'.archMem0 = w.applyMem g₁.archMem0 ∧ absPc s₁'.1 = w.nextPc) →
      (qget((coreWbCommit s₁.1) .fire) = 0#1 →
        g₁'.archReg0 = g₁.archReg0 ∧ g₁'.archMem0 = g₁.archMem0 ∧ absPc s₁'.1 = absPc s₁.1) →
      (qget((coreWbCommit s₂.1) .fire) = 1#1 →
        ∃ w, g₂.wbG = some w ∧ g₂'.archReg0 = w.applyRegs g₂.archReg0 ∧
          g₂'.archMem0 = w.applyMem g₂.archMem0 ∧ absPc s₂'.1 = w.nextPc) →
      (qget((coreWbCommit s₂.1) .fire) = 0#1 →
        g₂'.archReg0 = g₂.archReg0 ∧ g₂'.archMem0 = g₂.archMem0 ∧ absPc s₂'.1 = absPc s₂.1) →
      PairInv s₁' s₂' g₁' g₂')
    (hSpecExOf : ∀ s₁ s₂ env₁ g₁ g₂,
      StageRegsPubEq (cpuStages s₁.1) (cpuStages s₂.1) →
      FullCoreInv (img ++ nopPad16) baseAddr s₁ env₁ g₁ →
      SpecDecodeBoundInv s₁ g₁ →
      pol₁.ExtraInv s₁ env₁ g₁ → PairInv s₁ s₂ g₁ g₂ →
      SpecExLeakAgree img baseAddr (ra pub) s₁ s₂)
    (a0₁ a0₂ : BitVec Baochip1xState.size)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState)
    (t₁ t₂ : Nat)
    (hClean₁ : Bao1xCleanChipEntry (img ++ nopPad16) baseAddr
      (unpackSiliconState hBij invBit a0₁, ramTrace₁ 0) (envTrace₁ 0) (pc0 pub))
    (hClean₂ : Bao1xCleanChipEntry (img ++ nopPad16) baseAddr
      (unpackSiliconState hBij invBit a0₂, ramTrace₂ 0) (envTrace₂ 0) (pc0 pub))
    (hInc₁ : (Fetch.FetchStateRec.ofQ
      (cpuFetch qget((unpackSiliconState hBij invBit a0₁) .vexCore.cpuAclk))).inc = 0#1)
    (hInc₂ : (Fetch.FetchStateRec.ofQ
      (cpuFetch qget((unpackSiliconState hBij invBit a0₂) .vexCore.cpuAclk))).inc = 0#1)
    (hIcNoErr₁ : ICacheNoTagError
      (qget((unpackSiliconState hBij invBit a0₁) .vexCore.cpuAclk), (ramTrace₁ 0).cache))
    (hIcNoErr₂ : ICacheNoTagError
      (qget((unpackSiliconState hBij invBit a0₂) .vexCore.cpuAclk), (ramTrace₂ 0).cache))
    (hPub0 : Bao1xCtSiliconPubInit hBij invBit a0₁ a0₂ (ramTrace₁ 0) (ramTrace₂ 0)
      (envTrace₁ 0) (envTrace₂ 0))
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size (ra pub))
    (hPins₁ : Bao1xCleanPinSchedule inputs₁ t₁)
    (hPins₂ : Bao1xCleanPinSchedule inputs₂ t₂)
    (hSiRun₁ : SiliconChipClosedRun siliconStep a0₁ inputs₁ ramTrace₁ envTrace₁ t₁)
    (hSiRun₂ : SiliconChipClosedRun siliconStep a0₂ inputs₂ ramTrace₂ envTrace₂ t₂)
    (hCoup₁ : ChipM2FabricCoupled
      (unpackSiliconState hBij invBit a0₁) inputs₁ ramTrace₁ envTrace₁ coreEnv₁ t₁)
    (hCoup₂ : ChipM2FabricCoupled
      (unpackSiliconState hBij invBit a0₂) inputs₂ ramTrace₂ envTrace₂ coreEnv₂ t₂)
    (hPubIn : Bao1xCtChipPubInputsEq (unpackSiliconState hBij invBit a0₁)
      inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂))
    (hFcc₁ : ∀ k < t₁,
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0₁ eff₁ k)
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hFcc₂ : ∀ k < t₂,
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      let _st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0₂ eff₂ k)
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hRegs₁ : regsAgree32 (siliconAbsReg hBij invBit a0₁) (mkInit pub sec₁).data.regs)
    (hMem₁ : memAgrees32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₁) (envTrace₁ 0).extMem)
      (mkInit pub sec₁).data.dmem)
    (hPc₁ : (mkInit pub sec₁).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hDom₁ : KrakenDmemInM2 (mkInit pub sec₁))
    (hRegs₂ : regsAgree32 (siliconAbsReg hBij invBit a0₂) (mkInit pub sec₂).data.regs)
    (hMem₂ : memAgrees32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₂) (envTrace₂ 0).extMem)
      (mkInit pub sec₂).data.dmem)
    (hPc₂ : (mkInit pub sec₂).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hDom₂ : KrakenDmemInM2 (mkInit pub sec₂))
    (hBefore₁ : ∀ k < t₁,
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      siliconAbsPc hBij invBit (siliconStateAt siliconStep a0₁ eff₁ k) ≠ ra pub)
    (hat₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      siliconAbsPc hBij invBit (siliconStateAt siliconStep a0₁ eff₁ t₁) = ra pub)
    (hBefore₂ : ∀ k < t₂,
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      siliconAbsPc hBij invBit (siliconStateAt siliconStep a0₂ eff₂ k) ≠ ra pub)
    (hat₂ :
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      siliconAbsPc hBij invBit (siliconStateAt siliconStep a0₂ eff₂ t₂) = ra pub) :
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let a₁T := siliconStateAt siliconStep a0₁ eff₁ t₁
    let a₂T := siliconStateAt siliconStep a0₂ eff₂ t₂
    let _q₁T := unpackSiliconState hBij invBit a₁T
    let _q₂T := unpackSiliconState hBij invBit a₂T
    t₁ = t₂ ∧
    DebugAclkIdle qget(_q₁T.vexCore.debugAclk) ∧
    DebugAclkIdle qget(_q₂T.vexCore.debugAclk) ∧
    qget(_q₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    qget(_q₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    siliconChipTimingTrace siliconStep a0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      siliconChipTimingTrace siliconStep a0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (∃ ks₁_f ks₂_f,
      funcPost pub sec₁ ks₁_f ∧ funcPost pub sec₂ ks₂_f ∧
      regsAgree32 (siliconAbsReg hBij invBit a₁T) ks₁_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₁T) (envTrace₁ t₁).extMem)
        ks₁_f.data.dmem ∧
      ks₁_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) ∧
      regsAgree32 (siliconAbsReg hBij invBit a₂T) ks₂_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₂T) (envTrace₂ t₂).extMem)
        ks₂_f.data.dmem ∧
      ks₂_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64)) := by
  extract_lets eff₁ eff₂ a₁T a₂T _q₁T _q₂T
  let q0₁ := unpackSiliconState hBij invBit a0₁
  let q0₂ := unpackSiliconState hBij invBit a0₂
  obtain ⟨hIff₁, hSt₁, _, _⟩ := siliconChipClosedRun_iff_quartz hStep
    (statesRelated_unpackSiliconState hBij invBit a0₁) inputs₁ ramTrace₁ envTrace₁ t₁
    (fun j hj => (hPins₁ j hj).1)
  obtain ⟨hIff₂, hSt₂, _, _⟩ := siliconChipClosedRun_iff_quartz hStep
    (statesRelated_unpackSiliconState hBij invBit a0₂) inputs₂ ramTrace₂ envTrace₂ t₂
    (fun j hj => (hPins₂ j hj).1)
  have hQEq₁ : ∀ j ≤ t₁, qBaochip1xSiliconWrap.stateAt q0₁ eff₁ j =
      unpackSiliconState hBij invBit (siliconStateAt siliconStep a0₁ eff₁ j) :=
    fun j hj => (unpack_unapplyRMap_of_statesRelated hBij invBit (hSt₁ j hj)).symm
  have hQEq₂ : ∀ j ≤ t₂, qBaochip1xSiliconWrap.stateAt q0₂ eff₂ j =
      unpackSiliconState hBij invBit (siliconStateAt siliconStep a0₂ eff₂ j) :=
    fun j hj => (unpack_unapplyRMap_of_statesRelated hBij invBit (hSt₂ j hj)).symm
  have hRes := baochip1xQuartz_ct_joint_lockstep_specInv hRef img baseAddr pc0 ra mkInit valid
    funcPost hCt pub sec₁ sec₂ hv₁ hv₂ pol₁ pol₂ PairInv hPairInit hPairPres hSpecExOf
    q0₁ q0₂ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ t₁ t₂
    hClean₁ hClean₂ hInc₁ hInc₂ hIcNoErr₁ hIcNoErr₂ hPub0 hM2 hRaOut
    hPins₁ hPins₂ (hIff₁.mp hSiRun₁) (hIff₂.mp hSiRun₂) hCoup₁ hCoup₂ hPubIn
    (fun k hk => by dsimp only; rw [hQEq₁ k (Nat.le_of_lt hk)]; exact hFcc₁ k hk)
    (fun k hk => by dsimp only; rw [hQEq₂ k (Nat.le_of_lt hk)]; exact hFcc₂ k hk)
    hRegs₁ hMem₁ hPc₁ hDom₁ hRegs₂ hMem₂ hPc₂ hDom₂
    (fun k hk => by dsimp only; rw [hQEq₁ k (Nat.le_of_lt hk)]; exact hBefore₁ k hk)
    (by dsimp only; rw [hQEq₁ t₁ (Nat.le_refl t₁)]; exact hat₁)
    (fun k hk => by dsimp only; rw [hQEq₂ k (Nat.le_of_lt hk)]; exact hBefore₂ k hk)
    (by dsimp only; rw [hQEq₂ t₂ (Nat.le_refl t₂)]; exact hat₂)
  dsimp only at hRes
  rw [hQEq₁ t₁ (Nat.le_refl t₁), hQEq₂ t₂ (Nat.le_refl t₂)] at hRes
  rcases hRes with ⟨htEq, hId₁, hId₂, hSy₁, hSy₂, hTrEq, hFin⟩
  rw [siliconChipTimingTrace_eq_quartz hStep (statesRelated_unpackSiliconState hBij invBit a0₁)
      inputs₁ ramTrace₁ envTrace₁ t₁ (fun j hj => (hPins₁ j hj).1),
    siliconChipTimingTrace_eq_quartz hStep (statesRelated_unpackSiliconState hBij invBit a0₂)
      inputs₂ ramTrace₂ envTrace₂ t₂ (fun j hj => (hPins₂ j hj).1)]
  exact ⟨htEq, hId₁, hId₂, hSy₁, hSy₂, hTrEq, hFin⟩

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
