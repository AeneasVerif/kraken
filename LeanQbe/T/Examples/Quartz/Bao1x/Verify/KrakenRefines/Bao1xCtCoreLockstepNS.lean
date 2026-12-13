/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObs
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x Speculative-Shadow-Safe Core & 3-Domain VexCore CT Lockstep (100% Kraken-Free)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtCoreLockstepNS`)

**100% Kraken-free** (`0` `Kraken.*` imports, `0` `import all`, `<= std3`, `0` `sorry`,
`0` `native_decide`, `0` `bv_decide`, `0` `maxHeartbeats`, `0` warnings) speculative-shadow-safe
1-cycle live-RTL constant-time lockstep projections (`CorePubStateEqNS.absPc_eq`,
`CorePubStateEqNS.wbFire_eq`) and `rv32Decode_bare_mem_ctrl_ok` (re-exporting `CorePubStateEqNS`,
`CorePubStateEq.toNS`, `mmuNext_ptwRspValid_zero`, and `coreBusStep_pubStateEqNS_lockstep` from
`Bao1xCtHwObs`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs DecodeSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants Rv32IsaSpec CoreInv CoreBridge
  CoreInvConcrete

public section

/-- `CorePubStateEqNS` implies exact equality of architectural `absPc`. -/
theorem CorePubStateEqNS.absPc_eq {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ env₂ : Bao1xBusEnvState}
    (h : CorePubStateEqNS s₁ env₁ s₂ env₂) : absPc s₁.1 = absPc s₂.1 := by
  unfold absPc
  apply congrArg absPcFromPipe
  unfold pipePcSnapshotOf
  have hS := h.stagesEq
  have hDec : qget(s₁.1 .decomp.decodePc) = qget(s₂.1 .decomp.decodePc) := by
    change (cpuDecomp s₁.1).1 = (cpuDecomp s₂.1).1; rw [h.decompEq]
  have hCsr : qget(s₁.1 .csrTrap) = qget(s₂.1 .csrTrap) := h.csrTrapEq
  have hWv : qget(s₁.1 .stages.wb.valid) = qget(s₂.1 .stages.wb.valid) := hS.2.2.1.1
  have hWp : qget(s₁.1 .stages.wb.pc) = qget(s₂.1 .stages.wb.pc) := hS.2.2.1.2.1
  have hMv : qget(s₁.1 .stages.mem.valid) = qget(s₂.1 .stages.mem.valid) := hS.2.1.1
  have hMp : qget(s₁.1 .stages.mem.pc) = qget(s₂.1 .stages.mem.pc) := hS.2.1.2.1
  have hEv : qget(s₁.1 .stages.ex.valid) = qget(s₂.1 .stages.ex.valid) := hS.1.1
  have hEp : qget(s₁.1 .stages.ex.pc) = qget(s₂.1 .stages.ex.pc) := hS.1.2.1
  have hH : qget(s₁.1 .csrTrap.micro.excPipe.hadException) =
            qget(s₂.1 .csrTrap.micro.excPipe.hadException) := by
    change qget((qget(s₁.1 .csrTrap)) .micro.excPipe.hadException) =
           qget((qget(s₂.1 .csrTrap)) .micro.excPipe.hadException); rw [hCsr]
  have hE : qget(s₁.1 .csrTrap.micro.excPipe.excValids) =
            qget(s₂.1 .csrTrap.micro.excPipe.excValids) := by
    change qget((qget(s₁.1 .csrTrap)) .micro.excPipe.excValids) =
           qget((qget(s₂.1 .csrTrap)) .micro.excPipe.excValids); rw [hCsr]
  have hL : qget(s₁.1 .csrTrap.micro.excPipe.libPcValids) =
            qget(s₂.1 .csrTrap.micro.excPipe.libPcValids) := by
    change qget((qget(s₁.1 .csrTrap)) .micro.excPipe.libPcValids) =
           qget((qget(s₂.1 .csrTrap)) .micro.excPipe.libPcValids); rw [hCsr]
  rw [hWv, hWp, hMv, hMp, hEv, hEp, hDec, hH, hE, hL]

/-- `CorePubStateEqNS` implies exact equality of WriteBack commit fire bit `coreWbCommit.fire`. -/
theorem CorePubStateEqNS.wbFire_eq {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ env₂ : Bao1xBusEnvState}
    (h : CorePubStateEqNS s₁ env₁ s₂ env₂) (hBare₁ : CoreBareMModeInv s₁) :
    qget((coreWbCommit s₁.1) .fire) = qget((coreWbCommit s₂.1) .fire) := by
  let inp0 : CpuAclkIn.interp := CpuAclkIn.default
  obtain ⟨v₁⟩ := stepCpuAclk_ctView s₁.1 inp0
  obtain ⟨v₂⟩ := stepCpuAclk_ctView s₂.1 inp0
  have hS := h.stagesEq
  have hWbV : (cpuStages s₁.1).2.2.1.1 = (cpuStages s₂.1).2.2.1.1 := hS.2.2.1.1
  have hWbVR : (StageRegs.WbStageRec.ofQ (cpuStages s₁.1).2.2.1).valid =
               (StageRegs.WbStageRec.ofQ (cpuStages s₂.1).2.2.1).valid := hS.2.2.1.1
  have hWbCtrlR : (StageRegs.WbStageRec.ofQ (cpuStages s₁.1).2.2.1).ctrl =
                  (StageRegs.WbStageRec.ofQ (cpuStages s₂.1).2.2.1).ctrl := hS.2.2.1.2.2.2.1
  have hWbCtrlQ : (cpuStages s₁.1).2.2.1.2.2.2.1 = (cpuStages s₂.1).2.2.1.2.2.2.1 := by
    have := congrArg StageRegs.WbCtrlRec.toQ hWbCtrlR
    simpa [StageRegs.WbStageRec.ofQ, StageRegs.WbCtrlRec.toQ_ofQ] using this
  have hPtwShQ : (cpuStages s₁.1).2.2.2.1 = (cpuStages s₂.1).2.2.2.1 := by
    have hP := hS.2.2.2
    exact Prod.ext (congrArg StageRegs.PtwDbusShareRec.mem hP)
      (Prod.ext (congrArg StageRegs.PtwDbusShareRec.wb hP) rfl)
  have hPtwW0 : (cpuStages s₁.1).2.2.2.1.2.1 = 0#1 := hBare₁.ptwShareZero.2
  have hAxiO := dbusAxiFullOut_pubEq h.dbusAxiEq
  rw [← v₁.hW1.1, ← v₂.hW1.1] at hAxiO
  obtain ⟨hAxiRdy, hAxiRspV, hAxiRspE, _⟩ := hAxiO
  have hDcWbV : v₁.dcWbValid = v₂.dcWbValid := by
    rw [v₁.hW1.2.2.1, v₂.hW1.2.2.1, hWbV, hWbCtrlQ, hPtwShQ]
  have hDcWbEq : v₁.dcWbValid = ((cpuStages s₁.1).2.2.1.1 &&&
      (cpuStages s₁.1).2.2.1.2.2.2.1.2.2.2.1) := by
    rw [v₁.hW1.2.2.1, hPtwW0, bv1_or_zero]
  have hDcC := dcacheWbComb_pubEq h.dcacheEq.1 v₁.dcWbValid v₁.axiOut.1 v₁.axiOut.2.1.1
    v₁.axiOut.2.1.2.1
    (fun hV => by
      have hWb1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).wb.valid = 1#1 ∧
          (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).wb.ctrl.memEn = 1#1 := by
        rw [hDcWbEq] at hV; exact (bv1_and_eq_one_iff _ _).mp hV
      exact ⟨h.dcacheEq.2.2.1 (Or.inl hWb1), h.dcacheEq.2.2.2 hWb1.1 hWb1.2⟩)
    (cpuStages s₁.1).2.2.1.2.2.2.2.2.1 (cpuStages s₂.1).2.2.1.2.2.2.2.2.1
    v₁.axiOut.2.1.2.2.1 v₂.axiOut.2.1.2.2.1
  rw [← v₁.hW1.2.2.2.1, hDcWbV, hAxiRdy, hAxiRspV, hAxiRspE, ← v₂.hW1.2.2.2.1] at hDcC
  obtain ⟨_, _, hDcWbHalt, _, hDcRedo, _, _, _, _, _, hDcWbP⟩ := hDcC
  rw [← hDcWbV] at hDcWbP
  have hWbCom : v₁.wbCommit = v₂.wbCommit := by
    rw [v₁.hW3.1, v₂.hW3.1, hWbVR, hWbCtrlR, hPtwShQ, hDcRedo, hDcWbHalt]
    exact wbCommitEval_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ (fun h1 => by
      have hV : v₁.dcWbValid = 1#1 := by rw [hDcWbEq, hWbV, hWbCtrlQ]; exact h1
      have hP := hDcWbP hV
      exact ⟨hP.2.2.2.1, hP.2.1, hP.2.2.1⟩)
  rw [← ctView_wbCommit_eq_coreWbCommit v₁, ← ctView_wbCommit_eq_coreWbCommit v₂, hWbCom]

/-- Every bare-M-mode RV32IM memory instruction (`memEn = 1#1`) decodes with
`aluCtrl = addSub`, `isDiv = 0#1`, `shiftCtrl = disable`, and `branchCtrl = inc`. -/
theorem rv32Decode_bare_mem_ctrl_ok (inst : BitVec 32) (hBare : IsBareMModeRv32imInst inst) :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    c.memEn = 1#1 →
      c.aluCtrl = AluCtrl.addSub ∧ c.isDiv = 0#1 ∧
      c.shiftCtrl = ShiftCtrl.disable ∧ c.branchCtrl = BranchCtrl.inc := by
  intro c hMem
  have hP := (rv32Decode_bareMMode_props inst hBare).2.2.2.1 hMem
  exact ⟨hP.2.2.2.1, hP.2.1, hP.2.2.2.2.1, hP.2.2.1⟩

end

/-! ## Strict Axiom Hygiene Audit (`<= std3`, ZERO `Kraken.*`) -/

section AxiomAudit

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.CorePubStateEqNS.absPc_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CorePubStateEqNS.absPc_eq

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.CorePubStateEqNS.wbFire_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CorePubStateEqNS.wbFire_eq

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.coreBusStep_pubStateEqNS_lockstep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coreBusStep_pubStateEqNS_lockstep

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.rv32Decode_bare_mem_ctrl_ok'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rv32Decode_bare_mem_ctrl_ok

end AxiomAudit

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines
