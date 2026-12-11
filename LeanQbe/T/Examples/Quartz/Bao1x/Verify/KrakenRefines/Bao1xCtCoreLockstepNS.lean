/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObs
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

@[expose] public section

/-!
# Baochip-1x Speculative-Shadow-Safe Core & 3-Domain VexCore CT Lockstep (100% Kraken-Free)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtCoreLockstepNS`)

**100% Kraken-free** (`0` `Kraken.*` imports, `0` `import all`, `<= std3`, `0` `sorry`,
`0` `native_decide`, `0` `bv_decide`, `0` warnings) speculative-shadow-safe 1-cycle live-RTL
constant-time lockstep for `Core.stepCpuAclk` (`CoreBusStep`) and 3-clock-domain
`Core.qVexRiscvCore` (`VexCoreBusStep`), plus `rv32Decode_bare_ctrl_ok`, `PostRaFetchSafe`,
`Bao1xCtCorePubInit`, and `Bao1xCtVexPubInit`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc AddrMap AxiTypes AxiFabric CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs DecodeSpecs DatapathIsaSpecs CoreStageSpecs
  CacheSpecs DebugSpecs CsrMmuSpecs PipeArbFetchRegSpecs Rv32DatapathRef
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants Rv32IsaSpec CoreInv CoreBridge
  CoreInvConcrete CoreInvPreservation CoreRefinesStep Baochip1xRefinesRv32 Baochip1xChipRams18

/-! ## 1. Speculative-Shadow-Safe Core Public Equivalence (`CorePubStateEqNS`) -/

private theorem bv1_and_one_l' (x : BitVec 1) : (1#1 &&& x) = x := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_and_zero_l' (x : BitVec 1) : (0#1 &&& x) = 0#1 := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_and_zero_r' (x : BitVec 1) : (x &&& 0#1) = 0#1 := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_or_zero_r' (x : BitVec 1) : (x ||| 0#1) = x := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_or_one_l' (x : BitVec 1) : (1#1 ||| x) = 1#1 := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_or_one_r' (x : BitVec 1) : (x ||| 1#1) = 1#1 := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_not_one' : BitVec.ofBool ((1#1 : BitVec 1) == 0#1) = 0#1 := by decide
private theorem bv1_not_zero' : BitVec.ofBool ((0#1 : BitVec 1) == 0#1) = 1#1 := by decide

private theorem fin4_cases_ct (w : Fin 4) :
    w = ⟨0, by decide⟩ ∨ w = ⟨1, by decide⟩ ∨ w = ⟨2, by decide⟩ ∨ w = ⟨3, by decide⟩ := by
  rcases w with ⟨n, hn⟩
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem qvec4OfFn_congr {α : Type} {f g : Fin 4 → α} (h : ∀ w : Fin 4, f w = g w) :
    qvec4OfFn f = qvec4OfFn g := by
  unfold qvec4OfFn
  rw [h 0, h 1, h 2, h 3]

/-- **Speculative-Shadow-Safe Core Public Microarchitectural Equivalence (`CorePubStateEqNS`):**
Identical to `CorePubStateEq`, except `dcacheTags` separates `.mem` (always equal across both runs)
from `.rdReg` (required equal ONLY when `mem.valid = 1#1 ∧ mem.ctrl.wb.memEn = 1#1`, when
`DataCache` actually consumes the registered tag read output). This makes speculative `ex`
instructions behind mispredicted branches (`mem.valid = 1#1 ∧ mem.branchDo = 1#1`) 100%
unobservable! -/
structure CorePubStateEqNS (s₁ : CoreBridge.CoreWithRams) (env₁ : Bao1xBusEnvState)
    (s₂ : CoreBridge.CoreWithRams) (env₂ : Bao1xBusEnvState) : Prop where
  fetchEq         : cpuFetch s₁.1 = cpuFetch s₂.1
  decompEq        : cpuDecomp s₁.1 = cpuDecomp s₂.1
  stagesEq        : StageRegsPubEq (cpuStages s₁.1) (cpuStages s₂.1)
  regFileEq       : RegFilePubEq (cpuRegFile s₁.1) (cpuRegFile s₂.1)
  mulDivEq        : MulDivPubEq (cpuMulDiv s₁.1) (cpuMulDiv s₂.1)
  csrTrapEq       : cpuCsrTrap s₁.1 = cpuCsrTrap s₂.1
  mmuEq           : MmuPubEq (cpuMmu s₁.1) (cpuMmu s₂.1)
  icacheEq        : cpuICache s₁.1 = cpuICache s₂.1
  dcacheEq        :
    DataCachePubEq (cpuStages s₁.1) (cpuStages s₂.1) (cpuDCache s₁.1) (cpuDCache s₂.1)
  dbusAxiEq       : DbusAxiPubEq (cpuDbusAxi s₁.1) (cpuDbusAxi s₂.1)
  icacheBanksEq   : s₁.2.icacheBanks = s₂.2.icacheBanks
  icacheTagsEq    : s₁.2.icacheTags = s₂.2.icacheTags
  dcacheTagsMemEq : ∀ w : Fin 4, (s₁.2.dcacheTags w).mem = (s₂.2.dcacheTags w).mem
  dcacheTagsRdEq  :
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid = 1#1 →
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.ctrl.wb.memEn = 1#1 →
    ∀ w : Fin 4, (s₁.2.dcacheTags w).rdReg = (s₂.2.dcacheTags w).rdReg
  busEnvEq        : BusEnvPubEq env₁ env₂

/-- Every `CorePubStateEq` immediately implies `CorePubStateEqNS`. -/
theorem CorePubStateEq.toNS {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ env₂ : Bao1xBusEnvState}
    (h : CorePubStateEq s₁ env₁ s₂ env₂) : CorePubStateEqNS s₁ env₁ s₂ env₂ where
  fetchEq         := h.fetchEq
  decompEq        := h.decompEq
  stagesEq        := h.stagesEq
  regFileEq       := h.regFileEq
  mulDivEq        := h.mulDivEq
  csrTrapEq       := h.csrTrapEq
  mmuEq           := h.mmuEq
  icacheEq        := h.icacheEq
  dcacheEq        := h.dcacheEq
  dbusAxiEq       := h.dbusAxiEq
  icacheBanksEq   := h.icacheBanksEq
  icacheTagsEq    := h.icacheTagsEq
  dcacheTagsMemEq := fun w => by rw [h.dcacheTagsEq]
  dcacheTagsRdEq  := fun _ _ w => by rw [h.dcacheTagsEq]
  busEnvEq        := h.busEnvEq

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

private theorem bareMMode_mmuLookup_idle_ns
    {s : CoreBridge.CoreWithRams} {inp : CpuAclkIn.interp}
    (hBare : CoreBareMModeInv s)
    (hGod0 : inp.2.2.2.2.2.2.1.1.2.2.1 = 0#1)
    (v : CtStepView s.1 inp) :
    v.mmuComb.2.2.2.1 = 0#1 ∧ v.mmuComb.1.2.2.2.1 = 0#1 ∧
    v.mmuComb.2.1.2.2.2.2.2.1 = 0#1 := by
  have hSatp0 : qget((cpuCsrTrap s.1) .file.satp.mode) = 0#1 := hBare.satpBare
  have hPtw0 : qget((cpuMmu s.1) .ptw.state) = 0#3 := hBare.ptwIdle
  have hSatpE : v.csrEarly.2.1.1.1 = 0#1 := by
    rw [v.hW1.2.2.2.2.1]
    dsimp only [QCombModule.eval, CsrTrap.csrTrapEarlyMod, CsrTrap.csrTrapEarlyFn, QFns.interp,
      CsrTrap.csrTrapEarlyBody, CsrTrap.CsrTrapEarlyIn, CsrTrap.CsrTrapEarlyInRec.qtype,
      CsrTrap.CsrTrapEarlyOut, CsrTrap.CsrTrapEarlyOutRec.qtype, CsrTrap.CsrTrapState,
      CsrTrap.CsrTrapStateRec.qtype, CsrTrap.CsrFile, CsrTrap.CsrFileRec.qtype,
      CsrTrap.SatpState, CsrTrap.SatpStateRec.qtype, MmuCsrView, MmuCsrViewRec.qtype,
      MmuSatp, MmuSatpRec.qtype, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    exact hSatp0
  rw [v.hW1.2.2.2.2.2, hSatpE, hGod0]
  rcases hM : cpuMmu s.1 with ⟨it, dt, ⟨ps, po, v1, v0, p1, p0, rsp, ⟨⟩⟩, ⟨⟩⟩
  have hPs0 : ps = 0#3 := by rw [hM] at hPtw0; exact hPtw0
  subst hPs0
  dsimp only [QCombModule.eval, Mmu.mmuLookup, Mmu.mmuLookupBody, mkCombE,
    Mmu.MmuLookupIn.qtype, Mmu.MmuLookupOut.qtype, Mmu.MmuState.qtype, Mmu.PtwStateRec.qtype,
    Mmu.MmuCsrCtrl.qtype, Mmu.itlbRsp, Mmu.ItlbOut.qtype, Mmu.dtlbRsp, Mmu.DtlbOut.qtype,
    Mmu.sv32Translate, Mmu.Sv32TransRes.qtype, PtwState.toQ, PrivMode.toQ, QFns.interp,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  exact ⟨by decide, by simp, by simp⟩

private theorem wbCommitEval_pubEq_ns
    (wbV wbMen ptwW rfWe : BitVec 1) (envC : BitVec 3) (dcRedo dcHalt : BitVec 1)
    (a1 a2 m1 m2 u1 u2 : BitVec 1)
    (hFault : (wbV &&& wbMen) = 1#1 → a1 = a2 ∧ m1 = m2 ∧ u1 = u2) :
    PipeArb.wbCommitEval.eval (wbV, wbMen, ptwW, rfWe, envC, dcRedo, dcHalt, a1, m1, u1, ()) =
    PipeArb.wbCommitEval.eval (wbV, wbMen, ptwW, rfWe, envC, dcRedo, dcHalt, a2, m2, u2, ()) := by
  dsimp only [QCombModule.eval, PipeArb.wbCommitEval, mkCombE, PipeArb.wbCommitBody,
    PipeArb.WbCommitIn, PipeArb.WbCommitInRec.qtype, PipeArb.WbCommit, PipeArb.WbCommitRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  rcases bv1_cases (wbV &&& wbMen) with h0 | h1
  · rcases bv1_cases wbV with rfl | rfl <;> rcases bv1_cases wbMen with rfl | rfl
    · simp; rfl
    · simp; rfl
    · simp; rfl
    · exact absurd h0 (by decide)
  · obtain ⟨h1', h2', h3'⟩ := hFault h1
    subst h1'; subst h2'; subst h3'; rfl

private theorem ctView_wbCommit_eq_coreWbCommit_ns
    {st : CpuAclkState.interp} {inp : CpuAclkIn.interp} (v : CtStepView st inp) :
    v.wbCommit = coreWbCommit st := by
  rw [v.hW3.1]
  dsimp only [coreWbCommit, StageRegs.WbStageRec.ofQ, StageRegs.WbCtrlRec.ofQ,
    QPath.get, QType.structGetAt]
  have hDc : v.dcComb = DataCache.dcacheWbCombMod.eval
      (cpuDCache st, ((st.2.2.1.2.2.1.1 &&& st.2.2.1.2.2.1.2.2.2.1.2.2.2.1) |||
        st.2.2.1.2.2.2.1.2.1), st.2.2.1.2.2.1.2.2.2.2.2.1,
       (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).1,
       (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.1,
       (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.2.2.1,
       (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.2.1, ()) := by
    rw [v.hW1.2.2.2.1, v.hW1.2.2.1, v.hW1.1]; rfl
  rw [hDc]; rfl

private theorem coreTimingObs_eq_of_ctView_ns
    {st₁ st₂ : CpuAclkState.interp} {inp₁ inp₂ : CpuAclkIn.interp}
    (v₁ : CtStepView st₁ inp₁) (v₂ : CtStepView st₂ inp₂)
    (hIb : v₁.icRes = v₂.icRes)
    (hAwV : qget(v₁.axiOut.axiAw.valid) = qget(v₂.axiOut.axiAw.valid))
    (hAwP : qget(v₁.axiOut.axiAw.valid) = 1#1 →
      qget(v₁.axiOut.axiAw.addr) = qget(v₂.axiOut.axiAw.addr) ∧
      qget(v₁.axiOut.axiAw.len) = qget(v₂.axiOut.axiAw.len) ∧
      qget(v₁.axiOut.axiAw.size) = qget(v₂.axiOut.axiAw.size))
    (hWV : qget(v₁.axiOut.axiW.valid) = qget(v₂.axiOut.axiW.valid))
    (hWP : qget(v₁.axiOut.axiW.valid) = 1#1 →
      qget(v₁.axiOut.axiW.payload.strb) = qget(v₂.axiOut.axiW.payload.strb) ∧
      qget(v₁.axiOut.axiW.payload.last) = qget(v₂.axiOut.axiW.payload.last))
    (hBr : qget(v₁.axiOut.axiBReady) = qget(v₂.axiOut.axiBReady))
    (hArV : qget(v₁.axiOut.axiAr.valid) = qget(v₂.axiOut.axiAr.valid))
    (hArP : qget(v₁.axiOut.axiAr.valid) = 1#1 →
      qget(v₁.axiOut.axiAr.addr) = qget(v₂.axiOut.axiAr.addr) ∧
      qget(v₁.axiOut.axiAr.len) = qget(v₂.axiOut.axiAr.len) ∧
      qget(v₁.axiOut.axiAr.size) = qget(v₂.axiOut.axiAr.size))
    (hRr : qget(v₁.axiOut.axiRReady) = qget(v₂.axiOut.axiRReady))
    (hWbCom : v₁.wbCommit = v₂.wbCommit)
    (hWbPc : (StageRegs.PipeStagesStateRec.ofQ (cpuStages st₁)).wb.pc =
             (StageRegs.PipeStagesStateRec.ofQ (cpuStages st₂)).wb.pc) :
    coreTimingObsOfCoreOut st₁ (cpuAclkStepFn st₁ inp₁).2 =
    coreTimingObsOfCoreOut st₂ (cpuAclkStepFn st₂ inp₂).2 := by
  have hIbCmd : qget((cpuAclkStepFn st₁ inp₁).2 .ibusCmd) =
                qget((cpuAclkStepFn st₂ inp₂).2 .ibusCmd) := by
    rw [v₁.hW2.2.2.1, v₂.hW2.2.2.1, hIb]
  have hAwEq :
      (if qget(v₁.axiOut.axiAw.valid) == 1#1 then qget(v₁.axiOut.axiAw.addr) else 0#32) =
      (if qget(v₂.axiOut.axiAw.valid) == 1#1 then qget(v₂.axiOut.axiAw.addr) else 0#32) ∧
      (if qget(v₁.axiOut.axiAw.valid) == 1#1 then qget(v₁.axiOut.axiAw.len) else 0#8) =
      (if qget(v₂.axiOut.axiAw.valid) == 1#1 then qget(v₂.axiOut.axiAw.len) else 0#8) ∧
      (if qget(v₁.axiOut.axiAw.valid) == 1#1 then qget(v₁.axiOut.axiAw.size) else 0#3) =
      (if qget(v₂.axiOut.axiAw.valid) == 1#1 then qget(v₂.axiOut.axiAw.size) else 0#3) := by
    rw [← hAwV]
    rcases bv1_cases qget(v₁.axiOut.axiAw.valid) with h0 | h1
    · simp [h0]
    · obtain ⟨hA, hL, hS⟩ := hAwP h1; simp [h1, hA, hL, hS]
  have hWEq :
      (if qget(v₁.axiOut.axiW.valid) == 1#1 then qget(v₁.axiOut.axiW.payload.strb) else 0#4) =
      (if qget(v₂.axiOut.axiW.valid) == 1#1 then qget(v₂.axiOut.axiW.payload.strb) else 0#4) ∧
      (if qget(v₁.axiOut.axiW.valid) == 1#1 then qget(v₁.axiOut.axiW.payload.last) else 0#1) =
      (if qget(v₂.axiOut.axiW.valid) == 1#1 then qget(v₂.axiOut.axiW.payload.last) else 0#1) := by
    rw [← hWV]
    rcases bv1_cases qget(v₁.axiOut.axiW.valid) with h0 | h1
    · simp [h0]
    · obtain ⟨hSt, hLa⟩ := hWP h1; simp [h1, hSt, hLa]
  have hArEq :
      (if qget(v₁.axiOut.axiAr.valid) == 1#1 then qget(v₁.axiOut.axiAr.addr) else 0#32) =
      (if qget(v₂.axiOut.axiAr.valid) == 1#1 then qget(v₂.axiOut.axiAr.addr) else 0#32) ∧
      (if qget(v₁.axiOut.axiAr.valid) == 1#1 then qget(v₁.axiOut.axiAr.len) else 0#8) =
      (if qget(v₂.axiOut.axiAr.valid) == 1#1 then qget(v₂.axiOut.axiAr.len) else 0#8) ∧
      (if qget(v₁.axiOut.axiAr.valid) == 1#1 then qget(v₁.axiOut.axiAr.size) else 0#3) =
      (if qget(v₂.axiOut.axiAr.valid) == 1#1 then qget(v₂.axiOut.axiAr.size) else 0#3) := by
    rw [← hArV]
    rcases bv1_cases qget(v₁.axiOut.axiAr.valid) with h0 | h1
    · simp [h0]
    · obtain ⟨hA, hL, hS⟩ := hArP h1; simp [h1, hA, hL, hS]
  have hObsEqOf : ∀ (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) (v : CtStepView st inp),
      coreTimingObsOfCoreOut st (cpuAclkStepFn st inp).2 =
        { ibusCmdValid := qget((cpuAclkStepFn st inp).2 .ibusCmd).1
        , ibusCmdAddr  := qget((cpuAclkStepFn st inp).2 .ibusCmd).2.1
        , ibusCmdSize  := qget((cpuAclkStepFn st inp).2 .ibusCmd).2.2.1
        , dbusAwValid  := qget(v.axiOut.axiAw.valid)
        , dbusAwAddr   :=
            if qget(v.axiOut.axiAw.valid) == 1#1 then qget(v.axiOut.axiAw.addr) else 0#32
        , dbusAwLen    :=
            if qget(v.axiOut.axiAw.valid) == 1#1 then qget(v.axiOut.axiAw.len) else 0#8
        , dbusAwSize   :=
            if qget(v.axiOut.axiAw.valid) == 1#1 then qget(v.axiOut.axiAw.size) else 0#3
        , dbusWValid   := qget(v.axiOut.axiW.valid)
        , dbusWStrb    :=
            if qget(v.axiOut.axiW.valid) == 1#1 then qget(v.axiOut.axiW.payload.strb) else 0#4
        , dbusWLast    :=
            if qget(v.axiOut.axiW.valid) == 1#1 then qget(v.axiOut.axiW.payload.last) else 0#1
        , dbusArValid  := qget(v.axiOut.axiAr.valid)
        , dbusArAddr   :=
            if qget(v.axiOut.axiAr.valid) == 1#1 then qget(v.axiOut.axiAr.addr) else 0#32
        , dbusArLen    :=
            if qget(v.axiOut.axiAr.valid) == 1#1 then qget(v.axiOut.axiAr.len) else 0#8
        , dbusArSize   :=
            if qget(v.axiOut.axiAr.valid) == 1#1 then qget(v.axiOut.axiAr.size) else 0#3
        , dbusRReady   := qget(v.axiOut.axiRReady)
        , dbusBReady   := qget(v.axiOut.axiBReady)
        , wbFire       := v.wbCommit.1
        , wbPc         := (StageRegs.PipeStagesStateRec.ofQ (cpuStages st)).wb.pc } :=
    fun st inp v => by rw [← v.hW1.2.1, ctView_wbCommit_eq_coreWbCommit_ns v]; rfl
  rw [hObsEqOf st₁ inp₁ v₁, hObsEqOf st₂ inp₂ v₂, hIbCmd,
      hAwEq.1, hAwEq.2.1, hAwEq.2.2, hAwV, hWEq.1, hWEq.2, hWV,
      hArEq.1, hArEq.2.1, hArEq.2.2, hArV, hRr, hBr, hWbCom, hWbPc]

private theorem dcacheWbComb_valid_of_cmd_ns (dc : DataCache.DataCacheState.interp)
    (dcWbValid memCmdReady memRspValid memRspError : BitVec 1) (stD rspD : BitVec 32) :
    let o := DataCache.dcacheWbCombMod.eval
      (dc, dcWbValid, stD, memCmdReady, memRspValid, rspD, memRspError, ())
    (o.2.1.1 = 1#1 → dcWbValid = 1#1) ∧ (o.2.2.1.2.2.1 = 1#1 → dcWbValid = 1#1) := by
  rcases bv1_cases dcWbValid with rfl | rfl
  · rcases dc with ⟨sA, sM, ⟨w, rq, te, cl, un, wh, mk, ⟨⟩⟩,
                    ⟨ar, av, fw, fc, fs, lr, ms, lv, lc, lw, le, lp, ⟨⟩⟩, ⟨⟩⟩
    dsimp only [DataCache.dcacheWbCombMod, QCombModule.eval, DataCache.dcacheWbCombFn, QFns.interp]
    generalize (fun y => (Lsu.amoAluBody (var := QType.interp) (fn := QType.interpFn)
      (QExpr.var y)).interp) = fAmo
    dsimp only [DataCache.dcacheWbCombBody, Mmu.dtlbFault, DataCache.DataCacheState,
      DataCache.DataCacheStateRec.qtype, DataCache.DCacheWbCombIn,
      DataCache.DCacheWbCombInRec.qtype, DataCache.DCacheWbCombOut,
      DataCache.DCacheWbCombOutRec.qtype, DataCache.DCacheStageB,
      DataCache.DCacheStageBRec.qtype, DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype,
      DataCache.DCacheMmuRsp, DataCache.DCacheMmuRspRec.qtype,
      DataCache.DCacheCpuOut, DataCache.DCacheCpuOutRec.qtype,
      DataCache.DCacheMemCmdOut, DataCache.DCacheMemCmdOutRec.qtype,
      DataCache.DCacheWbInternal, DataCache.DCacheWbInternalRec.qtype,
      Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype, Lsu.AmoAluIn, Lsu.AmoAluInRec.qtype,
      Mmu.DtlbFaultOut.qtype, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QExpr.btrue, QExpr.bfalse, QType.default, QType.defaultStruct]
    exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem jumpArb_pubEq_ns
    (j₁ j₂ : PipeArb.JumpArbIn.interp)
    (h1 : j₁.1 = j₂.1) (h2 : j₁.2.1 = j₂.2.1)
    (h3v : j₁.2.2.1.1 = j₂.2.2.1.1)
    (h3p : j₁.2.2.1.1 = 1#1 → j₁.2.2.1.2.1 = j₂.2.2.1.2.1)
    (h4 : j₁.2.2.2.1 = j₂.2.2.2.1) (h5 : j₁.2.2.2.2.1 = j₂.2.2.2.2.1) :
    PipeArb.jumpArb.eval j₁ = PipeArb.jumpArb.eval j₂ := by
  rcases j₁ with ⟨a1, b1, ⟨c1v, c1p, ⟨⟩⟩, d1, e1, ⟨⟩⟩
  rcases j₂ with ⟨a2, b2, ⟨c2v, c2p, ⟨⟩⟩, d2, e2, ⟨⟩⟩
  dsimp only at h1 h2 h3v h3p h4 h5
  subst h1; subst h2; subst h3v; subst h4; subst h5
  rcases bv1_cases c1v with rfl | rfl
  · dsimp only [PipeArb.jumpArb, QCombModule.eval, mkCombE, PipeArb.jumpArbBody,
      PipeArb.qPriorityFlow, PipeArb.JumpArbIn, PipeArb.JumpArbInRec.qtype,
      PipeArb.JumpArbOut, PipeArb.JumpArbOutRec.qtype, PipeArb.JumpSource,
      PipeArb.JumpSourceRec.qtype, QPath.get, QType.structGetAt, QFns.interp,
      QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
    rfl
  · rw [h3p rfl]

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
    rw [v₁.hW1.2.2.1, hPtwW0, bv1_or_zero_r']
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
    exact wbCommitEval_pubEq_ns _ _ _ _ _ _ _ _ _ _ _ _ _ (fun h1 => by
      have hV : v₁.dcWbValid = 1#1 := by rw [hDcWbEq, hWbV, hWbCtrlQ]; exact h1
      have hP := hDcWbP hV
      exact ⟨hP.2.2.2.1, hP.2.1, hP.2.2.1⟩)
  rw [← ctView_wbCommit_eq_coreWbCommit_ns v₁, ← ctView_wbCommit_eq_coreWbCommit_ns v₂, hWbCom]

private theorem stageRegsPubEq_trans {a b c : StageRegs.PipeStagesState.interp}
    (h1 : StageRegsPubEq a b) (h2 : StageRegsPubEq b c) : StageRegsPubEq a c :=
  ⟨⟨h1.1.1.trans h2.1.1, h1.1.2.1.trans h2.1.2.1, h1.1.2.2.1.trans h2.1.2.2.1,
    h1.1.2.2.2.1.trans h2.1.2.2.2.1, h1.1.2.2.2.2.trans h2.1.2.2.2.2⟩,
   ⟨h1.2.1.1.trans h2.2.1.1, h1.2.1.2.1.trans h2.2.1.2.1, h1.2.1.2.2.1.trans h2.2.1.2.2.1,
    h1.2.1.2.2.2.1.trans h2.2.1.2.2.2.1,
    fun hV => by
      have p1 := h1.2.1.2.2.2.2.1 hV
      have p2 := h2.2.1.2.2.2.2.1 (h1.2.1.1.symm.trans hV)
      exact ⟨p1.1.trans p2.1, fun hB => (p1.2 hB).trans (p2.2 (p1.1.symm.trans hB))⟩,
    fun hV hM => (h1.2.1.2.2.2.2.2 hV hM).trans
      (h2.2.1.2.2.2.2.2 (h1.2.1.1.symm.trans hV) (by rw [← h1.2.1.2.2.2.1]; exact hM))⟩,
   ⟨h1.2.2.1.1.trans h2.2.2.1.1, h1.2.2.1.2.1.trans h2.2.2.1.2.1,
    h1.2.2.1.2.2.1.trans h2.2.2.1.2.2.1, h1.2.2.1.2.2.2.1.trans h2.2.2.1.2.2.2.1,
    fun hV hM => (h1.2.2.1.2.2.2.2 hV hM).trans
      (h2.2.2.1.2.2.2.2 (h1.2.2.1.1.symm.trans hV) (by rw [← h1.2.2.1.2.2.2.1]; exact hM))⟩,
   h1.2.2.2.trans h2.2.2.2⟩

private theorem stageRegsNext_exM0_indep
    (st : StageRegs.PipeStagesState.interp)
    (rst dV dM exS exR mS mM mR wS wR wE : BitVec 1)
    (decPc decInst : BitVec 32) (decIsRvc : BitVec 1) (decCtrl : StageRegs.ExCtrl.interp)
    (rs1 rs2 sh sd mRf ptwAddr : BitVec 32) (dcRef mmuClr : BitVec 1)
    (a1 a2 : BitVec 32) (b1 b2 : BitVec 1) (h1 h2 : BitVec 31) :
    let arb : StageRegs.StageArbCtrl.interp := (dV, dM, exS, 0#1, exR, mS, mM, mR, wS, wR, wE, ())
    let r1 := (StageRegs.qStageRegsStep.stepFn st
      (rst, arb, (decPc, decInst, decIsRvc, decCtrl, rs1, rs2, a1, b1, h1, sh, sd, mRf,
       0#1, ptwAddr, dcRef, mmuClr, ()), ())).1
    let r2 := (StageRegs.qStageRegsStep.stepFn st
      (rst, arb, (decPc, decInst, decIsRvc, decCtrl, rs1, rs2, a2, b2, h2, sh, sd, mRf,
       0#1, ptwAddr, dcRef, mmuClr, ()), ())).1
    StageRegsPubEq r1 r2 := by
  rcases st with ⟨⟨ev, ep, ei, er,
                    ⟨⟨⟨e1, e2, e3, e4, e5, e6, e7, ⟨⟩⟩, e8, e9, e10, e11, ⟨⟩⟩, erest⟩,
                    ers1, ers2, ⟨⟩⟩,
                  ⟨mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ⟨⟩⟩,
                  ⟨wv, wp, wi, wc, wrf, wsd, ⟨⟩⟩, psh, ⟨⟩⟩
  let ec : StageRegs.ExCtrlRec.qtype.interp :=
    (((e1, e2, e3, e4, e5, e6, e7, ()), e8, e9, e10, e11, ()), erest)
  have hEval : ∀ (a : BitVec 32) (b : BitVec 1) (h : BitVec 31),
      let exV' := if (rst != 0#1) = true then 0#1
        else if (BitVec.ofBool (exS == 0#1) != 0#1) = true then dV &&& dM
        else BitVec.ofBool (exR == 0#1) &&& ev
      let memV' := if (rst != 0#1) = true then 0#1
        else if (BitVec.ofBool (mS == 0#1) != 0#1) = true then ev &&& 0#1
        else BitVec.ofBool (mR == 0#1) &&& mv
      let wbV' := if (rst != 0#1) = true then 0#1
        else if (BitVec.ofBool (wS == 0#1) != 0#1) = true then mv &&& mM
        else BitVec.ofBool (wR == 0#1) &&& wv
      let exN : StageRegs.ExStageRec.qtype.interp :=
        (exV', if (BitVec.ofBool (exS == 0#1) != 0#1) = true then
                 (exV', decPc, decInst, decIsRvc, decCtrl, rs1, rs2, ()).2
               else (ev, ep, ei, er, ec, ers1, ers2, ()).2)
      let memN : StageRegs.MemStageRec.qtype.interp :=
        (memV', if (BitVec.ofBool (mS == 0#1) != 0#1) = true then
                  (memV', ep,
                   (ei.extractLsb' 30 2, ei.extractLsb' 28 2, ei.extractLsb' 26 2,
                    ei.extractLsb' 12 3, ei.extractLsb' 7 5, ()),
                   ((e1, e2, e3, e4, 1#1 &&& e5, e6, e7, ()), e8, e9, e10, e11, ()),
                   ers1, b, if (0#1 != 0#1) = true then ptwAddr else a, sd, sh, h, ()).2
                else (mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ()).2)
      let wbN : StageRegs.WbStageRec.qtype.interp :=
        (wbV',
         if ((BitVec.ofBool (wS == 0#1) &&& BitVec.ofBool (wE == 0#1)) != 0#1) = true then mp
         else wp,
         if (BitVec.ofBool (wS == 0#1) != 0#1) = true then
           (wbV', mp, (mi.2.1, mi.2.2.2.1, mi.2.2.2.2.1, ()), mc.1, mRf, msd, ()).2.2
         else (wv, wp, wi, wc, wrf, wsd, ()).2.2)
      let pshN : StageRegs.PtwDbusShareRec.qtype.interp :=
        (BitVec.ofBool (rst == 0#1) &&&
          (if (BitVec.ofBool (mS == 0#1) != 0#1) = true then
            (0#1 &&& (BitVec.ofBool (dcRef == 0#1) &&& BitVec.ofBool (exS == 0#1))) else psh.1),
         BitVec.ofBool (rst == 0#1) &&&
          (BitVec.ofBool (mmuClr == 0#1) &&&
            (if (BitVec.ofBool (wS == 0#1) != 0#1) = true then psh.1 else psh.2.1)), ())
      (StageRegs.qStageRegsStep.stepFn
        ((ev, ep, ei, er, ec, ers1, ers2, ()),
         (mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ()),
         (wv, wp, wi, wc, wrf, wsd, ()), psh, ())
        (rst, (dV, dM, exS, 0#1, exR, mS, mM, mR, wS, wR, wE, ()),
         (decPc, decInst, decIsRvc, decCtrl, rs1, rs2, a, b, h, sh, sd, mRf,
          0#1, ptwAddr, dcRef, mmuClr, ()), ())).1 = (exN, memN, wbN, pshN, ()) := by
    intro a b h
    dsimp only [ec, QSeqModule.stepFn, StageRegs.qStageRegsStep, mkSeq, StageRegs.stageRegsNext,
      PipeArb.qPipeValid, StageRegs.PipeStagesState, StageRegs.PipeStagesStateRec.qtype,
      StageRegs.ExStage, StageRegs.ExStageRec.qtype, StageRegs.MemStage,
      StageRegs.MemStageRec.qtype,
      StageRegs.WbStage, StageRegs.WbStageRec.qtype, StageRegs.PtwDbusShare,
      StageRegs.PtwDbusShareRec.qtype, StageRegs.StageArbCtrl, StageRegs.StageArbCtrlRec.qtype,
      StageRegs.StageDatapathIn, StageRegs.StageDatapathInRec.qtype, StageRegs.StageRegsStepIn,
      StageRegs.StageRegsStepInRec.qtype, StageRegs.MemInstFields, StageRegs.MemInstFieldsRec.qtype,
      StageRegs.WbInstFields, StageRegs.WbInstFieldsRec.qtype, StageRegs.ExCtrl,
      StageRegs.ExCtrlRec.qtype, StageRegs.MemCtrl, StageRegs.MemCtrlRec.qtype, StageRegs.WbCtrl,
      StageRegs.WbCtrlRec.qtype, StageRegs.sliceMemInst, StageRegs.sliceWbInst,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QExpr.btrue, QExpr.bfalse]
    exact Prod.ext (Prod.ext rfl (by rcases bv1_cases exS with rfl | rfl <;> rfl))
      (Prod.ext (Prod.ext rfl (by rcases bv1_cases mS with rfl | rfl <;> rfl))
        (Prod.ext (Prod.ext rfl (Prod.ext rfl (by rcases bv1_cases wS with rfl | rfl <;> rfl)))
          rfl))
  change StageRegsPubEq _ _
  rw [hEval a1 b1 h1, hEval a2 b2 h2]
  dsimp only [StageRegsPubEq, StageRegs.PipeStagesStateRec.ofQ, StageRegs.ExStageRec.ofQ,
    StageRegs.MemStageRec.ofQ, StageRegs.WbStageRec.ofQ, StageRegs.PtwDbusShareRec.ofQ]
  rcases bv1_cases mS with rfl | rfl
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl,
       fun hV => by rcases bv1_cases rst with rfl | rfl <;> simp at hV,
       fun hV _ => by rcases bv1_cases rst with rfl | rfl <;> simp at hV⟩,
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, rfl⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl⟩,
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, rfl⟩

/-- Non-speculative `StageRegs` lockstep: `hExBr` and `hExAlu` are ONLY required when
`arb.exMove = 1#1` (so a flushed speculative `ex` behind `mem.branchDo = 1#1` needs ZERO
data-independence hypothesis!). -/
theorem stageRegsNext_pubEq_ns
    {st₁ st₂ : StageRegs.PipeStagesState.interp}
    (hPub : StageRegsPubEq st₁ st₂)
    (rst : BitVec 1) (arb : StageRegs.StageArbCtrl.interp)
    (decPc decInst : BitVec 32) (decIsRvc : BitVec 1) (decCtrl : StageRegs.ExCtrl.interp)
    (rs1₁ rs1₂ rs2₁ rs2₂ alu₁ alu₂ sh₁ sh₂ sd₁ sd₂ mRf₁ mRf₂ : BitVec 32)
    (brDo₁ brDo₂ : BitVec 1) (brHi₁ brHi₂ : BitVec 31)
    (ptwAddr : BitVec 32) (dcRef mmuClr : BitVec 1)
    (hExBr : arb.2.2.2.1 = 1#1 → (StageRegs.PipeStagesStateRec.ofQ st₁).ex.valid = 1#1 →
      brDo₁ = brDo₂ ∧ (brDo₁ = 1#1 → brHi₁ = brHi₂))
    (hExAlu : arb.2.2.2.1 = 1#1 → (StageRegs.PipeStagesStateRec.ofQ st₁).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ st₁).ex.ctrl.mem.wb.memEn = 1#1 → alu₁ = alu₂)
    (hMemRf : (StageRegs.PipeStagesStateRec.ofQ st₁).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ st₁).mem.ctrl.wb.memEn = 1#1 → mRf₁ = mRf₂) :
    let dp₁ : StageRegs.StageDatapathIn.interp :=
      (decPc, decInst, decIsRvc, decCtrl, rs1₁, rs2₁, alu₁, brDo₁, brHi₁, sh₁, sd₁, mRf₁,
       0#1, ptwAddr, dcRef, mmuClr, ())
    let dp₂ : StageRegs.StageDatapathIn.interp :=
      (decPc, decInst, decIsRvc, decCtrl, rs1₂, rs2₂, alu₂, brDo₂, brHi₂, sh₂, sd₂, mRf₂,
       0#1, ptwAddr, dcRef, mmuClr, ())
    StageRegsPubEq
      (StageRegs.qStageRegsStep.stepFn st₁ (rst, arb, dp₁, ())).1
      (StageRegs.qStageRegsStep.stepFn st₂ (rst, arb, dp₂, ())).1 := by
  rcases arb with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  rcases bv1_cases exM with rfl | rfl
  · exact stageRegsPubEq_trans
      (stageRegsNext_pubEq hPub rst (dV, dM, exS, 0#1, exR, mS, mM, mR, wS, wR, wE, ())
        decPc decInst decIsRvc decCtrl rs1₁ rs1₂ rs2₁ rs2₂ alu₁ alu₁ sh₁ sh₂ sd₁ sd₂ mRf₁ mRf₂
        brDo₁ brDo₁ brHi₁ brHi₁ ptwAddr dcRef mmuClr
        (fun _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ => rfl) hMemRf)
      (stageRegsNext_exM0_indep st₂ rst dV dM exS exR mS mM mR wS wR wE
        decPc decInst decIsRvc decCtrl rs1₂ rs2₂ sh₂ sd₂ mRf₂ ptwAddr dcRef mmuClr
        alu₁ alu₂ brDo₁ brDo₂ brHi₁ brHi₂)
  · exact stageRegsNext_pubEq hPub rst (dV, dM, exS, 1#1, exR, mS, mM, mR, wS, wR, wE, ())
      decPc decInst decIsRvc decCtrl rs1₁ rs1₂ rs2₁ rs2₂ alu₁ alu₂ sh₁ sh₂ sd₁ sd₂ mRf₁ mRf₂
      brDo₁ brDo₂ brHi₁ brHi₂ ptwAddr dcRef mmuClr (hExBr rfl) (hExAlu rfl) hMemRf

/-- Write-only `RamCmd` agreement (`wr_en`, and `(wr_mask, wr_addr, wr_data)` when `wr_en = 1#1`):
preserves `(SyncRamState).mem` unconditionally, even when `rd_addr` differs! -/
def RamCmdWrEq {a d m : Nat} (c₁ c₂ : (Ram1w1rsCmd a d m).interp) : Prop :=
  ramWrEn (ramCmdWr c₁) = ramWrEn (ramCmdWr c₂) ∧
  (ramWrEn (ramCmdWr c₁) = 1#1 →
    ramWrMask (ramCmdWr c₁) = ramWrMask (ramCmdWr c₂) ∧
    ramWrAddr (ramCmdWr c₁) = ramWrAddr (ramCmdWr c₂) ∧
    ramWrData (ramCmdWr c₁) = ramWrData (ramCmdWr c₂))

theorem syncRamStep_mem_eq_of_wrEq {a d m : Nat} {expandMask : BitVec m → BitVec d}
    {cmd₁ cmd₂ : (Ram1w1rsCmd a d m).interp} {s₁ s₂ s₁' s₂' : SramModel.SyncRamState a d}
    (hMem : s₁.mem = s₂.mem) (hWr : RamCmdWrEq cmd₁ cmd₂)
    (h1 : SyncRamStep expandMask cmd₁ s₁ s₁') (h2 : SyncRamStep expandMask cmd₂ s₂ s₂') :
    s₁'.mem = s₂'.mem := by
  rcases h1 with ⟨hm1, _, _⟩; rcases h2 with ⟨hm2, _, _⟩
  funext addr
  rw [hm1 addr, hm2 addr, hMem, ← hWr.1]
  rcases bv1_cases (ramWrEn (ramCmdWr cmd₁)) with h0 | h1e
  · simp [h0]
  · obtain ⟨hMk, hWa, hWd⟩ := hWr.2 h1e
    simp [h1e, hMk, hWa, hWd]

theorem syncRamStep_rdReg_eq_of_cmdPubEq {a d m : Nat} {expandMask : BitVec m → BitVec d}
    {cmd₁ cmd₂ : (Ram1w1rsCmd a d m).interp} {s₁ s₂ s₁' s₂' : SramModel.SyncRamState a d}
    (hMem : s₁.mem = s₂.mem)
    (hRdHold : ramRdEn (ramCmdRd cmd₁) = 0#1 → s₁.rdReg = s₂.rdReg)
    (hCmd : RamCmdPubEq cmd₁ cmd₂)
    (h1 : SyncRamStep expandMask cmd₁ s₁ s₁') (h2 : SyncRamStep expandMask cmd₂ s₂ s₂')
    (hRdw : isRdwHazard cmd₁ → s₁'.rdReg = s₂'.rdReg) :
    s₁'.rdReg = s₂'.rdReg := by
  rcases h1 with ⟨_, hr0_1, hr1_1⟩; rcases h2 with ⟨_, hr0_2, hr1_2⟩
  rcases hCmd with ⟨hWe, hWp, hRe, hRa⟩
  rcases bv1_cases (ramRdEn (ramCmdRd cmd₁)) with h0 | h1e
  · exact (hr0_1 h0).trans ((hRdHold h0).trans (hr0_2 (hRe.symm.trans h0)).symm)
  · have hRa' := hRa h1e
    by_cases hHz : ramWrEn (ramCmdWr cmd₁) = 1#1 ∧
        ramRdAddr (ramCmdRd cmd₁) = ramWrAddr (ramCmdWr cmd₁)
    · exact hRdw ⟨h1e, hHz.1, hHz.2⟩
    · have hHz2 : ¬(ramWrEn (ramCmdWr cmd₂) = 1#1 ∧
          ramRdAddr (ramCmdRd cmd₂) = ramWrAddr (ramCmdWr cmd₂)) := by
        intro ⟨hw2, ha2⟩
        have hw1 : ramWrEn (ramCmdWr cmd₁) = 1#1 := hWe.trans hw2
        obtain ⟨_, hWa, _⟩ := hWp hw1
        exact hHz ⟨hw1, hRa'.trans (ha2.trans hWa.symm)⟩
      rw [hr1_1 h1e hHz, hr1_2 (hRe.symm.trans h1e) hHz2, hMem, hRa']

set_option maxHeartbeats 800000 in
private theorem dcacheNext_sameDc_diff_ex_tWays
    (rst exValid memValid memStuck wbValid wbStuck wbFire memCmdRdy memRspV memRspE : BitVec 1)
    (dc : DataCache.DataCacheState.interp)
    (hFlDone : (DataCache.DataCacheStateRec.ofQ dc).ctrl.flusherCounter.extractLsb' 7 1 = 1#1)
    (wbc : DataCache.DCacheWbInternal.interp)
    (exReq : Lsu.LsuDcReq.interp) (exA₁ exA₂ memA : BitVec 12)
    (mmuRsp : DataCache.DCacheMmuRsp.interp) (wbStD rspD : BitVec 32)
    (flSingle : BitVec 1) (flLine : BitVec 7)
    (dWays : QVec (BitVec 32) 4) (tWays₁ tWays₂ : QVec (BitVec 22) 4) :
    let inA : DataCache.DCacheNextIn.interp :=
      (rst, dc, wbc, (exValid, exA₁, exReq, ()), (memValid, memStuck, memA, mmuRsp, ()),
       (wbValid, wbStuck, wbFire, wbStD, ()),
       (0#1, flSingle, flLine, memCmdRdy, memRspV, rspD, memRspE, ()), (dWays, tWays₁, ()), ())
    let inB : DataCache.DCacheNextIn.interp :=
      (rst, dc, wbc, (exValid, exA₂, exReq, ()), (memValid, memStuck, memA, mmuRsp, ()),
       (wbValid, wbStuck, wbFire, wbStD, ()),
       (0#1, flSingle, flLine, memCmdRdy, memRspV, rspD, memRspE, ()), (dWays, tWays₂, ()), ())
    let rA := DataCache.dcacheNextMod.eval inA
    let rB := DataCache.dcacheNextMod.eval inB
    (DataCache.DataCacheStateRec.ofQ rA.1).ctrl =
      (DataCache.DataCacheStateRec.ofQ rB.1).ctrl ∧
    (∀ w : Fin 4, RamCmdWrEq (qvec4Get rA.2.1.2.1 w) (qvec4Get rB.2.1.2.1 w)) ∧
    ((exValid = 1#1 → exA₁ = exA₂) →
      ∀ w : Fin 4, RamCmdPubEq (qvec4Get rA.2.1.2.1 w) (qvec4Get rB.2.1.2.1 w)) ∧
    ((exA₁ = exA₂ ∨ memStuck = 1#1) →
      (DataCache.DataCacheStateRec.ofQ rA.1).stageA =
        (DataCache.DataCacheStateRec.ofQ rB.1).stageA) ∧
    (DataCache.DataCacheStateRec.ofQ rA.1).stageBMmu =
      (DataCache.DataCacheStateRec.ofQ rB.1).stageBMmu ∧
    ((tWays₁ = tWays₂ ∨ wbStuck = 1#1) →
      (DataCache.DataCacheStateRec.ofQ rA.1).stageB =
        (DataCache.DataCacheStateRec.ofQ rB.1).stageB) := by
  rcases dc with ⟨sA, sM, ⟨w_, rq, te, cl, un, wh, mk, ⟨⟩⟩,
                  ⟨ar, av, fw, fc, fs, lr, ms, lv, lc, lw, le, lp, ⟨⟩⟩, ⟨⟩⟩
  rcases wbc with ⟨amo, abf, slv, amw, scf, mcv, crd, ⟨⟩⟩
  let dc0 : DataCache.DataCacheState.interp :=
    (sA, sM, (w_, rq, te, cl, un, wh, mk, ()),
     (ar, av, fw, fc, fs, lr, ms, lv, lc, lw, le, lp, ()), ())
  let wbc0 : DataCache.DCacheWbInternal.interp := (amo, abf, slv, amw, scf, mcv, crd, ())
  let evalF : BitVec 12 → QVec (BitVec 22) 4 → DataCache.DCacheNextOut.interp := fun ea tw =>
    DataCache.dcacheNextMod.eval
      (rst, dc0, wbc0, (exValid, ea, exReq, ()), (memValid, memStuck, memA, mmuRsp, ()),
       (wbValid, wbStuck, wbFire, wbStD, ()),
       (0#1, flSingle, flLine, memCmdRdy, memRspV, rspD, memRspE, ()), (dWays, tw, ()), ())
  change (DataCache.DataCacheStateRec.ofQ (evalF exA₁ tWays₁).1).ctrl =
      (DataCache.DataCacheStateRec.ofQ (evalF exA₂ tWays₂).1).ctrl ∧
    (∀ w : Fin 4, RamCmdWrEq (qvec4Get (evalF exA₁ tWays₁).2.1.2.1 w)
                             (qvec4Get (evalF exA₂ tWays₂).2.1.2.1 w)) ∧
    ((exValid = 1#1 → exA₁ = exA₂) →
      ∀ w : Fin 4, RamCmdPubEq (qvec4Get (evalF exA₁ tWays₁).2.1.2.1 w)
                               (qvec4Get (evalF exA₂ tWays₂).2.1.2.1 w)) ∧
    ((exA₁ = exA₂ ∨ memStuck = 1#1) →
      (DataCache.DataCacheStateRec.ofQ (evalF exA₁ tWays₁).1).stageA =
        (DataCache.DataCacheStateRec.ofQ (evalF exA₂ tWays₂).1).stageA) ∧
    (DataCache.DataCacheStateRec.ofQ (evalF exA₁ tWays₁).1).stageBMmu =
      (DataCache.DataCacheStateRec.ofQ (evalF exA₂ tWays₂).1).stageBMmu ∧
    ((tWays₁ = tWays₂ ∨ wbStuck = 1#1) →
      (DataCache.DataCacheStateRec.ofQ (evalF exA₁ tWays₁).1).stageB =
        (DataCache.DataCacheStateRec.ofQ (evalF exA₂ tWays₂).1).stageB)
  have hCtrlEq : (DataCache.DataCacheStateRec.ofQ (evalF exA₁ tWays₁).1).ctrl =
      (DataCache.DataCacheStateRec.ofQ (evalF exA₂ tWays₂).1).ctrl := by
    let cRef : DataCache.DCacheCtrlRec :=
      { amoResultReg := amo
      , amoResultValid := wbStuck
      , flusherWaitDone := BitVec.ofBool (rst == 0#1) &&&
          (fs ||| (BitVec.ofBool ((fw &&& fc.extractLsb' 7 1) == 0#1) &&& fw))
      , flusherCounter := if (rst != 0#1) = true then 0#8
          else if (fs != 0#1) = true then 0#8
          else if (BitVec.ofBool (fc.extractLsb' 7 1 == 0#1) != 0#1) = true then fc + 1#8
          else fc
      , flusherStart := rst ||| (BitVec.ofBool (fw == 0#1) &&& (BitVec.ofBool (fs == 0#1) &&& 0#1))
      , lrScReserved := BitVec.ofBool (rst == 0#1) &&&
          (if ((wbValid &&& (wbFire &&& BitVec.ofBool (abf == 0#1))) != 0#1) = true then
            BitVec.ofBool (rq.1 == 0#1) &&& (rq.2.2.1 ||| lr) else lr)
      , memCmdSent := BitVec.ofBool ((rst ||| BitVec.ofBool (wbStuck == 0#1)) == 0#1) &&&
          ((mcv &&& memCmdRdy) ||| ms)
      , loaderValid := BitVec.ofBool ((rst ||| ((lv &&& memRspV) &&&
          BitVec.ofBool (lc == 7#3))) == 0#1) &&& (slv ||| lv)
      , loaderCounter := if (rst != 0#1) = true then 0#3
          else if ((lv &&& memRspV) != 0#1) = true then lc + 1#3 else lc
      , loaderWays := if (rst != 0#1) = true then 1#4
          else if (lv != 0#1) = true then lw
          else BitVec.cast (by decide : 3 + 1 = 4) (lw.extractLsb' 0 3 ++ lw.extractLsb' 3 1)
      , loaderError := BitVec.ofBool ((rst ||| ((lv &&& memRspV) &&&
          BitVec.ofBool (lc == 7#3))) == 0#1) &&& (((lv &&& memRspV) &&& memRspE) ||| le)
      , loaderValidPrev := lv }
    have hC : ∀ (ea : BitVec 12) (tw : QVec (BitVec 22) 4),
        (DataCache.DataCacheStateRec.ofQ (evalF ea tw).1).ctrl = cRef := by
      intro ea tw
      dsimp only [evalF, dc0, wbc0, cRef, DataCache.DataCacheStateRec.ofQ,
        DataCache.DCacheCtrlRec.ofQ, DataCache.dcacheNextMod, QCombModule.eval,
        DataCache.dcacheNextFn, DataCache.dcacheNextBody, CacheCommon.stepFlushCounter,
        CacheCommon.beatStep, CacheCommon.beatLast, CacheCommon.victimStep, CacheCommon.dcacheCfg,
        DataCache.DCacheNextIn, DataCache.DCacheNextInRec.qtype, DataCache.DCacheNextOut,
        DataCache.DCacheNextOutRec.qtype, DataCache.DataCacheState,
        DataCache.DataCacheStateRec.qtype, DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype,
        DataCache.DCacheStageB, DataCache.DCacheStageBRec.qtype, DataCache.DCacheExecIn,
        DataCache.DCacheExecInRec.qtype, DataCache.DCacheMemIn, DataCache.DCacheMemInRec.qtype,
        DataCache.DCacheWbCtrlIn, DataCache.DCacheWbCtrlInRec.qtype, DataCache.DCacheFlushMemIn,
        DataCache.DCacheFlushMemInRec.qtype, DataCache.DCacheWbInternal,
        DataCache.DCacheWbInternalRec.qtype, Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype,
        QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QExpr.btrue,
        QExpr.bfalse]
      simp only [bv1_and_zero_l', ↓reduceIte]
      rcases bv1_cases lv with rfl | rfl <;> rfl
    exact (hC exA₁ tWays₁).trans (hC exA₂ tWays₂).symm
  have hMmuEq : (DataCache.DataCacheStateRec.ofQ (evalF exA₁ tWays₁).1).stageBMmu =
      (DataCache.DataCacheStateRec.ofQ (evalF exA₂ tWays₂).1).stageBMmu := by
    let mRef := DataCache.DCacheMmuRspRec.ofQ
      (if ((BitVec.ofBool (wbStuck == 0#1) &&& BitVec.ofBool ((slv ||| lv) == 0#1)) != 0#1) = true
       then mmuRsp else sM)
    have hM : ∀ (ea : BitVec 12) (tw : QVec (BitVec 22) 4),
        (DataCache.DataCacheStateRec.ofQ (evalF ea tw).1).stageBMmu = mRef := by
      intro ea tw
      dsimp only [evalF, dc0, wbc0, mRef, DataCache.DataCacheStateRec.ofQ, DataCache.dcacheNextMod,
        QCombModule.eval, DataCache.dcacheNextFn, DataCache.dcacheNextBody, DataCache.DCacheNextIn,
        DataCache.DCacheNextInRec.qtype, DataCache.DCacheNextOut, DataCache.DCacheNextOutRec.qtype,
        DataCache.DataCacheState, DataCache.DataCacheStateRec.qtype, DataCache.DCacheCtrl,
        DataCache.DCacheCtrlRec.qtype, DataCache.DCacheMemIn, DataCache.DCacheMemInRec.qtype,
        DataCache.DCacheWbCtrlIn, DataCache.DCacheWbCtrlInRec.qtype, DataCache.DCacheWbInternal,
        DataCache.DCacheWbInternalRec.qtype, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
        QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
        QType.defaultStruct, QExpr.btrue, QExpr.bfalse]
      rfl
    exact (hM exA₁ tWays₁).trans (hM exA₂ tWays₂).symm
  have hTag : ∀ (ea : BitVec 12) (tw : QVec (BitVec 22) 4) (w : Fin 4),
      let ldrDone := (lv &&& memRspV) &&& BitVec.ofBool (lc == 7#3)
      let twM := if (ldrDone != 0#1) = true then lw else 0xF#4
      let ta := if (ldrDone != 0#1) = true then sM.1.extractLsb' 5 7 else fc.extractLsb' 0 7
      let td := BitVec.cast (by decide : 20 + (1 + 1) = 22) (sM.1.extractLsb' 12 20 ++
        BitVec.cast (by decide : 1 + 1 = 2) ((le ||| (memRspV &&& memRspE)) ++ ldrDone))
      (qvec4Get (evalF ea tw).2.1.2.1 w).1 =
        (ldrDone &&& twM.extractLsb' w.val 1, 0#0, ta, td, ()) ∧
      (qvec4Get (evalF ea tw).2.1.2.1 w).2.1 =
        (exValid &&& BitVec.ofBool (memStuck == 0#1), ea.extractLsb' 5 7, ()) := by
    intro ea tw w
    have hFlAct0 : BitVec.ofBool (fc.extractLsb' 7 1 == 0#1) = 0#1 := by
      have hF : fc.extractLsb' 7 1 = 1#1 := hFlDone; rw [hF]; decide
    have hAll : ∀ (ea' : BitVec 12) (tw' : QVec (BitVec 22) 4),
        let ldrDone := (lv &&& memRspV) &&& BitVec.ofBool (lc == 7#3)
        let twM := if (ldrDone != 0#1) = true then lw else 0xF#4
        let ta := if (ldrDone != 0#1) = true then sM.1.extractLsb' 5 7 else fc.extractLsb' 0 7
        let td := BitVec.cast (by decide : 20 + (1 + 1) = 22) (sM.1.extractLsb' 12 20 ++
          BitVec.cast (by decide : 1 + 1 = 2) ((le ||| (memRspV &&& memRspE)) ++ ldrDone))
        let rd := (exValid &&& BitVec.ofBool (memStuck == 0#1), ea'.extractLsb' 5 7, ())
        (evalF ea' tw').2.1.2.1 =
          QVec.cons ((ldrDone &&& twM.extractLsb' 0 1, 0#0, ta, td, ()), rd, ())
            (QVec.cons ((ldrDone &&& twM.extractLsb' 1 1, 0#0, ta, td, ()), rd, ())
              (QVec.cons ((ldrDone &&& twM.extractLsb' 2 1, 0#0, ta, td, ()), rd, ())
                (QVec.cons ((ldrDone &&& twM.extractLsb' 3 1, 0#0, ta, td, ()), rd, ())
                  QVec.nil))) := by
      intro ea' tw'
      dsimp only [evalF, dc0, wbc0, DataCache.dcacheNextMod, QCombModule.eval,
        DataCache.dcacheNextFn, DataCache.dcacheNextBody, CacheCommon.stepFlushCounter,
        CacheCommon.beatLast, CacheCommon.dcacheCfg, CacheCommon.mkWayRamFanout4,
        DataCache.DCacheNextIn, DataCache.DCacheNextInRec.qtype, DataCache.DCacheNextOut,
        DataCache.DCacheNextOutRec.qtype, DataCache.DataCacheState,
        DataCache.DataCacheStateRec.qtype, DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype,
        DataCache.DCacheMmuRsp, DataCache.DCacheMmuRspRec.qtype, DataCache.DCacheExecIn,
        DataCache.DCacheExecInRec.qtype, DataCache.DCacheMemIn, DataCache.DCacheMemInRec.qtype,
        DataCache.DCacheFlushMemIn, DataCache.DCacheFlushMemInRec.qtype, DataCache.DCacheSramCmds,
        DataCache.DCacheSramCmdsRec.qtype, QPath.get, QPath.upd, QType.structGetAt,
        QType.structUpdAt, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
        QVec.getD, QVec.replicate, QVec.modify, QExpr.btrue, QExpr.bfalse, QType.default,
        QType.defaultStruct]
      simp only [hFlAct0, bv1_and_zero_l', bv1_or_zero_r']; rfl
    rw [hAll ea tw]
    rcases fin4_cases_ct w with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hStAEval : ∀ (ea : BitVec 12) (tw : QVec (BitVec 22) 4),
      (DataCache.DataCacheStateRec.ofQ (evalF ea tw).1).stageA =
        DataCache.DCacheStageARec.ofQ
          (if (BitVec.ofBool (memStuck == 0#1) != 0#1) = true then
            let exMask := (if (exReq.2.1.extractLsb' 1 1 != 0#1) = true then 15#4
              else if (exReq.2.1.extractLsb' 0 1 != 0#1) = true then 3#4 else 1#4) <<<
              (BitVec.setWidth 4 (ea.extractLsb' 0 2)).toNat
            (exReq, exMask,
             if (((((lv &&& memRspV) ||| (wbValid &&& (BitVec.ofBool (sM.2.1 == 0#1) &&&
               (rq.1 &&& (BitVec.ofBool (BitVec.ofBool (wh == 0#4) == 0#1) &&&
                 (BitVec.ofBool (amw == 0#1) &&&
                   (BitVec.ofBool (scf == 0#1) &&& BitVec.ofBool (abf == 0#1)))))))) &&&
               (BitVec.ofBool ((if ((lv &&& memRspV) != 0#1) = true then
                 BitVec.cast (by decide : 7 + 3 = 10) (sM.1.extractLsb' 5 7 ++ lc)
                 else sM.1.extractLsb' 2 10) == ea.extractLsb' 2 10) &&&
                BitVec.ofBool (BitVec.ofBool ((exMask &&&
                 (if ((lv &&& memRspV) != 0#1) = true then 0xF#4 else mk)) == 0#4) == 0#1))) !=
               0#1) = true) then (if ((lv &&& memRspV) != 0#1) = true then lw else wh)
             else 0#4, ())
           else sA) := by
    intro ea tw
    dsimp only [evalF, dc0, wbc0, DataCache.dcacheNextMod, QCombModule.eval,
      DataCache.dcacheNextFn, DataCache.dcacheNextBody, DataCache.DataCacheStateRec.ofQ,
      DataCache.DCacheNextIn, DataCache.DCacheNextInRec.qtype, DataCache.DCacheNextOut,
      DataCache.DCacheNextOutRec.qtype, DataCache.DataCacheState,
      DataCache.DataCacheStateRec.qtype, DataCache.DCacheStageA, DataCache.DCacheStageARec.qtype,
      DataCache.DCacheStageB, DataCache.DCacheStageBRec.qtype, DataCache.DCacheCtrl,
      DataCache.DCacheCtrlRec.qtype, DataCache.DCacheMmuRsp, DataCache.DCacheMmuRspRec.qtype,
      DataCache.DCacheWbInternal, DataCache.DCacheWbInternalRec.qtype, DataCache.DCacheExecIn,
      DataCache.DCacheExecInRec.qtype, DataCache.DCacheMemIn, DataCache.DCacheMemInRec.qtype,
      DataCache.DCacheWbCtrlIn, DataCache.DCacheWbCtrlInRec.qtype, DataCache.DCacheFlushMemIn,
      DataCache.DCacheFlushMemInRec.qtype, Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype, QPath.get,
      QPath.upd, QType.structGetAt, QType.structUpdAt, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QExpr.btrue, QExpr.bfalse, QType.default, QType.defaultStruct]
    rfl
  have hStBEval : ∀ (ea : BitVec 12) (tw : QVec (BitVec 22) 4),
      (DataCache.DataCacheStateRec.ofQ (evalF ea tw).1).stageB =
        DataCache.DCacheStageBRec.ofQ
          (if (BitVec.ofBool (wbStuck == 0#1) != 0#1) = true then
            let refillWr := lv &&& memRspV
            let cWr := wbValid &&& (BitVec.ofBool (sM.2.1 == 0#1) &&& (rq.1 &&&
              (BitVec.ofBool (BitVec.ofBool (wh == 0#4) == 0#1) &&& (BitVec.ofBool (amw == 0#1) &&&
                (BitVec.ofBool (scf == 0#1) &&& BitVec.ofBool (abf == 0#1))))))
            let dWrV := refillWr ||| cWr
            let dWrW := if (refillWr != 0#1) = true then lw else wh
            let dWrA := if (refillWr != 0#1) = true then
                BitVec.cast (by decide : 7 + 3 = 10) (sM.1.extractLsb' 5 7 ++ lc)
              else sM.1.extractLsb' 2 10
            let dWrM := if (refillWr != 0#1) = true then 0xF#4 else mk
            let colA := dWrV &&& (BitVec.ofBool (dWrA == memA.extractLsb' 2 10) &&&
              BitVec.ofBool (BitVec.ofBool ((sA.2.1 &&& dWrM) == 0#4) == 0#1))
            let sACols := sA.2.2.1 ||| (if (colA != 0#1) = true then dWrW else 0#4)
            let wh4 := (CacheCommon.wayHits4 (var := QType.interp) (fn := QType.interpFn)
              (.var tw) (.var (mmuRsp.1.extractLsb' 12 20))).interp
            let te4 := (CacheCommon.wayTagErrors4 (var := QType.interp) (fn := QType.interpFn)
              (.var tw)).interp
            let unal := (Lsu.lsuIsMisaligned (var := QType.interp) (fn := QType.interpFn)
              (.var (memA.extractLsb' 0 2)) (.var sA.1.2.1)).interp
            (dWays, sA.1, te4, sACols, unal, wh4, sA.2.1, ())
          else (w_, rq, te, cl, un, wh, mk, ())) := by
    intro ea tw
    dsimp only [evalF, dc0, wbc0, DataCache.dcacheNextMod, QCombModule.eval,
      DataCache.dcacheNextFn, DataCache.dcacheNextBody, DataCache.DataCacheStateRec.ofQ,
      DataCache.DCacheNextIn, DataCache.DCacheNextInRec.qtype, DataCache.DCacheNextOut,
      DataCache.DCacheNextOutRec.qtype, DataCache.DataCacheState,
      DataCache.DataCacheStateRec.qtype, DataCache.DCacheStageA, DataCache.DCacheStageARec.qtype,
      DataCache.DCacheStageB, DataCache.DCacheStageBRec.qtype, DataCache.DCacheCtrl,
      DataCache.DCacheCtrlRec.qtype, DataCache.DCacheMmuRsp, DataCache.DCacheMmuRspRec.qtype,
      DataCache.DCacheWbInternal, DataCache.DCacheWbInternalRec.qtype, DataCache.DCacheMemIn,
      DataCache.DCacheMemInRec.qtype, DataCache.DCacheWbCtrlIn, DataCache.DCacheWbCtrlInRec.qtype,
      DataCache.DCacheFlushMemIn, DataCache.DCacheFlushMemInRec.qtype, DataCache.DCacheSramRdIn,
      DataCache.DCacheSramRdInRec.qtype, Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype,
      CacheCommon.victimWayMask4, CacheCommon.dcacheCfg, QPath.get, QPath.upd, QType.structGetAt,
      QType.structUpdAt, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QExpr.btrue, QExpr.bfalse, QType.default, QType.defaultStruct]
    rfl
  refine ⟨hCtrlEq, fun w => ?_, fun hEx w => ?_, fun hOr => ?_, hMmuEq, fun hOr => ?_⟩
  · have hEq : ramCmdWr (qvec4Get (evalF exA₁ tWays₁).2.1.2.1 w) =
               ramCmdWr (qvec4Get (evalF exA₂ tWays₂).2.1.2.1 w) :=
      (hTag exA₁ tWays₁ w).1.trans (hTag exA₂ tWays₂ w).1.symm
    exact ⟨congrArg ramWrEn hEq, fun _ =>
      ⟨congrArg ramWrMask hEq, congrArg ramWrAddr hEq, congrArg ramWrData hEq⟩⟩
  · have h1 := hTag exA₁ tWays₁ w; have h2 := hTag exA₂ tWays₂ w
    have hEqW : ramCmdWr (qvec4Get (evalF exA₁ tWays₁).2.1.2.1 w) =
                ramCmdWr (qvec4Get (evalF exA₂ tWays₂).2.1.2.1 w) := h1.1.trans h2.1.symm
    have hR1 : ramCmdRd (qvec4Get (evalF exA₁ tWays₁).2.1.2.1 w) =
        (exValid &&& BitVec.ofBool (memStuck == 0#1), exA₁.extractLsb' 5 7, ()) := h1.2
    have hR2 : ramCmdRd (qvec4Get (evalF exA₂ tWays₂).2.1.2.1 w) =
        (exValid &&& BitVec.ofBool (memStuck == 0#1), exA₂.extractLsb' 5 7, ()) := h2.2
    refine ⟨congrArg ramWrEn hEqW, fun _ =>
      ⟨congrArg ramWrMask hEqW, congrArg ramWrAddr hEqW, congrArg ramWrData hEqW⟩, ?_, ?_⟩
    · rw [hR1, hR2]; rfl
    · intro hRe
      rw [hR1] at hRe
      have hEx1 : exValid = 1#1 := ((bv1_and_eq_one_iff _ _).mp hRe).1
      rw [hR1, hR2, hEx hEx1]
  · rw [hStAEval exA₁ tWays₁, hStAEval exA₂ tWays₂]
    rcases hOr with rfl | rfl
    · rfl
    · simp only [show BitVec.ofBool ((1#1 : BitVec 1) == 0#1) = 0#1 by decide,
        show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
  · rcases hOr with rfl | rfl
    · rw [hStBEval exA₁ tWays₁, hStBEval exA₂ tWays₁]
    · have hB : ∀ (ea : BitVec 12) (tw : QVec (BitVec 22) 4),
          (DataCache.DataCacheStateRec.ofQ (evalF ea tw).1).stageB =
            DataCache.DCacheStageBRec.ofQ (w_, rq, te, cl, un, wh, mk, ()) := by
        intro ea tw
        dsimp only [evalF, dc0, wbc0, DataCache.DataCacheStateRec.ofQ, DataCache.dcacheNextMod,
          QCombModule.eval, DataCache.dcacheNextFn, DataCache.dcacheNextBody,
          DataCache.DCacheNextIn, DataCache.DCacheNextInRec.qtype, DataCache.DCacheNextOut,
          DataCache.DCacheNextOutRec.qtype, DataCache.DataCacheState,
          DataCache.DataCacheStateRec.qtype, DataCache.DCacheWbCtrlIn,
          DataCache.DCacheWbCtrlInRec.qtype, QFns.interp, QEExpr.interp, QExpr.interp,
          QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
          QType.default, QType.defaultStruct, QExpr.btrue, QExpr.bfalse]
        rfl
      rw [hB exA₁ tWays₁, hB exA₂ tWays₂]

/-- `DataCache.dcacheNextMod` with speculative-shadow tolerance. -/
theorem dcacheNext_pubEq_ns
    {dc₁ dc₂ : DataCache.DataCacheState.interp}
    (hCtrl : DCacheCtrlPubEq (DataCache.DataCacheStateRec.ofQ dc₁).ctrl
                             (DataCache.DataCacheStateRec.ofQ dc₂).ctrl)
    (hFlDone : (DataCache.DataCacheStateRec.ofQ dc₁).ctrl.flusherCounter.extractLsb' 7 1 = 1#1)
    (rst exValid memValid memStuck wbValid wbStuck wbFire memCmdRdy memRspV memRspE : BitVec 1)
    (exReq : Lsu.LsuDcReq.interp)
    (exAddrLo₁ exAddrLo₂ memAddrLo₁ memAddrLo₂ : BitVec 12)
    (mmuRsp₁ mmuRsp₂ : DataCache.DCacheMmuRsp.interp)
    (wbStD₁ wbStD₂ rspD₁ rspD₂ : BitVec 32)
    (wbComb₁ wbComb₂ : DataCache.DCacheWbInternal.interp)
    (dWays₁ dWays₂ : QVec (BitVec 32) 4)
    (tWays₁ tWays₂ : QVec (BitVec 22) 4)
    (hTagWays : memValid = 1#1 → tWays₁ = tWays₂)
    (hWbComb : wbComb₁.2.2.1 = wbComb₂.2.2.1 ∧ wbComb₁.2.2.2.2.2.1 = wbComb₂.2.2.2.2.2.1 ∧
               wbComb₁.2.2.2.2.2.2.1 = wbComb₂.2.2.2.2.2.2.1 ∧
               (wbComb₁.2.2.1 = 1#1 → wbValid = 1#1) ∧
               (wbValid = 1#1 → wbComb₁.2.1 = wbComb₂.2.1 ∧
                 wbComb₁.2.2.2.1 = wbComb₂.2.2.2.1 ∧ wbComb₁.2.2.2.2.1 = wbComb₂.2.2.2.2.1))
    (hMem : memValid = 1#1 →
      (DataCache.DataCacheStateRec.ofQ dc₁).stageA =
        (DataCache.DataCacheStateRec.ofQ dc₂).stageA ∧
      memAddrLo₁ = memAddrLo₂ ∧ mmuRsp₁ = mmuRsp₂)
    (hWbMmu : wbValid = 1#1 ∨ (DataCache.DataCacheStateRec.ofQ dc₁).ctrl.loaderValid = 1#1 →
      (DataCache.DataCacheStateRec.ofQ dc₁).stageBMmu =
        (DataCache.DataCacheStateRec.ofQ dc₂).stageBMmu)
    (hWbStageB : wbValid = 1#1 →
      DCacheStageBPubEq (DataCache.DataCacheStateRec.ofQ dc₁).stageB
                        (DataCache.DataCacheStateRec.ofQ dc₂).stageB)
    (flLine₁ flLine₂ : BitVec 7) (flSingle : BitVec 1) :
    let in₁ : DataCache.DCacheNextIn.interp :=
      (rst, dc₁, wbComb₁, (exValid, exAddrLo₁, exReq, ()),
       (memValid, memStuck, memAddrLo₁, mmuRsp₁, ()),
       (wbValid, wbStuck, wbFire, wbStD₁, ()),
       (0#1, flSingle, flLine₁, memCmdRdy, memRspV, rspD₁, memRspE, ()), (dWays₁, tWays₁, ()), ())
    let in₂ : DataCache.DCacheNextIn.interp :=
      (rst, dc₂, wbComb₂, (exValid, exAddrLo₂, exReq, ()),
       (memValid, memStuck, memAddrLo₂, mmuRsp₂, ()),
       (wbValid, wbStuck, wbFire, wbStD₂, ()),
       (0#1, flSingle, flLine₂, memCmdRdy, memRspV, rspD₂, memRspE, ()), (dWays₂, tWays₂, ()), ())
    let r₁ := DataCache.dcacheNextMod.eval in₁
    let r₂ := DataCache.dcacheNextMod.eval in₂
    DCacheCtrlPubEq (DataCache.DataCacheStateRec.ofQ r₁.1).ctrl
                    (DataCache.DataCacheStateRec.ofQ r₂.1).ctrl ∧
    (∀ w : Fin 4, RamCmdWrEq (qvec4Get r₁.2.1.2.1 w) (qvec4Get r₂.2.1.2.1 w)) ∧
    ((exValid = 1#1 → exAddrLo₁ = exAddrLo₂) →
      ∀ w : Fin 4, RamCmdPubEq (qvec4Get r₁.2.1.2.1 w) (qvec4Get r₂.2.1.2.1 w)) ∧
    (((memStuck = 0#1 ∧ exValid = 1#1 ∧ exAddrLo₁ = exAddrLo₂) ∨
      (memStuck = 1#1 ∧ memValid = 1#1)) →
      (DataCache.DataCacheStateRec.ofQ r₁.1).stageA =
        (DataCache.DataCacheStateRec.ofQ r₂.1).stageA) ∧
    (((wbStuck = 0#1 ∧ memValid = 1#1) ∨ (wbStuck = 1#1 ∧ wbValid = 1#1) ∨
      (DataCache.DataCacheStateRec.ofQ r₁.1).ctrl.loaderValid = 1#1) →
      (DataCache.DataCacheStateRec.ofQ r₁.1).stageBMmu =
        (DataCache.DataCacheStateRec.ofQ r₂.1).stageBMmu) ∧
    (((wbStuck = 0#1 ∧ memValid = 1#1) ∨ (wbStuck = 1#1 ∧ wbValid = 1#1)) →
      DCacheStageBPubEq (DataCache.DataCacheStateRec.ofQ r₁.1).stageB
                        (DataCache.DataCacheStateRec.ofQ r₂.1).stageB) := by
  have hMid := dcacheNext_pubEq hCtrl hFlDone rst exValid memValid memStuck wbValid wbStuck wbFire
    memCmdRdy memRspV memRspE exReq exAddrLo₁ exAddrLo₁ memAddrLo₁ memAddrLo₂ mmuRsp₁ mmuRsp₂
    wbStD₁ wbStD₂ rspD₁ rspD₂ wbComb₁ wbComb₂ dWays₁ dWays₂ tWays₁ hWbComb (fun _ => rfl)
    hMem hWbMmu hWbStageB flLine₁ flLine₂ flSingle
  have hFlDone₂ :
      (DataCache.DataCacheStateRec.ofQ dc₂).ctrl.flusherCounter.extractLsb' 7 1 = 1#1 := by
    rw [← hCtrl.2.2.1]; exact hFlDone
  have hDiff := dcacheNext_sameDc_diff_ex_tWays rst exValid memValid memStuck wbValid wbStuck wbFire
    memCmdRdy memRspV memRspE dc₂ hFlDone₂ wbComb₂ exReq exAddrLo₁ exAddrLo₂ memAddrLo₂ mmuRsp₂
    wbStD₂ rspD₂ flSingle flLine₂ dWays₂ tWays₁ tWays₂
  obtain ⟨hCtrlM, hTagM, hStAM, hMmuM, hStBM⟩ := hMid
  obtain ⟨hCtrlD, hTagWrD, hTagPubD, hStAD, hMmuD, hStBD⟩ := hDiff
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← hCtrlD]
  · intro w
    have h1 := hTagM w; have h2 := hTagWrD w
    exact ⟨h1.1.trans h2.1, fun hW => by
      obtain ⟨a1, b1, c1⟩ := h1.2.1 hW
      obtain ⟨a2, b2, c2⟩ := h2.2 (h1.1.symm.trans hW)
      exact ⟨a1.trans a2, b1.trans b2, c1.trans c2⟩⟩
  · intro hEx w
    have h1 := hTagM w; have h2 := hTagPubD hEx w
    exact ⟨h1.1.trans h2.1, fun hW => by
      obtain ⟨a1, b1, c1⟩ := h1.2.1 hW
      obtain ⟨a2, b2, c2⟩ := h2.2.1 (h1.1.symm.trans hW)
      exact ⟨a1.trans a2, b1.trans b2, c1.trans c2⟩,
      h1.2.2.1.trans h2.2.2.1, fun hR =>
      (h1.2.2.2 hR).trans (h2.2.2.2 (h1.2.2.1.symm.trans hR))⟩
  · intro hOr
    rcases hOr with ⟨hMs0, hEv1, hExEq⟩ | ⟨hMs1, hMv1⟩
    · exact (hStAM (Or.inl ⟨hMs0, hEv1⟩)).trans (hStAD (Or.inl hExEq))
    · exact (hStAM (Or.inr ⟨hMs1, hMv1⟩)).trans (hStAD (Or.inr hMs1))
  · intro hOr
    exact (hMmuM hOr).trans hMmuD
  · intro hOr
    have h1 := hStBM hOr
    rcases hOr with ⟨_, hMv1⟩ | ⟨hWs1, _⟩
    · rw [← hStBD (Or.inl (hTagWays hMv1))]; exact h1
    · rw [← hStBD (Or.inr hWs1)]; exact h1

/-- When `mem.flushNext = 1#1` (e.g. `mem.valid = 1#1 ∧ mem.branchDo = 1#1`), `PipeArb.fourStageArb`
flushes `ex` and `decode` (`ex.isMoving = 0#1`, `dec.isMoving = 0#1`). -/
theorem fourStageArb_memFlushNext_zero_exMove
    (inp : PipeArb.FourStageArbIn.interp)
    (hFl : inp.2.2.2.1.2.2.2.2.1 = 1#1) :
    let o := PipeArb.fourStageArb.eval inp
    o.2.1.2.2.2.2.1 = 0#1 ∧ o.1.2.2.2.2.1 = 0#1 := by
  rcases inp with ⟨rst, ⟨d1, d2, d3, d4, d5, d6, ⟨⟩⟩, ⟨e1, e2, e3, e4, e5, e6, ⟨⟩⟩,
                   ⟨m1, m2, m3, m4, mFl, m6, ⟨⟩⟩, ⟨w1, w2, w3, w4, w5, w6, ⟨⟩⟩, ⟨⟩⟩
  dsimp only at hFl; subst hFl
  dsimp only [QCombModule.eval, PipeArb.fourStageArb, mkCombE, PipeArb.fourStageArbBody,
    PipeArb.FourStageArbIn, PipeArb.FourStageArbInRec.qtype, PipeArb.FourStageArbOut,
    PipeArb.FourStageArbOutRec.qtype, PipeArb.StageArbReq, PipeArb.StageArbReqRec.qtype,
    PipeArb.StageControl, PipeArb.StageControlRec.qtype, QFns.interp, QEExpr.interp, QExpr.interp,
    QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct]
  exact ⟨by simp only [bv1_or_one_l', bv1_or_one_r', bv1_not_one', bv1_and_zero_r'],
         by simp only [bv1_or_one_l', bv1_or_one_r', bv1_not_one', bv1_and_zero_r']⟩

/-- Under `Mmu.mmuNext`, whenever `dBusRsp.valid = 0#1`, next `ptw.rsp.valid = 0#1`. -/
theorem mmuNext_ptwRspValid_zero
    (rst : BitVec 1) (m : Mmu.MmuState.qtype.interp)
    (comb : Mmu.MmuLookupOut.qtype.interp) (late : Mmu.MmuLateIn.qtype.interp)
    (hDb0 : late.2.2.2.2.2.2.2.2.2.2.2.2.1.1 = 0#1) :
    qget((Mmu.mmuNext.eval (rst, (m, (comb, late)))) .ptw.rsp.valid) = 0#1 := by
  rcases late with ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, ⟨dv, de, dr, dp, ⟨⟩⟩, ⟨⟩⟩
  dsimp only at hDb0; subst hDb0
  dsimp only [QCombModule.eval, Mmu.mmuNext, Mmu.mmuNextFns, QFns.interp]
  generalize (fun a => (Mmu.updateBankBody (var := QType.interp) (fn := QType.interpFn)
    (fun b => (Mmu.updWayBody (var := QType.interp) (fn := QType.interpFn) (QExpr.var b)).interp)
    (QExpr.var a)).interp) = fBank
  dsimp only [Mmu.stepPtwBody, Mmu.sv32PtwArb, Mmu.MmuState.qtype, Mmu.PtwStateRec.qtype,
    Mmu.StepPtwIn.qtype, Mmu.StepPtwOut.qtype, Mmu.MmuLateIn.qtype, Mmu.PtwRsp.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  exact bv1_and_zero_r' _

private theorem stageRegsNext_memEn_origin_ns
    (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp) :
    let st' := (StageRegs.qStageRegsStep.stepFn st (0#1, arb, dp, ())).1
    ((StageRegs.PipeStagesStateRec.ofQ st').mem.valid = 1#1 →
     (StageRegs.PipeStagesStateRec.ofQ st').mem.ctrl.wb.memEn = 1#1 →
     (arb.2.2.2.2.2.1 = 0#1 ∧ arb.2.2.2.1 = 1#1 ∧
      (st.1.1 &&& st.1.2.2.2.2.1.1.1.2.2.2.1) = 1#1) ∨
     (arb.2.2.2.2.2.1 = 1#1 ∧ (st.2.1.1 &&& st.2.1.2.2.2.1.1.2.2.2.1) = 1#1)) ∧
    ((StageRegs.PipeStagesStateRec.ofQ st').wb.valid = 1#1 →
     (StageRegs.PipeStagesStateRec.ofQ st').wb.ctrl.memEn = 1#1 →
     (arb.2.2.2.2.2.2.2.2.1 = 0#1 ∧ (st.2.1.1 &&& st.2.1.2.2.2.1.1.2.2.2.1) = 1#1) ∨
     (arb.2.2.2.2.2.2.2.2.1 = 1#1 ∧ (st.2.2.1.1 &&& st.2.2.1.2.2.2.1.2.2.2.1) = 1#1)) := by
  rcases st with ⟨⟨ev, ep, ei, er,
                     ⟨⟨⟨e1, e2, e3, e4, e5, e6, e7, ⟨⟩⟩, e8, e9, e10, e11, ⟨⟩⟩, erest⟩,
                   ers1, ers2, ⟨⟩⟩,
                  ⟨mv, mp, mi, ⟨⟨m1, m2, m3, m4, m5, m6, m7, ⟨⟩⟩, m8, m9, m10, m11, ⟨⟩⟩,
                   mrs1, mbd, mrf, msd, msh, mbh, ⟨⟩⟩,
                  ⟨wv, wp, wi, ⟨w1, w2, w3, w4, w5, w6, w7, ⟨⟩⟩, wrf, wsd, ⟨⟩⟩, psh, ⟨⟩⟩
  rcases arb with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  rcases dp with ⟨dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12,
                  dp13, dp14, dp15, dp16, ⟨⟩⟩
  let ec : StageRegs.ExCtrlRec.qtype.interp :=
    (((e1, e2, e3, e4, e5, e6, e7, ()), e8, e9, e10, e11, ()), erest)
  let mc : StageRegs.MemCtrlRec.qtype.interp :=
    ((m1, m2, m3, m4, m5, m6, m7, ()), m8, m9, m10, m11, ())
  let wc : StageRegs.WbCtrlRec.qtype.interp := (w1, w2, w3, w4, w5, w6, w7, ())
  have hM :
      ((StageRegs.PipeStagesStateRec.ofQ
        (StageRegs.qStageRegsStep.stepFn
          ((ev, ep, ei, er, ec, ers1, ers2, ()),
           (mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ()),
           (wv, wp, wi, wc, wrf, wsd, ()), psh, ())
          (0#1, (dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ()),
           (dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12,
            dp13, dp14, dp15, dp16, ()), ())).1).mem.valid,
       (StageRegs.PipeStagesStateRec.ofQ
        (StageRegs.qStageRegsStep.stepFn
          ((ev, ep, ei, er, ec, ers1, ers2, ()),
           (mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ()),
           (wv, wp, wi, wc, wrf, wsd, ()), psh, ())
          (0#1, (dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ()),
           (dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12,
            dp13, dp14, dp15, dp16, ()), ())).1).mem.ctrl.wb.memEn) =
      (if (mS != 0#1) = true then (BitVec.ofBool (mR == 0#1) &&& mv, m4)
       else (ev &&& exM, e4)) := by
    rcases bv1_cases mS with rfl | rfl <;>
    · dsimp only [ec, mc, wc, QSeqModule.stepFn, StageRegs.qStageRegsStep, mkSeq,
        StageRegs.stageRegsNext, PipeArb.qPipeValid, StageRegs.PipeStagesState,
        StageRegs.PipeStagesStateRec.qtype, StageRegs.ExStage, StageRegs.ExStageRec.qtype,
        StageRegs.MemStage, StageRegs.MemStageRec.qtype, StageRegs.WbStage,
        StageRegs.WbStageRec.qtype, StageRegs.PtwDbusShare, StageRegs.PtwDbusShareRec.qtype,
        StageRegs.StageArbCtrl, StageRegs.StageArbCtrlRec.qtype, StageRegs.StageDatapathIn,
        StageRegs.StageDatapathInRec.qtype, StageRegs.StageRegsStepIn,
        StageRegs.StageRegsStepInRec.qtype, StageRegs.PipeStagesStateRec.ofQ,
        StageRegs.MemStageRec.ofQ, StageRegs.MemCtrlRec.ofQ, StageRegs.WbCtrlRec.ofQ,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QFns.interp, QEExpr.interp,
        QExpr.interp, QUnop.interp, QBinop.interp, QType.default, QType.defaultStruct]
      rfl
  have hW :
      ((StageRegs.PipeStagesStateRec.ofQ
        (StageRegs.qStageRegsStep.stepFn
          ((ev, ep, ei, er, ec, ers1, ers2, ()),
           (mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ()),
           (wv, wp, wi, wc, wrf, wsd, ()), psh, ())
          (0#1, (dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ()),
           (dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12,
            dp13, dp14, dp15, dp16, ()), ())).1).wb.valid,
       (StageRegs.PipeStagesStateRec.ofQ
        (StageRegs.qStageRegsStep.stepFn
          ((ev, ep, ei, er, ec, ers1, ers2, ()),
           (mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ()),
           (wv, wp, wi, wc, wrf, wsd, ()), psh, ())
          (0#1, (dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ()),
           (dp1, dp2, dp3, dp4, dp5, dp6, dp7, dp8, dp9, dp10, dp11, dp12,
            dp13, dp14, dp15, dp16, ()), ())).1).wb.ctrl.memEn) =
      (if (wS != 0#1) = true then (BitVec.ofBool (wR == 0#1) &&& wv, w4)
       else (mv &&& mM, m4)) := by
    rcases bv1_cases wS with rfl | rfl <;>
    · dsimp only [ec, mc, wc, QSeqModule.stepFn, StageRegs.qStageRegsStep, mkSeq,
        StageRegs.stageRegsNext, PipeArb.qPipeValid, StageRegs.PipeStagesState,
        StageRegs.PipeStagesStateRec.qtype, StageRegs.ExStage, StageRegs.ExStageRec.qtype,
        StageRegs.MemStage, StageRegs.MemStageRec.qtype, StageRegs.WbStage,
        StageRegs.WbStageRec.qtype, StageRegs.PtwDbusShare, StageRegs.PtwDbusShareRec.qtype,
        StageRegs.StageArbCtrl, StageRegs.StageArbCtrlRec.qtype, StageRegs.StageDatapathIn,
        StageRegs.StageDatapathInRec.qtype, StageRegs.StageRegsStepIn,
        StageRegs.StageRegsStepInRec.qtype, StageRegs.PipeStagesStateRec.ofQ,
        StageRegs.WbStageRec.ofQ, StageRegs.WbCtrlRec.ofQ,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QFns.interp, QEExpr.interp,
        QExpr.interp, QUnop.interp, QBinop.interp, QType.default, QType.defaultStruct]
      rfl
  constructor
  · intro hMv hMm
    have h1 := congrArg Prod.fst hM; have h2 := congrArg Prod.snd hM
    dsimp only at h1 h2; rw [hMv] at h1; rw [hMm] at h2
    rcases bv1_cases mS with rfl | rfl
    · simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at h1 h2
      obtain ⟨hEv, hExM⟩ := (bv1_and_eq_one_iff _ _).mp h1.symm
      exact Or.inl ⟨rfl, hExM, (bv1_and_eq_one_iff _ _).mpr ⟨hEv, h2.symm⟩⟩
    · simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at h1 h2
      exact Or.inr ⟨rfl,
        (bv1_and_eq_one_iff _ _).mpr ⟨((bv1_and_eq_one_iff _ _).mp h1.symm).2, h2.symm⟩⟩
  · intro hWv hWm
    have h1 := congrArg Prod.fst hW; have h2 := congrArg Prod.snd hW
    dsimp only at h1 h2; rw [hWv] at h1; rw [hWm] at h2
    rcases bv1_cases wS with rfl | rfl
    · simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact Or.inl ⟨rfl,
        (bv1_and_eq_one_iff _ _).mpr ⟨((bv1_and_eq_one_iff _ _).mp h1.symm).1, h2.symm⟩⟩
    · simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at h1 h2
      exact Or.inr ⟨rfl,
        (bv1_and_eq_one_iff _ _).mpr ⟨((bv1_and_eq_one_iff _ _).mp h1.symm).2, h2.symm⟩⟩

private theorem dcacheNext_pubEq_transport_ns {in₁ in₂ in₁' in₂' : DataCache.DCacheNextIn.interp}
    {P : DataCache.DCacheNextOut.interp → DataCache.DCacheNextOut.interp → Prop}
    (h1 : in₁ = in₁') (h2 : in₂ = in₂')
    (hp : P (DataCache.dcacheNextMod.eval in₁) (DataCache.dcacheNextMod.eval in₂)) :
    P (DataCache.dcacheNextMod.eval in₁') (DataCache.dcacheNextMod.eval in₂') := by
  subst h1; subst h2; exact hp

private theorem projCmds_dcacheTags_eq (o : VexCoreOut.interp) (w : Fin 4) :
    (CoreBridge.projCmdsFromCoreOut o).dcacheTags w = qvec4Get qget(o.sramCmd.dcache).2.1 w := rfl

private theorem dcacheNext_tagRdEn_eq (inp : DataCache.DCacheNextIn.interp) (w : Fin 4) :
    ramRdEn (ramCmdRd (qvec4Get (DataCache.dcacheNextMod.eval inp).2.1.2.1 w)) =
      (inp.2.2.2.1.1 &&& BitVec.ofBool (inp.2.2.2.2.1.2.1 == 0#1)) := by
  rcases inp with ⟨rst, st, p2, ⟨exV, exA, exR, ⟨⟩⟩, ⟨mV, mS, mA, mM, ⟨⟩⟩, wb, fm, rd, ⟨⟩⟩
  rcases fin4_cases_ct w with rfl | rfl | rfl | rfl <;> rfl

set_option maxHeartbeats 400000 in
private theorem coreBusStep_dcacheAndSrams_ns
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams} {eff₁ eff₂ : Core.CpuAclkIn.interp}
    (v₁ : CtStepView s₁.1 eff₁) (v₂ : CtStepView s₂.1 eff₂)
    (hCpu₁ : s₁'.1 = (cpuAclkStepFn s₁.1 eff₁).1)
    (hCpu₂ : s₂'.1 = (cpuAclkStepFn s₂.1 eff₂).1)
    (hRams₁ :
      CacheRams16Step (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2) s₁.2 s₁'.2)
    (hRams₂ :
      CacheRams16Step (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₂.1 eff₂).2) s₂.2 s₂'.2)
    (hRdw :
      PublicSramRdwAgree s₁'.2 s₂'.2 (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2))
    (hEffRst₁ : eff₁.1 = 0#1) (hEffRst₂ : eff₂.1 = 0#1)
    (hSramDc1 : eff₁.2.2.2.2.2.1.2.2.1.2.1 = qvec4OfFn (fun w => (s₁.2.dcacheTags w).rdReg))
    (hSramDc2 : eff₂.2.2.2.2.2.1.2.2.1.2.1 = qvec4OfFn (fun w => (s₂.2.dcacheTags w).rdReg))
    (hDcEq : DataCachePubEq (cpuStages s₁.1) (cpuStages s₂.1) (cpuDCache s₁.1) (cpuDCache s₂.1))
    (hDcTagsMem : ∀ w : Fin 4, (s₁.2.dcacheTags w).mem = (s₂.2.dcacheTags w).mem)
    (hDcTagsRd :
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.ctrl.wb.memEn = 1#1 →
      ∀ w : Fin 4, (s₁.2.dcacheTags w).rdReg = (s₂.2.dcacheTags w).rdReg)
    (hFlDone :
      (DataCache.DataCacheStateRec.ofQ (cpuDCache s₁.1)).ctrl.flusherCounter.extractLsb' 7 1 = 1#1)
    (hExV : (cpuStages s₁.1).1.1 = (cpuStages s₂.1).1.1)
    (hExInst : (cpuStages s₁.1).1.2.2.1 = (cpuStages s₂.1).1.2.2.1)
    (hExCtrlQ : (cpuStages s₁.1).1.2.2.2.2.1 = (cpuStages s₂.1).1.2.2.2.2.1)
    (hMemV : (cpuStages s₁.1).2.1.1 = (cpuStages s₂.1).2.1.1)
    (hMemCtrlQ : (cpuStages s₁.1).2.1.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.1)
    (hMemRf : (cpuStages s₁.1).2.1.1 = 1#1 → (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1 = 1#1 →
      (cpuStages s₁.1).2.1.2.2.2.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.2.2.2.1)
    (hPtwShQ : (cpuStages s₁.1).2.2.2.1 = (cpuStages s₂.1).2.2.2.1)
    (hPtwShM0 : (cpuStages s₁.1).2.2.2.1.1 = 0#1)
    (hAxiRdy : v₁.axiOut.1 = v₂.axiOut.1)
    (hAxiRspV : v₁.axiOut.2.1.1 = v₂.axiOut.2.1.1)
    (hAxiRspE : v₁.axiOut.2.1.2.1 = v₂.axiOut.2.1.2.1)
    (hDcWbV : v₁.dcWbValid = v₂.dcWbValid)
    (hDcWbEq : v₁.dcWbValid = ((cpuStages s₁.1).2.2.1.1 &&& (cpuStages s₁.1).2.2.1.2.2.2.1.2.2.2.1))
    (hDcSlv : v₁.dcComb.2.2.1.2.2.1 = v₂.dcComb.2.2.1.2.2.1)
    (hDcMcv : v₁.dcComb.2.2.1.2.2.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.2.2.1)
    (hDcCrd : v₁.dcComb.2.2.1.2.2.2.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.2.2.2.1)
    (hDcWbC : v₁.dcWbValid = 1#1 →
      v₁.dcComb.2.2.1.2.1 = v₂.dcComb.2.2.1.2.1 ∧
      v₁.dcComb.2.2.1.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.1 ∧
      v₁.dcComb.2.2.1.2.2.2.2.1 = v₂.dcComb.2.2.1.2.2.2.2.1)
    (hDtlb : (cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20 =
      (cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20 → v₁.mmuComb.2.1 = v₂.mmuComb.2.1)
    (hWbCom : v₁.wbCommit = v₂.wbCommit)
    (hArbOut : v₁.arbOut = v₂.arbOut)
    (hForceDp₁ : v₁.forceDp = 0#1 ∧ v₁.ptwShare = 0#1)
    (hForceDp₂ : v₂.forceDp = 0#1 ∧ v₂.ptwShare = 0#1)
    (hExMgmt0 : (cpuStages s₁.1).1.1 = 1#1 →
      (cpuStages s₁.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hExAddrNS : v₁.arbOut.2.1.2.2.2.2.1 = 1#1 →
      (cpuStages s₁.1).1.1 = 1#1 → (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1 = 1#1 →
      v₁.srcOut.2.2.1 = v₂.srcOut.2.2.1) :
    DataCachePubEq (cpuStages s₁'.1) (cpuStages s₂'.1) (cpuDCache s₁'.1) (cpuDCache s₂'.1) ∧
    (∀ w : Fin 4, (s₁'.2.dcacheTags w).mem = (s₂'.2.dcacheTags w).mem) ∧
    ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁'.1)).mem.valid = 1#1 →
     (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁'.1)).mem.ctrl.wb.memEn = 1#1 →
     ∀ w : Fin 4, (s₁'.2.dcacheTags w).rdReg = (s₂'.2.dcacheTags w).rdReg) := by
  have hFm0 : ((cpuStages s₁.1).1.1 &&&
      (cpuStages s₁.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) = 0#1 := by
    rcases bv1_cases (cpuStages s₁.1).1.1 with h0 | h1
    · rw [h0]; simp
    · rw [h1, hExMgmt0 h1]; decide
  have hDcIn1 : v₁.dcIn = (0#1, cpuDCache s₁.1, v₁.dcComb.2.2.1,
      (((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1),
        v₁.srcOut.2.2.1.extractLsb' 0 12,
        ((cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.2.1,
         (cpuStages s₁.1).1.2.2.1.extractLsb' 12 2,
         (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.1,
         (cpuStages s₁.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
         (cpuStages s₁.1).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 0 1,
         (cpuStages s₁.1).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 2 3, ()), ()),
      ((((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
          (cpuStages s₁.1).2.2.2.1.1),
        v₁.arbOut.2.2.1.2.2.2.1, (cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12,
        (BitVec.cast (by decide : 20 + 12 = 32)
          (v₁.mmuComb.2.1.2.2.2.2.2.2.1 ++ (cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
         v₁.mmuComb.2.1.1, v₁.mmuComb.2.1.2.1, v₁.mmuComb.2.1.2.2.2.1, v₁.mmuComb.2.1.2.2.1,
         v₁.mmuComb.2.1.2.2.2.2.1, v₁.mmuComb.2.1.2.2.2.2.2.1, ()), ()),
      (v₁.dcWbValid, v₁.arbOut.2.2.2.1.2.2.2.1, v₁.wbCommit.1,
        (cpuStages s₁.1).2.2.1.2.2.2.2.2.1, ()),
      (0#1, bvNe ((cpuStages s₁.1).1.2.2.1.extractLsb' 15 5) 0#5,
        (cpuStages s₁.1).1.2.2.2.2.2.1.extractLsb' 5 7, v₁.axiOut.1, v₁.axiOut.2.1.1,
        v₁.axiOut.2.1.2.2.1, v₁.axiOut.2.1.2.1, ()),
      (eff₁.2.2.2.2.2.1.2.2.1.1, eff₁.2.2.2.2.2.1.2.2.1.2.1, ()), ()) := by
    have hD1 := v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rcases hDi : v₁.dcIn with ⟨a, b, c, d, e, f, g, h, ⟨⟩⟩
    rw [hDi] at hD1
    rcases hD1 with ⟨_, _, ha, hb, hc, hd, he, hf, hg, hh, _⟩
    dsimp only at ha hb hc hd he hf hg hh
    rw [ha, hEffRst₁, hb, hc, hd hForceDp₁.1 hForceDp₁.2, he, hf, hg, hFm0, hh]
    rcases eff₁.2.2.2.2.2.1.2.2.1 with ⟨dw, tw, ⟨⟩⟩; rfl
  have hDcIn2 : v₂.dcIn = (0#1, cpuDCache s₂.1, v₂.dcComb.2.2.1,
      (((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1),
        v₂.srcOut.2.2.1.extractLsb' 0 12,
        ((cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.2.1,
         (cpuStages s₁.1).1.2.2.1.extractLsb' 12 2,
         (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.1,
         (cpuStages s₁.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
         (cpuStages s₁.1).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 0 1,
         (cpuStages s₁.1).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 2 3, ()), ()),
      ((((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
          (cpuStages s₁.1).2.2.2.1.1),
        v₁.arbOut.2.2.1.2.2.2.1, (cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12,
        (BitVec.cast (by decide : 20 + 12 = 32)
          (v₂.mmuComb.2.1.2.2.2.2.2.2.1 ++ (cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
         v₂.mmuComb.2.1.1, v₂.mmuComb.2.1.2.1, v₂.mmuComb.2.1.2.2.2.1, v₂.mmuComb.2.1.2.2.1,
         v₂.mmuComb.2.1.2.2.2.2.1, v₂.mmuComb.2.1.2.2.2.2.2.1, ()), ()),
      (v₁.dcWbValid, v₁.arbOut.2.2.2.1.2.2.2.1, v₁.wbCommit.1,
        (cpuStages s₂.1).2.2.1.2.2.2.2.2.1, ()),
      (0#1, bvNe ((cpuStages s₁.1).1.2.2.1.extractLsb' 15 5) 0#5,
        (cpuStages s₂.1).1.2.2.2.2.2.1.extractLsb' 5 7, v₁.axiOut.1, v₁.axiOut.2.1.1,
        v₂.axiOut.2.1.2.2.1, v₁.axiOut.2.1.2.1, ()),
      (eff₂.2.2.2.2.2.1.2.2.1.1, eff₂.2.2.2.2.2.1.2.2.1.2.1, ()), ()) := by
    have hD2 := v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rcases hDi : v₂.dcIn with ⟨a, b, c, d, e, f, g, h, ⟨⟩⟩
    rw [hDi] at hD2
    rcases hD2 with ⟨_, _, ha, hb, hc, hd, he, hf, hg, hh, _⟩
    dsimp only at ha hb hc hd he hf hg hh
    rw [ha, hEffRst₂, hb, hc, hd hForceDp₂.1 hForceDp₂.2, he, hf, hg, hh,
        ← hExV, ← hExCtrlQ, ← hExInst, ← hMemV, ← hMemCtrlQ, ← hPtwShQ, ← hArbOut,
        ← hDcWbV, ← hWbCom, ← hAxiRdy, ← hAxiRspV, ← hAxiRspE, hFm0]
    rcases eff₂.2.2.2.2.2.1.2.2.1 with ⟨dw, tw, ⟨⟩⟩; rfl
  let mMmu1 : DataCache.DCacheMmuRsp.interp :=
    (BitVec.cast (by decide : 20 + 12 = 32)
      (v₁.mmuComb.2.1.2.2.2.2.2.2.1 ++ (cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
     v₁.mmuComb.2.1.1, v₁.mmuComb.2.1.2.1, v₁.mmuComb.2.1.2.2.2.1, v₁.mmuComb.2.1.2.2.1,
     v₁.mmuComb.2.1.2.2.2.2.1, v₁.mmuComb.2.1.2.2.2.2.2.1, ())
  let mMmu2 : DataCache.DCacheMmuRsp.interp :=
    (BitVec.cast (by decide : 20 + 12 = 32)
      (v₂.mmuComb.2.1.2.2.2.2.2.2.1 ++ (cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12),
     v₂.mmuComb.2.1.1, v₂.mmuComb.2.1.2.1, v₂.mmuComb.2.1.2.2.2.1, v₂.mmuComb.2.1.2.2.1,
     v₂.mmuComb.2.1.2.2.2.2.1, v₂.mmuComb.2.1.2.2.2.2.2.1, ())
  have hDcRes := dcacheNext_pubEq_ns hDcEq.1 hFlDone 0#1
    ((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1)
    (((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
      (cpuStages s₁.1).2.2.2.1.1)
    v₁.arbOut.2.2.1.2.2.2.1 v₁.dcWbValid v₁.arbOut.2.2.2.1.2.2.2.1 v₁.wbCommit.1
    v₁.axiOut.1 v₁.axiOut.2.1.1 v₁.axiOut.2.1.2.1
    ((cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.2.1,
     (cpuStages s₁.1).1.2.2.1.extractLsb' 12 2,
     (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.2.1,
     (cpuStages s₁.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (cpuStages s₁.1).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 0 1,
     (cpuStages s₁.1).1.2.2.1.extractLsb' 27 5 |>.extractLsb' 2 3, ())
    (v₁.srcOut.2.2.1.extractLsb' 0 12) (v₂.srcOut.2.2.1.extractLsb' 0 12)
    ((cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12)
    ((cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 0 12)
    mMmu1 mMmu2 (cpuStages s₁.1).2.2.1.2.2.2.2.2.1 (cpuStages s₂.1).2.2.1.2.2.2.2.2.1
    v₁.axiOut.2.1.2.2.1 v₂.axiOut.2.1.2.2.1 v₁.dcComb.2.2.1 v₂.dcComb.2.2.1
    eff₁.2.2.2.2.2.1.2.2.1.1 eff₂.2.2.2.2.2.1.2.2.1.1
    eff₁.2.2.2.2.2.1.2.2.1.2.1 eff₂.2.2.2.2.2.1.2.2.1.2.1
    (fun hMv => by
      rw [hPtwShM0, bv1_or_zero_r'] at hMv
      obtain ⟨h1, h2⟩ := (bv1_and_eq_one_iff _ _).mp hMv
      rw [hSramDc1, hSramDc2]; exact qvec4OfFn_congr (hDcTagsRd h1 h2))
    ⟨hDcSlv, hDcMcv, hDcCrd,
      fun hSl => by
        rw [v₁.hW1.2.2.2.1] at hSl; exact (dcacheWbComb_valid_of_cmd_ns _ _ _ _ _ _ _).2 hSl,
      hDcWbC⟩
    (fun hMv => by
      rw [hPtwShM0, bv1_or_zero_r'] at hMv
      obtain ⟨h1, h2⟩ := (bv1_and_eq_one_iff _ _).mp hMv
      have hR := hMemRf h1 h2; have hD := hDtlb (by rw [hR])
      exact ⟨hDcEq.2.1 h1 h2, by rw [hR], by dsimp only [mMmu1, mMmu2]; rw [hD, hR]⟩)
    (fun hOr => hDcEq.2.2.1 (by
      rcases hOr with hV | hL
      · rw [hDcWbEq] at hV; exact Or.inl ((bv1_and_eq_one_iff _ _).mp hV)
      · exact Or.inr hL))
    (fun hV => by
      rw [hDcWbEq] at hV
      obtain ⟨h1, h2⟩ := (bv1_and_eq_one_iff _ _).mp hV
      exact hDcEq.2.2.2 h1 h2)
    ((cpuStages s₁.1).1.2.2.2.2.2.1.extractLsb' 5 7)
    ((cpuStages s₂.1).1.2.2.2.2.2.1.extractLsb' 5 7)
    (bvNe ((cpuStages s₁.1).1.2.2.1.extractLsb' 15 5) 0#5)
  have hDcRes' := dcacheNext_pubEq_transport_ns
    (P := fun r₁ r₂ =>
      DCacheCtrlPubEq (DataCache.DataCacheStateRec.ofQ r₁.1).ctrl
                      (DataCache.DataCacheStateRec.ofQ r₂.1).ctrl ∧
      (∀ w : Fin 4, RamCmdWrEq (qvec4Get r₁.2.1.2.1 w) (qvec4Get r₂.2.1.2.1 w)) ∧
      ((((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1) = 1#1 →
        v₁.srcOut.2.2.1.extractLsb' 0 12 = v₂.srcOut.2.2.1.extractLsb' 0 12) →
        ∀ w : Fin 4, RamCmdPubEq (qvec4Get r₁.2.1.2.1 w) (qvec4Get r₂.2.1.2.1 w)) ∧
      (((v₁.arbOut.2.2.1.2.2.2.1 = 0#1 ∧
         ((cpuStages s₁.1).1.1 &&& (cpuStages s₁.1).1.2.2.2.2.1.1.1.2.2.2.1) = 1#1 ∧
         v₁.srcOut.2.2.1.extractLsb' 0 12 = v₂.srcOut.2.2.1.extractLsb' 0 12) ∨
        (v₁.arbOut.2.2.1.2.2.2.1 = 1#1 ∧
         (((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
           (cpuStages s₁.1).2.2.2.1.1) = 1#1)) →
        (DataCache.DataCacheStateRec.ofQ r₁.1).stageA =
          (DataCache.DataCacheStateRec.ofQ r₂.1).stageA) ∧
      (((v₁.arbOut.2.2.2.1.2.2.2.1 = 0#1 ∧
         (((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
           (cpuStages s₁.1).2.2.2.1.1) = 1#1) ∨
        (v₁.arbOut.2.2.2.1.2.2.2.1 = 1#1 ∧ v₁.dcWbValid = 1#1) ∨
        (DataCache.DataCacheStateRec.ofQ r₁.1).ctrl.loaderValid = 1#1) →
        (DataCache.DataCacheStateRec.ofQ r₁.1).stageBMmu =
          (DataCache.DataCacheStateRec.ofQ r₂.1).stageBMmu) ∧
      (((v₁.arbOut.2.2.2.1.2.2.2.1 = 0#1 ∧
         (((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1) |||
           (cpuStages s₁.1).2.2.2.1.1) = 1#1) ∨
        (v₁.arbOut.2.2.2.1.2.2.2.1 = 1#1 ∧ v₁.dcWbValid = 1#1)) →
        DCacheStageBPubEq (DataCache.DataCacheStateRec.ofQ r₁.1).stageB
                          (DataCache.DataCacheStateRec.ofQ r₂.1).stageB))
    hDcIn1.symm hDcIn2.symm hDcRes
  obtain ⟨hDcCtrlN, hDcTagWrN, hDcTagPubN, hDcStAN, hDcMmuN, hDcStBN⟩ := hDcRes'
  have hOrig := stageRegsNext_memEn_origin_ns (cpuStages s₁.1) v₁.stgArb v₁.stgDp
  have hStgN1 : cpuStages s₁'.1 = (StageRegs.qStageRegsStep.stepFn (cpuStages s₁.1)
      (0#1, v₁.stgArb, v₁.stgDp, ())).1 := by rw [hCpu₁, v₁.hW4Pipe.1, hEffRst₁]
  have hDcSt1 : cpuDCache s₁'.1 = (DataCache.dcacheNextMod.eval v₁.dcIn).1 := by
    rw [hCpu₁, v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hDcSt2 : cpuDCache s₂'.1 = (DataCache.dcacheNextMod.eval v₂.dcIn).1 := by
    rw [hCpu₂, v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hDcTagCmdEq1 : qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.dcache) =
      (DataCache.dcacheNextMod.eval v₁.dcIn).2.1 := v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDcTagCmdEq2 : qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.dcache) =
      (DataCache.dcacheNextMod.eval v₂.dcIn).2.1 := v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [hDcSt1, hDcSt2]
    refine ⟨hDcCtrlN, ?_, ?_, ?_⟩
    · intro hMv hMm
      rw [hStgN1] at hMv hMm
      have hO := hOrig.1 hMv hMm; rw [v₁.hW4Pipe.2.1] at hO
      apply hDcStAN
      rcases hO with ⟨hMs0, hExM1, hEx1⟩ | ⟨hMs1, hM1⟩
      · obtain ⟨hEv1, hEm1⟩ := (bv1_and_eq_one_iff _ _).mp hEx1
        exact Or.inl ⟨hMs0, hEx1, by rw [hExAddrNS hExM1 hEv1 hEm1]⟩
      · exact Or.inr ⟨hMs1, by rw [hPtwShM0, bv1_or_zero_r']; exact hM1⟩
    · intro hOr
      apply hDcMmuN
      rcases hOr with ⟨hWv, hWm⟩ | hL
      · rw [hStgN1] at hWv hWm
        have hO := hOrig.2 hWv hWm; rw [v₁.hW4Pipe.2.1] at hO
        rcases hO with ⟨hS, hM⟩ | ⟨hS, hW⟩
        · exact Or.inl ⟨hS, by rw [hPtwShM0, bv1_or_zero_r']; exact hM⟩
        · exact Or.inr (Or.inl ⟨hS, by rw [hDcWbEq]; exact hW⟩)
      · exact Or.inr (Or.inr hL)
    · intro hWv hWm
      rw [hStgN1] at hWv hWm
      have hO := hOrig.2 hWv hWm; rw [v₁.hW4Pipe.2.1] at hO
      apply hDcStBN
      rcases hO with ⟨hS, hM⟩ | ⟨hS, hW⟩
      · exact Or.inl ⟨hS, by rw [hPtwShM0, bv1_or_zero_r']; exact hM⟩
      · exact Or.inr ⟨hS, by rw [hDcWbEq]; exact hW⟩
  · intro w
    exact syncRamStep_mem_eq_of_wrEq (hDcTagsMem w)
      (by
        change RamCmdWrEq (qvec4Get qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.dcache).2.1 w)
                          (qvec4Get qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.dcache).2.1 w)
        rw [hDcTagCmdEq1, hDcTagCmdEq2]; exact hDcTagWrN w)
      (hRams₁.2.2.1 w) (hRams₂.2.2.1 w)
  · intro hMv' hMm' w
    rw [hStgN1] at hMv' hMm'
    have hO := hOrig.1 hMv' hMm'; rw [v₁.hW4Pipe.2.1] at hO
    rcases hO with ⟨hMs0, hExM1, hEx1⟩ | ⟨hMs1, hM1⟩
    · have hCmdPub : RamCmdPubEq
          ((CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2).dcacheTags w)
          ((CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₂.1 eff₂).2).dcacheTags w) := by
        rw [projCmds_dcacheTags_eq, projCmds_dcacheTags_eq, hDcTagCmdEq1, hDcTagCmdEq2]
        refine hDcTagPubN (fun hEx1' => ?_) w
        obtain ⟨hEv1, hEm1⟩ := (bv1_and_eq_one_iff _ _).mp hEx1'
        rw [hExAddrNS hExM1 hEv1 hEm1]
      have hRdEn1 : ramRdEn (ramCmdRd
          ((CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2).dcacheTags w)) = 1#1 := by
        rw [projCmds_dcacheTags_eq, hDcTagCmdEq1, dcacheNext_tagRdEn_eq v₁.dcIn w, hDcIn1]
        dsimp only; rw [hMs0, hEx1]; decide
      exact syncRamStep_rdReg_eq_of_cmdPubEq (hDcTagsMem w)
        (fun hRd0 => by exfalso; rw [hRdEn1] at hRd0; cases hRd0)
        hCmdPub (hRams₁.2.2.1 w) (hRams₂.2.2.1 w) (hRdw.2.2 w)
    · obtain ⟨hMv1, hMm1⟩ := (bv1_and_eq_one_iff _ _).mp hM1
      have hRd0₁ : ramRdEn (ramCmdRd
          ((CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2).dcacheTags w)) = 0#1 := by
        rw [projCmds_dcacheTags_eq, hDcTagCmdEq1, dcacheNext_tagRdEn_eq v₁.dcIn w, hDcIn1]
        dsimp only; rw [hMs1, bv1_not_one', bv1_and_zero_r']
      have hRd0₂ : ramRdEn (ramCmdRd
          ((CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₂.1 eff₂).2).dcacheTags w)) = 0#1 := by
        rw [projCmds_dcacheTags_eq, hDcTagCmdEq2, dcacheNext_tagRdEn_eq v₂.dcIn w, hDcIn2]
        dsimp only; rw [hMs1, bv1_not_one', bv1_and_zero_r']
      exact ((hRams₁.2.2.1 w).2.1 hRd0₁).trans
        ((hDcTagsRd hMv1 hMm1 w).trans ((hRams₂.2.2.1 w).2.1 hRd0₂).symm)

private theorem coreBusStep_mmuNext_ns
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams} {eff₁ eff₂ : Core.CpuAclkIn.interp}
    (v₁ : CtStepView s₁.1 eff₁) (v₂ : CtStepView s₂.1 eff₂)
    (hCpu₁ : s₁'.1 = (cpuAclkStepFn s₁.1 eff₁).1)
    (hCpu₂ : s₂'.1 = (cpuAclkStepFn s₂.1 eff₂).1)
    (hEffRst : eff₁.1 = eff₂.1)
    (hMmuEq : MmuPubEq (cpuMmu s₁.1) (cpuMmu s₂.1))
    (hPtwIdle : qget((cpuMmu s₁.1) .ptw.state) = 0#3)
    (hPtwRsp0 : qget((cpuMmu s₁.1) .ptw.rsp.valid) = 0#1)
    (hFetchEq : cpuFetch s₁.1 = cpuFetch s₂.1)
    (hCsrEq : cpuCsrTrap s₁.1 = cpuCsrTrap s₂.1)
    (hCsrE : v₁.csrEarly = v₂.csrEarly)
    (hArbOut : v₁.arbOut = v₂.arbOut)
    (hExV : (cpuStages s₁.1).1.1 = (cpuStages s₂.1).1.1)
    (hExInst : (cpuStages s₁.1).1.2.2.1 = (cpuStages s₂.1).1.2.2.1)
    (hExCtrlQ : (cpuStages s₁.1).1.2.2.2.2.1 = (cpuStages s₂.1).1.2.2.2.2.1)
    (hMemV : (cpuStages s₁.1).2.1.1 = (cpuStages s₂.1).2.1.1)
    (hMemCtrlQ : (cpuStages s₁.1).2.1.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.1)
    (hWbV : (cpuStages s₁.1).2.2.1.1 = (cpuStages s₂.1).2.2.1.1)
    (hDcExRef : v₁.dcComb.1.2.1 = v₂.dcComb.1.2.1)
    (hPtwShW0 : (cpuStages s₁.1).2.2.2.1.2.1 = 0#1)
    (hPtwShW0₂ : (cpuStages s₂.1).2.2.2.1.2.1 = 0#1)
    (hMmuIdle₁ : v₁.mmuComb.2.2.2.1 = 0#1 ∧ v₁.mmuComb.1.2.2.2.1 = 0#1 ∧
      v₁.mmuComb.2.1.2.2.2.2.2.1 = 0#1)
    (hMmuIdle₂ : v₂.mmuComb.2.2.2.1 = 0#1 ∧ v₂.mmuComb.1.2.2.2.1 = 0#1 ∧
      v₂.mmuComb.2.1.2.2.2.2.2.1 = 0#1) :
    MmuPubEq (cpuMmu s₁'.1) (cpuMmu s₂'.1) ∧
    qget((cpuMmu s₁'.1) .ptw.rsp.valid) = 0#1 := by
  have hM1 := v₁.hW4PrivMem.2.2.2; have hM2 := v₂.hW4PrivMem.2.2.2
  have hL1Eq : ∃ (a b c d e f g h i j k : _) (l1 : BitVec 20) (n1 o1 : BitVec 1)
      (p1 : Mmu.Sv32PteLite.qtype.interp),
      v₁.mmuLateIn = (a, b, c, d, e, f, g, h, i, j, k, l1, (0#1, n1, o1, p1, ()), ()) ∧
      ∃ (l2 : BitVec 20) (n2 o2 : BitVec 1) (p2 : Mmu.Sv32PteLite.qtype.interp),
      v₂.mmuLateIn = (a, b, c, d, e, f, g, h, i, j, k, l2, (0#1, n2, o2, p2, ()), ()) := by
    rcases h1 : v₁.mmuLateIn with ⟨a1, b1, c1, d1, e1, f1, g1, h1', i1, j1, k1, l1,
      ⟨m1, n1, o1, p1, ⟨⟩⟩, ⟨⟩⟩
    rcases h2 : v₂.mmuLateIn with ⟨a2, b2, c2, d2, e2, f2, g2, h2', i2, j2, k2, l2,
      ⟨m2, n2, o2, p2, ⟨⟩⟩, ⟨⟩⟩
    rw [h1] at hM1; rw [h2] at hM2
    dsimp only at hM1 hM2
    have hA : a1 = a2 := by
      rw [hM1.1, hM2.1, hExCtrlQ, hExV, hArbOut, hCsrEq, hCsrE, hExInst]
    have hB : b1 = b2 := by rw [hM1.2.1, hM2.2.1, hCsrE]
    have hC : c1 = c2 := by rw [hM1.2.2.1, hM2.2.2.1, hCsrEq]
    have hD : d1 = d2 := by rw [hM1.2.2.2.1, hM2.2.2.2.1, hArbOut]
    have hE : e1 = e2 := by rw [hM1.2.2.2.2.1, hM2.2.2.2.2.1, hExV]
    have hF : f1 = f2 := by rw [hM1.2.2.2.2.2.1, hM2.2.2.2.2.2.1, hMemV]
    have hG : g1 = g2 := by rw [hM1.2.2.2.2.2.2.1, hM2.2.2.2.2.2.2.1, hMemCtrlQ]
    have hH : h1' = h2' := by rw [hM1.2.2.2.2.2.2.2.1, hM2.2.2.2.2.2.2.2.1, hWbV]
    have hI : i1 = i2 := by rw [hM1.2.2.2.2.2.2.2.2.1, hM2.2.2.2.2.2.2.2.2.1, hDcExRef]
    have hJ : j1 = j2 := by rw [hM1.2.2.2.2.2.2.2.2.2.1, hM2.2.2.2.2.2.2.2.2.2.1, hFetchEq]
    have hK : k1 = k2 := by
      rw [hM1.2.2.2.2.2.2.2.2.2.2.1, hM2.2.2.2.2.2.2.2.2.2.2.1, hFetchEq]
    have hm1 : m1 = 0#1 := hM1.2.2.2.2.2.2.2.2.2.2.2.1 hPtwShW0
    have hm2 : m2 = 0#1 := hM2.2.2.2.2.2.2.2.2.2.2.2.1 hPtwShW0₂
    subst hA; subst hB; subst hC; subst hD; subst hE; subst hF
    subst hG; subst hH; subst hI; subst hJ; subst hK; subst hm1; subst hm2
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, l1, n1, o1, p1, rfl, l2, n2, o2, p2, rfl⟩
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l1, n1, o1, p1, hEq1, l2, n2, o2, p2, hEq2⟩ := hL1Eq
  refine ⟨?_, ?_⟩
  · rw [hCpu₁, hCpu₂, v₁.hW4PrivMem.2.2.1, v₂.hW4PrivMem.2.2.1, hEffRst, hEq1, hEq2]
    exact mmuNext_pubEq hMmuEq hPtwIdle hPtwRsp0 _ v₁.mmuComb v₂.mmuComb
      ⟨hMmuIdle₁.2.1, hMmuIdle₁.2.2, hMmuIdle₂.2.1, hMmuIdle₂.2.2⟩
      a b c d e f g h i j k l1 l2 n1 n2 o1 o2 p1 p2
  · rw [hCpu₁, v₁.hW4PrivMem.2.2.1]
    exact mmuNext_ptwRspValid_zero _ _ _ _ (v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPtwShW0)

private theorem coreBusStep_icacheRamsAndBusEnv_ns
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams}
    {env₁ env₁' env₂ env₂' : Bao1xBusEnvState} {eff₁ eff₂ : Core.CpuAclkIn.interp}
    (v₁ : CtStepView s₁.1 eff₁) (v₂ : CtStepView s₂.1 eff₂)
    (hIcBanksEq : s₁.2.icacheBanks = s₂.2.icacheBanks)
    (hIcTagsEq : s₁.2.icacheTags = s₂.2.icacheTags)
    (hBusEnvEq : BusEnvPubEq env₁ env₂)
    (hRams₁ :
      CacheRams16Step (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2) s₁.2 s₁'.2)
    (hRams₂ :
      CacheRams16Step (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₂.1 eff₂).2) s₂.2 s₂'.2)
    (hRdw :
      PublicSramRdwAgree s₁'.2 s₂'.2 (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2))
    (hEnv₁ : Bao1xBusEnvStep (busCmdOfCoreOut (cpuAclkStepFn s₁.1 eff₁).2) env₁ env₁')
    (hEnv₂ : Bao1xBusEnvStep (busCmdOfCoreOut (cpuAclkStepFn s₂.1 eff₂).2) env₂ env₂')
    (hIcRes : v₁.icRes = v₂.icRes)
    (hIcBankCmd : qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.icacheBanks) =
                  qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.icacheBanks))
    (hIcTagCmd : qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.icacheTags) =
                 qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.icacheTags))
    (hAwV : qget(v₁.axiOut.axiAw.valid) = qget(v₂.axiOut.axiAw.valid))
    (hAwP : qget(v₁.axiOut.axiAw.valid) = 1#1 →
      qget(v₁.axiOut.axiAw.addr) = qget(v₂.axiOut.axiAw.addr) ∧
      qget(v₁.axiOut.axiAw.len) = qget(v₂.axiOut.axiAw.len) ∧
      qget(v₁.axiOut.axiAw.size) = qget(v₂.axiOut.axiAw.size) ∧
      qget(v₁.axiOut.axiAw.id) = qget(v₂.axiOut.axiAw.id))
    (hWV : qget(v₁.axiOut.axiW.valid) = qget(v₂.axiOut.axiW.valid))
    (hBr : qget(v₁.axiOut.axiBReady) = qget(v₂.axiOut.axiBReady))
    (hArV : qget(v₁.axiOut.axiAr.valid) = qget(v₂.axiOut.axiAr.valid))
    (hArP : qget(v₁.axiOut.axiAr.valid) = 1#1 →
      qget(v₁.axiOut.axiAr.addr) = qget(v₂.axiOut.axiAr.addr) ∧
      qget(v₁.axiOut.axiAr.len) = qget(v₂.axiOut.axiAr.len) ∧
      qget(v₁.axiOut.axiAr.size) = qget(v₂.axiOut.axiAr.size) ∧
      qget(v₁.axiOut.axiAr.id) = qget(v₂.axiOut.axiAr.id))
    (hRr : qget(v₁.axiOut.axiRReady) = qget(v₂.axiOut.axiRReady)) :
    s₁'.2.icacheBanks = s₂'.2.icacheBanks ∧ s₁'.2.icacheTags = s₂'.2.icacheTags ∧
    BusEnvPubEq env₁' env₂' := by
  refine ⟨?_, ?_, ?_⟩
  · funext w
    have hProj : ∀ (o : VexCoreOut.interp),
        (CoreBridge.projCmdsFromCoreOut o).icacheBanks w = qvec4Get qget(o.sramCmd.icacheBanks) w :=
      fun _ => rfl
    have hEqC : (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2).icacheBanks w =
                (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₂.1 eff₂).2).icacheBanks w := by
      rw [hProj, hProj, hIcBankCmd]
    have hR2 := hRams₂.1 w; rw [← hIcBanksEq] at hR2
    exact syncRamStep_eq_of_cmdPubEq (by rw [hEqC]; exact ramCmdPubEq_refl _)
      (hRams₁.1 w) hR2 (hRdw.1 w)
  · funext w
    have hProj : ∀ (o : VexCoreOut.interp),
        (CoreBridge.projCmdsFromCoreOut o).icacheTags w = qvec4Get qget(o.sramCmd.icacheTags) w :=
      fun _ => rfl
    have hEqC : (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₁.1 eff₁).2).icacheTags w =
                (CoreBridge.projCmdsFromCoreOut (cpuAclkStepFn s₂.1 eff₂).2).icacheTags w := by
      rw [hProj, hProj, hIcTagCmd]
    have hR2 := hRams₂.2.1 w; rw [← hIcTagsEq] at hR2
    exact syncRamStep_eq_of_cmdPubEq (by rw [hEqC]; exact ramCmdPubEq_refl _)
      (hRams₁.2.1 w) hR2 (hRdw.2.1 w)
  · rw [hEnv₁, hEnv₂]
    have hBusAx : ∀ {o : VexCoreOut.interp} {ax : DbusAxi.DbusAxiOut.interp},
        qget(o.dbusAxi) = ax →
        let c := busCmdOfCoreOut o
        c.awValid = qget(ax.axiAw.valid) ∧ c.awAddr = qget(ax.axiAw.addr) ∧
        c.awId = qget(ax.axiAw.id) ∧ c.wValid = qget(ax.axiW.valid) ∧
        c.bReady = qget(ax.axiBReady) ∧ c.arValid = qget(ax.axiAr.valid) ∧
        c.arAddr = qget(ax.axiAr.addr) ∧ c.arLen = qget(ax.axiAr.len) ∧
        c.arId = qget(ax.axiAr.id) ∧ c.rReady = qget(ax.axiRReady) := by
      intro o ax h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hB1 := hBusAx v₁.hW1.2.1
    have hB2 := hBusAx v₂.hW1.2.1
    refine busEnvStep_pubEq hBusEnvEq ?_ ?_ ?_ ?_ ?_ ?_
    · have hIb : qget((cpuAclkStepFn s₁.1 eff₁).2 .ibusCmd) =
                 qget((cpuAclkStepFn s₂.1 eff₂).2 .ibusCmd) := by
        rw [v₁.hW2.2.2.1, v₂.hW2.2.2.1, hIcRes]
      exact ⟨congrArg Prod.fst hIb, fun _ => congrArg (fun x => x.2.1) hIb⟩
    · refine ⟨hB1.1.trans (hAwV.trans hB2.1.symm), fun hV => ?_⟩
      obtain ⟨hA, _, _, hI⟩ := hAwP (hB1.1.symm.trans hV)
      exact ⟨hB1.2.1.trans (hA.trans hB2.2.1.symm), hB1.2.2.1.trans (hI.trans hB2.2.2.1.symm)⟩
    · exact hB1.2.2.2.1.trans (hWV.trans hB2.2.2.2.1.symm)
    · exact hB1.2.2.2.2.1.trans (hBr.trans hB2.2.2.2.2.1.symm)
    · refine ⟨hB1.2.2.2.2.2.1.trans (hArV.trans hB2.2.2.2.2.2.1.symm), fun hV => ?_⟩
      obtain ⟨hA, hL, _, hI⟩ := hArP (hB1.2.2.2.2.2.1.symm.trans hV)
      exact ⟨hB1.2.2.2.2.2.2.1.trans (hA.trans hB2.2.2.2.2.2.2.1.symm),
             hB1.2.2.2.2.2.2.2.1.trans (hL.trans hB2.2.2.2.2.2.2.2.1.symm),
             hB1.2.2.2.2.2.2.2.2.1.trans (hI.trans hB2.2.2.2.2.2.2.2.2.1.symm)⟩
    · exact hB1.2.2.2.2.2.2.2.2.2.trans (hRr.trans hB2.2.2.2.2.2.2.2.2.2.symm)

set_option maxHeartbeats 1200000 in
/-- **Speculative-Shadow-Safe 1-Cycle Core Data-Independence Lockstep
(`coreBusStep_pubStateEqNS_lockstep`):**
Preserves `CorePubStateEqNS` and `ptw.rsp.valid = 0#1`, requiring `hExLeakNS` **ONLY on
non-speculative `ex` instructions** (`¬(mem.valid = 1#1 ∧ mem.branchDo = 1#1)`), while guaranteeing
bit-exact `coreTimingObsOfCoreOut`! -/
theorem coreBusStep_pubStateEqNS_lockstep
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams}
    {env₁ env₁' env₂ env₂' : Bao1xBusEnvState}
    {inp₁ inp₂ : Core.CpuAclkIn.interp}
    (hPub : CorePubStateEqNS s₁ env₁ s₂ env₂)
    (hBare₁ : CoreBareMModeInv s₁) (hBare₂ : CoreBareMModeInv s₂)
    (hPtwRsp0 : qget((cpuMmu s₁.1) .ptw.rsp.valid) = 0#1)
    (hRst₁ : inp₁.1 = 0#1) (hRst₂ : inp₂.1 = 0#1)
    (hRv : inp₁.2.1 = inp₂.2.1)
    (hIrq : inp₁.2.2.1 = inp₂.2.2.1)
    (hDbg : inp₁.2.2.2.2.2.2.1 = inp₂.2.2.2.2.2.2.1)
    (hGod0 : inp₁.2.2.2.2.2.2.1.1.2.2.1 = 0#1)
    (hRdw :
      let out₁ := (cpuAclkStepFn s₁.1 (feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ inp₁))).2
      PublicSramRdwAgree s₁'.2 s₂'.2 (CoreBridge.projCmdsFromCoreOut out₁))
    (hExBare :
      let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex
      ex.valid = 1#1 →
        ex.ctrl.mem.isCsr = 0#1 ∧ ex.ctrl.memMgmt = 0#1 ∧
        (ex.ctrl.mem.wb.memEn = 1#1 → ex.ctrl.aluCtrl = AluCtrl.addSub.toQ))
    (hMemBare :
      let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem
      mem.valid = 1#1 → mem.ctrl.wb.memEn = 1#1 →
        mem.ctrl.isCsr = 0#1 ∧ mem.ctrl.isDiv = 0#1 ∧
        mem.ctrl.shiftCtrl = ShiftCtrl.disable.toQ)
    (hExLeakNS :
      let mem₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem
      let ex₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex
      let ex₂ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).ex
      let src₁ := evalQFns AluBranchShift.srcPluginFn (ex₁.isRvc, ex₁.rs1, ex₁.rs2, ex₁.pc,
        ex₁.inst.extractLsb' 7 25, ex₁.ctrl.src1Ctrl, ex₁.ctrl.src2Ctrl,
        ex₁.ctrl.src2ForceZero, ex₁.ctrl.srcLessUns, ex₁.ctrl.srcUseSubLess, ())
      let src₂ := evalQFns AluBranchShift.srcPluginFn (ex₂.isRvc, ex₂.rs1, ex₂.rs2, ex₂.pc,
        ex₂.inst.extractLsb' 7 25, ex₂.ctrl.src1Ctrl, ex₂.ctrl.src2Ctrl,
        ex₂.ctrl.src2ForceZero, ex₂.ctrl.srcLessUns, ex₂.ctrl.srcUseSubLess, ())
      let br₁ := evalQFns AluBranchShift.branchUnitFn (ex₁.ctrl.branchCtrl,
        ex₁.ctrl.predBranched, ex₁.isRvc, ex₁.rs1, ex₁.pc.extractLsb' 1 31,
        ex₁.inst.extractLsb' 7 25, src₁, ())
      let br₂ := evalQFns AluBranchShift.branchUnitFn (ex₂.ctrl.branchCtrl,
        ex₂.ctrl.predBranched, ex₂.isRvc, ex₂.rs1, ex₂.pc.extractLsb' 1 31,
        ex₂.inst.extractLsb' 7 25, src₂, ())
      ¬(mem₁.valid = 1#1 ∧ mem₁.branchDo = 1#1) →
      (ex₁.valid = 1#1 → ex₁.ctrl.mem.wb.memEn = 1#1 → src₁.2.2.1 = src₂.2.2.1) ∧
      (ex₁.valid = 1#1 → ex₁.ctrl.branchCtrl ≠ BranchCtrl.inc.toQ →
        br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1)))
    (hStep₁ : CoreBusStep s₁ env₁ inp₁ s₁' env₁')
    (hStep₂ : CoreBusStep s₂ env₂ inp₂ s₂' env₂') :
    let out₁ := (cpuAclkStepFn s₁.1 (feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ inp₁))).2
    let out₂ := (cpuAclkStepFn s₂.1 (feedRamsToCpuAclk s₂.2 (feedCoreBusEnv env₂ inp₂))).2
    CorePubStateEqNS s₁' env₁' s₂' env₂' ∧
    qget((cpuMmu s₁'.1) .ptw.rsp.valid) = 0#1 ∧
    coreTimingObsOfCoreOut s₁.1 out₁ = coreTimingObsOfCoreOut s₂.1 out₂ := by
  rcases hStep₁ with ⟨⟨hCpu₁, hRams₁⟩, hEnv₁⟩
  rcases hStep₂ with ⟨⟨hCpu₂, hRams₂⟩, hEnv₂⟩
  let eff₁ := feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁ inp₁)
  let eff₂ := feedRamsToCpuAclk s₂.2 (feedCoreBusEnv env₂ inp₂)
  obtain ⟨v₁⟩ := stepCpuAclk_ctView s₁.1 eff₁
  obtain ⟨v₂⟩ := stepCpuAclk_ctView s₂.1 eff₂
  have hEffRst₁ : eff₁.1 = 0#1 := hRst₁
  have hEffRst₂ : eff₂.1 = 0#1 := hRst₂
  have hEffRst : eff₁.1 = eff₂.1 := hEffRst₁.trans hEffRst₂.symm
  have hEffRv : eff₁.2.1 = eff₂.2.1 := hRv
  have hEffIrq : eff₁.2.2.1 = eff₂.2.2.1 := hIrq
  have hEffIbRsp : eff₁.2.2.2.1 = eff₂.2.2.2.1 := busEnv_ibusRsp_eq hPub.busEnvEq
  have hEffDbg : eff₁.2.2.2.2.2.2.1 = eff₂.2.2.2.2.2.2.1 := hDbg
  have hEffGod0₁ : eff₁.2.2.2.2.2.2.1.1.2.2.1 = 0#1 := hGod0
  have hEffGod0₂ : eff₂.2.2.2.2.2.2.1.1.2.2.1 = 0#1 := by rw [← hEffDbg]; exact hGod0
  have hEffSramIb : eff₁.2.2.2.2.2.1.1 = eff₂.2.2.2.2.2.1.1 := by
    change qvec4OfFn (fun w => (s₁.2.icacheBanks w).rdReg) =
           qvec4OfFn (fun w => (s₂.2.icacheBanks w).rdReg)
    rw [hPub.icacheBanksEq]
  have hEffSramIt : eff₁.2.2.2.2.2.1.2.1 = eff₂.2.2.2.2.2.1.2.1 := by
    change qvec4OfFn (fun w => (s₁.2.icacheTags w).rdReg) =
           qvec4OfFn (fun w => (s₂.2.icacheTags w).rdReg)
    rw [hPub.icacheTagsEq]
  have hEffAxi1 : eff₁.2.2.2.2.1.1 = 1#1 ∧ eff₁.2.2.2.2.1.2.1 = 1#1 ∧
      eff₁.2.2.2.2.1.2.2.2.1 = 1#1 ∧ eff₁.2.2.2.2.1.2.2.2.2.1.2.2.1 = AxiResp.okay.toQ ∧
      eff₁.2.2.2.2.1.2.2.1.2.2.2.1 = env₁.bValid ∧
      eff₁.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1 = env₁.rValid := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hEffAxi2 : eff₂.2.2.2.2.1.1 = 1#1 ∧ eff₂.2.2.2.2.1.2.1 = 1#1 ∧
      eff₂.2.2.2.2.1.2.2.2.1 = 1#1 ∧ eff₂.2.2.2.2.1.2.2.2.2.1.2.2.1 = AxiResp.okay.toQ ∧
      eff₂.2.2.2.2.1.2.2.1.2.2.2.1 = env₂.bValid ∧
      eff₂.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1 = env₂.rValid := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hEffBV : eff₁.2.2.2.2.1.2.2.1.2.2.2.1 = eff₂.2.2.2.2.1.2.2.1.2.2.2.1 :=
    hEffAxi1.2.2.2.2.1.trans (hPub.busEnvEq.2.2.2.2.2.2.2.1.trans hEffAxi2.2.2.2.2.1.symm)
  have hEffRV : eff₁.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1 = eff₂.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1 :=
    hEffAxi1.2.2.2.2.2.trans (hPub.busEnvEq.2.2.2.2.2.1.trans hEffAxi2.2.2.2.2.2.symm)
  -- Unpack StageRegsPubEq
  have hStg := hPub.stagesEq
  have hExVR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).valid =
               (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).valid := hStg.1.1
  have hExPcR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).pc =
                (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).pc := hStg.1.2.1
  have hExInstR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).inst =
                  (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).inst := hStg.1.2.2.1
  have hExRvcR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).isRvc =
                 (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).isRvc := hStg.1.2.2.2.1
  have hExCtrlR : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).ctrl =
                  (StageRegs.ExStageRec.ofQ (cpuStages s₂.1).1).ctrl := hStg.1.2.2.2.2
  have hMemVR : (StageRegs.MemStageRec.ofQ (cpuStages s₁.1).2.1).valid =
                (StageRegs.MemStageRec.ofQ (cpuStages s₂.1).2.1).valid := hStg.2.1.1
  have hMemInstR : (StageRegs.MemStageRec.ofQ (cpuStages s₁.1).2.1).inst =
                   (StageRegs.MemStageRec.ofQ (cpuStages s₂.1).2.1).inst := hStg.2.1.2.2.1
  have hMemCtrlR : (StageRegs.MemStageRec.ofQ (cpuStages s₁.1).2.1).ctrl =
                   (StageRegs.MemStageRec.ofQ (cpuStages s₂.1).2.1).ctrl := hStg.2.1.2.2.2.1
  have hWbVR : (StageRegs.WbStageRec.ofQ (cpuStages s₁.1).2.2.1).valid =
               (StageRegs.WbStageRec.ofQ (cpuStages s₂.1).2.2.1).valid := hStg.2.2.1.1
  have hWbInstR : (StageRegs.WbStageRec.ofQ (cpuStages s₁.1).2.2.1).inst =
                  (StageRegs.WbStageRec.ofQ (cpuStages s₂.1).2.2.1).inst := hStg.2.2.1.2.2.1
  have hWbCtrlR : (StageRegs.WbStageRec.ofQ (cpuStages s₁.1).2.2.1).ctrl =
                  (StageRegs.WbStageRec.ofQ (cpuStages s₂.1).2.2.1).ctrl := hStg.2.2.1.2.2.2.1
  have hExV : (cpuStages s₁.1).1.1 = (cpuStages s₂.1).1.1 := hStg.1.1
  have hExInst : (cpuStages s₁.1).1.2.2.1 = (cpuStages s₂.1).1.2.2.1 := hStg.1.2.2.1
  have hExCtrlQ : (cpuStages s₁.1).1.2.2.2.2.1 = (cpuStages s₂.1).1.2.2.2.2.1 := by
    have := congrArg StageRegs.ExCtrlRec.toQ hExCtrlR
    simpa [StageRegs.ExStageRec.ofQ, StageRegs.ExCtrlRec.toQ_ofQ] using this
  have hMemV : (cpuStages s₁.1).2.1.1 = (cpuStages s₂.1).2.1.1 := hStg.2.1.1
  have hMemInstQ : (cpuStages s₁.1).2.1.2.2.1 = (cpuStages s₂.1).2.1.2.2.1 := by
    have := congrArg StageRegs.MemInstFieldsRec.toQ hMemInstR
    simpa [StageRegs.MemStageRec.ofQ, StageRegs.MemInstFieldsRec.toQ_ofQ] using this
  have hMemCtrlQ : (cpuStages s₁.1).2.1.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.1 := by
    have := congrArg StageRegs.MemCtrlRec.toQ hMemCtrlR
    simpa [StageRegs.MemStageRec.ofQ, StageRegs.MemCtrlRec.toQ_ofQ] using this
  have hMemBr : (cpuStages s₁.1).2.1.1 = 1#1 →
      (cpuStages s₁.1).2.1.2.2.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.2.2.1 ∧
      ((cpuStages s₁.1).2.1.2.2.2.2.2.1 = 1#1 →
        (cpuStages s₁.1).2.1.2.2.2.2.2.2.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.2.2.2.2.2.2.1) :=
    hStg.2.1.2.2.2.2.1
  have hMemRf : (cpuStages s₁.1).2.1.1 = 1#1 → (cpuStages s₁.1).2.1.2.2.2.1.1.2.2.2.1 = 1#1 →
      (cpuStages s₁.1).2.1.2.2.2.2.2.2.1 = (cpuStages s₂.1).2.1.2.2.2.2.2.2.1 :=
    hStg.2.1.2.2.2.2.2
  have hWbV : (cpuStages s₁.1).2.2.1.1 = (cpuStages s₂.1).2.2.1.1 := hStg.2.2.1.1
  have hWbPc : (cpuStages s₁.1).2.2.1.2.1 = (cpuStages s₂.1).2.2.1.2.1 := hStg.2.2.1.2.1
  have hWbInstQ : (cpuStages s₁.1).2.2.1.2.2.1 = (cpuStages s₂.1).2.2.1.2.2.1 := by
    have := congrArg StageRegs.WbInstFieldsRec.toQ hWbInstR
    simpa [StageRegs.WbStageRec.ofQ, StageRegs.WbInstFieldsRec.toQ_ofQ] using this
  have hWbCtrlQ : (cpuStages s₁.1).2.2.1.2.2.2.1 = (cpuStages s₂.1).2.2.1.2.2.2.1 := by
    have := congrArg StageRegs.WbCtrlRec.toQ hWbCtrlR
    simpa [StageRegs.WbStageRec.ofQ, StageRegs.WbCtrlRec.toQ_ofQ] using this
  have hWbRf : (cpuStages s₁.1).2.2.1.1 = 1#1 → (cpuStages s₁.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1 →
      (cpuStages s₁.1).2.2.1.2.2.2.2.1 = (cpuStages s₂.1).2.2.1.2.2.2.2.1 := hStg.2.2.1.2.2.2.2
  have hPtwShQ : (cpuStages s₁.1).2.2.2.1 = (cpuStages s₂.1).2.2.2.1 := by
    have hPtwSh := hStg.2.2.2
    exact Prod.ext (congrArg StageRegs.PtwDbusShareRec.mem hPtwSh)
      (Prod.ext (congrArg StageRegs.PtwDbusShareRec.wb hPtwSh) rfl)
  have hPtwShM0 : (cpuStages s₁.1).2.2.2.1.1 = 0#1 := hBare₁.ptwShareZero.1
  have hPtwShW0 : (cpuStages s₁.1).2.2.2.1.2.1 = 0#1 := hBare₁.ptwShareZero.2
  have hPtwShW0₂ : (cpuStages s₂.1).2.2.2.1.2.1 = 0#1 := hBare₂.ptwShareZero.2
  -- Wave 1
  have hAxiO := dbusAxiFullOut_pubEq hPub.dbusAxiEq
  rw [← v₁.hW1.1, ← v₂.hW1.1] at hAxiO
  obtain ⟨hAxiRdy, hAxiRspV, hAxiRspE, hAwV, hAwP, hWV, hWP, hBr, hArV, hArP, hRr⟩ := hAxiO
  have hDcWbV : v₁.dcWbValid = v₂.dcWbValid := by
    rw [v₁.hW1.2.2.1, v₂.hW1.2.2.1, hWbV, hWbCtrlQ, hPtwShQ]
  have hDcWbEq : v₁.dcWbValid = ((cpuStages s₁.1).2.2.1.1 &&&
      (cpuStages s₁.1).2.2.1.2.2.2.1.2.2.2.1) := by
    rw [v₁.hW1.2.2.1, hPtwShW0, bv1_or_zero_r']
  have hDcC := dcacheWbComb_pubEq hPub.dcacheEq.1 v₁.dcWbValid v₁.axiOut.1 v₁.axiOut.2.1.1
    v₁.axiOut.2.1.2.1
    (fun hV => by
      have hWb1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).wb.valid = 1#1 ∧
          (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).wb.ctrl.memEn = 1#1 := by
        rw [hDcWbEq] at hV; exact (bv1_and_eq_one_iff _ _).mp hV
      exact ⟨hPub.dcacheEq.2.2.1 (Or.inl hWb1), hPub.dcacheEq.2.2.2 hWb1.1 hWb1.2⟩)
    (cpuStages s₁.1).2.2.1.2.2.2.2.2.1 (cpuStages s₂.1).2.2.1.2.2.2.2.2.1
    v₁.axiOut.2.1.2.2.1 v₂.axiOut.2.1.2.2.1
  rw [← v₁.hW1.2.2.2.1, hDcWbV, hAxiRdy, hAxiRspV, hAxiRspE, ← v₂.hW1.2.2.2.1] at hDcC
  obtain ⟨hDcExHalt, hDcExRef, hDcWbHalt, hDcWbExcl, hDcRedo, hDcFlRdy,
    hDcMemV, hDcSlv, hDcMcv, hDcCrd, hDcWbP⟩ := hDcC
  rw [← hDcWbV] at hDcWbP
  have hCsrE : v₁.csrEarly = v₂.csrEarly := by
    rw [v₁.hW1.2.2.2.2.1, v₂.hW1.2.2.2.2.1, hPub.csrTrapEq, hEffDbg, hExV, hExCtrlQ,
        hWbV, hWbCtrlQ, hDcRedo, hWbInstQ]
    exact csrTrapEarly_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun h1 => by
      have hV : v₁.dcWbValid = 1#1 := by rw [hDcWbEq, hWbV, hWbCtrlQ]; exact h1
      have hP := hDcWbP hV
      exact ⟨hP.2.1, hP.2.2.2.1, hP.2.2.1⟩)
  have hSatp0 : v₁.csrEarly.2.1.1.1 = 0#1 := by
    rw [v₁.hW1.2.2.2.2.1]
    dsimp only [QCombModule.eval, CsrTrap.csrTrapEarlyMod, CsrTrap.csrTrapEarlyFn, QFns.interp,
      CsrTrap.csrTrapEarlyBody, CsrTrap.CsrTrapEarlyIn, CsrTrap.CsrTrapEarlyInRec.qtype,
      CsrTrap.CsrTrapEarlyOut, CsrTrap.CsrTrapEarlyOutRec.qtype, CsrTrap.CsrTrapState,
      CsrTrap.CsrTrapStateRec.qtype, CsrTrap.CsrFile, CsrTrap.CsrFileRec.qtype,
      CsrTrap.SatpState, CsrTrap.SatpStateRec.qtype, MmuCsrView, MmuCsrViewRec.qtype,
      MmuSatp, MmuSatpRec.qtype, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    exact hBare₁.satpBare
  have hMmuL := mmuLookup_pubEq hPub.mmuEq (v₁.csrEarly.2.1.1.2.2.1.extractLsb' 0 20)
    v₁.csrEarly.2.1.2.1 v₁.csrEarly.2.1.2.2.1 v₁.csrEarly.2.1.2.2.2.1
    (cpuCsrTrap s₁.1).1.1 (cpuCsrTrap s₁.1).1.2.1.1
    ((cpuFetch s₁.1).2.2.1.extractLsb' 12 20) (cpuStages s₁.1).2.2.2.1.1
    (cpuDCache s₁.1).1.1.1 (cpuDCache s₂.1).1.1.1
    ((cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20)
    ((cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20)
  have hMmuL1 : v₁.mmuComb = Mmu.mmuLookup.eval (cpuMmu s₁.1,
      (0#1, v₁.csrEarly.2.1.1.2.2.1.extractLsb' 0 20, v₁.csrEarly.2.1.2.1,
       v₁.csrEarly.2.1.2.2.1, v₁.csrEarly.2.1.2.2.2.1, ()),
      (cpuCsrTrap s₁.1).1.1, (cpuCsrTrap s₁.1).1.2.1.1, 0#1,
      (cpuFetch s₁.1).2.2.1.extractLsb' 12 20, (cpuStages s₁.1).2.2.2.1.1,
      (cpuDCache s₁.1).1.1.1, (cpuStages s₁.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20, ()) := by
    rw [v₁.hW1.2.2.2.2.2, hSatp0, hEffGod0₁]
  have hMmuL2 : v₂.mmuComb = Mmu.mmuLookup.eval (cpuMmu s₂.1,
      (0#1, v₁.csrEarly.2.1.1.2.2.1.extractLsb' 0 20, v₁.csrEarly.2.1.2.1,
       v₁.csrEarly.2.1.2.2.1, v₁.csrEarly.2.1.2.2.2.1, ()),
      (cpuCsrTrap s₁.1).1.1, (cpuCsrTrap s₁.1).1.2.1.1, 0#1,
      (cpuFetch s₁.1).2.2.1.extractLsb' 12 20, (cpuStages s₁.1).2.2.2.1.1,
      (cpuDCache s₂.1).1.1.1, (cpuStages s₂.1).2.1.2.2.2.2.2.2.1.extractLsb' 12 20, ()) := by
    rw [v₂.hW1.2.2.2.2.2, ← hCsrE, hSatp0, hEffGod0₂, hPub.csrTrapEq, hPub.fetchEq, hPtwShQ]
  rw [← hMmuL1, ← hMmuL2] at hMmuL
  obtain ⟨hItlb, hPtwAddr, hPtwV, hDtlb⟩ := hMmuL
  have hMmuIdle₁ := bareMMode_mmuLookup_idle_ns hBare₁ hEffGod0₁ v₁
  have hMmuIdle₂ := bareMMode_mmuLookup_idle_ns hBare₂ hEffGod0₂ v₂
  -- Wave 2
  have hIcMmu : v₁.icMmu = v₂.icMmu := by rw [v₁.hW2.1, v₂.hW2.1, hItlb, hPub.fetchEq]
  have hIcRes : v₁.icRes = v₂.icRes := by
    rw [v₁.hW2.2.1, v₂.hW2.2.1, hPub.icacheEq, hPub.fetchEq, hIcMmu, hEffSramIb, hEffSramIt]
  have hIbCls : v₁.ibusCls = v₂.ibusCls := by
    rw [v₁.hW2.2.2.2.1, v₂.hW2.2.2.2.1, hPub.fetchEq, hIcRes]
  have hStitch : v₁.stitch = v₂.stitch := by
    rw [v₁.hW2.2.2.2.2.1, v₂.hW2.2.2.2.2.1, hPub.decompEq, hPub.fetchEq, hIbCls, hIcRes, hEffDbg]
  have hDec : v₁.dec = v₂.dec := by rw [v₁.hW2.2.2.2.2.2.1, v₂.hW2.2.2.2.2.2.1, hStitch]
  have hIcFl : v₁.icFlush = v₂.icFlush := by
    rw [v₁.hW2.2.2.2.2.2.2.1, v₂.hW2.2.2.2.2.2.2.1, hStitch]
  have hWbFire : v₁.wbOut.2.2.2.2.1 = v₂.wbOut.2.2.2.2.1 := by
    rw [v₁.hW2.2.2.2.2.2.2.2, v₂.hW2.2.2.2.2.2.2.2, hWbV, hWbInstQ, hWbCtrlQ,
        hDcWbExcl, hDcRedo, hPtwShQ, hDcWbHalt]
    exact (wbStageComb_ctrl_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun h1 => by
        have hV : v₁.dcWbValid = 1#1 := by rw [hDcWbEq, hWbV, hWbCtrlQ]; exact h1
        have hP := hDcWbP hV
        exact ⟨hP.2.2.2.1, hP.2.1, hP.2.2.1⟩)).2.2.2
  have hMemRfEq : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.ctrl.wb.memEn = 1#1 →
      v₁.memRfComb = v₂.memRfComb := fun hV hM => by
    obtain ⟨hC0, hD0, hS0⟩ := hMemBare hV hM
    dsimp only [StageRegs.PipeStagesStateRec.ofQ] at hC0 hD0 hS0
    rw [v₁.hDp2.2.2.2.2.2, v₂.hDp2.2.2.2.2.2, ← hMemVR, ← hMemCtrlR, hS0, hD0, hC0,
        memResultMuxFn_memEn_eq, memResultMuxFn_memEn_eq]
    exact hMemRf hV hM
  -- Wave 3
  have hWbCom : v₁.wbCommit = v₂.wbCommit := by
    rw [v₁.hW3.1, v₂.hW3.1, hWbVR, hWbCtrlR, hPtwShQ, hDcRedo, hDcWbHalt]
    exact wbCommitEval_pubEq_ns _ _ _ _ _ _ _ _ _ _ _ _ _ (fun h1 => by
      have hV : v₁.dcWbValid = 1#1 := by rw [hDcWbEq, hWbV, hWbCtrlQ]; exact h1
      have hP := hDcWbP hV
      exact ⟨hP.2.2.2.1, hP.2.1, hP.2.2.1⟩)
  have hRs1Hz : v₁.rs1Res.1 = v₂.rs1Res.1 := by
    rw [v₁.hW3.2.1, v₂.hW3.2.1, hDec, hStitch, hExVR, hExCtrlR, hExInstR,
        hMemVR, hMemCtrlR, hMemInstR, hWbVR, hWbCtrlR, hWbInstR]
    exact resolveOperand_hazard_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hRs2Hz : v₁.rs2Res.1 = v₂.rs2Res.1 := by
    rw [v₁.hW3.2.2.1, v₂.hW3.2.2.1, hDec, hStitch, hExVR, hExCtrlR, hExInstR,
        hMemVR, hMemCtrlR, hMemInstR, hWbVR, hWbCtrlR, hWbInstR]
    exact resolveOperand_hazard_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hMmuPs : (cpuMmu s₁.1).2.2.1.1 = (cpuMmu s₂.1).2.2.1.1 := hPub.mmuEq.2.2.1
  have hMmuPo : (cpuMmu s₁.1).2.2.1.2.1 = (cpuMmu s₂.1).2.2.1.2.1 := hPub.mmuEq.2.2.2.1
  have hDivDone : (cpuMulDiv s₁.1).1.2.2.2.2.1 = (cpuMulDiv s₂.1).1.2.2.2.2.1 := hPub.mulDivEq.1
  have hMemBrDo : ((cpuStages s₁.1).2.1.1 &&& (cpuStages s₁.1).2.1.2.2.2.2.2.1) =
                  ((cpuStages s₂.1).2.1.1 &&& (cpuStages s₂.1).2.1.2.2.2.2.2.1) := by
    rcases bv1_cases (cpuStages s₁.1).2.1.1 with h0 | h1
    · have h0' : (cpuStages s₂.1).2.1.1 = 0#1 := hMemV.symm.trans h0
      rw [h0, h0']; simp
    · have h1' : (cpuStages s₂.1).2.1.1 = 1#1 := hMemV.symm.trans h1
      rw [h1, h1', (hMemBr h1).1]
  have hArbIn : v₁.arbIn = v₂.arbIn := by
    rw [v₁.hArbDet, v₂.hArbDet, hEffRst, hStitch, hMmuPs, hMmuPo, hDec, hEffDbg, hPtwV,
        hRs1Hz, hRs2Hz, hExV, hExCtrlQ, hPub.csrTrapEq, hCsrE, hExInst, hWbCom, hMemBrDo, hMemV,
        hMemCtrlQ, hDcExHalt, hDcExRef, hDcFlRdy, hWbV, hIbCls, hDivDone]
  have hArbOut : v₁.arbOut = v₂.arbOut := by rw [v₁.hW3.2.2.2.1, v₂.hW3.2.2.2.1, hArbIn]
  have hJmpOut : v₁.jumpOut = v₂.jumpOut := by
    rw [v₁.hW3.2.2.2.2.1, v₂.hW3.2.2.2.2.1]
    refine jumpArb_pubEq_ns v₁.jumpIn v₂.jumpIn ?_ ?_ ?_ ?_ ?_ ?_
    · rw [v₁.hJmpDet.1, v₂.hJmpDet.1, hWbCom, hWbPc]
    · rcases h1 : v₁.jumpIn.2.1 with ⟨a1, b1, ⟨⟩⟩
      rcases h2 : v₂.jumpIn.2.1 with ⟨a2, b2, ⟨⟩⟩
      have hA1 := v₁.hJmpDet.2.1; have hA2 := v₂.hJmpDet.2.1
      have hB1 := v₁.hJmpDet.2.2.1; have hB2 := v₂.hJmpDet.2.2.1
      rw [h1] at hA1 hB1; rw [h2] at hA2 hB2; dsimp only at hA1 hA2 hB1 hB2
      rw [hA1, hA2, hB1, hB2, hCsrE, hPub.csrTrapEq]
    · rw [v₁.hJmpDet.2.2.2.1, v₂.hJmpDet.2.2.2.1]; exact hMemBrDo
    · intro hBrV
      rw [v₁.hJmpDet.2.2.2.1] at hBrV
      obtain ⟨hMv1, hBd1⟩ := (bv1_and_eq_one_iff _ _).mp hBrV
      rw [v₁.hJmpDet.2.2.2.1, v₂.hJmpDet.2.2.2.1]
      dsimp only; rw [(hMemBr hMv1).2 hBd1]
    · rw [v₁.hJmpDet.2.2.2.2.1, v₂.hJmpDet.2.2.2.2.1, hExV, hExCtrlQ, hPub.csrTrapEq,
          hCsrE, hExInst, hPub.decompEq]
    · rw [v₁.hJmpDet.2.2.2.2.2, v₂.hJmpDet.2.2.2.2.2, hStitch, hDec, hPub.decompEq]
  have hPcSel : v₁.pcSel = v₂.pcSel := by
    rw [v₁.hW3.2.2.2.2.2, v₂.hW3.2.2.2.2.2, hPub.fetchEq, hPub.decompEq, hIbCls, hJmpOut]
  -- Speculative-shadow link: `arbOut.ex.isMoving = 1#1 → ¬(mem.valid = 1#1 ∧ mem.branchDo = 1#1)`
  have hExMovNS : v₁.arbOut.2.1.2.2.2.2.1 = 1#1 →
      ¬((StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.valid = 1#1 ∧
        (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).mem.branchDo = 1#1) := by
    intro hMov ⟨hMv1, hMb1⟩
    have hFl1 : v₁.arbIn.2.2.2.1.2.2.2.2.1 = 1#1 := by
      rw [v₁.hArbDet]; exact (bv1_and_eq_one_iff _ _).mpr ⟨hMv1, hMb1⟩
    have hZ := (fourStageArb_memFlushNext_zero_exMove v₁.arbIn hFl1).1
    rw [← v₁.hW3.2.2.2.1] at hZ
    exact absurd (hZ.symm.trans hMov) (by decide)
  have hExAluEqNS : v₁.stgArb.2.2.2.1 = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.ctrl.mem.wb.memEn = 1#1 →
      v₁.exAluOut = v₂.exAluOut := fun hM hV hMe => by
    have hMov : v₁.arbOut.2.1.2.2.2.2.1 = 1#1 := by rw [v₁.hW4Pipe.2.1] at hM; exact hM
    have hAdd : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).ctrl.aluCtrl =
        AluCtrl.addSub.toQ := (hExBare hV).2.2 hMe
    have hSrc : v₁.srcOut.2.2.1 = v₂.srcOut.2.2.1 := by
      rw [v₁.hDp2.1, v₂.hDp2.1]; exact (hExLeakNS (hExMovNS hMov)).1 hV hMe
    rw [v₁.hDp2.2.1, v₂.hDp2.2.1, ← hExCtrlR, hAdd, intAluFn_addSub_eq, intAluFn_addSub_eq]
    exact hSrc
  have hExBrEqNS : v₁.stgArb.2.2.2.1 = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).ex.valid = 1#1 →
      v₁.exBrOut.1 = v₂.exBrOut.1 ∧ (v₁.exBrOut.1 = 1#1 → v₁.exBrOut.2.1 = v₂.exBrOut.2.1) := by
    intro hM hV
    have hMov : v₁.arbOut.2.1.2.2.2.2.1 = 1#1 := by rw [v₁.hW4Pipe.2.1] at hM; exact hM
    by_cases hInc : (StageRegs.ExStageRec.ofQ (cpuStages s₁.1).1).ctrl.branchCtrl =
        BranchCtrl.inc.toQ
    · rw [v₁.hDp2.2.2.1, v₂.hDp2.2.2.1, ← hExCtrlR, ← hExRvcR, ← hExPcR, ← hExInstR, hInc]
      rw [branchUnitFn_inc_indep _ _ _ _ _ _ v₁.srcOut v₂.srcOut]
      exact ⟨rfl, fun _ => rfl⟩
    · rw [v₁.hDp2.2.2.1, v₂.hDp2.2.2.1, v₁.hDp2.1, v₂.hDp2.1]
      exact (hExLeakNS (hExMovNS hMov)).2 hV hInc
  -- Wave 4: Frontend
  have hFetchN : cpuFetch s₁'.1 = cpuFetch s₂'.1 := by
    rw [hCpu₁, hCpu₂, v₁.hW4Front.1, v₂.hW4Front.1, v₁.hW4Front.2.2.2.2.2.1,
        v₂.hW4Front.2.2.2.2.2.1, hPub.fetchEq, hEffRst, hEffRv, hIcRes, hIcFl, hPub.decompEq,
        hArbOut, hStitch, hIbCls, hMmuPs, hMmuPo, hWbCom, hPub.csrTrapEq, hCsrE,
        hArbIn, hEffDbg, hJmpOut]
  have hDecompN : cpuDecomp s₁'.1 = cpuDecomp s₂'.1 := by
    rw [hCpu₁, hCpu₂, v₁.hW4Front.2.1, v₂.hW4Front.2.1, hPub.decompEq, hEffRst, hEffRv,
        v₁.hW4Front.2.2.2.2.2.2.1, v₂.hW4Front.2.2.2.2.2.2.1, hIcRes, hArbOut, hArbIn,
        hJmpOut, hIbCls, hStitch]
  have hIcNextIn : v₁.icNextIn = v₂.icNextIn := by
    rw [v₁.hW4Front.2.2.2.2.2.2.2, v₂.hW4Front.2.2.2.2.2.2.2, hEffRst, hPub.icacheEq,
        hIcRes, hIcMmu, hIcFl, hPcSel, hPub.fetchEq, hArbOut, hArbIn, hStitch, hIbCls,
        hMmuPs, hMmuPo, hEffIbRsp]
  have hICacheN : cpuICache s₁'.1 = cpuICache s₂'.1 := by
    rw [hCpu₁, hCpu₂, v₁.hW4Front.2.2.1, v₂.hW4Front.2.2.1, hIcNextIn]
  have hIcBankCmd : qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.icacheBanks) =
                    qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.icacheBanks) := by
    rw [v₁.hW4Front.2.2.2.1, v₂.hW4Front.2.2.2.1, hIcNextIn]
  have hIcTagCmd : qget((cpuAclkStepFn s₁.1 eff₁).2 .sramCmd.icacheTags) =
                   qget((cpuAclkStepFn s₂.1 eff₂).2 .sramCmd.icacheTags) := by
    rw [v₁.hW4Front.2.2.2.2.1, v₂.hW4Front.2.2.2.2.1, hIcNextIn]
  -- Wave 4: Pipeline
  have hForceDp₁ : v₁.forceDp = 0#1 ∧ v₁.ptwShare = 0#1 := v₁.hW4Pipe.2.2.2.1 hMmuIdle₁.1
  have hForceDp₂ : v₂.forceDp = 0#1 ∧ v₂.ptwShare = 0#1 := v₂.hW4Pipe.2.2.2.1 hMmuIdle₂.1
  have hMmuClr₁ : v₁.mmuClr = 0#1 := v₁.hW4Pipe.2.2.2.2.1 hPtwShW0
  have hMmuClr₂ : v₂.mmuClr = 0#1 := v₂.hW4Pipe.2.2.2.2.1 hPtwShW0₂
  have hStgArb : v₁.stgArb = v₂.stgArb := by
    rw [v₁.hW4Pipe.2.1, v₂.hW4Pipe.2.1, hStitch, hArbOut, hWbCom, hPub.csrTrapEq]
  have hStagesN : StageRegsPubEq (cpuStages s₁'.1) (cpuStages s₂'.1) := by
    rw [hCpu₁, hCpu₂, v₁.hW4Pipe.1, v₂.hW4Pipe.1, hEffRst, hStgArb,
        v₁.hW4Pipe.2.2.1, v₂.hW4Pipe.2.2.1, hPub.decompEq, hStitch, hDec, hEffDbg,
        hForceDp₁.1, hForceDp₂.1, hPtwAddr, hDcExRef, hMmuClr₁, hMmuClr₂]
    exact stageRegsNext_pubEq_ns hPub.stagesEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [← hStgArb]; exact hExBrEqNS) (by rw [← hStgArb]; exact hExAluEqNS) hMemRfEq
  have hRegFileN : RegFilePubEq (cpuRegFile s₁'.1) (cpuRegFile s₂'.1) := by
    rw [hCpu₁, hCpu₂, v₁.hW4Pipe.2.2.2.2.2.1, v₂.hW4Pipe.2.2.2.2.2.1,
        hEffRst, hWbInstQ, hWbFire]
    exact regFileNext_pubEq hPub.regFileEq _ _ _ _ _
  have hMulDivN : MulDivPubEq (cpuMulDiv s₁'.1) (cpuMulDiv s₂'.1) := by
    rw [hCpu₁, hCpu₂, v₁.hW4Pipe.2.2.2.2.2.2, v₂.hW4Pipe.2.2.2.2.2.2,
        hEffRst, hArbOut, hMemV, hMemCtrlQ, hMemInstQ, hExCtrlQ, hExInst, hWbInstQ]
    exact mulDiv_pubEq hPub.mulDivEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  -- Wave 4: `CsrTrap` & `Mmu` + `ptw.rsp.valid' = 0#1`
  have hCsrNextN : cpuCsrTrap s₁'.1 = cpuCsrTrap s₂'.1 := by
    rw [hCpu₁, hCpu₂, v₁.hW4PrivMem.1, v₂.hW4PrivMem.1,
        v₁.hW4PrivMem.2.1, v₂.hW4PrivMem.2.1, hEffRst, hPub.csrTrapEq, hCsrE,
        hArbOut, hMemBrDo, hArbIn, hEffIrq, hStitch, hDec, hIcRes,
        hPub.fetchEq, hExV, hExCtrlQ, hExInst, hWbV, hWbCtrlQ, hWbPc, hEffDbg]
    exact csrTrapNext_pubEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun hV => by rw [← hExCtrlQ]; exact (hExBare (hExV.trans hV)).1)
      (fun hWbDcExc => by
        have hWb1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).wb.valid = 1#1 ∧
            (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₁.1)).wb.ctrl.memEn = 1#1 := by
          rw [← hCsrE, v₁.hW1.2.2.2.2.1] at hWbDcExc
          dsimp only [QCombModule.eval, CsrTrap.csrTrapEarlyMod, CsrTrap.csrTrapEarlyFn,
            QFns.interp, CsrTrap.csrTrapEarlyBody, CsrTrap.CsrTrapEarlyIn,
            CsrTrap.CsrTrapEarlyInRec.qtype, CsrTrap.CsrTrapEarlyOut,
            CsrTrap.CsrTrapEarlyOutRec.qtype, CsrTrap.CsrTrapState,
            CsrTrap.CsrTrapStateRec.qtype, QEExpr.interp, QExpr.interp, QUnop.interp,
            QBinop.interp, QPath.get, QType.structGetAt] at hWbDcExc
          have hA := (bv1_and_eq_one_iff _ _).mp hWbDcExc
          exact ⟨hA.1, ((bv1_and_eq_one_iff _ _).mp hA.2).1⟩
        have hV : v₁.dcWbValid = 1#1 := by
          rw [hDcWbEq]; exact (bv1_and_eq_one_iff _ _).mpr hWb1
        have hP := hDcWbP hV
        exact ⟨hWbRf hWb1.1 hWb1.2, hP.2.1, hP.2.2.1⟩)
  obtain ⟨hMmuN, hPtwRsp0'⟩ := coreBusStep_mmuNext_ns v₁ v₂ hCpu₁ hCpu₂ hEffRst hPub.mmuEq
    hBare₁.ptwIdle hPtwRsp0 hPub.fetchEq hPub.csrTrapEq hCsrE hArbOut hExV hExInst hExCtrlQ
    hMemV hMemCtrlQ hWbV hDcExRef hPtwShW0 hPtwShW0₂ hMmuIdle₁ hMmuIdle₂
  -- Wave 4: `DataCache` + `dcacheTags`
  obtain ⟨hDCacheN, hDcTagsMemN, hDcTagsRdN⟩ := coreBusStep_dcacheAndSrams_ns v₁ v₂ hCpu₁ hCpu₂
    hRams₁ hRams₂ hRdw hEffRst₁ hEffRst₂ rfl rfl hPub.dcacheEq hPub.dcacheTagsMemEq
    hPub.dcacheTagsRdEq hBare₁.dcFlushDone hExV hExInst hExCtrlQ hMemV hMemCtrlQ hMemRf
    hPtwShQ hPtwShM0 hAxiRdy hAxiRspV hAxiRspE hDcWbV hDcWbEq hDcSlv hDcMcv hDcCrd
    (fun hV => let hP := hDcWbP hV; ⟨hP.2.2.2.2.2.2.2.2.2.2.1,
      hP.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    hDtlb hWbCom hArbOut hForceDp₁ hForceDp₂ (fun hV => (hExBare hV).2.1)
    (fun hM hV hMe => by rw [v₁.hDp2.1, v₂.hDp2.1]; exact (hExLeakNS (hExMovNS hM)).1 hV hMe)
  -- Wave 4: `DbusAxi`
  have hDbusAxiN : DbusAxiPubEq (cpuDbusAxi s₁'.1) (cpuDbusAxi s₂'.1) := by
    rw [hCpu₁, hCpu₂, v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        v₁.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        v₂.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        hEffRst, hDcMemV, hEffAxi1.1, hEffAxi2.1, hEffAxi1.2.1, hEffAxi2.2.1,
        hEffAxi1.2.2.1, hEffAxi2.2.2.1, hEffAxi1.2.2.2.1, hEffAxi2.2.2.2.1, hEffBV, hEffRV]
    exact dbusAxiNext_pubEq hPub.dbusAxiEq _ _ _ _ _ _ _
      (fun hV => by
        rw [← hDcMemV, v₁.hW1.2.2.2.1] at hV
        have hW1 := (dcacheWbComb_valid_of_cmd_ns _ _ _ _ _ _ _).1 hV
        have hP := hDcWbP hW1
        exact ⟨hP.2.2.2.2.1, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1,
               hP.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.1⟩) _ _
  -- Wave 4: `icacheBanks`, `icacheTags`, `BusEnv`
  obtain ⟨hIcBanksN, hIcTagsN, hBusEnvN⟩ := coreBusStep_icacheRamsAndBusEnv_ns v₁ v₂
    hPub.icacheBanksEq hPub.icacheTagsEq hPub.busEnvEq hRams₁ hRams₂ hRdw hEnv₁ hEnv₂
    hIcRes hIcBankCmd hIcTagCmd hAwV hAwP hWV hBr hArV hArP hRr
  have hObsEq : coreTimingObsOfCoreOut s₁.1 (cpuAclkStepFn s₁.1 eff₁).2 =
                coreTimingObsOfCoreOut s₂.1 (cpuAclkStepFn s₂.1 eff₂).2 :=
    coreTimingObs_eq_of_ctView_ns v₁ v₂ hIcRes hAwV
      (fun h => let p := hAwP h; ⟨p.1, p.2.1, p.2.2.1⟩)
      hWV hWP hBr hArV (fun h => let p := hArP h; ⟨p.1, p.2.1, p.2.2.1⟩)
      hRr hWbCom hWbPc
  exact ⟨⟨hFetchN, hDecompN, hStagesN, hRegFileN, hMulDivN, hCsrNextN, hMmuN,
          hICacheN, hDCacheN, hDbusAxiN, hIcBanksN, hIcTagsN, hDcTagsMemN, hDcTagsRdN, hBusEnvN⟩,
         hPtwRsp0', hObsEq⟩

/-! ## 2. Static Bare-M-Mode Control Lemmas & 100% Kraken-Free Core Public Init Bundles -/

/-- Every bare-M-mode RV32IM memory instruction (`memEn = 1#1`) decodes with
`aluCtrl = addSub`, `isDiv = 0#1`, `shiftCtrl = disable`, and `branchCtrl = inc`. -/
theorem rv32Decode_bare_mem_ctrl_ok (inst : BitVec 32) (hBare : IsBareMModeRv32imInst inst) :
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    c.memEn = 1#1 →
      c.aluCtrl = AluCtrl.addSub ∧ c.isDiv = 0#1 ∧
      c.shiftCtrl = ShiftCtrl.disable ∧ c.branchCtrl = BranchCtrl.inc := by
  have hLeg : DecodeSpecs.rv32LegalEval inst = 1#1 := by
    have hL := hBare.2.1
    unfold Decode.Rv32DecodedRec.ofQ DecodeSpecs.rv32DecodeEval Decode.rv32DecodeBody at hL
    dsimp only [QEExpr.interp, QExpr.interp] at hL
    change (if (DecodeSpecs.rv32LegalEval inst != 0#1) = true then
      DecodeSpecs.ctrlOfEval inst (DecodeSpecs.rv32ClassifyEval inst) else
      (Decode.illegalFill (var := QType.interp) (fn := QType.interpFn) (.var inst)).interp).1 =
      1#1 at hL
    rcases bv1_cases (DecodeSpecs.rv32LegalEval inst) with h0 | h1
    · rw [h0] at hL
      simp only [show ((0#1 : BitVec 1) != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        at hL
      have hIll0 : (Decode.illegalFill (var := QType.interp) (fn := QType.interpFn)
          (.var inst)).interp.1 = 0#1 := rfl
      rw [hIll0] at hL; cases hL
    · exact h1
  dsimp only
  intro hMem
  have hEq := DecodeSpecs.rv32Decode_legal_eq_ctrlOf_full inst hLeg
  rw [hEq] at hMem ⊢
  unfold Decode.Rv32DecodedRec.ofQ Decode.DecodedCtrlRec.ofQ DecodeSpecs.ctrlOfEval Decode.ctrlOf
    DecodeSpecs.rv32ClassifyEval Decode.rv32Classify at hMem ⊢
  dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Decode.Rv32ClassRec.qtype, Decode.Rv32Decoded, Decode.Rv32DecodedRec.qtype,
    Decode.DecodedCtrl, Decode.DecodedCtrlRec.qtype, QExpr.btrue, QExpr.bfalse] at hMem ⊢
  simp only [bv1_extract_eq_ofBool, bv1_isZero_ofBool, bv1_ofBool_or, bv1_ofBool_and,
    bv1_ofBool_ne_zero, bv1_if_ofBool_eq] at hMem ⊢
  rw [bv1_ofBool_eq_one_iff] at hMem
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hMem
  have hOp : inst.extractLsb' 0 7 = Decode.opLoad ∨ inst.extractLsb' 0 7 = Decode.opStore ∨
             inst.extractLsb' 0 7 = Decode.opAmo := by
    rcases hMem with hLd | hSt | (hLr | hSc) | hAmo
    · exact Or.inl hLd.1
    · exact Or.inr (Or.inl hSt.1)
    · exact Or.inr (Or.inr hLr.1.1)
    · exact Or.inr (Or.inr hSc.1.1)
    · exact Or.inr (Or.inr hAmo.1.1)
  rcases hOp with hOp | hOp | hOp <;>
    (rw [hOp]; simp [Decode.opLoad, Decode.opStore, Decode.opAmo,
      Decode.opJal, Decode.opJalr, Decode.opBranch, Decode.opImm, Decode.opReg, Decode.opSystem];
     exact ⟨rfl, rfl, rfl⟩)

/-- **100% Kraken-Free Post-`ra` Non-Speculative Fetch Safety (`PostRaFetchSafe`):**
Ensures that no non-speculative `ex` instruction outside `img` before `absPc = ra` can perform a
memory access or branch/jump: satisfied automatically by EITHER (a) NOP padding at `ra` and
`ra + 4` (covering fallthrough programs in `img ++ nopPad16`), OR (b) every instruction in `img`
reaching `ra` via `JALR` (`RET`) or a non-predicted branch (`btfnPredNextPc ≠ ra`). -/
def PostRaFetchSafe (img : ByteArray) (baseAddr ra : BitVec 32) (codeMem : PhysMem) : Prop :=
  (codeMem.readWord32 ra = 0x00000013#32 ∧ codeMem.readWord32 (ra + 4#32) = 0x00000013#32) ∨
  (∀ pc, AddrInRange baseAddr img.size pc → pc.extractLsb' 0 2 = 0#2 →
    let inst := codeMem.readWord32 pc
    let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
    c.branchCtrl = BranchCtrl.jalr ∨ btfnPredNextPc pc inst ≠ ra)

/-- **100% Kraken-Free Public Core Initial-State Bundle (`Bao1xCtCorePubInit`):**
Packages public microarchitectural agreement (`CorePubStateEq`) and `ptw.rsp.valid = 0#1` across
two clean core entry states while allowing ARBITRARILY DIFFERENT secret registers, `dcacheData`,
and `extMem` data bytes. -/
structure Bao1xCtCorePubInit (s₁ s₂ : CoreBridge.CoreWithRams)
    (env₁ env₂ : Bao1xBusEnvState) : Prop where
  pubEq     : CorePubStateEq s₁ env₁ s₂ env₂
  ptwRsp0   : qget((cpuMmu s₁.1) .ptw.rsp.valid) = 0#1

/-- **100% Kraken-Free Public Core Input-Schedule Agreement (`Bao1xCtCorePubInputsEq`):**
Packages matching public core inputs (`rst = 0#1`, `resetVec`, `extIrq`, `dbgMoore`) and
deterministic RDW resolution on the 12 public cache SRAMs across cycles `k < t`. -/
structure Bao1xCtCorePubInputsEq
    (s₁ s₂ : Nat → CoreBridge.CoreWithRams)
    (env₁ env₂ : Nat → Bao1xBusEnvState)
    (inps₁ inps₂ : Nat → Core.CpuAclkIn.interp) (t : Nat) : Prop where
  rvEq  : ∀ k < t, (inps₁ k).2.1 = (inps₂ k).2.1
  irqEq : ∀ k < t, (inps₁ k).2.2.1 = (inps₂ k).2.2.1
  dbgEq : ∀ k < t, (inps₁ k).2.2.2.2.2.2.1 = (inps₂ k).2.2.2.2.2.2.1
  rdwEq : ∀ k < t,
    let out₁ := (cpuAclkStepFn (s₁ k).1 (feedRamsToCpuAclk (s₁ k).2
      (feedCoreBusEnv (env₁ k) (inps₁ k)))).2
    PublicSramRdwAgree (s₁ (k + 1)).2 (s₂ (k + 1)).2 (CoreBridge.projCmdsFromCoreOut out₁)

/-! ## 3. Strict Axiom Hygiene Audit (`<= std3`, ZERO `Kraken.*`) -/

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
