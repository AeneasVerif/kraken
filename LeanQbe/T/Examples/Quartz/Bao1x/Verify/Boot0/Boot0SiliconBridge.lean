/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Header
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x `boot0` ↔ Live `11,548`-FF Silicon Reset & 5-Channel M0 `p_axi_*` Pin Bridge
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0SiliconBridge`)

Strictly `<= std3`, zero-`sorry`, zero-`native_decide`, zero-`bv_decide`, zero-warning bridge
connecting Baochip-1x's live Quartz RTL and certified `11,548`-FF silicon netlist
(`Baochip1xSiliconCorrectness`, `SiliconDatasheetTheorems`, `CoreInvConcrete`) to `boot0`:

1. **`baochip1xSilicon_reset_to_boot0_entry`:**
   Directly on `qCramAxiSoc` / `qBaochip1xSiliconWrap` AND lifted via
   `Baochip1xSiliconCorrectness` to any certified `11,548`-FF silicon netlist:
   - `externalResetVector = 0x180#10 ++ 0#8 ++ 0#14 = BOOT0_START` (`0x6000_0000`),
   - Power-on reset (`rst = 1#1`, `aclkPos = 1#1`, `trimmingReset = 0#8`) from ANY arbitrary
     `11,548`-FF state lands at `pcReg = decodePc = absPc = mtvec = BOOT0_START` in M-mode with
     `satp = 0#32`, `CoreResetState`, `coreInvConcrete`, `BothAdaptersHwInv`, `CsrBridgeHwInv`,
     and `fdreCosim = 0#1`.
2. **Complete 5-Channel M0 `p_axi_*` Pin Projections & Handshake Predicates:**
   - Projects all 5 connected AXI4-Lite master output channels (`siliconOutPAxiAw`,
     `siliconOutPAxiW`, `siliconOutPAxiBready`, `siliconOutPAxiAr`, `siliconOutPAxiRready`)
     directly from `BitVec 2319` (`SiliconOut`) with `*_projSiliconOut` round-trip theorems.
   - Defines pure `<= std3` pin-level handshake predicates (`pAxiAwHandshakeAt`,
     `pAxiWHandshakeAt`, `pAxiBHandshakeAt`, `pAxiArHandshakeAt`, `pAxiRHandshakeAt`,
     `pAxiWriteHandshakeAt`, `pAxiReadHandshakeAt`) directly over physical
     `(inps : Nat → Baochip1xSiliconWrapIn.interp)` and `(outs : Nat → BitVec 2319)`.
   - Proves exact Moore output projections (`qBaochip1xSiliconWrap_pAxi_all_pins`,
     `qBaochip1xSiliconWrap_pAxi_write_pins`, `qBaochip1xSiliconWrap_pAxi_read_pins`) to
     `adapter0.{wr,rd}`.
3. **`baochip1xSilicon_boot0_inNetlist_and_m0_pins` & `baochip1xSilicon_pAxi_handshakes_adapter0`:**
   Packages all `boot0`-relevant `11,548`-FF silicon guarantees (`CoreUser` sticky lock &
   Hamming-distance-≥2 `coreuserVex` separation, `IrqArray13` W1C & IRQ output, `CramsocTimer`
   countdown/reload/snapshot, `adapter0`/`adapter1` & `CsrBridge` invariants) plus full 5-channel
   M0 `p_axi_*` pin projection and handshake equivalence on any certified silicon netlist.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqArray
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.TicktimerSusres
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocLiveDatasheetSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocUnitsSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.AxiFabricSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreUnitsSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.SocBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems

/-! ## 1. Power-On Reset to `BOOT0_START` on Live Quartz & `11,548`-FF Silicon -/

/-- Exact Baochip-1x hardware reset-vector bit concatenation
(`0x180#10 ++ 0#8 ++ 0#14 = BOOT0_START`), matching `SocUnitsSpecs.resetStatus_captures_on_rst`
at `trim = 0#8`. -/
public theorem bao1x_externalResetVector_trim0 :
    ((0x180#10 ++ 0#8) ++ 0#14 : BitVec 32) = BOOT0_START ∧
    BitVec.ofNat 32 (((0x180 <<< 8) ||| (0#8).toNat) <<< 14) = BOOT0_START := by
  decide

private theorem resetVec_concat_assoc (trim : BitVec 8) :
    (BitVec.cast (by decide : 10 + (8 + 14) = 32)
      (0x180#10 ++ (trim ++ 0#14)) : BitVec 32) =
      ((0x180#10 ++ trim) ++ 0#14 : BitVec 32) := by
  revert trim; decide

set_option maxRecDepth 200000 in
/-- Single-step `qCramAxiSoc` output projection for `externalResetVector` and `vexReset`
(without unfolding child bodies). -/
public theorem qCramAxiSoc_step_reset_outputs
    (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp) :
    let _out := (qCramAxiSoc.stepFn st inp).2
    qget(_out.externalResetVector) = ((0x180#10 ++ qget(inp.trimmingReset)) ++ 0#14) ∧
    (qget(inp.rst) = 1#1 → qget(_out.vexReset) = 1#1) := by
  have hCsrRst : ∀ (cs : CsrSubsysState.interp) (ci : CsrSubsysIn.qtype.interp),
      qget(ci.rst) = 1#1 → qget((qCsrSubsys.stepFn cs ci).2 .vexReset) = 1#1 := by
    intro cs ci hR
    rcases ci with ⟨⟨tkAclk, tkAon, ⟨⟩⟩, rst, bus, irqBs, mbS, cuS, trim, dbgOut,
      ⟨wfi, ibR, dbR, dbW, pbR, pbW, ⟨⟩⟩, ⟨⟩⟩
    dsimp only [QPath.get, QType.structGetAt] at hR
    subst hR
    dsimp only [QSeqModule.stepFn, qCsrSubsys, mkSeq]
    repeat rw [FastWf.bindQFns_interp]
    generalize (csrBridgeFn QType.interp QType.interpFn).interp = bridgeFn
    generalize (irqClusterFn QType.interp QType.interpFn).interp = irqClustFn
    generalize (mailboxSubsysFn QType.interp QType.interpFn).interp = mboxFn
    generalize (ticktimerSusresStepFn QType.interp QType.interpFn).interp = ttSrFn
    generalize (qCramsocTimer.step QType.interp QType.interpFn).interp = timerFn
    generalize (qD11cTime.step QType.interp QType.interpFn).interp = d11Fn
    generalize (qCoreUser.step QType.interp QType.interpFn).interp = coreUserFn
    generalize (qIdleSleep.step QType.interp QType.interpFn).interp = idleSleepFn
    generalize (qResetStatus.step QType.interp QType.interpFn).interp = rstStatFn
    generalize (qDebugResetSync.step QType.interp QType.interpFn).interp = dbgRstFn
    generalize (qCsrWtest.step QType.interp QType.interpFn).interp = wtestFn
    dsimp only [QFns.interp]
    rw [QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp]
    generalize (orIrqReadBanks _ 20).interp = irqOr16
    rw [QEExpr.interp]
    generalize (QExpr.binop QBinop.or _ _).interp = datR
    dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt]
    exact bv1_one_or _
  have hSocWire :
      let out := (qCramAxiSoc.stepFn st inp).2
      qget(out.externalResetVector) =
        (BitVec.cast (by decide : 10 + (8 + 14) = 32)
          (0x180#10 ++ (qget(inp.trimmingReset) ++ 0#14)) : BitVec 32) ∧
      ∃ csrIn : CsrSubsysIn.qtype.interp,
        qget(csrIn.rst) = qget(inp.rst) ∧
        qget(out.vexReset) = qget((qCsrSubsys.stepFn st.2.2.2.2.2.2.1 csrIn).2 .vexReset) := by
    dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
    repeat rw [FastWf.bindQFns_interp]
    generalize (qAxiCrossbar.step QType.interp QType.interpFn).interp = cbFn
    generalize (crossbarAsyncRstFn QType.interp QType.interpFn).interp = cbAsyncFn
    generalize (qAxiAxilAdapter.step QType.interp QType.interpFn).interp = adFn
    generalize (qFdreCosim.step QType.interp QType.interpFn).interp = fdFn
    generalize (qRam1024x32Unmasked.step QType.interp QType.interpFn).interp = ramFn
    generalize (csrBridgeFn QType.interp QType.interpFn).interp = brFn
    generalize (qCsrSubsys.step QType.interp QType.interpFn).interp = csrFn
    dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    exact ⟨rfl, _, rfl, rfl⟩
  refine ⟨hSocWire.1.trans (resetVec_concat_assoc _), fun hR => ?_⟩
  obtain ⟨csrIn, hCiRst, hVexEq⟩ := hSocWire.2
  rw [hVexEq]
  exact hCsrRst st.2.2.2.2.2.2.1 csrIn (hCiRst.trans hR)

-- O(N) DAG-preserving `stepCpuAclk` reset PC & CSR projection
private theorem qeexpr_letE_elim_b {tx t : QType} {nm : String}
    {a : QExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t}
    {P : t.interp → Prop}
    (h : ∀ x : tx.interp, x = a.interp → P (body x).interp) :
    P (QEExpr.letE nm a body).interp :=
  h a.interp rfl

private theorem qeexpr_bind_elim_b {tx t : QType} {nm : String}
    {a : QEExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t}
    {P : t.interp → Prop}
    (h : ∀ x : tx.interp, x = a.interp → P (body x).interp) :
    P (QEExpr.bind nm a body).interp :=
  h a.interp rfl

private theorem qeexpr_bind_upd_elim_b {t t2 : QType} {nm : String} {p : QPath}
    {idx : QExpr QType.interp QType.interpFn p.indices}
    {s : QExpr QType.interp QType.interpFn (p.plug t)}
    {v : QExpr QType.interp QType.interpFn t}
    {body : (p.plug t).interp → QEExpr QType.interp QType.interpFn t2}
    {P : t2.interp → Prop}
    (h : ∀ x : t.interp, x = v.interp →
         ∀ u : (p.plug t).interp, u = p.upd s.interp idx.interp (fun _ => x) →
         P (body u).interp) :
    P (QEExpr.bind nm (QEExpr.upd p idx s v) body).interp :=
  h v.interp rfl (p.upd s.interp idx.interp (fun _ => v.interp)) rfl

private theorem qseq_bind_pairL_apply_b {In State Out : QType} (m : QSeqModule In State Out)
    {st : State.interp} {arg : QEExpr QType.interp QType.interpFn In}
    {P : State.interp → Prop} (h : P (m.stepFn st arg.interp).1) :
    P (QExpr.get (QPath.hole.pairL Out)
      (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
        QEExpr.ret (QExpr.call (m.step QType.interp QType.interpFn).interp
          (QExpr.binop QBinop.mkPair (QExpr.var st) (QExpr.var anf_elem))))).interp)
      QExpr.tt).interp := h

private def StepCpuAclkResetGoal (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) : Prop :=
  (∃ fIn : Fetch.FetchStepIn.interp,
    cpuFetch cpuN = (Fetch.qFetchStep.stepFn (cpuFetch st) (inp.1, inp.2.1, fIn, ())).1) ∧
  (∃ dIn : Fetch.DecompStepIn.interp,
    cpuDecomp cpuN = (Fetch.qDecompStep.stepFn (cpuDecomp st) (inp.1, inp.2.1, dIn, ())).1) ∧
  (∃ (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp),
    cpuStages cpuN =
      (StageRegs.qStageRegsStep.stepFn (cpuStages st) (inp.1, arb, dp, ())).1) ∧
  (∃ (csrEIn : CsrTrap.CsrTrapEarlyIn.interp) (rmw : CsrTrap.CsrRmwOut.interp)
     (ctrl : CsrTrap.CsrStageCtrlIn.interp) (extIrq : BitVec 32)
     (dec : CsrTrap.CsrDecodeNextIn.interp) (exe : CsrTrap.CsrExecuteNextIn.interp)
     (wb : CsrTrap.CsrWbNextIn.interp) (dbg : DebugCoreCtrl.interp),
    cpuCsrTrap cpuN = CsrTrap.csrTrapNextMod.eval
      (inp.1, cpuCsrTrap st, CsrTrap.csrTrapEarlyMod.eval csrEIn, rmw, ctrl, extIrq,
       dec, exe, wb, dbg, ()))

private def StepCpuAclkResetOutGoal (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (out : CpuAclkStepOut.interp) : Prop :=
  StepCpuAclkResetGoal st inp out.1

set_option maxRecDepth 200000 in
private theorem stepCpuAclk_decompose_reset
    (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :
    StepCpuAclkResetGoal st inp (CoreBridge.cpuAclkStepFn st inp).1 := by
  change StepCpuAclkResetOutGoal st inp (Core.combEval Core.stepCpuAclk (st, inp))
  dsimp only [Core.combEval, Core.stepCpuAclk]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  refine qeexpr_letE_elim_b fun st_ hSt => ?_
  refine qeexpr_letE_elim_b fun inp_ hInp => ?_
  refine qeexpr_letE_elim_b fun rst hRst => ?_
  refine qeexpr_letE_elim_b fun ft hFt => ?_
  refine qeexpr_letE_elim_b fun decSt hDecSt => ?_
  refine qeexpr_letE_elim_b fun stages hStages => ?_
  refine qeexpr_letE_elim_b fun _ _ => ?_
  refine qeexpr_letE_elim_b fun _ _ => ?_
  refine qeexpr_letE_elim_b fun _ _ => ?_
  refine qeexpr_letE_elim_b fun _ _ => ?_
  refine qeexpr_letE_elim_b fun _ _ => ?_
  refine qeexpr_letE_elim_b fun _ _ => ?_
  refine qeexpr_letE_elim_b fun _ _ => ?_
  refine qeexpr_letE_elim_b fun csr hCsr => ?_
  repeat first
    | (refine qeexpr_letE_elim_b fun _ _ => ?_)
    | (refine qeexpr_bind_elim_b fun _ _ => ?_)
  rename_i csrNext hCsrNext _ _ _ _ _ _ _ _ _ _ _ _ cpuNext hCpuNext _ _ _ _
    u7 hU7 u5 hU5 u3 hU3 u1 hU1
  have hStEq : st_ = st := hSt
  have hInpEq : inp_ = inp := hInp
  subst st_; subst inp_
  have hRstEq : rst = inp.1 := hRst
  have hFtEq : ft = cpuFetch st := hFt
  have hDecEq : decSt = cpuDecomp st := hDecSt
  have hStgEq : stages = cpuStages st := hStages
  have hCsrEq : csr = cpuCsrTrap st := hCsr
  dsimp only [StepCpuAclkResetOutGoal]
  change StepCpuAclkResetGoal st inp u1.1
  have hU1Eq : u1.1 = cpuNext := by
    rw [hU1]; change u3.1 = cpuNext
    rw [hU3]; change u5.1 = cpuNext
    rw [hU5]; change u7.1 = cpuNext
    rw [hU7]; rfl
  rw [hU1Eq, hCpuNext]
  refine qeexpr_bind_upd_elim_b fun vFt hVFt cf0 hCf0 => ?_
  refine qeexpr_bind_upd_elim_b fun vDec hVDec cf1 hCf1 => ?_
  refine qeexpr_bind_upd_elim_b fun vStg hVStg cf2 hCf2 => ?_
  refine qeexpr_bind_upd_elim_b fun _ _ cf3 hCf3 => ?_
  refine qeexpr_bind_upd_elim_b fun _ _ cf4 hCf4 => ?_
  refine qeexpr_bind_upd_elim_b fun _ _ cf5 hCf5 => ?_
  refine qeexpr_bind_upd_elim_b fun vCsr hVCsr cf6 hCf6 => ?_
  refine qeexpr_bind_upd_elim_b fun _ _ cf7 hCf7 => ?_
  refine qeexpr_bind_upd_elim_b fun _ _ cf8 hCf8 => ?_
  refine qeexpr_bind_upd_elim_b fun _ _ cf9 hCf9 => ?_
  subst hCf0; subst hCf1; subst hCf2; subst hCf3; subst hCf4
  subst hCf5; subst hCf6; subst hCf7; subst hCf8; subst hCf9
  dsimp only [StepCpuAclkResetGoal, cpuFetch, cpuDecomp, cpuStages, cpuCsrTrap,
    CpuAclkState, CpuAclkStateRec.qtype,
    QEExpr.interp, QExpr.interp, QPath.upd, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  dsimp only [cpuFetch, cpuDecomp, cpuStages, cpuCsrTrap] at hFtEq hDecEq hStgEq hCsrEq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hVFt, ← hFtEq, ← hRstEq]
    refine qseq_bind_pairL_apply_b Fetch.qFetchStep (P := fun y =>
      ∃ fIn, y = (Fetch.qFetchStep.stepFn ft (rst, inp.2.1, fIn, ())).1) ?_
    have hFn : ∀ x : Fetch.FetchModIn.interp, x.1 = rst → x.2.1 = inp.2.1 →
        ∃ fIn, (Fetch.qFetchStep.stepFn ft x).1 =
          (Fetch.qFetchStep.stepFn ft (rst, inp.2.1, fIn, ())).1 := by
      intro ⟨r, rv, fi, ⟨⟩⟩ h1 h2; dsimp only at h1 h2; subst h1; subst h2; exact ⟨fi, rfl⟩
    exact hFn _ rfl rfl
  · rw [hVDec, ← hDecEq, ← hRstEq]
    refine qseq_bind_pairL_apply_b Fetch.qDecompStep (P := fun y =>
      ∃ dIn, y = (Fetch.qDecompStep.stepFn decSt (rst, inp.2.1, dIn, ())).1) ?_
    have hFn : ∀ x : Fetch.DecompModIn.interp, x.1 = rst → x.2.1 = inp.2.1 →
        ∃ dIn, (Fetch.qDecompStep.stepFn decSt x).1 =
          (Fetch.qDecompStep.stepFn decSt (rst, inp.2.1, dIn, ())).1 := by
      intro ⟨r, rv, di, ⟨⟩⟩ h1 h2; dsimp only at h1 h2; subst h1; subst h2; exact ⟨di, rfl⟩
    exact hFn _ rfl rfl
  · rw [hVStg, ← hStgEq, ← hRstEq]
    refine qseq_bind_pairL_apply_b StageRegs.qStageRegsStep (P := fun y =>
      ∃ arb dp, y = (StageRegs.qStageRegsStep.stepFn stages (rst, arb, dp, ())).1) ?_
    have hFn : ∀ x : StageRegs.StageRegsStepIn.interp, x.1 = rst →
        ∃ arb dp, (StageRegs.qStageRegsStep.stepFn stages x).1 =
          (StageRegs.qStageRegsStep.stepFn stages (rst, arb, dp, ())).1 := by
      intro ⟨r, a, d, ⟨⟩⟩ h1; dsimp only at h1; subst h1; exact ⟨a, d, rfl⟩
    exact hFn _ rfl
  · rw [hVCsr]; change ∃ csrEIn rmw ctrl extIrq dec exe wb_ dbg, csrNext = _
    rw [hCsrNext, ← hCsrEq, ← hRstEq]
    have hFn : ∀ (x : CsrTrap.CsrTrapNextIn.interp)
        (csrEArg : QEExpr QType.interp QType.interpFn CsrTrap.CsrTrapEarlyIn),
        x.1 = rst → x.2.1 = csr →
        x.2.2.1 = (QEExpr.bind "anf_elem" csrEArg (fun anf_elem =>
          QEExpr.ret (QExpr.call
            (CsrTrap.csrTrapEarlyMod.body QType.interp QType.interpFn).interp
            (QExpr.var anf_elem)))).interp →
        ∃ csrEIn' rmw ctrl extIrq dec exe wb_ dbg,
          CsrTrap.csrTrapNextMod.eval x = CsrTrap.csrTrapNextMod.eval
            (rst, csr, CsrTrap.csrTrapEarlyMod.eval csrEIn', rmw, ctrl, extIrq,
             dec, exe, wb_, dbg, ()) := by
      intro ⟨r, s_, ea, rmw, ctrl, extIrq, dec, exe, wb_, dbg, ⟨⟩⟩ csrEArg h1 h2 h3
      dsimp only at h1 h2 h3; subst h1; subst h2; subst h3
      exact ⟨csrEArg.interp, rmw, ctrl, extIrq, dec, exe, wb_, dbg, rfl⟩
    exact hFn _ _ rfl rfl rfl

private theorem cpuAclkStepFn_reset_to_boot0
    (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (hRst : inp.1 = 1#1) (hVec : inp.2.1 = BOOT0_START) :
    let cpuN := (CoreBridge.cpuAclkStepFn st inp).1
    (Fetch.FetchStateRec.ofQ (cpuFetch cpuN)).pcReg = BOOT0_START ∧
    (Fetch.DecompStateRec.ofQ (cpuDecomp cpuN)).decodePc = BOOT0_START ∧
    CoreBridge.absPc cpuN = BOOT0_START ∧
    (CoreBridge.absCsrFile qget(cpuN.csrTrap.file)).privilege = .M ∧
    (CoreBridge.absCsrFile qget(cpuN.csrTrap.file)).satp = 0#32 ∧
    (CoreBridge.absCsrFile qget(cpuN.csrTrap.file)).mtvec = BOOT0_START ∧
    CoreResetState cpuN ∧
    (∀ rams : CacheRams16, coreInvConcrete.holds (cpuN, rams)) := by
  let dummyRams : CacheRams16 :=
    { icacheBanks := fun w =>
        { mem := fun _ => 0#64, rdReg := qvec4Get qget(inp.sramRd.icacheBanks) w }
    , icacheTags  := fun w =>
        { mem := fun _ => 0#22, rdReg := qvec4Get qget(inp.sramRd.icacheTags) w }
    , dcacheTags  := fun w =>
        { mem := fun _ => 0#22, rdReg := qvec4Get qget(inp.sramRd.dcache.tagWays) w }
    , dcacheData  := fun w =>
        { mem := fun _ => 0#32, rdReg := qvec4Get qget(inp.sramRd.dcache.dataWays) w } }
  have hFeedId : CoreBridge.feedRamsToCpuAclk dummyRams inp = inp := by
    dsimp only [dummyRams]
    rcases inp with ⟨r, rv, irq, ib, db, ⟨icB, icT, ⟨dcD, dcT, ⟨⟩⟩, ⟨⟩⟩, dbg, tdo, ⟨⟩⟩
    match icB, icT, dcD, dcT with
    | .cons _ (.cons _ (.cons _ (.cons _ .nil))),
      .cons _ (.cons _ (.cons _ (.cons _ .nil))),
      .cons _ (.cons _ (.cons _ (.cons _ .nil))),
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) =>
      dsimp only [CoreBridge.feedRamsToCpuAclk, CoreBridge.qvec4OfFn, CoreBridge.qvec4Get,
        QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
      rfl
  obtain ⟨s', hStep⟩ := CoreBridge.coreWithRamsStep_exists_next (st, dummyRams) inp
  have hCoreRst :=
    (CoreInvConcrete.coreWithRamsStep_reset_establishes (st, dummyRams) s' inp hStep hRst).1
  have hS'1 : s'.1 = (CoreBridge.cpuAclkStepFn st inp).1 := by
    rw [hStep.1, hFeedId]
  rw [hS'1] at hCoreRst
  obtain ⟨⟨fIn, hFt⟩, ⟨dIn, hDec⟩, ⟨arb, dp, hStg⟩,
    ⟨csrEIn, rmw, ctrl, extIrq, dec, exe, wb, dbg, hCsr⟩⟩ :=
    stepCpuAclk_decompose_reset st inp
  rw [hRst] at hFt hDec hStg hCsr
  rw [hVec] at hFt hDec
  clear hStep hS'1 hFeedId dummyRams hStg arb dp
  generalize (CoreBridge.cpuAclkStepFn st inp).1 = cpuN at hCoreRst hFt hDec hCsr ⊢
  have hPcReg : (Fetch.FetchStateRec.ofQ (cpuFetch cpuN)).pcReg = BOOT0_START := by
    rw [hFt]
    dsimp only [QSeqModule.stepFn, Fetch.qFetchStep, mkSeq, Fetch.fetchNext,
      Fetch.FetchStateRec.ofQ, Fetch.FetchState, Fetch.FetchStateRec.qtype,
      Fetch.FetchModIn, Fetch.FetchModInRec.qtype, QExpr.bfalse,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QType.interp]
    rfl
  have hDecPc : (Fetch.DecompStateRec.ofQ (cpuDecomp cpuN)).decodePc = BOOT0_START := by
    rw [hDec]
    dsimp only [QSeqModule.stepFn, Fetch.qDecompStep, mkSeq, Fetch.decompNext,
      Fetch.DecompStateRec.ofQ, Fetch.DecompState, Fetch.DecompStateRec.qtype,
      Fetch.DecompModIn, Fetch.DecompModInRec.qtype, QExpr.bfalse,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QType.interp]
    rfl
  have hC := csrTrap_reset_establishes (cpuCsrTrap st)
    (CsrTrap.csrTrapEarlyMod.eval csrEIn) rmw ctrl extIrq dec exe wb dbg
  have hExcVal : qget(cpuN.csrTrap.micro.excPipe.excValids) = 0#4 := by
    change (cpuCsrTrap cpuN).2.1.2.2.1.1 = 0#4
    rw [hCsr]; exact hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHadExc : qget(cpuN.csrTrap.micro.excPipe.hadException) = 0#1 := by
    change (cpuCsrTrap cpuN).2.1.2.2.1.2.2.2.1 = 0#1
    rw [hCsr]; exact hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAbsPc : CoreBridge.absPc cpuN = BOOT0_START := by
    unfold CoreBridge.absPc Rv32IsaSpec.absPcFromPipe CoreBridge.pipePcSnapshotOf
    have hExV : qget(cpuN.stages.ex.valid) = 0#1 := hCoreRst.2.2.1.1
    have hMemV : qget(cpuN.stages.mem.valid) = 0#1 := hCoreRst.2.2.1.2.1
    have hWbV : qget(cpuN.stages.wb.valid) = 0#1 := hCoreRst.2.2.1.2.2.1
    have hDPc : qget(cpuN.decomp.decodePc) = BOOT0_START := hDecPc
    simp [hWbV, hMemV, hExV, hHadExc, hExcVal, hDPc]
  have hPriv : (CoreBridge.absCsrFile qget(cpuN.csrTrap.file)).privilege = .M := by
    have hp : (cpuCsrTrap cpuN).1.1 = PrivMode.machine.toQ := by rw [hCsr]; exact hC.1
    change CoreBridge.absPriv (cpuCsrTrap cpuN).1.1 = .M
    rw [hp]; rfl
  have hSatp : (CoreBridge.absCsrFile qget(cpuN.csrTrap.file)).satp = 0#32 := by
    have hs : (cpuCsrTrap cpuN).1.2.2.1 = (0#1, 0#9, 0#22, ()) := by
      rw [hCsr]; exact hC.2.2.1
    change (CoreBridge.absCsrFile (cpuCsrTrap cpuN).1).satp = 0#32
    rcases hFile : (cpuCsrTrap cpuN).1 with
      ⟨p, ⟨mpp, spp, mieB, mpie, sieB, spie, mxr, sum, mprv, ⟨⟩⟩, satp, med,
       ⟨mtB, mtM, mepc, mcI, mcC, mtv, mscr, ⟨⟩⟩,
       ⟨stB, stM, sepc, scI, scC, stv, sscr, ⟨⟩⟩,
       ⟨ep, mm, sm, mid, mi3, mp3, si3, sp4, ⟨⟩⟩,
       ⟨mb, me, ⟨⟩⟩, mcyc, minst, ⟨⟩⟩
    rw [hFile] at hs; dsimp only at hs; subst hs
    dsimp only [CoreBridge.absCsrFile]; decide
  have hMtvec : (CoreBridge.absCsrFile qget(cpuN.csrTrap.file)).mtvec = BOOT0_START := by
    have hb : (cpuCsrTrap cpuN).1.2.2.2.2.1.1 = 0x18000000#30 := by
      rw [hCsr]; exact hC.2.2.2.2.1
    have hm : (cpuCsrTrap cpuN).1.2.2.2.2.1.2.1 = 0#2 := by
      rw [hCsr]; exact hC.2.2.2.2.2.1
    change (CoreBridge.absCsrFile (cpuCsrTrap cpuN).1).mtvec = BOOT0_START
    rcases hFile : (cpuCsrTrap cpuN).1 with
      ⟨p, ⟨mpp, spp, mieB, mpie, sieB, spie, mxr, sum, mprv, ⟨⟩⟩, ⟨sm0, sa0, sp0, ⟨⟩⟩, med,
       ⟨mtB, mtM, mepc, mcI, mcC, mtv, mscr, ⟨⟩⟩,
       ⟨stB, stM, sepc, scI, scC, stv, sscr, ⟨⟩⟩,
       ⟨ep, mm, sm, mid, mi3, mp3, si3, sp4, ⟨⟩⟩,
       ⟨mb, me, ⟨⟩⟩, mcyc, minst, ⟨⟩⟩
    rw [hFile] at hb hm; dsimp only at hb hm; subst hb; subst hm
    dsimp only [CoreBridge.absCsrFile]; decide
  exact ⟨hPcReg, hDecPc, hAbsPc, hPriv, hSatp, hMtvec, hCoreRst,
    fun rams => CoreInvConcrete.coreInvConcrete_of_resetState (cpuN, rams) hCoreRst⟩

/-- Single-step power-on reset on live `qBaochip1xSiliconWrap` (`11,548` FF):
from ANY arbitrary `11,548`-FF state `q`, asserting `rst = 1#1`, `aclkPos = 1#1`, and
`trimmingReset = 0#8` under `SiliconFunctionalPins` lands at `BOOT0_START` (`0x6000_0000`) with
full core + SoC reset invariants. -/
public theorem qBaochip1xSiliconWrap_reset_to_boot0
    (q : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp)
    (hPins : SiliconFunctionalPins wInp)
    (hAclk : qget(wInp.ticks.aclkPos) = 1#1)
    (hRst  : qget(wInp.func.rst) = 1#1)
    (hTrim : qget(wInp.func.trimmingReset) = 0#8) :
    let q' := (qBaochip1xSiliconWrap.stepFn q wInp).1
    let cpu' := qget(q'.vexCore.cpuAclk)
    (Fetch.FetchStateRec.ofQ (cpuFetch cpu')).pcReg = BOOT0_START ∧
    (Fetch.DecompStateRec.ofQ (cpuDecomp cpu')).decodePc = BOOT0_START ∧
    CoreBridge.absPc cpu' = BOOT0_START ∧
    (CoreBridge.absCsrFile qget(cpu'.csrTrap.file)).privilege = .M ∧
    (CoreBridge.absCsrFile qget(cpu'.csrTrap.file)).satp = 0#32 ∧
    (CoreBridge.absCsrFile qget(cpu'.csrTrap.file)).mtvec = BOOT0_START ∧
    CoreResetState cpu' ∧
    (∀ rams : CacheRams16, coreInvConcrete.holds (cpu', rams)) ∧
    BothAdaptersHwInv q' ∧
    CsrBridgeHwInv (csrBridgeOf q') ∧
    (fdreOf q').1 = 0#1 := by
  have hSoc := qBaochip1xSiliconWrap_step_soc q wInp hPins.1 hPins.2.2.2.2.1
  let sIn := socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func)
  have hSocRstOut := qCramAxiSoc_step_reset_outputs (socOf q) sIn
  have hSInRst : qget(sIn.rst) = 1#1 := hRst
  have hSInTrim : qget(sIn.trimmingReset) = 0#8 := hTrim
  have hSInAclk : qget(sIn.ticks.tickAclkPos) = 1#1 := hAclk
  have hExtVec :
      qget((qCramAxiSoc.stepFn (socOf q) sIn).2 .externalResetVector) = BOOT0_START := by
    rw [hSocRstOut.1, hSInTrim]; exact bao1x_externalResetVector_trim0.1
  have hVexRst : qget((qCramAxiSoc.stepFn (socOf q) sIn).2 .vexReset) = 1#1 :=
    hSocRstOut.2 hSInRst
  let vexIn := vexInOfBaochip1x q wInp
  have hVexEq := CoreBridge.qVexRiscvCore_stepFn_eq q.1 vexIn
  have hVexAclk : vexIn.1.2.2.1 = 1#1 := hAclk
  have hVexInRst : vexIn.2.1 = 1#1 := hVexRst
  have hVexInVec : vexIn.2.2.2.1 = BOOT0_START := hExtVec
  have hCpuNextEq :
      qget((qBaochip1xSiliconWrap.stepFn q wInp).1 .vexCore.cpuAclk) =
        (CoreBridge.cpuAclkStepFn q.1.1
          (vexIn.2.1, vexIn.2.2.2.1, vexIn.2.2.2.2.1, vexIn.2.2.2.2.2.2.1,
           vexIn.2.2.2.2.2.2.2.1, vexIn.2.2.2.2.2.2.2.2.1,
           combEval Debug.debugAclkMooreOut q.1.2.1, q.1.2.2.2.1.1, ())).1 := by
    change (qBaochip1xSiliconWrap.stepFn q wInp).1.1.1 = _
    rw [hSoc.1]
    change (Core.qVexRiscvCore.stepFn q.1 vexIn).1.1 = _
    rcases hQ1 : q.1 with ⟨cpuSt, dbgSt, tckP, tckN, ⟨⟩⟩
    rcases hVI : vexIn with ⟨⟨tP, tN, tA, ⟨⟩⟩, vr, vdr, vrv, virq, vj, vib, vdb, vsr, ⟨⟩⟩
    rw [hQ1, hVI] at hVexEq
    rw [hVI] at hVexAclk; dsimp only at hVexAclk; subst hVexAclk
    dsimp only at hVexEq
    rw [hVexEq]; rfl
  have hCpuRst := cpuAclkStepFn_reset_to_boot0 q.1.1
    (vexIn.2.1, vexIn.2.2.2.1, vexIn.2.2.2.2.1, vexIn.2.2.2.2.2.2.1,
     vexIn.2.2.2.2.2.2.2.1, vexIn.2.2.2.2.2.2.2.2.1,
     combEval Debug.debugAclkMooreOut q.1.2.1, q.1.2.2.2.1.1, ())
    hVexInRst hVexInVec
  obtain ⟨_, _, csrIn, _, _, hCsrRst, hCsrAclk, _, _, _, _, hAd0', hAd1', hFd', hCsr', _, _⟩ :=
    qCramAxiSoc_step_decompose (socOf q) sIn
  have hBothAd : BothAdaptersHwInv (qBaochip1xSiliconWrap.stepFn q wInp).1 := by
    have hDefRd : AdapterRdMRreadyInv AxiAxilAdapterState.qtype.default.1 := by
      intro h; change 0#1 = 1#1 at h; exact absurd h (by decide)
    have hDefWr : AdapterWrStateIsArch AxiAxilAdapterState.qtype.default.2.1 := trivial
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [adapter0Of]; rw [hSoc.2.1, hAd0', hSInRst]; exact hDefRd
    · dsimp only [adapter0Of]; rw [hSoc.2.1, hAd0', hSInRst]; exact hDefWr
    · dsimp only [adapter1Of]; rw [hSoc.2.1, hAd1', hSInRst]; exact hDefRd
    · dsimp only [adapter1Of]; rw [hSoc.2.1, hAd1', hSInRst]; exact hDefWr
  have hBridge : CsrBridgeHwInv (csrBridgeOf (qBaochip1xSiliconWrap.stepFn q wInp).1) := by
    obtain ⟨csrDatR, _, _, hBr', _⟩ := qCsrSubsys_step_decompose (csrOf q) csrIn
    dsimp only [csrBridgeOf, csrOf]
    rw [hSoc.2.1, hCsr', hBr', hCsrAclk.trans hSInAclk]
    simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte]
    have hRst1 : qget(csrIn.rst) = 1#1 := hCsrRst.trans hSInRst
    have hBrRt : (csrOf q).1 = CsrBridgeState.toQ (csrBridgeOf q) :=
      (CsrBridgeState.toQ_ofQ _).symm
    have hInEq : (qget(csrIn.rst), (csrOf q).1, qget(csrIn.csrBus), csrDatR, ()) =
        CsrBridgeStepIn.toQ { rst := 1#1, st := csrBridgeOf q,
                              bus := CsrBusCore.ofQ qget(csrIn.csrBus), datR := csrDatR } := by
      rw [hRst1, hBrRt]; dsimp only [CsrBridgeStepIn.toQ]; rw [CsrBusCore.toQ_ofQ]
    have hPres := csrBridge_reset_establishes_hwInv (csrBridgeOf q)
      (CsrBusCore.ofQ qget(csrIn.csrBus)) csrDatR
    dsimp only [CsrBridgeStepOut.ofQ] at hPres
    rwa [← hInEq] at hPres
  have hFd0 : (fdreOf (qBaochip1xSiliconWrap.stepFn q wInp).1).1 = 0#1 := by
    dsimp only [fdreOf]; rw [hSoc.2.1, hFd', hSInRst]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hBothAd, hBridge, hFd0⟩
  · rw [hCpuNextEq]; exact hCpuRst.1
  · rw [hCpuNextEq]; exact hCpuRst.2.1
  · rw [hCpuNextEq]; exact hCpuRst.2.2.1
  · rw [hCpuNextEq]; exact hCpuRst.2.2.2.1
  · rw [hCpuNextEq]; exact hCpuRst.2.2.2.2.1
  · rw [hCpuNextEq]; exact hCpuRst.2.2.2.2.2.1
  · rw [hCpuNextEq]; exact hCpuRst.2.2.2.2.2.2.1
  · rw [hCpuNextEq]; exact hCpuRst.2.2.2.2.2.2.2

/-- **Theorem 4 (`baochip1xSilicon_reset_to_boot0_entry`, `<= std3`):**
Lifted directly via `Baochip1xSiliconCorrectness` to ANY certified `11,548`-FF Baochip-1x silicon
netlist `(siliconStep, rmap, invBit)`:
1. In `Arch/Soc/CramAxiSoc`, `externalResetVector = 0x180#10 ++ 0#8 ++ 0#14 = BOOT0_START`
   (`0x6000_0000#32`) whenever `trimmingReset = 0#8`.
2. From ANY arbitrary power-on `11,548`-FF flop vector `a0` and ANY initial `18`-SRAM contents
   `ramTrace 0`, stepping cycle `0` with `SiliconFunctionalPins`, `aclkPos = 1#1`, `rst = 1#1`,
   and `trimmingReset = 0#8` lands the unpacked silicon state `st1` directly at `BOOT0_START`
   (`pcReg = decodePc = absPc = mtvec = BOOT0_START`, M-mode, `satp = 0#32`) with ALL core
   (`CoreResetState`, `coreInvConcrete`) and SoC (`BothAdaptersHwInv`, `CsrBridgeHwInv`,
   `fdreCosim = 0#1`) invariants established. -/
public theorem baochip1xSilicon_reset_to_boot0_entry
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18)
    (hPins0 : SiliconFunctionalPins (inputs 0))
    (hAclk0 : qget((inputs 0) .ticks.aclkPos) = 1#1)
    (hRst0  : qget((inputs 0) .func.rst) = 1#1)
    (hTrim0 : qget((inputs 0) .func.trimmingReset) = 0#8) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    let st1 := unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn 1)
    let cpu1 := qget(st1.vexCore.cpuAclk)
    ((0x180#10 ++ 0#8) ++ 0#14 : BitVec 32) = BOOT0_START ∧
    (∀ (socSt : CramAxiSocState.interp) (socIn : CramAxiSocIn.interp),
      qget(socIn.trimmingReset) = 0#8 →
      qget((qCramAxiSoc.stepFn socSt socIn).2 .externalResetVector) = BOOT0_START) ∧
    (Fetch.FetchStateRec.ofQ (cpuFetch cpu1)).pcReg = BOOT0_START ∧
    (Fetch.DecompStateRec.ofQ (cpuDecomp cpu1)).decodePc = BOOT0_START ∧
    CoreBridge.absPc cpu1 = BOOT0_START ∧
    (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).privilege = .M ∧
    (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).satp = 0#32 ∧
    (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).mtvec = BOOT0_START ∧
    CoreResetState cpu1 ∧
    (∀ rams : CacheRams16, coreInvConcrete.holds (cpu1, rams)) ∧
    BothAdaptersHwInv st1 ∧
    CsrBridgeHwInv (csrBridgeOf st1) ∧
    (fdreOf st1).1 = 0#1 := by
  classical
  dsimp only
  let bij := Classical.choice hCert.bijection.2.2
  let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
  obtain ⟨q0, _, hEq⟩ := hCert.multiClockChip18Equiv a0 (ramTrace 0)
  have hPins1 : ∀ t < 1, SiliconFunctionalPins (inputs t) :=
    fun t ht => by
      cases t with
      | zero => exact hPins0
      | succ _ => omega
  obtain ⟨_, hStRel, _⟩ := hEq inputs ramTrace 1 rfl hPins1
  have hUnp1 : unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn 1) =
      (qBaochip1xSiliconWrap.stepFn q0 (effIn 0)).1 :=
    unpack_unapplyRMap_of_statesRelated bij invBit (hStRel 1 (Nat.le_refl 1))
  have hEffPins0 : SiliconFunctionalPins (effIn 0) :=
    (siliconFunctionalPins_feedChipRams18 (ramTrace 0) (inputs 0)).mpr hPins0
  have hWrap := qBaochip1xSiliconWrap_reset_to_boot0 q0 (effIn 0)
    hEffPins0 hAclk0 hRst0 hTrim0
  refine ⟨bao1x_externalResetVector_trim0.1,
    fun socSt socIn hT => by
      rw [(qCramAxiSoc_step_reset_outputs socSt socIn).1, hT]
      exact bao1x_externalResetVector_trim0.1,
    ?_⟩
  rw [hUnp1]
  exact hWrap

/-! ## 2. Complete 5-Channel M0 `p_axi_*` Pin Projections & Handshake Predicates -/

/-- Extract physical M0 `p_axi_aw*` write-address pins (`addr`, `prot0`, `prot2`, `valid`)
directly from a `2,319`-bit connected silicon output (`SiliconOut`). -/
@[expose] public def siliconOutPAxiAw (out2319 : BitVec 2319) : SiliconAxiLiteAddr.interp :=
  let _s := SiliconOut.unpack out2319
  qget(_s.pAxiAw)

/-- Extract physical M0 `p_axi_w*` write-data pins (`data`, `strb`, `valid`) directly from a
`2,319`-bit connected silicon output (`SiliconOut`). -/
@[expose] public def siliconOutPAxiW (out2319 : BitVec 2319) : AxiLiteW.qtype.interp :=
  let _s := SiliconOut.unpack out2319
  qget(_s.pAxiW)

/-- Extract physical M0 `p_axi_bready` write-response ready pin directly from a `2,319`-bit
connected silicon output (`SiliconOut`). -/
@[expose] public def siliconOutPAxiBready (out2319 : BitVec 2319) : BitVec 1 :=
  let _s := SiliconOut.unpack out2319
  qget(_s.pAxiBready)

/-- Extract physical M0 `p_axi_ar*` read-address pins (`addr`, `prot0`, `prot2`, `valid`)
directly from a `2,319`-bit connected silicon output (`SiliconOut`). -/
@[expose] public def siliconOutPAxiAr (out2319 : BitVec 2319) : SiliconAxiLiteAddr.interp :=
  let _s := SiliconOut.unpack out2319
  qget(_s.pAxiAr)

/-- Extract physical M0 `p_axi_rready` read-data ready pin directly from a `2,319`-bit connected
silicon output (`SiliconOut`). -/
@[expose] public def siliconOutPAxiRready (out2319 : BitVec 2319) : BitVec 1 :=
  let _s := SiliconOut.unpack out2319
  qget(_s.pAxiRready)

public theorem siliconOutPAxiAw_projSiliconOut (out : Baochip1xOut.interp) :
    siliconOutPAxiAw (projSiliconOut out) = projSiliconAxiLiteAddr qget(out.pAxiReq.aw) := by
  unfold siliconOutPAxiAw projSiliconOut
  rw [QType.unpack_pack]; rfl

public theorem siliconOutPAxiW_projSiliconOut (out : Baochip1xOut.interp) :
    siliconOutPAxiW (projSiliconOut out) = qget(out.pAxiReq.w) := by
  unfold siliconOutPAxiW projSiliconOut
  rw [QType.unpack_pack]; rfl

public theorem siliconOutPAxiBready_projSiliconOut (out : Baochip1xOut.interp) :
    siliconOutPAxiBready (projSiliconOut out) = qget(out.pAxiReq.bready) := by
  unfold siliconOutPAxiBready projSiliconOut
  rw [QType.unpack_pack]; rfl

public theorem siliconOutPAxiAr_projSiliconOut (out : Baochip1xOut.interp) :
    siliconOutPAxiAr (projSiliconOut out) = projSiliconAxiLiteAddr qget(out.pAxiReq.ar) := by
  unfold siliconOutPAxiAr projSiliconOut
  rw [QType.unpack_pack]; rfl

public theorem siliconOutPAxiRready_projSiliconOut (out : Baochip1xOut.interp) :
    siliconOutPAxiRready (projSiliconOut out) = qget(out.pAxiReq.rready) := by
  unfold siliconOutPAxiRready projSiliconOut
  rw [QType.unpack_pack]; rfl

/-- Physical M0 `p_axi_aw` channel handshake at cycle `t` (`awvalid ∧ awready ∧ awaddr = addr`). -/
@[expose] public def pAxiAwHandshakeAt
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (t : Nat) (addr : BitVec 32) : Prop :=
  let _aw := siliconOutPAxiAw (outs t)
  qget(_aw.valid) = 1#1 ∧ qget((inps t) .func.pAxiRsp.awready) = 1#1 ∧ qget(_aw.addr) = addr

/-- Physical M0 `p_axi_w` channel handshake at cycle `t`
(`wvalid ∧ wready ∧ wdata = data ∧ wstrb = strb`). -/
@[expose] public def pAxiWHandshakeAt
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (t : Nat) (data : BitVec 32) (strb : BitVec 4) : Prop :=
  let _w := siliconOutPAxiW (outs t)
  qget(_w.valid) = 1#1 ∧ qget((inps t) .func.pAxiRsp.wready) = 1#1 ∧
  qget(_w.data) = data ∧ qget(_w.strb) = strb

/-- Physical M0 `p_axi_b` write-response handshake at cycle `t`
(`bready ∧ bvalid ∧ bresp = resp`). -/
@[expose] public def pAxiBHandshakeAt
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (t : Nat) (resp : BitVec 2) : Prop :=
  siliconOutPAxiBready (outs t) = 1#1 ∧
  qget((inps t) .func.pAxiRsp.b.valid) = 1#1 ∧
  qget((inps t) .func.pAxiRsp.b.resp) = resp

/-- Physical M0 `p_axi_ar` read-address handshake at cycle `t`
(`arvalid ∧ arready ∧ araddr = addr`). -/
@[expose] public def pAxiArHandshakeAt
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (t : Nat) (addr : BitVec 32) : Prop :=
  let _ar := siliconOutPAxiAr (outs t)
  qget(_ar.valid) = 1#1 ∧ qget((inps t) .func.pAxiRsp.arready) = 1#1 ∧ qget(_ar.addr) = addr

/-- Physical M0 `p_axi_r` read-data handshake at cycle `t`
(`rready ∧ rvalid ∧ rdata = data ∧ rresp = resp`). -/
@[expose] public def pAxiRHandshakeAt
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (t : Nat) (data : BitVec 32) (resp : BitVec 2) : Prop :=
  siliconOutPAxiRready (outs t) = 1#1 ∧
  qget((inps t) .func.pAxiRsp.r.valid) = 1#1 ∧
  qget((inps t) .func.pAxiRsp.r.data) = data ∧
  qget((inps t) .func.pAxiRsp.r.resp) = resp

/-- Complete physical M0 AXI4-Lite write transaction (`AW` at `tAw`, `W` at `tW`, `B` at `tB` with
`tAw ≤ tB ∧ tW ≤ tB`) directly over silicon boundary inputs and `2,319`-bit connected outputs. -/
@[expose] public def pAxiWriteHandshakeAt
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (tAw tW tB : Nat) (addr data : BitVec 32) (strb : BitVec 4) (resp : BitVec 2) : Prop :=
  tAw ≤ tB ∧ tW ≤ tB ∧
  pAxiAwHandshakeAt inps outs tAw addr ∧
  pAxiWHandshakeAt inps outs tW data strb ∧
  pAxiBHandshakeAt inps outs tB resp

/-- Complete physical M0 AXI4-Lite read transaction (`AR` at `tAr`, `R` at `tR` with `tAr ≤ tR`)
directly over silicon boundary inputs and `2,319`-bit connected outputs. -/
@[expose] public def pAxiReadHandshakeAt
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (tAr tR : Nat) (addr data : BitVec 32) (resp : BitVec 2) : Prop :=
  tAr ≤ tR ∧
  pAxiArHandshakeAt inps outs tAr addr ∧
  pAxiRHandshakeAt inps outs tR data resp

/-- `feedChipRams18` never touches `pAxiRsp`, so `pAxiWriteHandshakeAt` is identical on raw
external `inputs` and `feedChipRams18`-fed inputs. -/
public theorem pAxiWriteHandshakeAt_feedChipRams18
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (ramTrace : Nat → ChipRams18)
    (outs : Nat → BitVec 2319) (tAw tW tB : Nat)
    (addr data : BitVec 32) (strb : BitVec 4) (resp : BitVec 2) :
    pAxiWriteHandshakeAt (fun j => feedChipRams18 (ramTrace j) (inps j)) outs
      tAw tW tB addr data strb resp ↔
    pAxiWriteHandshakeAt inps outs tAw tW tB addr data strb resp := by
  dsimp only [pAxiWriteHandshakeAt, pAxiAwHandshakeAt, pAxiWHandshakeAt, pAxiBHandshakeAt,
    feedChipRams18, feedChipRams18In, feedRamsToCacheSramExt, feedMboxRamsToExt,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
  exact Iff.rfl

/-- `feedChipRams18` never touches `pAxiRsp`, so `pAxiReadHandshakeAt` is identical on raw
external `inputs` and `feedChipRams18`-fed inputs. -/
public theorem pAxiReadHandshakeAt_feedChipRams18
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (ramTrace : Nat → ChipRams18)
    (outs : Nat → BitVec 2319) (tAr tR : Nat)
    (addr data : BitVec 32) (resp : BitVec 2) :
    pAxiReadHandshakeAt (fun j => feedChipRams18 (ramTrace j) (inps j)) outs
      tAr tR addr data resp ↔
    pAxiReadHandshakeAt inps outs tAr tR addr data resp := by
  dsimp only [pAxiReadHandshakeAt, pAxiArHandshakeAt, pAxiRHandshakeAt,
    feedChipRams18, feedChipRams18In, feedRamsToCacheSramExt, feedMboxRamsToExt,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
  exact Iff.rfl

set_option maxRecDepth 200000 in
/-- Complete 5-channel Moore output projection of external M0 `p_axi_*` pins directly from
`qBaochip1xSiliconWrap`: on every cycle, `SiliconOut.pAxi{Aw,W,Bready,Ar,Rready}` match
`adapter0.wr.{mAw,mW,mBready}` and `adapter0.rd.{mAr,mRready}` verbatim. -/
public theorem qBaochip1xSiliconWrap_pAxi_all_pins
    (q : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp) :
    let out := (qBaochip1xSiliconWrap.stepFn q wInp).2
    siliconOutPAxiAw (projSiliconOut out) =
      projSiliconAxiLiteAddr qget((adapter0Of q) .wr.mAw) ∧
    siliconOutPAxiW (projSiliconOut out) = qget((adapter0Of q) .wr.mW) ∧
    siliconOutPAxiBready (projSiliconOut out) = qget((adapter0Of q) .wr.mBready) ∧
    siliconOutPAxiAr (projSiliconOut out) =
      projSiliconAxiLiteAddr qget((adapter0Of q) .rd.mAr) ∧
    siliconOutPAxiRready (projSiliconOut out) = qget((adapter0Of q) .rd.mRready) := by
  dsimp only
  rw [siliconOutPAxiAw_projSiliconOut, siliconOutPAxiW_projSiliconOut,
      siliconOutPAxiBready_projSiliconOut, siliconOutPAxiAr_projSiliconOut,
      siliconOutPAxiRready_projSiliconOut, qBaochip1xSiliconWrap_out_eq]
  have hSocPAxi : ∀ (socSt : CramAxiSocState.interp) (socIn : CramAxiSocIn.interp),
      let sOut := (qCramAxiSoc.stepFn socSt socIn).2
      qget(sOut.pAxiReq.aw)     = qget(socSt.adapter0.wr.mAw) ∧
      qget(sOut.pAxiReq.w)      = qget(socSt.adapter0.wr.mW) ∧
      qget(sOut.pAxiReq.bready) = qget(socSt.adapter0.wr.mBready) ∧
      qget(sOut.pAxiReq.ar)     = qget(socSt.adapter0.rd.mAr) ∧
      qget(sOut.pAxiReq.rready) = qget(socSt.adapter0.rd.mRready) := by
    intro socSt socIn
    dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
    repeat rw [FastWf.bindQFns_interp]
    generalize (qAxiCrossbar.step QType.interp QType.interpFn).interp = cbFn
    generalize (crossbarAsyncRstFn QType.interp QType.interpFn).interp = cbAsyncFn
    generalize (qAxiAxilAdapter.step QType.interp QType.interpFn).interp = adFn
    generalize (qFdreCosim.step QType.interp QType.interpFn).interp = fdFn
    generalize (qRam1024x32Unmasked.step QType.interp QType.interpFn).interp = ramFn
    generalize (csrBridgeFn QType.interp QType.interpFn).interp = brFn
    generalize (qCsrSubsys.step QType.interp QType.interpFn).interp = csrFn
    dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, adapterCombOut]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hOutWire :
      ∃ socIn : CramAxiSocIn.interp,
        qget(((baochip1xCoreStepFn QType.interp QType.interpFn).interp
          (q, (qget(wInp.ticks), qget(wInp.func)))).2 .pAxiReq) =
        qget((qCramAxiSoc.stepFn (socOf q) socIn).2 .pAxiReq) := by
    dsimp only [baochip1xCoreStepFn, socOf, QSeqModule.stepFn]
    repeat rw [FastWf.bindQFns_interp]
    generalize (DbusAxi.dbusAxiFullOut.body QType.interp QType.interpFn).interp = fAxi
    generalize (Debug.debugAclkMooreOut.body QType.interp QType.interpFn).interp = fDbg
    generalize (qCramAxiSoc.step QType.interp QType.interpFn).interp = fSoc
    generalize (Core.qVexRiscvCore.step QType.interp QType.interpFn).interp = fVex
    generalize (stepVexCacheSramsFn QType.interp QType.interpFn).interp = fSram
    dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
      QType.defaultStruct, Baochip1xOut, Baochip1xOutRec.qtype,
      CramAxiSocOut, CramAxiSocOutRec.qtype]
    exact ⟨_, rfl⟩
  obtain ⟨socIn, hReqEq⟩ := hOutWire
  have hP := hSocPAxi (socOf q) socIn
  generalize ((baochip1xCoreStepFn QType.interp QType.interpFn).interp
    (q, (qget(wInp.ticks), qget(wInp.func)))).2 = bOut at hReqEq ⊢
  generalize (qCramAxiSoc.stepFn (socOf q) socIn).2 = sOut at hReqEq hP
  have hAw : qget(bOut.pAxiReq.aw) = qget(sOut.pAxiReq.aw) :=
    congrArg (fun x : CramAxiSoc.AxiLiteReq.qtype.interp => x.1) hReqEq
  have hW : qget(bOut.pAxiReq.w) = qget(sOut.pAxiReq.w) :=
    congrArg (fun x : CramAxiSoc.AxiLiteReq.qtype.interp => x.2.1) hReqEq
  have hBr : qget(bOut.pAxiReq.bready) = qget(sOut.pAxiReq.bready) :=
    congrArg (fun x : CramAxiSoc.AxiLiteReq.qtype.interp => x.2.2.1) hReqEq
  have hAr : qget(bOut.pAxiReq.ar) = qget(sOut.pAxiReq.ar) :=
    congrArg (fun x : CramAxiSoc.AxiLiteReq.qtype.interp => x.2.2.2.1) hReqEq
  have hRr : qget(bOut.pAxiReq.rready) = qget(sOut.pAxiReq.rready) :=
    congrArg (fun x : CramAxiSoc.AxiLiteReq.qtype.interp => x.2.2.2.2.1) hReqEq
  rw [hAw, hW, hBr, hAr, hRr]
  exact ⟨congrArg projSiliconAxiLiteAddr hP.1, hP.2.1, hP.2.2.1,
    congrArg projSiliconAxiLiteAddr hP.2.2.2.1, hP.2.2.2.2⟩

/-- Moore output projection of external M0 `p_axi_*` write pins (`AW`, `W`, `Bready`) directly
from `qBaochip1xSiliconWrap` to `adapter0.wr`. -/
public theorem qBaochip1xSiliconWrap_pAxi_write_pins
    (q : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp) :
    let out := (qBaochip1xSiliconWrap.stepFn q wInp).2
    siliconOutPAxiAw (projSiliconOut out) =
      projSiliconAxiLiteAddr qget((adapter0Of q) .wr.mAw) ∧
    siliconOutPAxiW (projSiliconOut out) = qget((adapter0Of q) .wr.mW) ∧
    siliconOutPAxiBready (projSiliconOut out) = qget((adapter0Of q) .wr.mBready) := by
  have h := qBaochip1xSiliconWrap_pAxi_all_pins q wInp
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Moore output projection of external M0 `p_axi_*` read pins (`AR`, `Rready`) directly from
`qBaochip1xSiliconWrap` to `adapter0.rd`. -/
public theorem qBaochip1xSiliconWrap_pAxi_read_pins
    (q : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp) :
    let out := (qBaochip1xSiliconWrap.stepFn q wInp).2
    siliconOutPAxiAr (projSiliconOut out) =
      projSiliconAxiLiteAddr qget((adapter0Of q) .rd.mAr) ∧
    siliconOutPAxiRready (projSiliconOut out) = qget((adapter0Of q) .rd.mRready) := by
  have h := qBaochip1xSiliconWrap_pAxi_all_pins q wInp
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-! ## 3. Live `11,548`-FF Silicon Guarantees & Physical 5-Channel M0 Pin Bridge -/

/-- **Theorem 5 (`baochip1xSilicon_boot0_inNetlist_and_m0_pins`, `<= std3`):**
Packages ALL live `11,548`-FF silicon hardware guarantees directly relevant to `bao1x-boot0.img`'s
`EarlyInitComplete` on ANY certified silicon netlist `(siliconStep, rmap, invBit)`:
1. **In-Netlist M1 `CoreUser` (`HW_COREUSER_BASE`, bank `2`) Sticky Lock & Codeword Separation:**
   - Once `fdreCosim` locks (`protect = 1#1`), `fdreCosim` remains `1#1` and the entire `CoreUser`
     ASID→user CAM + `enable1` + `invertPriv1` remain 100% frozen across all non-reset cycles;
   - Across any two silicon runs carrying distinct 2-bit `CoreUser` IDs (`u₀ ≠ u₁`), the physical
     `8`-bit `coreuserVex` output pins have Hamming distance `≥ 2`.
2. **In-Netlist M1 `IrqArray13` (`HW_IRQARRAY13_BASE`, bank `9`, `irqBanks[13]`, `cpuIrqBit = 13`,
   `zeroMask = 0`) W1C & IRQ Output:**
   Exact `eventMgrIrqOut` and bitwise W1C pending-clear semantics directly on `irqBanks[13]`.
3. **In-Netlist M1 `CramsocTimer` (`HW_TIMER0_BASE`, bank `28`) Countdown, Reload & Snapshot:**
   Exact `aclk↑` countdown (`value' = value - 1`), reload (`value' = reload`), disable-hold, and
   snapshot semantics directly on silicon.
4. **In-Netlist `AxiFabric` (`adapter0` M0 → `p_axi_*`, `adapter1` M1 → `CsrBridge`) Invariants:**
   Multi-cycle preservation of `BothAdaptersHwInv` and `CsrBridgeHwInv` plus per-cycle AW/AR
   mutual exclusion & `OKAY` (`0#2`) responses.
5. **Physical 5-Channel M0 `p_axi_*` Pin Boundary Projection (`Aw`/`W`/`Bready`/`Ar`/`Rready`):**
   At EVERY cycle `t < k`, ALL 5 connected M0 AXI4-Lite master channels projected from the
   `2,319`-bit silicon output match `adapter0.wr.{mAw,mW,mBready}` and
   `adapter0.rd.{mAr,mRready}` bit-for-bit! -/
public theorem baochip1xSilicon_boot0_inNetlist_and_m0_pins
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hRun : SiliconWithRams18Run siliconStep a0 inputs ramTrace k) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    let stAt := fun t => unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t)
    -- (1a) In-netlist M1 CoreUser sticky lock & CAM freeze (all non-reset cycles)
    ((∀ t < k, (inputs t).2.2.1.1 = 0#1) →
      (fdreOf (stAt 0)).1 = 1#1 →
      (∀ t ≤ k,
        (fdreOf (stAt t)).1 = 1#1 ∧
        (coreUserOf (stAt t)).cam = (coreUserOf (stAt 0)).cam ∧
        (coreUserOf (stAt t)).pipe.enable1 = (coreUserOf (stAt 0)).pipe.enable1 ∧
        (coreUserOf (stAt t)).pipe.invertPriv1 = (coreUserOf (stAt 0)).pipe.invertPriv1) ∧
      (∀ t < k,
        siliconOutCoreuserVex (siliconOutAt siliconStep a0 effIn t) =
          (coreUserOf (stAt t)).pipe.coreuserVex ∧
        ((coreUserOf (stAt (t + 1))).pipe.coreuserVex = 0#8 ∨
          CoreUserCodeword (coreUserOf (stAt (t + 1))).pipe.coreuserVex ∨
          (coreUserOf (stAt (t + 1))).pipe.coreuserVex =
            (coreUserOf (stAt t)).pipe.coreuserVex))) ∧
    -- (1b) 2-trace Hamming-distance-≥2 separation on physical `coreuserVex` output pin
    (∀ (a0B : Bool → BitVec Baochip1xState.size)
       (inputsB : Bool → Nat → Baochip1xSiliconWrapIn.interp)
       (ramTraceB : Bool → Nat → ChipRams18),
      (∀ i t, t < k → SiliconFunctionalPins (inputsB i t)) →
      (∀ i, SiliconWithRams18Run siliconStep (a0B i) (inputsB i) (ramTraceB i) k) →
      ∀ t : Fin k,
        let effB := fun i j => feedChipRams18 (ramTraceB i j) (inputsB i j)
        let s0 := unpackSiliconState bij invBit
          (siliconStateAt siliconStep (a0B false) (effB false) t.val)
        let s1 := unpackSiliconState bij invBit
          (siliconStateAt siliconStep (a0B true)  (effB true)  t.val)
        let o0 := siliconOutCoreuserVex (siliconOutAt siliconStep (a0B false) (effB false) t.val)
        let o1 := siliconOutCoreuserVex (siliconOutAt siliconStep (a0B true)  (effB true)  t.val)
        o0 = (coreUserOf s0).pipe.coreuserVex ∧
        o1 = (coreUserOf s1).pipe.coreuserVex ∧
        (∀ u0 u1 : BitVec 2, u0 ≠ u1 →
          (coreUserOf s0).pipe.coreuserVex =
            (encodeCoreUser (var := QType.interp) (fn := QType.interpFn) (.const u0)).interp →
          (coreUserOf s1).pipe.coreuserVex =
            (encodeCoreUser (var := QType.interp) (fn := QType.interpFn) (.const u1)).interp →
          SocUnitsSpecs.popcount8 (o0 ^^^ o1) ≥ 2)) ∧
    -- (2) In-netlist M1 `IrqArray13` (`irqBanks[13]`, `bankId = 9`, `cpuIrqBit = 13`) W1C & IRQ
    (∀ t < k,
      let bank13 := QVec.getD IrqBankState.default (irqBanksOf (stAt t)) 13
      let csr := bank13.1.1
      let aon := bank13.2.1
      ((eventMgrIrqOut (var := QType.interp) (fn := QType.interpFn)
          (.const csr) (.const aon)).interp = 1#1 ↔ (aon.1 &&& csr.2.2.2.2.1) ≠ 0#16) ∧
      (∀ (rawIrqs : BitVec 16),
        let aon' := (stepEventMgrAon (w := 16) (.const 0#1) (.const 0#16)
          (.const csr) (.const aon) (.const rawIrqs)).interp
        let effIrqs := rawIrqs &&& ~~~0#16
        let softSet := if csr.1.2.1 != 0#1 then csr.1.1 else 0#16
        let clrMask := if csr.2.2.2.1.2.1 != 0#1 then csr.2.2.2.1.1 else 0#16
        let rise := (csr.2.2.1 &&& effIrqs) &&& ~~~aon.2.1
        let fall := (~~~csr.2.2.1 &&& ~~~effIrqs) &&& aon.2.1
        let hwSet := (csr.2.1 &&& (rise ||| fall)) ||| (~~~csr.2.1 &&& effIrqs)
        aon'.2.1 = effIrqs ∧
        aon'.1 = (hwSet ||| softSet) ||| (aon.1 &&& ~~~clrMask) ∧
        (hwSet = 0#16 → softSet = 0#16 → aon'.1 = aon.1 &&& ~~~clrMask))) ∧
    -- (3) In-netlist M1 `CramsocTimer` (`timer0`, bank `28`) countdown/reload/snapshot spec
    (∀ t < k, (inputs t).2.2.1.1 = 0#1 → (inputs t).1.1 = 1#1 →
      let tm  := cramsocTimerOf (stAt t)
      let tm' := cramsocTimerOf (stAt (t + 1))
      (tm.csr.en = 1#1 → tm.core.value ≠ 0#32 →
        tm'.core.value = tm.core.value - 1#32 ∧ tm'.core.zeroTriggerD = 0#1) ∧
      (tm.csr.en = 1#1 → tm.core.value = 0#32 →
        tm'.core.value = tm.csr.reload ∧ tm'.core.zeroTriggerD = 1#1 ∧
        (tm.core.zeroTriggerD = 0#1 → tm'.core.zeroPending = 1#1)) ∧
      (tm.csr.en = 0#1 → tm'.core.value = tm.csr.load) ∧
      (tm.csr.updateValueRe = 1#1 → tm'.core.valueStatus = tm.core.value)) ∧
    -- (4a) In-netlist `AxiFabric` `adapter0` (M0) & `adapter1` (M1) invariants
    (BothAdaptersHwInv (stAt 0) → ∀ t ≤ k, BothAdaptersHwInv (stAt t)) ∧
    -- (4b) In-netlist M1 `CsrBridge` invariant + AW/AR mutual exclusion & `OKAY` response
    ((CsrBridgeHwInv (csrBridgeOf (stAt 0)) → ∀ t ≤ k, CsrBridgeHwInv (csrBridgeOf (stAt t))) ∧
     (∀ t < k, ∀ (rst : BitVec 1) (bus : CsrBusCore) (datR : BitVec 32),
       let out := CsrBridgeStepOut.ofQ ((csrBridgeFn QType.interp QType.interpFn).interp
         (CsrBridgeStepIn.toQ
           { rst := rst, st := csrBridgeOf (stAt t), bus := bus, datR := datR }))
       ¬(out.rsp.awReady = 1#1 ∧ out.rsp.arReady = 1#1) ∧
       out.rsp.bResp = 0#2 ∧ out.rsp.rResp = 0#2)) ∧
    -- (5) Physical 5-channel M0 `p_axi_*` pin projection (`Aw`, `W`, `Bready`, `Ar`, `Rready`)
    (∀ t < k,
      let o := siliconOutAt siliconStep a0 effIn t
      siliconOutPAxiAw     o = projSiliconAxiLiteAddr qget((adapter0Of (stAt t)) .wr.mAw) ∧
      siliconOutPAxiW      o = qget((adapter0Of (stAt t)) .wr.mW) ∧
      siliconOutPAxiBready o = qget((adapter0Of (stAt t)) .wr.mBready) ∧
      siliconOutPAxiAr     o = projSiliconAxiLiteAddr qget((adapter0Of (stAt t)) .rd.mAr) ∧
      siliconOutPAxiRready o = qget((adapter0Of (stAt t)) .rd.mRready)) := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hNoRst hLock0
    exact silicon_coreuser_sticky_lock_on_silicon hCert a0 inputs ramTrace k hPins hNoRst hLock0
  · intro a0B inputsB ramTraceB hPinsB hRunsB
    exact silicon_two_trace_coreuser_hamming_separation hCert k a0B inputsB ramTraceB hPinsB hRunsB
  · intro t hlt
    have hIrq := silicon_irqArray_w1c_and_irq_spec hCert a0 inputs ramTrace k hPins hRun
      t hlt ⟨13, by decide⟩
    exact ⟨hIrq.1, fun raw => hIrq.2 0#16 raw⟩
  · intro t hlt hNoRst hAclk
    exact (silicon_cramsocTimer_and_d11ctime_spec hCert a0 inputs ramTrace k
      hPins t hlt hNoRst).1 hAclk
  · exact silicon_axi_adapters_invariants hCert a0 inputs ramTrace k hPins hRun
  · exact silicon_csr_bridge_hwInv_and_aw_ar_mutex hCert a0 inputs ramTrace k hPins hRun
  · intro t hlt
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    obtain ⟨q0, _, hEq⟩ := hCert.multiClockChip18Equiv a0 (ramTrace 0)
    obtain ⟨_, hStRel, hOutEq⟩ := hEq inputs ramTrace k rfl hPins
    have hUnp : unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t) =
        qBaochip1xSiliconWrap.stateAt q0 effIn t :=
      unpack_unapplyRMap_of_statesRelated bij invBit (hStRel t (Nat.le_of_lt hlt))
    rw [← hOutEq t hlt, hUnp]
    exact qBaochip1xSiliconWrap_pAxi_all_pins (qBaochip1xSiliconWrap.stateAt q0 effIn t) (effIn t)

/-- Physical M0 write/read handshake bridge on any certified `11,548`-FF silicon netlist:
equates `pAxiWriteHandshakeAt` and `pAxiReadHandshakeAt` directly on the physical
`(inputs, siliconOutAt)` trace with `adapter0.{wr,rd}` channel handshakes against `pAxiRsp`. -/
public theorem baochip1xSilicon_pAxi_handshakes_adapter0
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hRun : SiliconWithRams18Run siliconStep a0 inputs ramTrace k) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (inputs j)
    let stAt := fun t => unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn t)
    let outs := fun t => siliconOutAt siliconStep a0 effIn t
    (∀ tAw tW tB, tAw < k → tW < k → tB < k →
      ∀ (addr data : BitVec 32) (strb : BitVec 4) (resp : BitVec 2),
        pAxiWriteHandshakeAt inputs outs tAw tW tB addr data strb resp ↔
        (tAw ≤ tB ∧ tW ≤ tB ∧
         qget((adapter0Of (stAt tAw)) .wr.mAw.valid) = 1#1 ∧
         qget((inputs tAw) .func.pAxiRsp.awready) = 1#1 ∧
         qget((adapter0Of (stAt tAw)) .wr.mAw.addr) = addr ∧
         qget((adapter0Of (stAt tW)) .wr.mW.valid) = 1#1 ∧
         qget((inputs tW) .func.pAxiRsp.wready) = 1#1 ∧
         qget((adapter0Of (stAt tW)) .wr.mW.data) = data ∧
         qget((adapter0Of (stAt tW)) .wr.mW.strb) = strb ∧
         qget((adapter0Of (stAt tB)) .wr.mBready) = 1#1 ∧
         qget((inputs tB) .func.pAxiRsp.b.valid) = 1#1 ∧
         qget((inputs tB) .func.pAxiRsp.b.resp) = resp)) ∧
    (∀ tAr tR, tAr < k → tR < k →
      ∀ (addr data : BitVec 32) (resp : BitVec 2),
        pAxiReadHandshakeAt inputs outs tAr tR addr data resp ↔
        (tAr ≤ tR ∧
         qget((adapter0Of (stAt tAr)) .rd.mAr.valid) = 1#1 ∧
         qget((inputs tAr) .func.pAxiRsp.arready) = 1#1 ∧
         qget((adapter0Of (stAt tAr)) .rd.mAr.addr) = addr ∧
         qget((adapter0Of (stAt tR)) .rd.mRready) = 1#1 ∧
         qget((inputs tR) .func.pAxiRsp.r.valid) = 1#1 ∧
         qget((inputs tR) .func.pAxiRsp.r.data) = data ∧
         qget((inputs tR) .func.pAxiRsp.r.resp) = resp)) := by
  classical
  have hM0 := (baochip1xSilicon_boot0_inNetlist_and_m0_pins
    hCert a0 inputs ramTrace k hPins hRun).2.2.2.2.2.2
  dsimp only at hM0 ⊢
  refine ⟨fun tAw tW tB hAwLt hWLt hBLt addr data strb resp => ?_,
          fun tAr tR hArLt hRLt addr data resp => ?_⟩
  · have hAw := (hM0 tAw hAwLt).1
    have hW  := (hM0 tW hWLt).2.1
    have hBr := (hM0 tB hBLt).2.2.1
    unfold pAxiWriteHandshakeAt pAxiAwHandshakeAt pAxiWHandshakeAt pAxiBHandshakeAt
    rw [hAw, hW, hBr]
    dsimp only [projSiliconAxiLiteAddr, QPath.get, QType.structGetAt]
    exact ⟨fun ⟨h1, h2, ⟨a1, a2, a3⟩, ⟨w1, w2, w3, w4⟩, ⟨b1, b2, b3⟩⟩ =>
             ⟨h1, h2, a1, a2, a3, w1, w2, w3, w4, b1, b2, b3⟩,
           fun ⟨h1, h2, a1, a2, a3, w1, w2, w3, w4, b1, b2, b3⟩ =>
             ⟨h1, h2, ⟨a1, a2, a3⟩, ⟨w1, w2, w3, w4⟩, ⟨b1, b2, b3⟩⟩⟩
  · have hAr := (hM0 tAr hArLt).2.2.2.1
    have hRr := (hM0 tR hRLt).2.2.2.2
    unfold pAxiReadHandshakeAt pAxiArHandshakeAt pAxiRHandshakeAt
    rw [hAr, hRr]
    dsimp only [projSiliconAxiLiteAddr, QPath.get, QType.structGetAt]
    exact ⟨fun ⟨h1, ⟨a1, a2, a3⟩, ⟨r1, r2, r3, r4⟩⟩ => ⟨h1, a1, a2, a3, r1, r2, r3, r4⟩,
           fun ⟨h1, a1, a2, a3, r1, r2, r3, r4⟩ => ⟨h1, ⟨a1, a2, a3⟩, ⟨r1, r2, r3, r4⟩⟩⟩

/-! ## 4. Axiom Hygiene Audit (`<= std3`, zero `sorry`, zero `native_decide`, zero `bv_decide`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.baochip1xSilicon_reset_to_boot0_entry'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baochip1xSilicon_reset_to_boot0_entry

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.qBaochip1xSiliconWrap_pAxi_write_pins'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qBaochip1xSiliconWrap_pAxi_write_pins

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.qBaochip1xSiliconWrap_pAxi_read_pins'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qBaochip1xSiliconWrap_pAxi_read_pins

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.baochip1xSilicon_boot0_inNetlist_and_m0_pins'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms baochip1xSilicon_boot0_inNetlist_and_m0_pins

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.baochip1xSilicon_pAxi_handshakes_adapter0'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baochip1xSilicon_pAxi_handshakes_adapter0

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
