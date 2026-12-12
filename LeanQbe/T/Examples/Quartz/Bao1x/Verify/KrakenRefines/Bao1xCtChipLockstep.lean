/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtSocLockstep
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

public section

/-!
# Baochip-1x 3-Domain VexCore & Whole-Chip `11,548`-FF CT Lockstep (100% Kraken-Free)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtChipLockstep`)

**100% Kraken-free** (`0` `Kraken.*` imports, `0` `import all`, `<= std3`, `0` `sorry`,
`0` `native_decide`, `0` `bv_decide`, `0` warnings) live-RTL 1-cycle constant-time
data-independence lockstep spanning the 3-clock-domain `VexRiscvCore` (`4,625` FF) and the
full taped-out `Baochip1x` SoC (`11,548` FF + `18` behavioral SRAM macros + `Bao1xBusEnvState`):

1. **3-Clock-Domain `VexCore` Lockstep (`DebugAclkPubEq`, `VexPubStateEqNS`,
   `vexCoreBusStep_pubStateEqNS_lockstep`):**
   Excludes `DebugPluginState.busReadDataReg` (which unconditionally latches secret `wbFinal`) so
   `VexPubStateEqNS` is inductively preserved on EVERY cycle under `DebugAclkIdle` with bit-exact
   `coreTimingObsOfCoreOut`.
2. **Whole-Chip `11,548`-FF CT Lockstep (`ChipPubStateEqNS`, `ChipPubPinsEq`,
   `PublicChipSramRdwAgree`, `quartzChipStep_pubStateEq_lockstep`):**
   Couples two `QuartzChipClosedRun` + `ChipM2FabricCoupled` executions through
   `vexCoreBusStep_pubStateEqNS_lockstep` and `qCramAxiSoc_pubEq_step`, proving inductive
   preservation of `ChipPubStateEqNS`, `CrossbarChipInv`, `DebugAclkIdle`, `debugResetSync`, and
   `ptw.rsp.valid = 0#1`, AND exact bit-for-bit equality `chipTimingObsOfChipOut out₁ =
   chipTimingObsOfChipOut out₂` on EVERY cycle!
3. **100% Kraken-Free Public CT-2 / CT-3 Bundles (`Bao1xCtVexPubInit`, `Bao1xCtVexPubInputsEq`,
   `Bao1xCtChipPubInit`, `Bao1xCtSiliconPubInit`, `Bao1xCtChipPubInputsEq`):**
   Allow CT-2 (`Bao1xCtRefinesKraken`) and CT-3 (`Bao1xCtEndToEnd`) to state their public whole-chip
   and gate-level silicon CT theorems with ZERO `Kraken.*` imports.
-/

set_option autoImplicit false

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

private theorem bv1_and_z_l (x : BitVec 1) : (0#1 &&& x) = 0#1 := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_and_z_r (x : BitVec 1) : (x &&& 0#1) = 0#1 := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_or_z_l (x : BitVec 1) : (0#1 ||| x) = x := by
  rcases bv1_cases x with rfl | rfl <;> decide
private theorem bv1_ofBool_t : BitVec.ofBool true = 1#1 := rfl
private theorem bv1_ofBool_f : BitVec.ofBool false = 0#1 := rfl

/-! ## 1. 3-Clock-Domain `VexCore` Public Equivalence (`DebugAclkPubEq`, `VexPubStateEqNS`) -/

/-- Public partition of `DebugAclkState` (`327` FF): agrees on EVERY flip-flop except
`plugin.busReadDataReg` (which unconditionally latches secret `wbFinal` when `wb.valid = 1#1`),
gating `busReadDataReg` equality on `plugin.busCmdFireReg = 1#1`. -/
@[expose] def DebugAclkPubEq (d₁ d₂ : Debug.DebugAclkState.interp) : Prop :=
  d₁.1.1 = d₂.1.1 ∧
  (qget(d₁.plugin.busCmdFireReg) = 1#1 →
    qget(d₁.plugin.busReadDataReg) = qget(d₂.plugin.busReadDataReg)) ∧
  d₁.1.2.2 = d₂.1.2.2 ∧
  d₁.2 = d₂.2

theorem DebugAclkPubEq.of_eq {d₁ d₂ : Debug.DebugAclkState.interp} (h : d₁ = d₂) :
    DebugAclkPubEq d₁ d₂ := by
  subst h; exact ⟨rfl, fun _ => rfl, rfl, rfl⟩

/-- `DebugAclkPubEq` implies bit-for-bit identical Wave-1 `Debug.debugAclkMooreOut`. -/
theorem DebugAclkPubEq.moore_eq {d₁ d₂ : Debug.DebugAclkState.interp} (h : DebugAclkPubEq d₁ d₂) :
    Debug.debugAclkMooreOut.eval d₁ = Debug.debugAclkMooreOut.eval d₂ := by
  rcases d₁ with ⟨⟨bps1, br1, dU1, dEb1, gm1, hIt1, hBrk1, pB1, rIt1, rItN1, sIt1, cF1, rLo1, ⟨⟩⟩,
                  sys1, ja1, inj1, ⟨⟩⟩
  rcases d₂ with ⟨⟨bps2, br2, dU2, dEb2, gm2, hIt2, hBrk2, pB2, rIt2, rItN2, sIt2, cF2, rLo2, ⟨⟩⟩,
                  sys2, ja2, inj2, ⟨⟩⟩
  rcases h with ⟨hB, _, hR, hT⟩
  dsimp only at hB hR hT
  injection hR with h1 hR; injection hR with h2 hR; injection hR with h3 hR
  injection hR with h4 hR; injection hR with h5 hR; injection hR with h6 hR
  injection hR with h7 hR; injection hR with h8 hR; injection hR with h9 hR
  injection hR with h10 hR; injection hR with h11 _
  injection hT with hS hT; injection hT with hJ hT; injection hT with hI _
  subst hB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hS hJ hI
  dsimp only [QCombModule.eval, Debug.debugAclkMooreOut, mkCombE, Debug.debugAclkMooreBody,
    Debug.DebugAclkState, Debug.DebugAclkStateRec.qtype, Debug.DebugPluginState,
    Debug.DebugPluginStateRec.qtype, Debug.DebugAclkMooreOut, Debug.DebugAclkMooreOutRec.qtype,
    DebugCoreCtrl, DebugCoreCtrlRec.qtype, Debug.JtagBridgeAclkState,
    Debug.JtagBridgeAclkStateRec.qtype, QFns.interp, QEExpr.interp, QExpr.interp, QPath.get,
    QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  rfl

/-- `DebugAclkPubEq` transfers `DebugAclkIdle`. -/
theorem DebugAclkPubEq.idle_of_left {d₁ d₂ : Debug.DebugAclkState.interp}
    (h : DebugAclkPubEq d₁ d₂) (hIdle : DebugAclkIdle d₁) : DebugAclkIdle d₂ := by
  rcases d₁ with ⟨⟨bps1, br1, rest1⟩, tail1⟩
  rcases d₂ with ⟨⟨bps2, br2, rest2⟩, tail2⟩
  rcases h with ⟨hB, _, hR, hT⟩
  dsimp only at hB hR hT; subst hB; subst hR; subst hT
  rcases hIdle with ⟨hP, hS, hJ, hI⟩
  exact ⟨hP, hS, hJ, hI⟩

/-- Live `Debug.stepDebugAclk` preserves `DebugAclkPubEq` under `DebugAclkIdle`, completely
independent of secret `core.wbFinal`, `decIsStuck`, and `decIsFiring`! -/
theorem stepDebugAclk_pubEq
    {d₁ d₂ : Debug.DebugAclkState.interp}
    (hPub : DebugAclkPubEq d₁ d₂) (hIdle : DebugAclkIdle d₁)
    (rst dbgRst : BitVec 1) (fcc : Debug.ToggleSyncSrcState.interp)
    (cFetch : Debug.DebugFetchStatus.interp) (cPipe : Debug.DebugPipeCtrlIn.interp)
    (wbF₁ wbF₂ : BitVec 32) (decSt₁ decSt₂ decFi₁ decFi₂ : BitVec 1) :
    DebugAclkPubEq
      (Debug.stepDebugAclk.eval
        (d₁, (rst, dbgRst, fcc, (cFetch, cPipe, wbF₁, ()), decSt₁, decFi₁, ()))).1
      (Debug.stepDebugAclk.eval
        (d₂, (rst, dbgRst, fcc, (cFetch, cPipe, wbF₂, ()), decSt₂, decFi₂, ()))).1 := by
  rcases d₁ with ⟨⟨bps1, br1, dU1, dEb1, gm1, hIt1, hBrk1, pB1, rIt1, rItN1, sIt1, cF1, rLo1, ⟨⟩⟩,
                  ⟨dSh1, hSh1, cnt1, dLd1, hLd1, ⟨⟩⟩,
                  ⟨⟨b0_1, b1_1, hit1, m2sV1, m2sP1, ⟨⟩⟩, rsp1, ⟨⟩⟩,
                  ⟨fsm1, stepInh1, injInst1, ⟨⟩⟩, ⟨⟩⟩
  rcases d₂ with ⟨⟨bps2, br2, dU2, dEb2, gm2, hIt2, hBrk2, pB2, rIt2, rItN2, sIt2, cF2, rLo2, ⟨⟩⟩,
                  ⟨dSh2, hSh2, cnt2, dLd2, hLd2, ⟨⟩⟩,
                  ⟨⟨b0_2, b1_2, hit2, m2sV2, m2sP2, ⟨⟩⟩, rsp2, ⟨⟩⟩,
                  ⟨fsm2, stepInh2, injInst2, ⟨⟩⟩, ⟨⟩⟩
  rcases hPub with ⟨hBps, hBr, hRest, hTail⟩
  rcases hIdle with ⟨⟨_, _, _, _, _, _, _, hSIt0⟩, hDLd0, _, ⟨hFsm0, _⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hBps hBr hRest hTail hSIt0 hDLd0 hFsm0
  injection hRest with hDU hRest; injection hRest with hDEb hRest
  injection hRest with hGm hRest; injection hRest with hHIt hRest
  injection hRest with hHBrk hRest; injection hRest with hPB hRest
  injection hRest with hRIt hRest; injection hRest with hRItN hRest
  injection hRest with hSIt hRest; injection hRest with hCF hRest
  injection hRest with hRLo _
  injection hTail with hSys hTail; injection hTail with hJa hTail; injection hTail with hInj _
  injection hSys with hDSh hSys; injection hSys with hHSh hSys; injection hSys with hCnt hSys
  injection hSys with hDLd hSys; injection hSys with hHLd _
  injection hJa with hFcc hJa; injection hJa with hRsp _
  injection hFcc with hB0 hFcc; injection hFcc with hB1 hFcc; injection hFcc with hHit hFcc
  injection hFcc with hM2sV hFcc; injection hFcc with hM2sP _
  injection hInj with hFsm hInj; injection hInj with hStepInh hInj; injection hInj with hInjInst _
  subst hBps hDU hDEb hGm hHIt hHBrk hPB hRIt hRItN hSIt hCF hRLo
  subst hDSh hHSh hCnt hDLd hHLd hB0 hB1 hHit hM2sV hM2sP hRsp hFsm hStepInh hInjInst
  subst hSIt0 hDLd0 hFsm0
  dsimp only [DebugAclkPubEq, QCombModule.eval, Debug.stepDebugAclk, mkCombE,
    Debug.stepDebugAclkBody, Debug.debugAclkMooreBody, Debug.dbgPacketOf, Debug.dbgWriteOf,
    Debug.stepDebugPluginBody, Debug.stepSystemDebuggerBody, Debug.stepJtagBridgeAclkBody,
    Debug.stepDebugInjectBody, Debug.stepCtrlFlag, Debug.stepHwBp, Debug.InjectFsm.toQ,
    Debug.DebugAclkState, Debug.DebugAclkStateRec.qtype, Debug.DebugAclkIn,
    Debug.DebugAclkInRec.qtype, Debug.DebugAclkOut, Debug.DebugAclkOutRec.qtype,
    Debug.DebugPluginState, Debug.DebugPluginStateRec.qtype, Debug.SystemDebuggerState,
    Debug.SystemDebuggerStateRec.qtype, Debug.JtagBridgeAclkState,
    Debug.JtagBridgeAclkStateRec.qtype, Debug.ToggleSyncDstState,
    Debug.ToggleSyncDstStateRec.qtype, Debug.DebugInjectState, Debug.DebugInjectStateRec.qtype,
    Debug.DebugCoreTapIn, Debug.DebugCoreTapInRec.qtype, Debug.DebugFetchStatus,
    Debug.DebugFetchStatusRec.qtype, Debug.DebugPipeCtrlIn, Debug.DebugPipeCtrlInRec.qtype,
    Debug.DebugBusCmd, Debug.DebugBusCmdRec.qtype, Debug.DbgWrite, Debug.DbgWriteRec.qtype,
    Debug.DebugMemRsp, Debug.DebugMemRspRec.qtype, Debug.JtagCmdChan, Debug.JtagCmdChanRec.qtype,
    Debug.JtagRspChan, Debug.JtagRspChanRec.qtype, Debug.DebugAclkMooreOut,
    Debug.DebugAclkMooreOutRec.qtype, DebugCoreCtrl, DebugCoreCtrlRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QExpr.btrue, QExpr.bfalse]
  refine ⟨rfl, fun hCf' => ?_, rfl, ?_⟩
  · simp only [bv1_and_z_l, bv1_and_z_r] at hCf'; cases hCf'
  · refine Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext ?_ rfl))
    · rcases bv1_cases cF1 with rfl | rfl
      · simp only [bv1_or_z_l, show ((0#1 : BitVec 1) != 0#1) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
        rfl
      · rw [hBr rfl]
    · simp only [bv1_and_z_l, bv1_and_z_r, show (0#1 != 0#1) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      rfl

private theorem icacheLookupFn_decode_fields_eq
    (ic : ICache.ICacheState.interp) (fl₁ fl₂ : BitVec 1) (pc₁ pc₂ : BitVec 32)
    (m₁ m₂ : ICache.ICacheMmuLatch.interp) (b₁ b₂ : QVec (BitVec 64) 4)
    (t₁ t₂ : QVec (BitVec 22) 4) :
    let o₁ := evalQFns ICache.icacheLookupFn (ic, fl₁, pc₁, m₁, b₁, t₁, ())
    let o₂ := evalQFns ICache.icacheLookupFn (ic, fl₂, pc₂, m₂, b₂, t₂, ())
    o₁.2.2.1 = o₂.2.2.1 ∧ o₁.2.2.2.1 = o₂.2.2.2.1 ∧ o₁.2.2.2.2.1 = o₂.2.2.2.2.1 ∧
    o₁.2.2.2.2.2.1 = o₂.2.2.2.2.2.1 ∧ o₁.2.2.2.2.2.2.1 = o₂.2.2.2.2.2.2.1 := by
  rcases ic with ⟨⟨fd, dm, hv, he, ⟨⟩⟩, ldr, ⟨⟩⟩
  dsimp only [evalQFns, ICache.icacheLookupFn, ICache.icacheLookup, ICache.ICacheLookupIn,
    ICache.ICacheLookupInRec.qtype, ICache.ICacheLookupOut, ICache.ICacheLookupOutRec.qtype,
    ICache.ICacheState, ICache.ICacheStateRec.qtype, ICache.ICacheDecodeState,
    ICache.ICacheDecodeStateRec.qtype, ICache.ICacheMmuLatch, ICache.ICacheMmuLatchRec.qtype,
    Mmu.itlbFault, Mmu.ItlbFaultOut.qtype, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem bindQFns_elim_cl {a b t1 t2 : QType}
    {f : QFns QType.interp QType.interpFn t1 t2}
    {body : (t1.interp → t2.interp) → QFns QType.interp QType.interpFn a b}
    {x : a.interp} {P : b.interp → Prop}
    (h : ∀ g : t1.interp → t2.interp, P ((body g).interp x)) :
    P ((bindQFns f body).interp x) := by
  rw [FastWf.bindQFns_interp]; exact h f.interp

private theorem icacheLookupFn_eq_constDecode :
    (ICache.icacheLookupFn QType.interp QType.interpFn).interp =
      fun arg : ICache.ICacheLookupIn.interp =>
        let orig := evalQFns ICache.icacheLookupFn arg
        let ic0 := evalQFns ICache.icacheLookupFn
          ((arg.1, 0#1, 0#32, ICache.ICacheMmuLatch.default,
            QVec.replicate 4 0#64, QVec.replicate 4 0#22, ()) : ICache.ICacheLookupIn.interp)
        (orig.1, orig.2.1, ic0.2.2.1, ic0.2.2.2.1, ic0.2.2.2.2.1,
         ic0.2.2.2.2.2.1, ic0.2.2.2.2.2.2.1, orig.2.2.2.2.2.2.2) := by
  funext arg
  rcases arg with ⟨ic, fl, pc, mmuL, b, t, ⟨⟩⟩
  have h := icacheLookupFn_decode_fields_eq ic fl 0#1 pc 0#32
    mmuL ICache.ICacheMmuLatch.default b (QVec.replicate 4 0#64) t (QVec.replicate 4 0#22)
  dsimp only [evalQFns] at h ⊢
  rcases h1 : (ICache.icacheLookupFn QType.interp QType.interpFn).interp
      (ic, fl, pc, mmuL, b, t, ()) with ⟨o0, o1, o2, o3, o4, o5, o6, oTail⟩
  rw [h1] at h
  dsimp only at h
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

/-- `Core.stepCpuAclk`'s `dbgTap.{fetch, pipe}` depend ONLY on public `CorePubStateEqNS` state
(completely independent of `inp`, secret registers, and secret memory)! -/
theorem stepCpuAclk_dbgTap_pub_eq
    {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ env₂ : Bao1xBusEnvState}
    (hPub : CorePubStateEqNS s₁ env₁ s₂ env₂) (inp₁ inp₂ : Core.CpuAclkIn.interp) :
    let o₁ := Core.combEval Core.stepCpuAclk (s₁.1, inp₁)
    let o₂ := Core.combEval Core.stepCpuAclk (s₂.1, inp₂)
    o₁.2.2.1.1 = o₂.2.2.1.1 ∧ o₁.2.2.1.2.1 = o₂.2.2.1.2.1 := by
  have hProj : ∀ (cpu : Core.CpuAclkState.interp) (inp : Core.CpuAclkIn.interp),
      let o := Core.combEval Core.stepCpuAclk (cpu, inp)
      let ic0 := evalQFns ICache.icacheLookupFn
        ((cpuICache cpu, 0#1, 0#32, ICache.ICacheMmuLatch.default,
          QVec.replicate 4 0#64, QVec.replicate 4 0#22, ()) : ICache.ICacheLookupIn.interp)
      o.2.2.1.1 =
        ((cpuDecomp cpu).2.2.1, (cpuDecomp cpu).2.2.2.2.2.1,
         (cpuFetch cpu).2.2.2.2.2.1.extractLsb' 1 1, (cpuFetch cpu).2.2.2.2.1,
         ic0.2.2.2.1, ic0.2.2.1.extractLsb' 16 2, ic0.2.2.2.2.1,
         ic0.2.2.2.2.2.2.1, ic0.2.2.2.2.2.1, ()) ∧
      o.2.2.1.2.1 =
        ((cpuStages cpu).1.2.2.2.2.1.2.2.2.2.2.2.2.1, (cpuStages cpu).1.2.1,
         (cpuStages cpu).1.1, (cpuStages cpu).2.2.1.1, (cpuStages cpu).2.1.1,
         (cpuFetch cpu).2.2.2.1, ()) := by
    intro cpu inp
    let ic0 := evalQFns ICache.icacheLookupFn
      ((cpuICache cpu, 0#1, 0#32, ICache.ICacheMmuLatch.default,
        QVec.replicate 4 0#64, QVec.replicate 4 0#22, ()) : ICache.ICacheLookupIn.interp)
    have hPipe : (Core.combEval Core.stepCpuAclk (cpu, inp)).2.2.1.2.1 =
        ((cpuStages cpu).1.2.2.2.2.1.2.2.2.2.2.2.2.1, (cpuStages cpu).1.2.1,
         (cpuStages cpu).1.1, (cpuStages cpu).2.2.1.1, (cpuStages cpu).2.1.1,
         (cpuFetch cpu).2.2.2.1, ()) := by
      dsimp only [Core.combEval, Core.stepCpuAclk]
      let P : CpuAclkStepOut.interp → Prop := fun o =>
        o.2.2.1.2.1 = ((cpuStages cpu).1.2.2.2.2.1.2.2.2.2.2.2.2.1, (cpuStages cpu).1.2.1,
          (cpuStages cpu).1.1, (cpuStages cpu).2.2.1.1, (cpuStages cpu).2.1.1,
          (cpuFetch cpu).2.2.2.1, ())
      change P _
      repeat (apply bindQFns_elim_cl; intro _)
      rfl
    have hFetch : (Core.combEval Core.stepCpuAclk (cpu, inp)).2.2.1.1 =
        ((cpuDecomp cpu).2.2.1, (cpuDecomp cpu).2.2.2.2.2.1,
         (cpuFetch cpu).2.2.2.2.2.1.extractLsb' 1 1, (cpuFetch cpu).2.2.2.2.1,
         ic0.2.2.2.1, ic0.2.2.1.extractLsb' 16 2, ic0.2.2.2.2.1,
         ic0.2.2.2.2.2.2.1, ic0.2.2.2.2.2.1, ()) := by
      dsimp only [Core.combEval, Core.stepCpuAclk]
      let P : CpuAclkStepOut.interp → Prop := fun o =>
        o.2.2.1.1 = ((cpuDecomp cpu).2.2.1, (cpuDecomp cpu).2.2.2.2.2.1,
          (cpuFetch cpu).2.2.2.2.2.1.extractLsb' 1 1, (cpuFetch cpu).2.2.2.2.1,
          ic0.2.2.2.1, ic0.2.2.1.extractLsb' 16 2, ic0.2.2.2.2.1,
          ic0.2.2.2.2.2.2.1, ic0.2.2.2.2.2.1, ())
      change P _
      apply bindQFns_elim_cl; intro _
      apply bindQFns_elim_cl; intro _
      apply bindQFns_elim_cl; intro _
      rw [FastWf.bindQFns_interp, icacheLookupFn_eq_constDecode]
      repeat (apply bindQFns_elim_cl; intro _)
      rfl
    exact ⟨hFetch, hPipe⟩
  have h1 := hProj s₁.1 inp₁
  have h2 := hProj s₂.1 inp₂
  dsimp only at h1 h2 ⊢
  have hS := hPub.stagesEq
  have hExCtrlQ : (cpuStages s₁.1).1.2.2.2.2.1 = (cpuStages s₂.1).1.2.2.2.2.1 := by
    have h0 := congrArg StageRegs.ExCtrlRec.toQ hS.1.2.2.2.2
    dsimp only [StageRegs.PipeStagesStateRec.ofQ, StageRegs.ExStageRec.ofQ] at h0
    rwa [StageRegs.ExCtrlRec.toQ_ofQ, StageRegs.ExCtrlRec.toQ_ofQ] at h0
  have hExV : (cpuStages s₁.1).1.1 = (cpuStages s₂.1).1.1 := hS.1.1
  have hExPc : (cpuStages s₁.1).1.2.1 = (cpuStages s₂.1).1.2.1 := hS.1.2.1
  have hMemV : (cpuStages s₁.1).2.1.1 = (cpuStages s₂.1).2.1.1 := hS.2.1.1
  have hWbV : (cpuStages s₁.1).2.2.1.1 = (cpuStages s₂.1).2.2.1.1 := hS.2.2.1.1
  rw [h1.1, h2.1, h1.2, h2.2, hPub.decompEq, hPub.fetchEq, hPub.icacheEq,
      hExCtrlQ, hExPc, hExV, hWbV, hMemV]
  exact ⟨rfl, rfl⟩

private theorem stepDebugAclk_pubEq_of_cpu
    {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ env₂ : Bao1xBusEnvState}
    (hPub : CorePubStateEqNS s₁ env₁ s₂ env₂)
    {d₁ d₂ : Debug.DebugAclkState.interp}
    (hDPub : DebugAclkPubEq d₁ d₂) (hIdle : DebugAclkIdle d₁)
    (rst dbgRst : BitVec 1) (fcc : Debug.ToggleSyncSrcState.interp)
    (ci₁ ci₂ : Core.CpuAclkIn.interp) :
    let (_, _, dbgTap₁, decStuck₁, decFiring₁, ()) := Core.combEval Core.stepCpuAclk (s₁.1, ci₁)
    let (_, _, dbgTap₂, decStuck₂, decFiring₂, ()) := Core.combEval Core.stepCpuAclk (s₂.1, ci₂)
    DebugAclkPubEq
      (Core.combEval Debug.stepDebugAclk
        (d₁, (rst, dbgRst, fcc, dbgTap₁, decStuck₁, decFiring₁, ()))).1
      (Core.combEval Debug.stepDebugAclk
        (d₂, (rst, dbgRst, fcc, dbgTap₂, decStuck₂, decFiring₂, ()))).1 := by
  have hTap := stepCpuAclk_dbgTap_pub_eq hPub ci₁ ci₂
  dsimp only at hTap ⊢
  generalize hO1 : Core.combEval Core.stepCpuAclk (s₁.1, ci₁) = o₁ at hTap ⊢
  generalize hO2 : Core.combEval Core.stepCpuAclk (s₂.1, ci₂) = o₂ at hTap ⊢
  rcases o₁ with ⟨_, _, ⟨f1, p1, wb1, ⟨⟩⟩, ds1, df1, ⟨⟩⟩
  rcases o₂ with ⟨_, _, ⟨f2, p2, wb2, ⟨⟩⟩, ds2, df2, ⟨⟩⟩
  dsimp only at hTap ⊢
  rw [← hTap.1, ← hTap.2]
  exact stepDebugAclk_pubEq hDPub hIdle rst dbgRst fcc f1 p1 wb1 wb2 ds1 ds2 df1 df2

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **Speculative-Shadow-Safe 3-Clock-Domain `VexCore` Public Equivalence (`VexPubStateEqNS`):**
Inductively preserved on EVERY `VexCoreBusStep` cycle (excluding secret registers, `dcacheData`,
`extMem`, `MulDiv`/`AesZkn`, AXI data payloads, AND `DebugPluginState.busReadDataReg`!). -/
structure VexPubStateEqNS (s₁ : CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env₁ : Bao1xBusEnvState)
    (s₂ : CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env₂ : Bao1xBusEnvState) : Prop where
  corePub      : CorePubStateEqNS (qget(s₁.1 .cpuAclk), s₁.2) env₁ (qget(s₂.1 .cpuAclk), s₂.2) env₂
  debugAclkPub : DebugAclkPubEq qget(s₁.1 .debugAclk) qget(s₂.1 .debugAclk)
  jtagTckPosEq : qget(s₁.1 .jtagTckPos) = qget(s₂.1 .jtagTckPos)
  jtagTckNegEq : qget(s₁.1 .jtagTckNeg) = qget(s₂.1 .jtagTckNeg)

theorem VexPubStateEq.toNS {s₁ s₂ : CoreInv.CoreWithRams Core.VexCoreState.interp}
    {env₁ env₂ : Bao1xBusEnvState} (h : VexPubStateEq s₁ env₁ s₂ env₂) :
    VexPubStateEqNS s₁ env₁ s₂ env₂ where
  corePub      := h.corePub.toNS
  debugAclkPub := DebugAclkPubEq.of_eq h.debugAclkEq
  jtagTckPosEq := h.jtagTckPosEq
  jtagTckNegEq := h.jtagTckNegEq

private theorem stepCpuAclk_execEbreak_eq
    {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ env₂ : Bao1xBusEnvState}
    (hPub : CorePubStateEqNS s₁ env₁ s₂ env₂) (ci₁ ci₂ : Core.CpuAclkIn.interp) :
    qget((Core.combEval Core.stepCpuAclk (s₁.1, ci₁)) .dbgTap.pipe.execEbreak) =
    qget((Core.combEval Core.stepCpuAclk (s₂.1, ci₂)) .dbgTap.pipe.execEbreak) :=
  congrArg (fun x : Debug.DebugPipeCtrlIn.interp => x.1)
    (stepCpuAclk_dbgTap_pub_eq hPub ci₁ ci₂).2

private theorem qVexRiscvCore_stepFn_nonCpu_projs
    (cpuSt : Core.CpuAclkState.interp) (dbgSt : Debug.DebugAclkState.interp)
    (tpSt : Debug.JtagTckPosState.interp) (tnSt : Debug.JtagTckNegState.interp)
    (tkP tkN r dr : BitVec 1) (rv irq : BitVec 32)
    (jt : Debug.JtagDataPinsIn.interp) (ib : Core.IBusMemRspIn.interp)
    (db : Core.DBusAxiRspIn.interp) (sr : Core.CacheSramRdIn.interp) :
    let st : Core.VexCoreState.interp := (cpuSt, dbgSt, tpSt, tnSt, ())
    let inp : Core.VexCoreIn.interp :=
      ((tkP, tkN, 1#1, ()), r, dr, rv, irq, jt, ib, db, sr, ())
    let _st' := (Core.qVexRiscvCore.stepFn st inp).1
    let dbgM := Core.combEval Debug.debugAclkMooreOut dbgSt
    let cpuOut := Core.combEval Core.stepCpuAclk
      (cpuSt, (r, rv, irq, ib, db, sr, dbgM, tnSt.1, ()))
    qget(_st'.debugAclk) =
      (Core.combEval Debug.stepDebugAclk
        (dbgSt, (r, dr, tpSt.2.1, cpuOut.2.2.1, cpuOut.2.2.2.1, cpuOut.2.2.2.2.1, ()))).1 ∧
    qget(_st'.jtagTckPos) =
      (if (tkP != 0#1) = true then
         Core.combEval Debug.stepJtagTckPos (tpSt, (jt, dbgM.2.2.2.2.2.1, ()))
       else tpSt) ∧
    qget(_st'.jtagTckNeg) =
      (if (tkN != 0#1) = true then Core.combEval Debug.stepJtagTckNeg (tnSt, (tpSt.1, ()))
       else tnSt) := by
  dsimp only [QSeqModule.stepFn, Core.qVexRiscvCore, mkSeq, Core.combEval]
  repeat rw [FastWf.bindQFns_interp]
  generalize (Debug.debugAclkMooreOut.body QType.interp QType.interpFn).interp = fDbgM
  generalize (Core.stepCpuAclk.body QType.interp QType.interpFn).interp = fCpu
  generalize (Debug.stepDebugAclk.body QType.interp QType.interpFn).interp = fDbgA
  generalize (Debug.stepJtagTckPos.body QType.interp QType.interpFn).interp = fTckP
  generalize (Debug.stepJtagTckNeg.body QType.interp QType.interpFn).interp = fTckN
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QExpr.btrue, QExpr.bfalse]
  exact ⟨rfl, rfl, rfl⟩

theorem vexCore_step_nonCpu_pubEq
    {s₁ s₂ : CoreInv.CoreWithRams Core.VexCoreState.interp}
    {env₁ env₂ : Bao1xBusEnvState}
    (hPub : VexPubStateEqNS s₁ env₁ s₂ env₂)
    (hIdle₁ : DebugAclkIdle qget(s₁.1 .debugAclk))
    {e₁ e₂ : Core.VexCoreIn.interp}
    (hTicks : qget(e₁.ticks) = qget(e₂.ticks))
    (hTick₁ : qget(e₁.ticks.tickAclkPos) = 1#1)
    (hRst : qget(e₁.rst) = qget(e₂.rst))
    (hDbgRst : qget(e₁.debugReset) = qget(e₂.debugReset))
    (hJtag : qget(e₁.jtag) = qget(e₂.jtag)) :
    let _st₁' := (Core.qVexRiscvCore.stepFn s₁.1 e₁).1
    let _st₂' := (Core.qVexRiscvCore.stepFn s₂.1 e₂).1
    DebugAclkPubEq qget(_st₁'.debugAclk) qget(_st₂'.debugAclk) ∧
    qget(_st₁'.jtagTckPos) = qget(_st₂'.jtagTckPos) ∧
    qget(_st₁'.jtagTckNeg) = qget(_st₂'.jtagTckNeg) := by
  rcases s₁ with ⟨⟨cpu1, dbg1, tp1, tn1, ⟨⟩⟩, ram1⟩
  rcases s₂ with ⟨⟨cpu2, dbg2, tp2, tn2, ⟨⟩⟩, ram2⟩
  rcases e₁ with ⟨⟨tkP1, tkN1, tkA1, ⟨⟩⟩, r1, dr1, rv1, irq1, j1, ib1, db1, sr1, ⟨⟩⟩
  rcases e₂ with ⟨⟨tkP2, tkN2, tkA2, ⟨⟩⟩, r2, dr2, rv2, irq2, j2, ib2, db2, sr2, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hTicks hTick₁ hRst hDbgRst hJtag
  injection hTicks with hTkP hTicks; injection hTicks with hTkN hTicks
  injection hTicks with hTkA _
  subst hTkP hTkN hTkA hTick₁ hRst hDbgRst hJtag
  have hP1 := qVexRiscvCore_stepFn_nonCpu_projs
    cpu1 dbg1 tp1 tn1 tkP1 tkN1 r1 dr1 rv1 irq1 j1 ib1 db1 sr1
  have hP2 := qVexRiscvCore_stepFn_nonCpu_projs
    cpu2 dbg2 tp2 tn2 tkP1 tkN1 r1 dr1 rv2 irq2 j1 ib2 db2 sr2
  have hDbgEq : Core.combEval Debug.debugAclkMooreOut dbg1 =
                Core.combEval Debug.debugAclkMooreOut dbg2 := hPub.debugAclkPub.moore_eq
  have hP : tp1 = tp2 := hPub.jtagTckPosEq
  have hN : tn1 = tn2 := hPub.jtagTckNegEq
  have hR : (Core.combEval Debug.debugAclkMooreOut dbg1).2.2.2.2.2.1 =
            (Core.combEval Debug.debugAclkMooreOut dbg2).2.2.2.2.2.1 :=
    congrArg (fun m : Debug.DebugAclkMooreOut.interp => m.2.2.2.2.2.1) hDbgEq
  have hFccSrc : tp1.2.1 = tp2.2.1 := congrArg (fun x : Debug.JtagTckPosState.interp => x.2.1) hP
  refine ⟨?_, ?_, ?_⟩
  · rw [hP1.1, hP2.1, hFccSrc]
    have hTap := stepCpuAclk_dbgTap_pub_eq hPub.corePub
      (r1, rv1, irq1, ib1, db1, sr1, Core.combEval Debug.debugAclkMooreOut dbg1, tn1.1, ())
      (r1, rv2, irq2, ib2, db2, sr2, Core.combEval Debug.debugAclkMooreOut dbg2, tn2.1, ())
    dsimp only [QPath.get, QType.structGetAt] at hTap ⊢
    generalize Core.combEval Core.stepCpuAclk
      (cpu1, (r1, rv1, irq1, ib1, db1, sr1, Core.combEval Debug.debugAclkMooreOut dbg1, tn1.1, ()))
      = o1 at hTap ⊢
    generalize Core.combEval Core.stepCpuAclk
      (cpu2, (r1, rv2, irq2, ib2, db2, sr2, Core.combEval Debug.debugAclkMooreOut dbg2, tn2.1, ()))
      = o2 at hTap ⊢
    rcases o1 with ⟨_, _, ⟨f1, p1, wb1, ⟨⟩⟩, ds1, df1, ⟨⟩⟩
    rcases o2 with ⟨_, _, ⟨f2, p2, wb2, ⟨⟩⟩, ds2, df2, ⟨⟩⟩
    dsimp only at hTap ⊢
    rw [← hTap.1, ← hTap.2]
    exact stepDebugAclk_pubEq hPub.debugAclkPub hIdle₁ r1 dr1 tp2.2.1 f1 p1 wb1 wb2 ds1 ds2 df1 df2
  · rw [hP1.2.1, hP2.2.1, hP, hR]
  · rw [hP1.2.2, hP2.2.2, hP, hN]

/-- **Speculative-Shadow-Safe 3-Clock-Domain `VexCoreBusStep` 1-Cycle CT Lockstep
(`vexCoreBusStep_pubStateEqNS_lockstep`):**
Preserves FULL `VexPubStateEqNS`, `DebugAclkIdle`, `ptw.rsp.valid = 0#1`, and bit-exact
`coreTimingObsOfCoreOut` across arbitrary secret registers, `dcacheData`, and `extMem` —
requiring `hExLeakNS` ONLY on non-speculative `ex` instructions! -/
theorem vexCoreBusStep_pubStateEqNS_lockstep
    {s₁ s₁' s₂ s₂' : CoreInv.CoreWithRams Core.VexCoreState.interp}
    {env₁ env₁' env₂ env₂' : Bao1xBusEnvState}
    {inp₁ inp₂ : Core.VexCoreIn.interp}
    (hPub : VexPubStateEqNS s₁ env₁ s₂ env₂)
    (hIdle₁ : DebugAclkIdle qget(s₁.1 .debugAclk))
    (hBare₁ : CoreBareMModeInv (qget(s₁.1 .cpuAclk), s₁.2))
    (hBare₂ : CoreBareMModeInv (qget(s₂.1 .cpuAclk), s₂.2))
    (hPtwRsp0 : qget((cpuMmu qget(s₁.1 .cpuAclk)) .ptw.rsp.valid) = 0#1)
    (hTicks : qget(inp₁.ticks) = qget(inp₂.ticks))
    (hTick₁ : qget(inp₁.ticks.tickAclkPos) = 1#1)
    (hFcc₁ :
      qget(s₁.1 .jtagTckPos.flowCcSrc.target) = qget(s₁.1 .debugAclk.jtagAclk.flowCcDst.buf0))
    (hNoEb₁ :
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)
      let effIn := feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁ inp₁)
      let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := effIn
      qget((Core.combEval Core.stepCpuAclk
        (qget(s₁.1 .cpuAclk),
          (rst, rv, irq, ib, db, sr, dbgMoore, qget(s₁.1 .jtagTckNeg.tdoReg), ())))
        .dbgTap.pipe.execEbreak) = 0#1)
    (hRst₁ : qget(inp₁.rst) = 0#1) (hRst₂ : qget(inp₂.rst) = 0#1)
    (hDbgRst : qget(inp₁.debugReset) = qget(inp₂.debugReset))
    (hRv : qget(inp₁.externalResetVector) = qget(inp₂.externalResetVector))
    (hIrq : qget(inp₁.extIrq) = qget(inp₂.extIrq))
    (hJtag : qget(inp₁.jtag) = qget(inp₂.jtag))
    (hRdw :
      let out₁ := (Core.qVexRiscvCore.stepFn s₁.1
        (feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁ inp₁))).2
      PublicSramRdwAgree s₁'.2 s₂'.2 (CoreBridge.projCmdsFromCoreOut out₁))
    (hExBare :
      let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₁.1 .cpuAclk))).ex
      ex.valid = 1#1 →
        ex.ctrl.mem.isCsr = 0#1 ∧ ex.ctrl.memMgmt = 0#1 ∧
        (ex.ctrl.mem.wb.memEn = 1#1 → ex.ctrl.aluCtrl = AluCtrl.addSub.toQ))
    (hMemBare :
      let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₁.1 .cpuAclk))).mem
      mem.valid = 1#1 → mem.ctrl.wb.memEn = 1#1 →
        mem.ctrl.isCsr = 0#1 ∧ mem.ctrl.isDiv = 0#1 ∧
        mem.ctrl.shiftCtrl = ShiftCtrl.disable.toQ)
    (hExLeakNS :
      let mem₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₁.1 .cpuAclk))).mem
      let ex₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₁.1 .cpuAclk))).ex
      let ex₂ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s₂.1 .cpuAclk))).ex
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
    (hStep₁ : VexCoreBusStep s₁ env₁ inp₁ s₁' env₁')
    (hStep₂ : VexCoreBusStep s₂ env₂ inp₂ s₂' env₂') :
    let out₁ := (Core.qVexRiscvCore.stepFn s₁.1
      (feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁ inp₁))).2
    let out₂ := (Core.qVexRiscvCore.stepFn s₂.1
      (feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂ inp₂))).2
    VexPubStateEqNS s₁' env₁' s₂' env₂' ∧
    DebugAclkIdle qget(s₁'.1 .debugAclk) ∧ DebugAclkIdle qget(s₂'.1 .debugAclk) ∧
    qget((cpuMmu qget(s₁'.1 .cpuAclk)) .ptw.rsp.valid) = 0#1 ∧
    coreTimingObsOfCoreOut qget(s₁.1 .cpuAclk) out₁ =
    coreTimingObsOfCoreOut qget(s₂.1 .cpuAclk) out₂ := by
  have hIdle₂ : DebugAclkIdle qget(s₂.1 .debugAclk) := hPub.debugAclkPub.idle_of_left hIdle₁
  have hTick₂ : qget(inp₂.ticks.tickAclkPos) = 1#1 :=
    (congrArg (fun x => x.2.2.1) hTicks).symm.trans hTick₁
  have hFcc₂ :
      qget(s₂.1 .jtagTckPos.flowCcSrc.target) = qget(s₂.1 .debugAclk.jtagAclk.flowCcDst.buf0) := by
    have hT := congrArg (fun x : Debug.JtagTckPosState.interp => x.2.1.1) hPub.jtagTckPosEq
    have hD := congrArg (fun x => x.2.1.1.1) hPub.debugAclkPub.2.2.2
    exact hT.symm.trans (hFcc₁.trans hD)
  have hNoEb₂ :
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(s₂.1 .debugAclk)
      let effIn := feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂ inp₂)
      let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := effIn
      qget((Core.combEval Core.stepCpuAclk
        (qget(s₂.1 .cpuAclk),
          (rst, rv, irq, ib, db, sr, dbgMoore, qget(s₂.1 .jtagTckNeg.tdoReg), ())))
        .dbgTap.pipe.execEbreak) = 0#1 :=
    (stepCpuAclk_execEbreak_eq hPub.corePub _ _).symm.trans hNoEb₁
  have hDec₁ := vexCoreBusStep_to_coreBusStep_of_debugIdle s₁ s₁' env₁ env₁' inp₁
    hIdle₁ hTick₁ hFcc₁ hNoEb₁ hStep₁
  have hDec₂ := vexCoreBusStep_to_coreBusStep_of_debugIdle s₂ s₂' env₂ env₂' inp₂
    hIdle₂ hTick₂ hFcc₂ hNoEb₂ hStep₂
  have hNonCpu := vexCore_step_nonCpu_pubEq hPub hIdle₁
    (e₁ := feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁ inp₁))
    (e₂ := feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂ inp₂))
    (by rcases inp₁ with ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩
        rcases inp₂ with ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩; exact hTicks)
    (by rcases inp₁ with ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩; exact hTick₁)
    (by rcases inp₁ with ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩
        rcases inp₂ with ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩; exact hRst₁.trans hRst₂.symm)
    (by rcases inp₁ with ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩
        rcases inp₂ with ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩; exact hDbgRst)
    (by rcases inp₁ with ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩
        rcases inp₂ with ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩; exact hJtag)
  have hDbgN : DebugAclkPubEq qget(s₁'.1 .debugAclk) qget(s₂'.1 .debugAclk) := by
    rw [hStep₁.1.1, hStep₂.1.1]; exact hNonCpu.1
  have hTckPosN : qget(s₁'.1 .jtagTckPos) = qget(s₂'.1 .jtagTckPos) := by
    rw [hStep₁.1.1, hStep₂.1.1]; exact hNonCpu.2.1
  have hTckNegN : qget(s₁'.1 .jtagTckNeg) = qget(s₂'.1 .jtagTckNeg) := by
    rw [hStep₁.1.1, hStep₂.1.1]; exact hNonCpu.2.2
  rcases inp₁ with ⟨t1, r1, dr1, rv1, irq1, j1, ib1, db1, sr1, ⟨⟩⟩
  rcases inp₂ with ⟨t2, r2, dr2, rv2, irq2, j2, ib2, db2, sr2, ⟨⟩⟩
  have hOutEq₁ :
      (Core.qVexRiscvCore.stepFn s₁.1
        (feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁
          (t1, r1, dr1, rv1, irq1, j1, ib1, db1, sr1, ())))).2 =
      (cpuAclkStepFn qget(s₁.1 .cpuAclk)
        (feedRamsToCpuAclk s₁.2 (feedCoreBusEnv env₁
          (r1, rv1, irq1, ib1, db1, sr1,
           Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk),
           qget(s₁.1 .jtagTckNeg.tdoReg), ())))).2 :=
    (CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu s₁.1
      (feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁
        (t1, r1, dr1, rv1, irq1, j1, ib1, db1, sr1, ())))
      hIdle₁ hTick₁ hFcc₁ hNoEb₁).2.2.1
  have hOutEq₂ :
      (Core.qVexRiscvCore.stepFn s₂.1
        (feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂
          (t2, r2, dr2, rv2, irq2, j2, ib2, db2, sr2, ())))).2 =
      (cpuAclkStepFn qget(s₂.1 .cpuAclk)
        (feedRamsToCpuAclk s₂.2 (feedCoreBusEnv env₂
          (r2, rv2, irq2, ib2, db2, sr2,
           Core.combEval Debug.debugAclkMooreOut qget(s₂.1 .debugAclk),
           qget(s₂.1 .jtagTckNeg.tdoReg), ())))).2 :=
    (CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu s₂.1
      (feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂
        (t2, r2, dr2, rv2, irq2, j2, ib2, db2, sr2, ())))
      hIdle₂ hTick₂ hFcc₂ hNoEb₂).2.2.1
  have hDbgEq : Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk) =
                Core.combEval Debug.debugAclkMooreOut qget(s₂.1 .debugAclk) :=
    hPub.debugAclkPub.moore_eq
  have hGod0 : (Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)).1.2.2.1 = 0#1 := by
    have hZ := hDec₁.2.1.1
    change (Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)).1 =
      (0#1, 0#1, 0#1, 0#1, 0#1, ()) at hZ
    rw [hZ]
  have hCore := coreBusStep_pubStateEqNS_lockstep hPub.corePub hBare₁ hBare₂ hPtwRsp0
    hRst₁ hRst₂ hRv hIrq hDbgEq hGod0 (by rw [← hOutEq₁]; exact hRdw)
    hExBare hMemBare hExLeakNS hDec₁.2.2 hDec₂.2.2
  refine ⟨⟨hCore.1, hDbgN, hTckPosN, hTckNegN⟩, hDec₁.1, hDec₂.1, hCore.2.1, ?_⟩
  rw [hOutEq₁, hOutEq₂]
  exact hCore.2.2


/-! ## 2. Whole-Chip `11,548`-FF CT Lockstep (`ChipPubStateEqNS`) -/

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **Speculative-Shadow-Safe Whole-Chip Public Microarchitectural Equivalence
(`ChipPubStateEqNS`):**
Couples two full `11,548`-FF `Baochip1xState × ChipRams18` executions with their external chip bus
environments `(env₁, env₂)` and `ChipM2FabricCoupled` core-interface environments
`(coreEnv₁, coreEnv₂)`, allowing ARBITRARILY DIFFERENT secret registers, `dcacheData` SRAMs,
`extMem` data bytes, `DebugPluginState.busReadDataReg`, AXI `W`/`R` data words, and `cacheSrams`
ATPG shadow flops! -/
structure ChipPubStateEqNS
    (s₁ : Baochip1xState.interp × ChipRams18) (env₁ coreEnv₁ : Bao1xBusEnvState)
    (s₂ : Baochip1xState.interp × ChipRams18) (env₂ coreEnv₂ : Bao1xBusEnvState) : Prop where
  vexPub     : VexPubStateEqNS (qget(s₁.1 .vexCore), s₁.2.cache) coreEnv₁
                               (qget(s₂.1 .vexCore), s₂.2.cache) coreEnv₂
  socPub     : SocPubEq qget(s₁.1 .soc) qget(s₂.1 .soc)
  mboxRamsEq : s₁.2.mbox = s₂.2.mbox
  chipEnvPub : BusEnvChipPubEq env₁ env₂

/-- Lift exact `ChipPubStateEq` (when `coreEnv = env`, mailbox SRAMs agree, and `rRem`/`rId`/`bId`
agree) into `ChipPubStateEqNS`. -/
theorem ChipPubStateEq.toNS
    {s₁ s₂ : Baochip1xState.interp × ChipRams18} {env₁ env₂ : Bao1xBusEnvState}
    (h : ChipPubStateEq s₁ env₁ s₂ env₂)
    (hMbox : s₁.2.mbox = s₂.2.mbox)
    (hRRem : env₁.rRem = env₂.rRem) (hRId : env₁.rId = env₂.rId) (hBId : env₁.bId = env₂.bId) :
    ChipPubStateEqNS s₁ env₁ env₁ s₂ env₂ env₂ where
  vexPub     := h.vexPub.toNS
  socPub     := SocPubEq.of_eq h.socEq
  mboxRamsEq := hMbox
  chipEnvPub := ⟨h.vexPub.corePub.busEnvEq, hRRem, hRId, hBId⟩

/-- Public external chip-pin agreement across two `Baochip1xSiliconWrapIn` cycles (excludes the bus
and SRAM `qa` pins overwritten by `feedChipRams18` and `feedChipBusEnv`). -/
@[expose] def ChipPubPinsEq (w₁ w₂ : Baochip1xSiliconWrapIn.interp) : Prop :=
  qget(w₁.func.jtag) = qget(w₂.func.jtag) ∧
  qget(w₁.func.pAxiRsp) = qget(w₂.func.pAxiRsp) ∧
  qget(w₁.func.irqBanks) = qget(w₂.func.irqBanks) ∧
  qget(w₁.func.extMbox) = qget(w₂.func.extMbox) ∧
  qget(w₁.func.defaultUser) = qget(w₂.func.defaultUser) ∧
  qget(w₁.func.defaultMm) = qget(w₂.func.defaultMm) ∧
  qget(w₁.func.trimmingReset) = qget(w₂.func.trimmingReset) ∧
  qget(w₁.func.mboxSramExt.aclk) = qget(w₂.func.mboxSramExt.aclk) ∧
  qget(w₁.func.mboxSramExt.sramTrm) = qget(w₂.func.mboxSramExt.sramTrm) ∧
  qget(w₁.func.mboxSramExt.cmBist) = qget(w₂.func.mboxSramExt.cmBist) ∧
  qget(w₁.func.mboxSramExt.cmAtpg) = qget(w₂.func.mboxSramExt.cmAtpg) ∧
  qget(w₁.func.mboxSramExt.rbif0Ramclk) = qget(w₂.func.mboxSramExt.rbif0Ramclk) ∧
  qget(w₁.func.mboxSramExt.rbif0Ramclkb) = qget(w₂.func.mboxSramExt.rbif0Ramclkb) ∧
  qget(w₁.func.mboxSramExt.rbif0) = qget(w₂.func.mboxSramExt.rbif0) ∧
  qget(w₁.func.mboxSramExt.rbif1) = qget(w₂.func.mboxSramExt.rbif1)

theorem chipPubPinsEq_refl (w : Baochip1xSiliconWrapIn.interp) : ChipPubPinsEq w w :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Deterministic RDW resolution agreement on the `14` public chip SRAM macros (`12` public cache
SRAMs + `2` mailbox SRAMs, explicitly excluding the `4` secret `dcacheData` SRAMs!). -/
@[expose] def PublicChipSramRdwAgree (r₁' r₂' : ChipRams18) (cmd : ChipRams18Cmd) : Prop :=
  PublicSramRdwAgree r₁'.cache r₂'.cache cmd.cache ∧
  (∀ c : Fin 2, isRdwHazard (cmd.mbox c) → (r₁'.mbox c).rdReg = (r₂'.mbox c).rdReg)

private theorem qVexRiscvCore_stepFn_cpu_proj
    (st : Core.VexCoreState.interp) (inp : Core.VexCoreIn.interp)
    (hTick : qget(inp.ticks.tickAclkPos) = 1#1) :
    let dbgM := Core.combEval Debug.debugAclkMooreOut qget(st.debugAclk)
    let cpuIn : Core.CpuAclkIn.interp :=
      (qget(inp.rst), qget(inp.externalResetVector), qget(inp.extIrq), qget(inp.ibusRsp),
       qget(inp.dbusAxi), qget(inp.sramRd), dbgM, qget(st.jtagTckNeg.tdoReg), ())
    qget((Core.qVexRiscvCore.stepFn st inp).1 .cpuAclk) =
      (cpuAclkStepFn qget(st.cpuAclk) cpuIn).1 := by
  rcases st with ⟨cpuSt, dbgSt, tpSt, tnSt, ⟨⟩⟩
  rcases inp with ⟨⟨tkP, tkN, tkA, ⟨⟩⟩, r, dr, rv, irq, jt, ib, db, sr, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hTick
  subst hTick
  dsimp only [QSeqModule.stepFn, Core.qVexRiscvCore, mkSeq, cpuAclkStepFn, Core.combEval]
  repeat rw [FastWf.bindQFns_interp]
  generalize (Debug.debugAclkMooreOut.body QType.interp QType.interpFn).interp = fDbgM
  generalize (Core.stepCpuAclk.body QType.interp QType.interpFn).interp = fCpu
  generalize (Debug.stepDebugAclk.body QType.interp QType.interpFn).interp = fDbgA
  generalize (Debug.stepJtagTckPos.body QType.interp QType.interpFn).interp = fTckP
  generalize (Debug.stepJtagTckNeg.body QType.interp QType.interpFn).interp = fTckN
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QExpr.btrue, QExpr.bfalse]
  rfl

private theorem stepCpuAclk_dbusAxi_holds_s2m_of_not_ready
    (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (hRst : qget(inp.rst) = 0#1)
    (hS2mV : qget(st.dbusAxi.s2m.valid) = 1#1)
    (hForkA : qget(st.dbusAxi.forkAddrEn) = 1#1)
    (hInB : qget(st.dbusAxi.inBurst) = 0#1)
    (hNotRdy : (qget(st.dbusAxi.s2m.payload.wr) = 0#1 ∧ qget(inp.dbusAxi.arReady) = 0#1) ∨
               (qget(st.dbusAxi.s2m.payload.wr) = 1#1 ∧ qget(inp.dbusAxi.awReady) = 0#1)) :
    let _a' := qget((cpuAclkStepFn st inp).1 .dbusAxi)
    qget(_a'.s2m.valid) = 1#1 ∧ qget(_a'.s2m.payload.wr) = qget(st.dbusAxi.s2m.payload.wr) ∧
    qget(_a'.forkAddrEn) = 1#1 ∧ qget(_a'.inBurst) = 0#1 := by
  let inp0 : CpuAclkIn.interp := (0#1, inp.2)
  have hInp : inp = inp0 := Prod.ext hRst rfl
  obtain ⟨v⟩ := stepCpuAclk_ctView st inp0
  have hDbusN : cpuDbusAxi (cpuAclkStepFn st inp0).1 =
      DbusAxi.dbusAxiNext.eval (0#1, (cpuDbusAxi st, v.axiNextIn)) :=
    v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAxiInEq := v.hW4PrivMem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNR : (qget(st.dbusAxi.s2m.payload.wr) = 0#1 ∧ qget(v.axiNextIn.arReady) = 0#1) ∨
             (qget(st.dbusAxi.s2m.payload.wr) = 1#1 ∧ qget(v.axiNextIn.awReady) = 0#1) := by
    rw [hAxiInEq]; exact hNotRdy
  have hHold := dbusAxiNext_holds_s2m_of_not_ready (cpuDbusAxi st) v.axiNextIn
    hS2mV hForkA hInB hNR
  dsimp only at hHold ⊢
  rw [hInp, show qget((cpuAclkStepFn st inp0).1 .dbusAxi) =
    cpuDbusAxi (cpuAclkStepFn st inp0).1 from rfl, hDbusN]
  exact hHold

private theorem qVexRiscvCore_stepFn_dbusAxi_holds_s2m_of_not_ready
    (st : Core.VexCoreState.interp) (inp : Core.VexCoreIn.interp)
    (hTick : qget(inp.ticks.tickAclkPos) = 1#1)
    (hRst : qget(inp.rst) = 0#1)
    (hS2mV : qget(st.cpuAclk.dbusAxi.s2m.valid) = 1#1)
    (hForkA : qget(st.cpuAclk.dbusAxi.forkAddrEn) = 1#1)
    (hInB : qget(st.cpuAclk.dbusAxi.inBurst) = 0#1)
    (hNotRdy :
      (qget(st.cpuAclk.dbusAxi.s2m.payload.wr) = 0#1 ∧ qget(inp.dbusAxi.arReady) = 0#1) ∨
      (qget(st.cpuAclk.dbusAxi.s2m.payload.wr) = 1#1 ∧ qget(inp.dbusAxi.awReady) = 0#1)) :
    let _a' := qget((Core.qVexRiscvCore.stepFn st inp).1 .cpuAclk.dbusAxi)
    qget(_a'.s2m.valid) = 1#1 ∧
    qget(_a'.s2m.payload.wr) = qget(st.cpuAclk.dbusAxi.s2m.payload.wr) ∧
    qget(_a'.forkAddrEn) = 1#1 ∧ qget(_a'.inBurst) = 0#1 := by
  have hCpu := qVexRiscvCore_stepFn_cpu_proj st inp hTick
  have hStep := stepCpuAclk_dbusAxi_holds_s2m_of_not_ready qget(st.cpuAclk)
    (qget(inp.rst), qget(inp.externalResetVector), qget(inp.extIrq), qget(inp.ibusRsp),
     qget(inp.dbusAxi), qget(inp.sramRd),
     Core.combEval Debug.debugAclkMooreOut qget(st.debugAclk), qget(st.jtagTckNeg.tdoReg), ())
    hRst hS2mV hForkA hInB hNotRdy
  have hSub : qget((Core.qVexRiscvCore.stepFn st inp).1 .cpuAclk.dbusAxi) =
      qget((cpuAclkStepFn qget(st.cpuAclk)
        (qget(inp.rst), qget(inp.externalResetVector), qget(inp.extIrq), qget(inp.ibusRsp),
         qget(inp.dbusAxi), qget(inp.sramRd),
         Core.combEval Debug.debugAclkMooreOut qget(st.debugAclk),
         qget(st.jtagTckNeg.tdoReg), ())).1 .dbusAxi) :=
    congrArg (fun c : CpuAclkState.interp => qget(c.dbusAxi)) hCpu
  dsimp only at hStep ⊢; rw [hSub]; exact hStep

private theorem vexCoreMooreOut_pub_eq
    {c₁ c₂ : CpuAclkState.interp} {r₁ r₂ : CacheRams16} {e₁ e₂ : Bao1xBusEnvState}
    (hPub : CorePubStateEqNS (c₁, r₁) e₁ (c₂, r₂) e₂) {g₁ g₂ : BitVec 1} (hG : g₁ = g₂) :
    (Core.vexCoreMooreOut (var := QType.interp) (fn := QType.interpFn) (.var c₁) (.var g₁)).interp =
    (Core.vexCoreMooreOut (var := QType.interp) (fn := QType.interpFn) (.var c₂) (.var g₂)).interp
    := by
  subst hG
  have hEnvCtrl : qget(c₁.stages.ex.ctrl.mem.wb.envCtrl) =
      qget(c₂.stages.ex.ctrl.mem.wb.envCtrl) :=
    congrArg (fun c : StageRegs.ExCtrlRec => c.mem.wb.envCtrl) hPub.stagesEq.1.2.2.2.2
  have hForm : ∀ (c : CpuAclkState.interp),
      (Core.vexCoreMooreOut (var := QType.interp) (fn := QType.interpFn)
        (.var c) (.var g₁)).interp =
      let fn := fun (cs : CsrTrap.CsrTrapState.interp) (ic : ICache.ICacheState.interp)
          (exV : BitVec 1) (envC : BitVec 3) =>
        (Core.vexCoreMooreOut (var := QType.interp) (fn := QType.interpFn)
          (.var (c.1, c.2.1,
            ((exV, c.2.2.1.1.2.1, c.2.2.1.1.2.2.1, c.2.2.1.1.2.2.2.1,
              (((envC, c.2.2.1.1.2.2.2.2.1.1.1.2), c.2.2.1.1.2.2.2.2.1.1.2),
               c.2.2.1.1.2.2.2.2.1.2), c.2.2.1.1.2.2.2.2.2),
             c.2.2.1.2),
            c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, cs, c.2.2.2.2.2.2.2.1, ic,
            c.2.2.2.2.2.2.2.2.2)) (.var g₁)).interp
      fn qget(c.csrTrap) qget(c.icache) qget(c.stages.ex.valid)
         qget(c.stages.ex.ctrl.mem.wb.envCtrl) := fun _ => rfl
  have hIndep : ∀ (c1 c2 : CpuAclkState.interp) (cs : CsrTrap.CsrTrapState.interp)
      (ic : ICache.ICacheState.interp) (exV : BitVec 1) (envC : BitVec 3),
      (Core.vexCoreMooreOut (var := QType.interp) (fn := QType.interpFn)
        (.var (c1.1, c1.2.1,
          ((exV, c1.2.2.1.1.2.1, c1.2.2.1.1.2.2.1, c1.2.2.1.1.2.2.2.1,
            (((envC, c1.2.2.1.1.2.2.2.2.1.1.1.2), c1.2.2.1.1.2.2.2.2.1.1.2),
             c1.2.2.1.1.2.2.2.2.1.2), c1.2.2.1.1.2.2.2.2.2),
           c1.2.2.1.2),
          c1.2.2.2.1, c1.2.2.2.2.1, c1.2.2.2.2.2.1, cs, c1.2.2.2.2.2.2.2.1, ic,
          c1.2.2.2.2.2.2.2.2.2)) (.var g₁)).interp =
      (Core.vexCoreMooreOut (var := QType.interp) (fn := QType.interpFn)
        (.var (c2.1, c2.2.1,
          ((exV, c2.2.2.1.1.2.1, c2.2.2.1.1.2.2.1, c2.2.2.1.1.2.2.2.1,
            (((envC, c2.2.2.1.1.2.2.2.2.1.1.1.2), c2.2.2.1.1.2.2.2.2.1.1.2),
             c2.2.2.1.1.2.2.2.2.1.2), c2.2.2.1.1.2.2.2.2.2),
           c2.2.2.1.2),
          c2.2.2.2.1, c2.2.2.2.2.1, c2.2.2.2.2.2.1, cs, c2.2.2.2.2.2.2.2.1, ic,
          c2.2.2.2.2.2.2.2.2.2)) (.var g₁)).interp := fun _ _ _ _ _ _ => rfl
  rw [hForm c₁, hForm c₂]
  dsimp only
  rw [show qget(c₁.csrTrap) = qget(c₂.csrTrap) from hPub.csrTrapEq,
      show qget(c₁.icache) = qget(c₂.icache) from hPub.icacheEq,
      show qget(c₁.stages.ex.valid) = qget(c₂.stages.ex.valid) from hPub.stagesEq.1.1,
      hEnvCtrl]
  exact hIndep c₁ c₂ _ _ _ _

private theorem busEnvChipPubEq_m2_and_ibus
    {e₁ e₂ : Bao1xBusEnvState} (h : BusEnvChipPubEq e₁ e₂) :
    e₁.m2WrIn = e₂.m2WrIn ∧
    qget(e₁.m2RdIn.arready) = qget(e₂.m2RdIn.arready) ∧
    qget(e₁.m2RdIn.rid) = qget(e₂.m2RdIn.rid) ∧
    qget(e₁.m2RdIn.rresp) = qget(e₂.m2RdIn.rresp) ∧
    qget(e₁.m2RdIn.rlast) = qget(e₂.m2RdIn.rlast) ∧
    qget(e₁.m2RdIn.ruser) = qget(e₂.m2RdIn.ruser) ∧
    qget(e₁.m2RdIn.rvalid) = qget(e₂.m2RdIn.rvalid) ∧
    qget(e₁.ibusRsp.rspValid) = qget(e₂.ibusRsp.rspValid) ∧
    e₁.ibusMon = e₂.ibusMon := by
  rcases h with ⟨⟨_, hBa, hBaP, _, _, hRv, _, hBv, _⟩, hRRem, hRId, hBId⟩
  refine ⟨?_, rfl, hRId, rfl, ?_, rfl, hRv, ?_, ?_⟩
  · unfold Bao1xBusEnvState.m2WrIn; rw [hBId, hBv]
  · change (if e₁.rRem == 0#8 then 1#1 else 0#1) = (if e₂.rRem == 0#8 then 1#1 else 0#1)
    rw [hRRem]
  · change (if e₁.burstActive then 1#1 else 0#1) = (if e₂.burstActive then 1#1 else 0#1)
    rw [hBa]
  · unfold Bao1xBusEnvState.ibusMon
    cases hB1 : e₁.burstActive
    · have hB2 : e₂.burstActive = false := hBa.symm.trans hB1
      simp [hB2]
    · have hB2 : e₂.burstActive = true := hBa.symm.trans hB1
      have hBi : e₁.beatIdx = e₂.beatIdx := (hBaP hB1).2
      simp [hB2, hBi]

private theorem baochip1x_soc_pubEq_step_aux
    {st₁ st₂ : Baochip1xState.interp} {rams₁ rams₂ : ChipRams18}
    {env₁ coreEnv₁ env₂ coreEnv₂ : Bao1xBusEnvState}
    {w₁ w₂ : Baochip1xSiliconWrapIn.interp}
    (hPub : ChipPubStateEqNS (st₁, rams₁) env₁ coreEnv₁ (st₂, rams₂) env₂ coreEnv₂)
    (hCbInv₁ : CrossbarChipInv qget(st₁.vexCore.cpuAclk.dbusAxi) qget(st₁.soc.crossbar))
    (hClean₁ : Bao1xCleanPins w₁) (hClean₂ : Bao1xCleanPins w₂)
    (hPinsEq : ChipPubPinsEq w₁ w₂)
    (hAwM2₁ :
      let _ao := combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi)
      qget(_ao.axiAw.valid) = 1#1 → InM2Addr qget(_ao.axiAw.addr)) :
    let _eff₁ := feedChipRams18 rams₁ (feedChipBusEnv env₁ w₁)
    let _eff₂ := feedChipRams18 rams₂ (feedChipBusEnv env₂ w₂)
    let socIn₁ := socInOfBaochip1x st₁ ClockTicks5.allActive qget(_eff₁.func)
    let socIn₂ := socInOfBaochip1x st₂ ClockTicks5.allActive qget(_eff₂.func)
    let r₁ := qCramAxiSoc.stepFn qget(st₁.soc) socIn₁
    let r₂ := qCramAxiSoc.stepFn qget(st₂.soc) socIn₂
    SocPubEq r₁.1 r₂.1 ∧
    qget(r₁.2 .vexReset) = qget(r₂.2 .vexReset) ∧
    qget(r₁.2 .vexDebugReset) = qget(r₂.2 .vexDebugReset) ∧
    qget(r₁.2 .externalResetVector) = qget(r₂.2 .externalResetVector) ∧
    qget(r₁.2 .cpuIrq) = qget(r₂.2 .cpuIrq) ∧
    qget(r₁.2 .mboxRam0) = qget(r₂.2 .mboxRam0) ∧
    qget(r₁.2 .mboxRam1) = qget(r₂.2 .mboxRam1) ∧
    qget(r₁.2 .m2Bready) = qget(r₂.2 .m2Bready) ∧
    qget(r₁.2 .m2Rready) = qget(r₂.2 .m2Rready) ∧
    qget(r₁.2 .m2Aw.valid) = qget(r₂.2 .m2Aw.valid) ∧
    (qget(r₁.2 .m2Aw.valid) = 1#1 → qget(r₁.2 .m2Aw) = qget(r₂.2 .m2Aw)) ∧
    qget(r₁.2 .m2W.valid) = qget(r₂.2 .m2W.valid) ∧
    (qget(r₁.2 .m2W.valid) = 1#1 → AxiWPayPubEq qget(r₁.2 .m2W.payload) qget(r₂.2 .m2W.payload)) ∧
    qget(r₁.2 .m2Ar.valid) = qget(r₂.2 .m2Ar.valid) ∧
    (qget(r₁.2 .m2Ar.valid) = 1#1 → qget(r₁.2 .m2Ar) = qget(r₂.2 .m2Ar)) ∧
    ((qget(r₁.1 .crossbar.wr.addr.ctrl.mAvalid) = 1#1 →
        qget(r₁.1 .crossbar.wr.addr.ctrl.mSelect) = AxiAperture.m2.toQ) ∧
     (qget(r₁.1 .crossbar.wr.mWcValid) = 1#1 →
        qget(r₁.1 .crossbar.wr.addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧
        qget(r₁.1 .crossbar.wr.addr.ctrl.mDecerr) = 0#1) ∧
     (qget(r₁.1 .crossbar.wr.s0.wSelectValid) = 1#1 →
        qget(r₁.1 .crossbar.wr.s0.wSelect) = AxiAperture.m2.toQ) ∧
     (∀ i : Fin 3, i.val < 2 →
        qget((qvec3Get qget(r₁.1 .crossbar.wr.masters) i) .aw.mValid) = 0#1 ∧
        qget((qvec3Get qget(r₁.1 .crossbar.wr.masters) i) .w.main.valid) = 0#1 ∧
        qget((qvec3Get qget(r₁.1 .crossbar.wr.masters) i) .w.temp.valid) = 0#1)) ∧
    (∀ P : Prop,
      ((qget(st₁.soc.crossbar.rd.addr.ctrl.mAvalid) = 1#1 ∨
        qget(st₁.soc.crossbar.rd.addr.ctrl.mRcValid) = 1#1) →
          qget(st₁.soc.crossbar.rd.addr.ctrl.state) = 1#1 ∧
          qget(st₁.soc.crossbar.rd.addr.ctrl.sAready) = 0#1 ∧ P) →
      (qget(socIn₁.dbusAr.valid) = 1#1 → P) →
      (qget(r₁.1 .crossbar.rd.addr.ctrl.mAvalid) = 1#1 ∨
       qget(r₁.1 .crossbar.rd.addr.ctrl.mRcValid) = 1#1) →
        qget(r₁.1 .crossbar.rd.addr.ctrl.state) = 1#1 ∧
        qget(r₁.1 .crossbar.rd.addr.ctrl.sAready) = 0#1 ∧
        qget(r₁.2 .dbusArready) = 0#1 ∧ P) ∧
    (∀ P : Prop,
      ((qget(st₁.soc.crossbar.wr.addr.ctrl.mAvalid) = 1#1 ∨
        qget(st₁.soc.crossbar.wr.addr.ctrl.mRcValid) = 1#1) →
          qget(st₁.soc.crossbar.wr.addr.ctrl.state) = 1#1 ∧
          qget(st₁.soc.crossbar.wr.addr.ctrl.sAready) = 0#1 ∧ P) →
      (qget(socIn₁.dbusAw.valid) = 1#1 → P) →
      (qget(r₁.1 .crossbar.wr.addr.ctrl.mAvalid) = 1#1 ∨
       qget(r₁.1 .crossbar.wr.addr.ctrl.mRcValid) = 1#1) →
        qget(r₁.1 .crossbar.wr.addr.ctrl.state) = 1#1 ∧
        qget(r₁.1 .crossbar.wr.addr.ctrl.sAready) = 0#1 ∧
        qget(r₁.2 .dbusAwready) = 0#1 ∧ P) := by
  extract_lets eff₁ eff₂ socIn₁ socIn₂ r₁ r₂
  have hDbgM : combEval Debug.debugAclkMooreOut qget(st₁.vexCore.debugAclk) =
               combEval Debug.debugAclkMooreOut qget(st₂.vexCore.debugAclk) :=
    hPub.vexPub.debugAclkPub.moore_eq
  have hGod :
      qget((combEval Debug.debugAclkMooreOut qget(st₁.vexCore.debugAclk)) .cpuCtrl.godmode) =
      qget((combEval Debug.debugAclkMooreOut qget(st₂.vexCore.debugAclk)) .cpuCtrl.godmode) :=
    congrArg (fun d : Debug.DebugAclkMooreOutRec.qtype.interp => qget(d.cpuCtrl.godmode)) hDbgM
  have hCpuM := vexCoreMooreOut_pub_eq hPub.vexPub.corePub hGod
  have hAxiP := dbusAxiFullOut_pubEq hPub.vexPub.corePub.dbusAxiEq
  have hAxiC := dbusAxiFullOut_chan_props hPub.vexPub.corePub.dbusAxiEq
  have hEnv := busEnvChipPubEq_m2_and_ibus hPub.chipEnvPub
  rcases hClean₁ with ⟨_, _, hRst₁, hTrst₁, _, _, _⟩
  rcases hClean₂ with ⟨_, _, hRst₂, hTrst₂, _, _, _⟩
  rcases hPinsEq with ⟨_, hPRsp, hIrq, hEMb, hDU, hDMm, hTrim, hMAc, hMTrm, hMBist, hMAtpg,
    hMRc, hMRcb, hMR0, hMR1⟩
  have hEffProjs :
      qget(eff₁.func.rst) = 0#1 ∧ qget(eff₂.func.rst) = 0#1 ∧
      qget(eff₁.func.jtagTrstN) = qget(eff₂.func.jtagTrstN) ∧
      qget(eff₁.func.pAxiRsp) = qget(eff₂.func.pAxiRsp) ∧
      qget(eff₁.func.m2WrIn) = env₁.m2WrIn ∧ qget(eff₂.func.m2WrIn) = env₂.m2WrIn ∧
      qget(eff₁.func.m2RdIn) = env₁.m2RdIn ∧ qget(eff₂.func.m2RdIn) = env₂.m2RdIn ∧
      qget(eff₁.func.irqBanks) = qget(eff₂.func.irqBanks) ∧
      qget(eff₁.func.extMbox) = qget(eff₂.func.extMbox) ∧
      qget(eff₁.func.defaultUser) = qget(eff₂.func.defaultUser) ∧
      qget(eff₁.func.defaultMm) = qget(eff₂.func.defaultMm) ∧
      qget(eff₁.func.trimmingReset) = qget(eff₂.func.trimmingReset) ∧
      qget(eff₁.func.ibusRsp) = env₁.ibusRsp ∧ qget(eff₂.func.ibusRsp) = env₂.ibusRsp ∧
      qget(eff₁.func.ibusMon) = env₁.ibusMon ∧ qget(eff₂.func.ibusMon) = env₂.ibusMon ∧
      qget(eff₁.func.mboxSramExt) = qget(eff₂.func.mboxSramExt) := by
    have hMbox : qget(eff₁.func.mboxSramExt) = qget(eff₂.func.mboxSramExt) := by
      change (qget(w₁.func.mboxSramExt.aclk), qget(w₁.func.mboxSramExt.sramTrm),
              qget(w₁.func.mboxSramExt.cmBist), qget(w₁.func.mboxSramExt.cmAtpg),
              qget(w₁.func.mboxSramExt.rbif0Ramclk), qget(w₁.func.mboxSramExt.rbif0Ramclkb),
              qget(w₁.func.mboxSramExt.rbif0), qget(w₁.func.mboxSramExt.rbif1),
              (rams₁.mbox 0).rdReg, (rams₁.mbox 1).rdReg, ()) =
             (qget(w₂.func.mboxSramExt.aclk), qget(w₂.func.mboxSramExt.sramTrm),
              qget(w₂.func.mboxSramExt.cmBist), qget(w₂.func.mboxSramExt.cmAtpg),
              qget(w₂.func.mboxSramExt.rbif0Ramclk), qget(w₂.func.mboxSramExt.rbif0Ramclkb),
              qget(w₂.func.mboxSramExt.rbif0), qget(w₂.func.mboxSramExt.rbif1),
              (rams₂.mbox 0).rdReg, (rams₂.mbox 1).rdReg, ())
      rw [hMAc, hMTrm, hMBist, hMAtpg, hMRc, hMRcb, hMR0, hMR1, hPub.mboxRamsEq]
    exact ⟨hRst₁, hRst₂, hTrst₁.trans hTrst₂.symm, hPRsp, rfl, rfl, rfl, rfl,
      hIrq, hEMb, hDU, hDMm, hTrim, rfl, rfl, rfl, rfl, hMbox⟩
  obtain ⟨hER1, hER2, hEJ, hEP, hEMw1, hEMw2, hEMr1, hEMr2, hEIq, hEMb', hEDU, hEDM, hETr,
    hEIb1, hEIb2, hEIm1, hEIm2, hEMs⟩ := hEffProjs
  have hMkSoc : ∀ (c : CpuAclkState.interp) (ao : DbusAxi.DbusAxiOut.interp)
      (dm : Debug.DebugAclkMooreOut.interp) (f : Baochip1xIn.interp),
      let _si := mkSocInFromMoore c ao dm ClockTicks5.allActive f
      let _cm := (Core.vexCoreMooreOut (var := QType.interp) (fn := QType.interpFn)
        (.var c) (.var qget(dm.cpuCtrl.godmode))).interp
      qget(_si.ticks) = (1#1, 1#1, 1#1, ()) ∧ qget(_si.ticks.tickAclkPos) = 1#1 ∧
      qget(_si.rst) = qget(f.rst) ∧ qget(_si.jtagTrstN) = qget(f.jtagTrstN) ∧
      qget(_si.dbusAw) = qget(ao.axiAw) ∧ qget(_si.dbusW) = qget(ao.axiW) ∧
      qget(_si.dbusBready) = qget(ao.axiBReady) ∧ qget(_si.dbusAr) = qget(ao.axiAr) ∧
      qget(_si.dbusRready) = qget(ao.axiRReady) ∧ qget(_si.pAxiRsp) = qget(f.pAxiRsp) ∧
      qget(_si.m2WrIn) = qget(f.m2WrIn) ∧ qget(_si.m2RdIn) = qget(f.m2RdIn) ∧
      qget(_si.irqBanks) = qget(f.irqBanks) ∧ qget(_si.extMbox) = qget(f.extMbox) ∧
      qget(_si.coreUserExt) =
        (qget(_cm.satpAsid), qget(_cm.effPriv), qget(f.defaultUser), qget(f.defaultMm), ()) ∧
      qget(_si.trimmingReset) = qget(f.trimmingReset) ∧
      qget(_si.debugResetOut) = qget(dm.debugResetOut) ∧
      qget(_si.idleExt) =
        (qget(_cm.inWfi), qget(_cm.ibusArValid), qget(f.ibusRsp.rspValid), 1#1,
         qget(f.ibusMon.rlast), ()) ∧
      qget(_si.mboxSram) = qget(f.mboxSramExt) := fun _ _ _ _ =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hS1 := hMkSoc qget(st₁.vexCore.cpuAclk)
    (combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi))
    (combEval Debug.debugAclkMooreOut qget(st₁.vexCore.debugAclk)) qget(eff₁.func)
  have hS2 := hMkSoc qget(st₂.vexCore.cpuAclk)
    (combEval DbusAxi.dbusAxiFullOut qget(st₂.vexCore.cpuAclk.dbusAxi))
    (combEval Debug.debugAclkMooreOut qget(st₂.vexCore.debugAclk)) qget(eff₂.func)
  apply qCramAxiSoc_pubEq_step (inp₁ := socIn₁) (inp₂ := socIn₂) hPub.socPub
    hS1.2.1 (hS1.2.2.1.trans hER1) (hS1.1.trans hS2.1.symm) (hS2.2.2.1.trans hER2)
    (hS1.2.2.2.1.trans (hEJ.trans hS2.2.2.2.1.symm))
    (hS1.2.2.2.2.2.2.1.trans (hAxiP.2.2.2.2.2.2.2.1.trans hS2.2.2.2.2.2.2.1.symm))
    (hS1.2.2.2.2.2.2.2.2.1.trans (hAxiP.2.2.2.2.2.2.2.2.2.2.trans hS2.2.2.2.2.2.2.2.2.1.symm))
    (hS1.2.2.2.2.2.2.2.2.2.1.trans (hEP.trans hS2.2.2.2.2.2.2.2.2.2.1.symm))
    (hS1.2.2.2.2.2.2.2.2.2.2.1.trans
      (hEMw1.trans (hEnv.1.trans (hEMw2.symm.trans hS2.2.2.2.2.2.2.2.2.2.2.1.symm))))
    (by
      have hRdLift : ∀ (a b : AxiMasterRdIn.qtype.interp),
          a = env₁.m2RdIn → b = env₂.m2RdIn →
          qget(a.arready) = qget(b.arready) ∧ qget(a.rid) = qget(b.rid) ∧
          qget(a.rresp) = qget(b.rresp) ∧ qget(a.rlast) = qget(b.rlast) ∧
          qget(a.ruser) = qget(b.ruser) ∧ qget(a.rvalid) = qget(b.rvalid) := by
        intro a b ha hb; subst ha hb
        exact ⟨hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, hEnv.2.2.2.2.1,
          hEnv.2.2.2.2.2.1, hEnv.2.2.2.2.2.2.1⟩
      exact hRdLift qget(socIn₁.m2RdIn) qget(socIn₂.m2RdIn)
        (hS1.2.2.2.2.2.2.2.2.2.2.2.1.trans hEMr1) (hS2.2.2.2.2.2.2.2.2.2.2.2.1.trans hEMr2))
    (hS1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hEIq.trans hS2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm))
    (hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hEMb'.trans hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm))
    (by
      refine hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
        (Eq.trans ?_ hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)
      exact congr (congrArg Prod.mk
          (congrArg (fun m : Core.VexCoreMooreOutRec.qtype.interp => qget(m.satpAsid)) hCpuM))
        (congr (congrArg Prod.mk
          (congrArg (fun m : Core.VexCoreMooreOutRec.qtype.interp => qget(m.effPriv)) hCpuM))
          (congr (congrArg Prod.mk hEDU) (congr (congrArg Prod.mk hEDM) rfl))))
    (hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
      (hETr.trans hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm))
    (hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
      ((congrArg (fun d : Debug.DebugAclkMooreOutRec.qtype.interp =>
          qget(d.debugResetOut)) hDbgM).trans
        hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm))
    (by
      have hRvEq : qget(eff₁.func.ibusRsp.rspValid) = qget(eff₂.func.ibusRsp.rspValid) := by
        have h1 : qget(eff₁.func.ibusRsp.rspValid) = qget(env₁.ibusRsp.rspValid) :=
          congrArg (fun x : IBusMemRspIn.interp => qget(x.rspValid)) hEIb1
        have h2 : qget(eff₂.func.ibusRsp.rspValid) = qget(env₂.ibusRsp.rspValid) :=
          congrArg (fun x : IBusMemRspIn.interp => qget(x.rspValid)) hEIb2
        rw [h1, h2, hEnv.2.2.2.2.2.2.2.1]
      have hRlEq : qget(eff₁.func.ibusMon.rlast) = qget(eff₂.func.ibusMon.rlast) := by
        have h1 : qget(eff₁.func.ibusMon.rlast) = qget(env₁.ibusMon.rlast) :=
          congrArg (fun x : IBusExtMonIn.qtype.interp => qget(x.rlast)) hEIm1
        have h2 : qget(eff₂.func.ibusMon.rlast) = qget(env₂.ibusMon.rlast) :=
          congrArg (fun x : IBusExtMonIn.qtype.interp => qget(x.rlast)) hEIm2
        rw [h1, h2, hEnv.2.2.2.2.2.2.2.2]
      refine hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
        (Eq.trans ?_ hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)
      exact congr (congrArg Prod.mk
          (congrArg (fun m : Core.VexCoreMooreOutRec.qtype.interp => qget(m.inWfi)) hCpuM))
        (congr (congrArg Prod.mk
          (congrArg (fun m : Core.VexCoreMooreOutRec.qtype.interp => qget(m.ibusArValid)) hCpuM))
          (congr (congrArg Prod.mk hRvEq) (congr (congrArg Prod.mk rfl)
            (congr (congrArg Prod.mk hRlEq) rfl)))))
    (hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans
      (hEMs.trans hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm))
    (by
      have h1 : qget(socIn₁.dbusAw.valid) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi)) .axiAw.valid) :=
        congrArg (fun x : AxiSlaveAddrChan.qtype.interp => qget(x.valid)) hS1.2.2.2.2.1
      have h2 : qget(socIn₂.dbusAw.valid) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₂.vexCore.cpuAclk.dbusAxi)) .axiAw.valid) :=
        congrArg (fun x : AxiSlaveAddrChan.qtype.interp => qget(x.valid)) hS2.2.2.2.2.1
      rw [h1, h2]; exact hAxiP.2.2.2.1)
    (by
      intro hOr
      have hSv : qget(st₁.vexCore.cpuAclk.dbusAxi.s2m.valid) = 1#1 := by
        rcases hOr with hAw | hCtrl
        · have h1 : qget((combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi))
              .axiAw.valid) = 1#1 :=
            (congrArg (fun x : AxiSlaveAddrChan.qtype.interp => qget(x.valid))
              hS1.2.2.2.2.1).symm.trans hAw
          exact (hAxiC.2.1 h1).1
        · exact (hCbInv₁.wrCtrlInv hCtrl).2.2.1
      exact hS1.2.2.2.2.1.trans ((hAxiC.2.2 hSv).2.trans hS2.2.2.2.2.1.symm))
    (by
      intro hAw
      have h1 : qget((combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi))
          .axiAw.valid) = 1#1 :=
        (congrArg (fun x : AxiSlaveAddrChan.qtype.interp => qget(x.valid))
          hS1.2.2.2.2.1).symm.trans hAw
      have hAddr : qget(socIn₁.dbusAw.addr) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi)) .axiAw.addr) :=
        congrArg (fun x : AxiSlaveAddrChan.qtype.interp => qget(x.addr)) hS1.2.2.2.2.1
      rw [hAddr]; exact hAwM2₁ h1)
    (by
      have h1 : qget(socIn₁.dbusW.valid) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi)) .axiW.valid) :=
        congrArg (fun x : AxiWChan.qtype.interp => qget(x.valid)) hS1.2.2.2.2.2.1
      have h2 : qget(socIn₂.dbusW.valid) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₂.vexCore.cpuAclk.dbusAxi)) .axiW.valid) :=
        congrArg (fun x : AxiWChan.qtype.interp => qget(x.valid)) hS2.2.2.2.2.2.1
      rw [h1, h2]; exact hAxiP.2.2.2.2.2.1)
    (by
      intro hW
      have h1 : qget((combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi))
          .axiW.valid) = 1#1 :=
        (congrArg (fun x : AxiWChan.qtype.interp => qget(x.valid))
          hS1.2.2.2.2.2.1).symm.trans hW
      have hp1 : qget(socIn₁.dbusW.payload) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi)) .axiW.payload) :=
        congrArg (fun x : AxiWChan.qtype.interp => qget(x.payload)) hS1.2.2.2.2.2.1
      have hp2 : qget(socIn₂.dbusW.payload) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₂.vexCore.cpuAclk.dbusAxi)) .axiW.payload) :=
        congrArg (fun x : AxiWChan.qtype.interp => qget(x.payload)) hS2.2.2.2.2.2.1
      rw [hp1, hp2]; exact hAxiP.2.2.2.2.2.2.1 h1)
    (by
      have h1 : qget(socIn₁.dbusAr.valid) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi)) .axiAr.valid) :=
        congrArg (fun x : AxiSlaveAddrChan.qtype.interp => qget(x.valid)) hS1.2.2.2.2.2.2.2.1
      have h2 : qget(socIn₂.dbusAr.valid) =
          qget((combEval DbusAxi.dbusAxiFullOut qget(st₂.vexCore.cpuAclk.dbusAxi)) .axiAr.valid) :=
        congrArg (fun x : AxiSlaveAddrChan.qtype.interp => qget(x.valid)) hS2.2.2.2.2.2.2.2.1
      rw [h1, h2]; exact hAxiP.2.2.2.2.2.2.2.2.1)
    (by
      intro hOr
      have hSv : qget(st₁.vexCore.cpuAclk.dbusAxi.s2m.valid) = 1#1 := by
        rcases hOr with hAr | hCtrl
        · have h1 : qget((combEval DbusAxi.dbusAxiFullOut qget(st₁.vexCore.cpuAclk.dbusAxi))
              .axiAr.valid) = 1#1 :=
            (congrArg (fun x : AxiSlaveAddrChan.qtype.interp => qget(x.valid))
              hS1.2.2.2.2.2.2.2.1).symm.trans hAr
          exact (hAxiC.1 h1).1
        · exact (hCbInv₁.rdCtrlInv hCtrl).2.2.1
      exact hS1.2.2.2.2.2.2.2.1.trans ((hAxiC.2.2 hSv).1.trans hS2.2.2.2.2.2.2.2.1.symm))
    hCbInv₁.wrM01Unused

private theorem chipTimingObsOfChipOut_congr
    {o₁ o₂ : Baochip1xOutRec.qtype.interp}
    (hIv : qget(o₁.ibusCmd.cmdValid) = qget(o₂.ibusCmd.cmdValid))
    (hIa : qget(o₁.ibusCmd.cmdAddr) = qget(o₂.ibusCmd.cmdAddr))
    (hAwV : qget(o₁.m2Aw.valid) = qget(o₂.m2Aw.valid))
    (hAwP : qget(o₁.m2Aw.valid) = 1#1 → qget(o₁.m2Aw) = qget(o₂.m2Aw))
    (hWV : qget(o₁.m2W.valid) = qget(o₂.m2W.valid))
    (hWP : qget(o₁.m2W.valid) = 1#1 → AxiWPayPubEq qget(o₁.m2W.payload) qget(o₂.m2W.payload))
    (hArV : qget(o₁.m2Ar.valid) = qget(o₂.m2Ar.valid))
    (hArP : qget(o₁.m2Ar.valid) = 1#1 → qget(o₁.m2Ar) = qget(o₂.m2Ar))
    (hRr : qget(o₁.m2Rready) = qget(o₂.m2Rready))
    (hBr : qget(o₁.m2Bready) = qget(o₂.m2Bready)) :
    chipTimingObsOfChipOut o₁ = chipTimingObsOfChipOut o₂ := by
  unfold chipTimingObsOfChipOut
  dsimp only
  rw [hIv, hIa, hAwV, hWV, hArV, hRr, hBr]
  have hAwA : (if (qget(o₂.m2Aw.valid) == 1#1) = true then qget(o₁.m2Aw.payload.addr) else 0#32) =
      (if (qget(o₂.m2Aw.valid) == 1#1) = true then qget(o₂.m2Aw.payload.addr) else 0#32) := by
    by_cases h : (qget(o₂.m2Aw.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]
      exact congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.addr))
        (hAwP (hAwV.trans (beq_iff_eq.mp h)))
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hAwL : (if (qget(o₂.m2Aw.valid) == 1#1) = true then qget(o₁.m2Aw.payload.len) else 0#8) =
      (if (qget(o₂.m2Aw.valid) == 1#1) = true then qget(o₂.m2Aw.payload.len) else 0#8) := by
    by_cases h : (qget(o₂.m2Aw.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]
      exact congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.len))
        (hAwP (hAwV.trans (beq_iff_eq.mp h)))
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hAwS : (if (qget(o₂.m2Aw.valid) == 1#1) = true then qget(o₁.m2Aw.payload.size) else 0#3) =
      (if (qget(o₂.m2Aw.valid) == 1#1) = true then qget(o₂.m2Aw.payload.size) else 0#3) := by
    by_cases h : (qget(o₂.m2Aw.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]
      exact congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.size))
        (hAwP (hAwV.trans (beq_iff_eq.mp h)))
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hWS : (if (qget(o₂.m2W.valid) == 1#1) = true then qget(o₁.m2W.payload.strb) else 0#4) =
      (if (qget(o₂.m2W.valid) == 1#1) = true then qget(o₂.m2W.payload.strb) else 0#4) := by
    by_cases h : (qget(o₂.m2W.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]
      exact (hWP (hWV.trans (beq_iff_eq.mp h))).1
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hWL : (if (qget(o₂.m2W.valid) == 1#1) = true then qget(o₁.m2W.payload.last) else 0#1) =
      (if (qget(o₂.m2W.valid) == 1#1) = true then qget(o₂.m2W.payload.last) else 0#1) := by
    by_cases h : (qget(o₂.m2W.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]
      exact (hWP (hWV.trans (beq_iff_eq.mp h))).2
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hArA : (if (qget(o₂.m2Ar.valid) == 1#1) = true then qget(o₁.m2Ar.payload.addr) else 0#32) =
      (if (qget(o₂.m2Ar.valid) == 1#1) = true then qget(o₂.m2Ar.payload.addr) else 0#32) := by
    by_cases h : (qget(o₂.m2Ar.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]
      exact congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.addr))
        (hArP (hArV.trans (beq_iff_eq.mp h)))
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hArL : (if (qget(o₂.m2Ar.valid) == 1#1) = true then qget(o₁.m2Ar.payload.len) else 0#8) =
      (if (qget(o₂.m2Ar.valid) == 1#1) = true then qget(o₂.m2Ar.payload.len) else 0#8) := by
    by_cases h : (qget(o₂.m2Ar.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]
      exact congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.len))
        (hArP (hArV.trans (beq_iff_eq.mp h)))
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hArS : (if (qget(o₂.m2Ar.valid) == 1#1) = true then qget(o₁.m2Ar.payload.size) else 0#3) =
      (if (qget(o₂.m2Ar.valid) == 1#1) = true then qget(o₂.m2Ar.payload.size) else 0#3) := by
    by_cases h : (qget(o₂.m2Ar.valid) == 1#1) = true
    · simp only [h, ↓reduceIte]
      exact congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.payload.size))
        (hArP (hArV.trans (beq_iff_eq.mp h)))
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  rw [hAwA, hAwL, hAwS, hWS, hWL, hArA, hArL, hArS]

private theorem busEnvChipPubEq_step_of_chipOut
    {env₁ env₂ : Bao1xBusEnvState} {o₁ o₂ : Baochip1xOutRec.qtype.interp}
    (hEnv : BusEnvChipPubEq env₁ env₂)
    (hIv : qget(o₁.ibusCmd.cmdValid) = qget(o₂.ibusCmd.cmdValid))
    (hIa : qget(o₁.ibusCmd.cmdAddr) = qget(o₂.ibusCmd.cmdAddr))
    (hAwV : qget(o₁.m2Aw.valid) = qget(o₂.m2Aw.valid))
    (hAwP : qget(o₁.m2Aw.valid) = 1#1 → qget(o₁.m2Aw) = qget(o₂.m2Aw))
    (hWV : qget(o₁.m2W.valid) = qget(o₂.m2W.valid))
    (hBr : qget(o₁.m2Bready) = qget(o₂.m2Bready))
    (hArV : qget(o₁.m2Ar.valid) = qget(o₂.m2Ar.valid))
    (hArP : qget(o₁.m2Ar.valid) = 1#1 → qget(o₁.m2Ar) = qget(o₂.m2Ar))
    (hRr : qget(o₁.m2Rready) = qget(o₂.m2Rready)) :
    BusEnvChipPubEq (env₁.step (busCmdOfChipOut o₁)) (env₂.step (busCmdOfChipOut o₂)) :=
  busEnvChipPubEq_step (c₁ := busCmdOfChipOut o₁) (c₂ := busCmdOfChipOut o₂)
    hEnv hIv hIa hAwV
    (fun hv => ⟨congrArg (fun _x : AxiAddrChan.qtype.interp => qget(_x.payload.addr)) (hAwP hv),
                congrArg (fun _x : AxiAddrChan.qtype.interp => qget(_x.payload.id)) (hAwP hv)⟩)
    hWV hBr hArV
    (fun hv => ⟨congrArg (fun _x : AxiAddrChan.qtype.interp => qget(_x.payload.addr)) (hArP hv),
                congrArg (fun _x : AxiAddrChan.qtype.interp => qget(_x.payload.len)) (hArP hv),
                congrArg (fun _x : AxiAddrChan.qtype.interp => qget(_x.payload.id)) (hArP hv)⟩)
    hRr

/-- **Parametric 2-Horizon Whole-Chip `11,548`-FF Single-Cycle CT Lockstep
(`quartzChipStep_pubStateEq_lockstep_2k_of_vexLock`):**
Unifies `quartzChipStep_pubStateEq_lockstep` (`k₁ = k₂ = k`, `hNoEb₁`) and
`quartzChipStep_pubStateEq_lockstep_2k` (`k₁, k₂`, `hDbgInv₁`) through one shared whole-chip
SoC + crossbar + SRAM + bus-environment assembly. -/
theorem quartzChipStep_pubStateEq_lockstep_2k_of_vexLock
    {q0₁ q0₂ : Baochip1xState.interp}
    {inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp}
    {ramTrace₁ ramTrace₂ : Nat → ChipRams18}
    {envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState}
    {k₁ k₂ t : Nat} (ht₁ : t < k₁) (ht₂ : t < k₂)
    (hRun₁ : QuartzChipClosedRun q0₁ inputs₁ ramTrace₁ envTrace₁ k₁)
    (hRun₂ : QuartzChipClosedRun q0₂ inputs₂ ramTrace₂ envTrace₂ k₂)
    (hPins₁ : Bao1xCleanPinSchedule inputs₁ k₁)
    (hPins₂ : Bao1xCleanPinSchedule inputs₂ k₂)
    (hCoup₁ : ChipM2FabricCoupled q0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ k₁)
    (hCoup₂ : ChipM2FabricCoupled q0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ k₂)
    (hPub :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      ChipPubStateEqNS (qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t, ramTrace₁ t)
                       (envTrace₁ t) (coreEnv₁ t)
                       (qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t, ramTrace₂ t)
                       (envTrace₂ t) (coreEnv₂ t))
    (hCbInv₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _st₁ := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t
      CrossbarChipInv qget(_st₁.vexCore.cpuAclk.dbusAxi) qget(_st₁.soc.crossbar))
    (hDbgIdle₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      DebugAclkIdle qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.debugAclk))
    (hSync₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .soc.csrSubsys.debugResetSync) =
        (0#1, 0#1, ()))
    (hSync₂ :
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t) .soc.csrSubsys.debugResetSync) =
        (0#1, 0#1, ()))
    (hPinsEq : ChipPubPinsEq (inputs₁ t) (inputs₂ t))
    (hRdw :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let out₁ := qBaochip1xSiliconWrap.outAt q0₁ eff₁ t
      PublicChipSramRdwAgree (ramTrace₁ (t + 1)) (ramTrace₂ (t + 1)) (projChipRams18Cmd out₁))
    (hAwM2₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _st₁ := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t
      let _ao := combEval DbusAxi.dbusAxiFullOut qget(_st₁.vexCore.cpuAclk.dbusAxi)
      qget(_ao.axiAw.valid) = 1#1 → InM2Addr qget(_ao.axiAw.addr))
    (hVexStepLock :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      let st₁ := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t
      let st₂ := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t
      let _st₁' := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ (t + 1)
      let _st₂' := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ (t + 1)
      let vexIn₁ := vexInOfBaochip1x st₁ (eff₁ t)
      let vexIn₂ := vexInOfBaochip1x st₂ (eff₂ t)
      qget(vexIn₁.ticks) = qget(vexIn₂.ticks) →
      qget(vexIn₁.ticks.tickAclkPos) = 1#1 →
      qget(vexIn₁.rst) = 0#1 → qget(vexIn₂.rst) = 0#1 →
      qget(vexIn₁.debugReset) = qget(vexIn₂.debugReset) →
      qget(vexIn₁.externalResetVector) = qget(vexIn₂.externalResetVector) →
      qget(vexIn₁.extIrq) = qget(vexIn₂.extIrq) →
      qget(vexIn₁.jtag) = qget(vexIn₂.jtag) →
      PublicSramRdwAgree (ramTrace₁ (t + 1)).cache (ramTrace₂ (t + 1)).cache
        (CoreBridge.projCmdsFromCoreOut (Core.qVexRiscvCore.stepFn qget(st₁.vexCore)
          (feedRamsToVexCore (ramTrace₁ t).cache (feedVexCoreBusEnv (coreEnv₁ t) vexIn₁))).2) →
      VexCoreBusStep (qget(st₁.vexCore), (ramTrace₁ t).cache) (coreEnv₁ t) vexIn₁
        (qget(_st₁'.vexCore), (ramTrace₁ (t + 1)).cache) (coreEnv₁ (t + 1)) →
      VexCoreBusStep (qget(st₂.vexCore), (ramTrace₂ t).cache) (coreEnv₂ t) vexIn₂
        (qget(_st₂'.vexCore), (ramTrace₂ (t + 1)).cache) (coreEnv₂ (t + 1)) →
      let vOut₁ := (Core.qVexRiscvCore.stepFn qget(st₁.vexCore)
        (feedRamsToVexCore (ramTrace₁ t).cache (feedVexCoreBusEnv (coreEnv₁ t) vexIn₁))).2
      let vOut₂ := (Core.qVexRiscvCore.stepFn qget(st₂.vexCore)
        (feedRamsToVexCore (ramTrace₂ t).cache (feedVexCoreBusEnv (coreEnv₂ t) vexIn₂))).2
      VexPubStateEqNS (qget(_st₁'.vexCore), (ramTrace₁ (t + 1)).cache) (coreEnv₁ (t + 1))
                      (qget(_st₂'.vexCore), (ramTrace₂ (t + 1)).cache) (coreEnv₂ (t + 1)) ∧
      DebugAclkIdle qget(_st₁'.vexCore.debugAclk) ∧ DebugAclkIdle qget(_st₂'.vexCore.debugAclk) ∧
      qget((cpuMmu qget(_st₁'.vexCore.cpuAclk)) .ptw.rsp.valid) = 0#1 ∧
      coreTimingObsOfCoreOut qget(st₁.vexCore.cpuAclk) vOut₁ =
      coreTimingObsOfCoreOut qget(st₂.vexCore.cpuAclk) vOut₂) :
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let st₁' := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ (t + 1)
    let st₂' := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ (t + 1)
    let out₁ := qBaochip1xSiliconWrap.outAt q0₁ eff₁ t
    let out₂ := qBaochip1xSiliconWrap.outAt q0₂ eff₂ t
    ChipPubStateEqNS (st₁', ramTrace₁ (t + 1)) (envTrace₁ (t + 1)) (coreEnv₁ (t + 1))
                     (st₂', ramTrace₂ (t + 1)) (envTrace₂ (t + 1)) (coreEnv₂ (t + 1)) ∧
    CrossbarChipInv qget(st₁'.vexCore.cpuAclk.dbusAxi) qget(st₁'.soc.crossbar) ∧
    DebugAclkIdle qget(st₁'.vexCore.debugAclk) ∧
    DebugAclkIdle qget(st₂'.vexCore.debugAclk) ∧
    qget(st₁'.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    qget(st₂'.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    qget(st₁'.vexCore.cpuAclk.mmu.ptw.rsp.valid) = 0#1 ∧
    chipTimingObsOfChipOut out₁ = chipTimingObsOfChipOut out₂ ∧
    qget((coreWbCommit qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.cpuAclk)) .fire) =
      qget((coreWbCommit qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t) .vexCore.cpuAclk))
        .fire) := by
  extract_lets eff₁ eff₂ st₁' st₂' out₁ out₂
  let st₁ := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t
  let st₂ := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t
  let vexIn₁ := vexInOfBaochip1x st₁ (eff₁ t)
  let vexIn₂ := vexInOfBaochip1x st₂ (eff₂ t)
  let socIn₁ := socInOfBaochip1x st₁ ClockTicks5.allActive qget((eff₁ t) .func)
  let socIn₂ := socInOfBaochip1x st₂ ClockTicks5.allActive qget((eff₂ t) .func)
  let socRes₁ := qCramAxiSoc.stepFn qget(st₁.soc) socIn₁
  let socRes₂ := qCramAxiSoc.stepFn qget(st₂.soc) socIn₂
  let vexRes₁ := Core.qVexRiscvCore.stepFn qget(st₁.vexCore) vexIn₁
  let vexRes₂ := Core.qVexRiscvCore.stepFn qget(st₂.vexCore) vexIn₂
  have hDbgIdle₂ : DebugAclkIdle qget(st₂.vexCore.debugAclk) :=
    hPub.vexPub.debugAclkPub.idle_of_left hDbgIdle₁
  have hExt₁ := quartzChipClosedRun_extract_vexStep q0₁ inputs₁ ramTrace₁ envTrace₁ k₁
    hRun₁ hPins₁ t ht₁
  have hExt₂ := quartzChipClosedRun_extract_vexStep q0₂ inputs₂ ramTrace₂ envTrace₂ k₂
    hRun₂ hPins₂ t ht₂
  have hSyncStep₁ := hExt₁.2.2.2.2.2.2.2.2 hSync₁ hDbgIdle₁
  have hSyncStep₂ := hExt₂.2.2.2.2.2.2.2.2 hSync₂ hDbgIdle₂
  have hEffPins : ∀ (r : ChipRams18) (e : Bao1xBusEnvState) (w : Baochip1xSiliconWrapIn.interp),
      Bao1xCleanPins w →
      let ef := feedChipRams18 r (feedChipBusEnv e w)
      qget(ef.ticks) = ClockTicks5.allActive ∧ qget(ef.testSe) = 0#1 ∧
      qget(ef.func.cacheSramExt.cmAtpg) = 0#1 :=
    fun _ _ _ ⟨⟨hSe, _, _, _, hCa, _, _, _⟩, hTks, _, _, _, _, _⟩ => ⟨hTks, hSe, hCa⟩
  obtain ⟨hEffTks₁, hEffSe₁, hEffCa₁⟩ :=
    hEffPins (ramTrace₁ t) (envTrace₁ t) (inputs₁ t) (hPins₁ t ht₁)
  obtain ⟨hEffTks₂, hEffSe₂, hEffCa₂⟩ :=
    hEffPins (ramTrace₂ t) (envTrace₂ t) (inputs₂ t) (hPins₂ t ht₂)
  have hDec₁ := baochip1x_step_full_decomp st₁ (eff₁ t) hEffTks₁ hEffSe₁ hEffCa₁
  have hDec₂ := baochip1x_step_full_decomp st₂ (eff₂ t) hEffTks₂ hEffSe₂ hEffCa₂
  have hSoc := baochip1x_soc_pubEq_step_aux hPub hCbInv₁
    (hPins₁ t ht₁) (hPins₂ t ht₂) hPinsEq hAwM2₁
  have hVexStep₁ : VexCoreBusStep
      (qget(st₁.vexCore), (ramTrace₁ t).cache) (coreEnv₁ t) vexIn₁
      (qget(st₁'.vexCore), (ramTrace₁ (t + 1)).cache) (coreEnv₁ (t + 1)) :=
    ⟨⟨by rw [hCoup₁.coreStepEquiv t ht₁]; exact hExt₁.2.1,
      by rw [hCoup₁.coreStepEquiv t ht₁]; exact hExt₁.2.2.1⟩,
     by rw [hCoup₁.coreStepEquiv t ht₁]; exact hCoup₁.coreEnvStep t ht₁⟩
  have hVexStep₂ : VexCoreBusStep
      (qget(st₂.vexCore), (ramTrace₂ t).cache) (coreEnv₂ t) vexIn₂
      (qget(st₂'.vexCore), (ramTrace₂ (t + 1)).cache) (coreEnv₂ (t + 1)) :=
    ⟨⟨by rw [hCoup₂.coreStepEquiv t ht₂]; exact hExt₂.2.1,
      by rw [hCoup₂.coreStepEquiv t ht₂]; exact hExt₂.2.2.1⟩,
     by rw [hCoup₂.coreStepEquiv t ht₂]; exact hCoup₂.coreEnvStep t ht₂⟩
  have hVexInProjs :
      qget(vexIn₁.ticks) = qget(vexIn₂.ticks) ∧
      qget(vexIn₁.externalResetVector) = qget(vexIn₂.externalResetVector) ∧
      qget(vexIn₁.extIrq) = qget(vexIn₂.extIrq) ∧
      qget(vexIn₁.jtag) = qget(vexIn₂.jtag) := by
    have hMkVex : ∀ (tks : ClockTicks5.qtype.interp) (f : Baochip1xIn.interp)
        (ce : VexCacheSramExtIn.qtype.interp) (so : CramAxiSocOut.interp),
        let _v := mkVexInFromSocOut tks f ce so
        qget(_v.ticks) = (qget(tks.tckPos), qget(tks.tckNeg), qget(tks.aclkPos), ()) ∧
        qget(_v.externalResetVector) = qget(so.externalResetVector) ∧
        qget(_v.extIrq) = qget(so.cpuIrq) ∧
        qget(_v.jtag) = qget(f.jtag) := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
    have hV1 : vexIn₁ = mkVexInFromSocOut ClockTicks5.allActive qget((eff₁ t) .func)
        qget((eff₁ t) .func.cacheSramExt) socRes₁.2 := by
      change mkVexInFromSocOut qget((eff₁ t) .ticks) qget((eff₁ t) .func)
        qget((eff₁ t) .func.cacheSramExt)
        (qCramAxiSoc.stepFn qget(st₁.soc)
          (socInOfBaochip1x st₁ qget((eff₁ t) .ticks) qget((eff₁ t) .func))).2 = _
      rw [hEffTks₁]
    have hV2 : vexIn₂ = mkVexInFromSocOut ClockTicks5.allActive qget((eff₂ t) .func)
        qget((eff₂ t) .func.cacheSramExt) socRes₂.2 := by
      change mkVexInFromSocOut qget((eff₂ t) .ticks) qget((eff₂ t) .func)
        qget((eff₂ t) .func.cacheSramExt)
        (qCramAxiSoc.stepFn qget(st₂.soc)
          (socInOfBaochip1x st₂ qget((eff₂ t) .ticks) qget((eff₂ t) .func))).2 = _
      rw [hEffTks₂]
    have hJ : qget((eff₁ t) .func.jtag) = qget((eff₂ t) .func.jtag) := hPinsEq.1
    have hp1 := hMkVex ClockTicks5.allActive qget((eff₁ t) .func)
      qget((eff₁ t) .func.cacheSramExt) socRes₁.2
    have hp2 := hMkVex ClockTicks5.allActive qget((eff₂ t) .func)
      qget((eff₂ t) .func.cacheSramExt) socRes₂.2
    rw [hV1, hV2]
    exact ⟨hp1.1.trans hp2.1.symm,
      hp1.2.1.trans (hSoc.2.2.2.1.trans hp2.2.1.symm),
      hp1.2.2.1.trans (hSoc.2.2.2.2.1.trans hp2.2.2.1.symm),
      hp1.2.2.2.trans (hJ.trans hp2.2.2.2.symm)⟩
  have hCacheCmdEq :
      projCmdsFromCoreOut
        (Core.qVexRiscvCore.stepFn qget(st₁.vexCore)
          (feedRamsToVexCore (ramTrace₁ t).cache (feedVexCoreBusEnv (coreEnv₁ t) vexIn₁))).2 =
      (projChipRams18Cmd out₁).cache := by
    rw [hCoup₁.coreStepEquiv t ht₁]
    exact (baochip1x_step_core_and_m2 st₁ (ramTrace₁ t) (envTrace₁ t) (inputs₁ t)
      (hPins₁ t ht₁)).2.2.1.symm
  have hVexLock := hVexStepLock hVexInProjs.1 hExt₁.2.2.2.2.1
    hSyncStep₁.1 hSyncStep₂.1 (hExt₁.2.2.2.2.2.1.trans hExt₂.2.2.2.2.2.1.symm)
    hVexInProjs.2.1 hVexInProjs.2.2.1 hVexInProjs.2.2.2
    (by rw [hCacheCmdEq]; exact hRdw.1)
    hVexStep₁ hVexStep₂
  have hIbusEq : qget(out₁.ibusCmd.cmdValid) = qget(out₂.ibusCmd.cmdValid) ∧
      qget(out₁.ibusCmd.cmdAddr) = qget(out₂.ibusCmd.cmdAddr) := by
    have hCoreObs := hVexLock.2.2.2.2
    rw [hCoup₁.coreStepEquiv t ht₁, hCoup₂.coreStepEquiv t ht₂] at hCoreObs
    have hV : qget(vexRes₁.2 .ibusCmd.cmdValid) = qget(vexRes₂.2 .ibusCmd.cmdValid) :=
      congrArg CoreTimingObs.ibusCmdValid hCoreObs
    have hA : qget(vexRes₁.2 .ibusCmd.cmdAddr) = qget(vexRes₂.2 .ibusCmd.cmdAddr) :=
      congrArg CoreTimingObs.ibusCmdAddr hCoreObs
    have hO1 := hDec₁.2.1; have hO2 := hDec₂.2.1
    exact ⟨(congrArg (fun x : Core.IBusMemCmdOutRec.qtype.interp => qget(x.cmdValid)) hO1).trans
        (hV.trans
          (congrArg (fun x : Core.IBusMemCmdOutRec.qtype.interp => qget(x.cmdValid)) hO2).symm),
      (congrArg (fun x : Core.IBusMemCmdOutRec.qtype.interp => qget(x.cmdAddr)) hO1).trans
        (hA.trans
          (congrArg (fun x : Core.IBusMemCmdOutRec.qtype.interp => qget(x.cmdAddr)) hO2).symm)⟩
  have hSocPub' : SocPubEq qget(st₁'.soc) qget(st₂'.soc) := by
    change SocPubEq qget((qBaochip1xSiliconWrap.stepFn st₁ (eff₁ t)).1 .soc)
                    qget((qBaochip1xSiliconWrap.stepFn st₂ (eff₂ t)).1 .soc)
    rw [hDec₁.1, hDec₂.1]; exact hSoc.1
  have hRunOut₁ :=
    (quartzChipClosedRun_iff_chipOut q0₁ inputs₁ ramTrace₁ envTrace₁ k₁).mp hRun₁ t ht₁
  have hRunOut₂ :=
    (quartzChipClosedRun_iff_chipOut q0₂ inputs₂ ramTrace₂ envTrace₂ k₂).mp hRun₂ t ht₂
  have hMboxCmdEq : (projChipRams18Cmd out₁).mbox = (projChipRams18Cmd out₂).mbox := by
    funext ⟨i, hi⟩
    have hMb0 : qget(out₁.mboxRam0) = qget(out₂.mboxRam0) :=
      hDec₁.2.2.2.2.2.2.2.1.trans (hSoc.2.2.2.2.2.1.trans hDec₂.2.2.2.2.2.2.2.1.symm)
    have hMb1 : qget(out₁.mboxRam1) = qget(out₂.mboxRam1) :=
      hDec₁.2.2.2.2.2.2.2.2.trans (hSoc.2.2.2.2.2.2.1.trans hDec₂.2.2.2.2.2.2.2.2.symm)
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact congrArg projRamCmdUnmasked hMb0
    · exact congrArg projRamCmdUnmasked hMb1
  have hMboxRams' : (ramTrace₁ (t + 1)).mbox = (ramTrace₂ (t + 1)).mbox := by
    funext c
    have hS1 := hRunOut₁.1.2 c; have hS2 := hRunOut₂.1.2 c
    rw [← hPub.mboxRamsEq, ← hMboxCmdEq] at hS2
    exact syncRamStep_eq_of_cmdPubEq (ramCmdPubEq_refl _) hS1 hS2 (hRdw.2 c)
  have hM2AwEq : qget(out₁.m2Aw.valid) = qget(out₂.m2Aw.valid) ∧
      (qget(out₁.m2Aw.valid) = 1#1 → qget(out₁.m2Aw) = qget(out₂.m2Aw)) := by
    have h1 := hDec₁.2.2.1; have h2 := hDec₂.2.2.1
    refine ⟨(congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.valid)) h1).trans
        (hSoc.2.2.2.2.2.2.2.2.2.1.trans
          (congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.valid)) h2).symm),
      fun hv => h1.trans ((hSoc.2.2.2.2.2.2.2.2.2.2.1
        ((congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.valid)) h1).symm.trans hv)).trans
        h2.symm)⟩
  have hM2WEq : qget(out₁.m2W.valid) = qget(out₂.m2W.valid) ∧
      (qget(out₁.m2W.valid) = 1#1 →
        AxiWPayPubEq qget(out₁.m2W.payload) qget(out₂.m2W.payload)) := by
    have h1 := hDec₁.2.2.2.1; have h2 := hDec₂.2.2.2.1
    refine ⟨(congrArg (fun x : AxiWChan.qtype.interp => qget(x.valid)) h1).trans
        (hSoc.2.2.2.2.2.2.2.2.2.2.2.1.trans
          (congrArg (fun x : AxiWChan.qtype.interp => qget(x.valid)) h2).symm),
      fun hv => ?_⟩
    have hp1 : qget(out₁.m2W.payload) = qget(socRes₁.2 .m2W.payload) :=
      congrArg (fun x : AxiWChan.qtype.interp => qget(x.payload)) h1
    have hp2 : qget(out₂.m2W.payload) = qget(socRes₂.2 .m2W.payload) :=
      congrArg (fun x : AxiWChan.qtype.interp => qget(x.payload)) h2
    rw [hp1, hp2]
    exact hSoc.2.2.2.2.2.2.2.2.2.2.2.2.1
      ((congrArg (fun x : AxiWChan.qtype.interp => qget(x.valid)) h1).symm.trans hv)
  have hM2BrEq : qget(out₁.m2Bready) = qget(out₂.m2Bready) :=
    hDec₁.2.2.2.2.1.trans (hSoc.2.2.2.2.2.2.2.1.trans hDec₂.2.2.2.2.1.symm)
  have hM2ArEq : qget(out₁.m2Ar.valid) = qget(out₂.m2Ar.valid) ∧
      (qget(out₁.m2Ar.valid) = 1#1 → qget(out₁.m2Ar) = qget(out₂.m2Ar)) := by
    have h1 := hDec₁.2.2.2.2.2.1; have h2 := hDec₂.2.2.2.2.2.1
    refine ⟨(congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.valid)) h1).trans
        (hSoc.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
          (congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.valid)) h2).symm),
      fun hv => h1.trans ((hSoc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ((congrArg (fun x : AxiAddrChan.qtype.interp => qget(x.valid)) h1).symm.trans hv)).trans
        h2.symm)⟩
  have hM2RrEq : qget(out₁.m2Rready) = qget(out₂.m2Rready) :=
    hDec₁.2.2.2.2.2.2.1.trans (hSoc.2.2.2.2.2.2.2.2.1.trans hDec₂.2.2.2.2.2.2.1.symm)
  have hChipEnv' : BusEnvChipPubEq (envTrace₁ (t + 1)) (envTrace₂ (t + 1)) := by
    rw [hRunOut₁.2, hRunOut₂.2]
    exact busEnvChipPubEq_step_of_chipOut (o₁ := out₁) (o₂ := out₂)
      hPub.chipEnvPub hIbusEq.1 hIbusEq.2 hM2AwEq.1 hM2AwEq.2
      hM2WEq.1 hM2BrEq hM2ArEq.1 hM2ArEq.2 hM2RrEq
  have hCbInv' : CrossbarChipInv qget(st₁'.vexCore.cpuAclk.dbusAxi) qget(st₁'.soc.crossbar) := by
    have hV1Dbus : vexIn₁ = mkVexInFromSocOut ClockTicks5.allActive qget((eff₁ t) .func)
        qget((eff₁ t) .func.cacheSramExt) socRes₁.2 := by
      change mkVexInFromSocOut qget((eff₁ t) .ticks) qget((eff₁ t) .func)
        qget((eff₁ t) .func.cacheSramExt)
        (qCramAxiSoc.stepFn qget(st₁.soc)
          (socInOfBaochip1x st₁ qget((eff₁ t) .ticks) qget((eff₁ t) .func))).2 = _
      rw [hEffTks₁]
    have hMkRdy : ∀ (tks : ClockTicks5.qtype.interp) (f : Baochip1xIn.interp)
        (ce : VexCacheSramExtIn.qtype.interp) (so : CramAxiSocOut.interp),
        let _v := mkVexInFromSocOut tks f ce so
        qget(_v.dbusAxi.arReady) = qget(so.dbusArready) ∧
        qget(_v.dbusAxi.awReady) = qget(so.dbusAwready) := fun _ _ _ _ => ⟨rfl, rfl⟩
    have hArRdyEq : qget(vexIn₁.dbusAxi.arReady) = qget(socRes₁.2 .dbusArready) := by
      rw [hV1Dbus]; exact (hMkRdy _ _ _ _).1
    have hAwRdyEq : qget(vexIn₁.dbusAxi.awReady) = qget(socRes₁.2 .dbusAwready) := by
      rw [hV1Dbus]; exact (hMkRdy _ _ _ _).2
    have hAxiC1 := dbusAxiFullOut_chan_props hPub.vexPub.corePub.dbusAxiEq
    have hLiftInv : ∀ (st : Baochip1xStateRec.qtype.interp)
        (s : CramAxiSocState.interp) (v : Core.VexCoreState.interp),
        qget(st.soc) = s → qget(st.vexCore) = v →
        CrossbarChipInv qget(v.cpuAclk.dbusAxi) qget(s.crossbar) →
        CrossbarChipInv qget(st.vexCore.cpuAclk.dbusAxi) qget(st.soc.crossbar) := by
      intro st s v hs hv h
      have hs' : qget(st.soc.crossbar) = qget(s.crossbar) :=
        congrArg (fun _x : CramAxiSocState.interp => qget(_x.crossbar)) hs
      have hv' : qget(st.vexCore.cpuAclk.dbusAxi) = qget(v.cpuAclk.dbusAxi) :=
        congrArg (fun _x : Core.VexCoreState.interp => qget(_x.cpuAclk.dbusAxi)) hv
      rw [hs', hv']; exact h
    apply hLiftInv st₁' socRes₁.1 vexRes₁.1 hDec₁.1 hExt₁.2.1
    refine ⟨?_, ?_, hSoc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · intro hAct
      let P : Prop :=
        qget(st₁.vexCore.cpuAclk.dbusAxi.s2m.valid) = 1#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.s2m.payload.wr) = 0#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.forkAddrEn) = 1#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.inBurst) = 0#1
      obtain ⟨hSt1, hAr0, hDAr0, hSv, hWr0, hFa, hIb⟩ :=
        hSoc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P
          (fun h => let ⟨h1, h2, h3, h4, h5, h6⟩ := hCbInv₁.rdCtrlInv h; ⟨h1, h2, h3, h4, h5, h6⟩)
          (fun hAr => hAxiC1.1 hAr) hAct
      have hHold := qVexRiscvCore_stepFn_dbusAxi_holds_s2m_of_not_ready qget(st₁.vexCore) vexIn₁
        hExt₁.2.2.2.2.1 hSyncStep₁.1 hSv hFa hIb (Or.inl ⟨hWr0, hArRdyEq.trans hDAr0⟩)
      exact ⟨hSt1, hAr0, hHold.1, hHold.2.1.trans hWr0, hHold.2.2.1, hHold.2.2.2⟩
    · intro hAct
      let P : Prop :=
        qget(st₁.vexCore.cpuAclk.dbusAxi.s2m.valid) = 1#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.s2m.payload.wr) = 1#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.forkAddrEn) = 1#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.inBurst) = 0#1
      obtain ⟨hSt1, hAw0, hDAw0, hSv, hWr1, hFa, hIb⟩ :=
        hSoc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 P
          (fun h => let ⟨h1, h2, h3, h4, h5, h6⟩ := hCbInv₁.wrCtrlInv h; ⟨h1, h2, h3, h4, h5, h6⟩)
          (fun hAw => hAxiC1.2.1 hAw) hAct
      have hHold := qVexRiscvCore_stepFn_dbusAxi_holds_s2m_of_not_ready qget(st₁.vexCore) vexIn₁
        hExt₁.2.2.2.2.1 hSyncStep₁.1 hSv hFa hIb (Or.inr ⟨hWr1, hAwRdyEq.trans hDAw0⟩)
      exact ⟨hSt1, hAw0, hHold.1, hHold.2.1.trans hWr1, hHold.2.2.1, hHold.2.2.2⟩
  have hObsEq : chipTimingObsOfChipOut out₁ = chipTimingObsOfChipOut out₂ :=
    chipTimingObsOfChipOut_congr (o₁ := out₁) (o₂ := out₂)
      hIbusEq.1 hIbusEq.2 hM2AwEq.1 hM2AwEq.2 hM2WEq.1 hM2WEq.2
      hM2ArEq.1 hM2ArEq.2 hM2RrEq hM2BrEq
  exact ⟨⟨hVexLock.1, hSocPub', hMboxRams', hChipEnv'⟩, hCbInv',
    hVexLock.2.1, hVexLock.2.2.1, hSyncStep₁.2, hSyncStep₂.2, hVexLock.2.2.2.1, hObsEq,
    congrArg CoreTimingObs.wbFire hVexLock.2.2.2.2⟩

/-- **Whole-Chip `11,548`-FF Single-Cycle CT Lockstep (`quartzChipStep_pubStateEq_lockstep`):** -/
theorem quartzChipStep_pubStateEq_lockstep
    {q0₁ q0₂ : Baochip1xState.interp}
    {inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp}
    {ramTrace₁ ramTrace₂ : Nat → ChipRams18}
    {envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState}
    {k t : Nat} (ht : t < k)
    (hRun₁ : QuartzChipClosedRun q0₁ inputs₁ ramTrace₁ envTrace₁ k)
    (hRun₂ : QuartzChipClosedRun q0₂ inputs₂ ramTrace₂ envTrace₂ k)
    (hPins₁ : Bao1xCleanPinSchedule inputs₁ k)
    (hPins₂ : Bao1xCleanPinSchedule inputs₂ k)
    (hCoup₁ : ChipM2FabricCoupled q0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ k)
    (hCoup₂ : ChipM2FabricCoupled q0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ k)
    (hPub :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      ChipPubStateEqNS (qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t, ramTrace₁ t)
                       (envTrace₁ t) (coreEnv₁ t)
                       (qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t, ramTrace₂ t)
                       (envTrace₂ t) (coreEnv₂ t))
    (hCbInv₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _st₁ := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t
      CrossbarChipInv qget(_st₁.vexCore.cpuAclk.dbusAxi) qget(_st₁.soc.crossbar))
    (hDbgIdle₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      DebugAclkIdle qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.debugAclk))
    (hSync₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .soc.csrSubsys.debugResetSync) =
        (0#1, 0#1, ()))
    (hSync₂ :
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t) .soc.csrSubsys.debugResetSync) =
        (0#1, 0#1, ()))
    (hBare₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      CoreBareMModeInv (qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.cpuAclk),
                        (ramTrace₁ t).cache))
    (hBare₂ :
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      CoreBareMModeInv (qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t) .vexCore.cpuAclk),
                        (ramTrace₂ t).cache))
    (hPtwRsp0 :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.cpuAclk.mmu.ptw.rsp.valid) = 0#1)
    (hPinsEq : ChipPubPinsEq (inputs₁ t) (inputs₂ t))
    (hRdw :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let out₁ := qBaochip1xSiliconWrap.outAt q0₁ eff₁ t
      PublicChipSramRdwAgree (ramTrace₁ (t + 1)) (ramTrace₂ (t + 1)) (projChipRams18Cmd out₁))
    (hFcc₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _st₁ := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t
      qget(_st₁.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st₁.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hNoEb₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _st₁ := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t
      let vexIn₁ := vexInOfBaochip1x _st₁ (eff₁ t)
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(_st₁.vexCore.debugAclk)
      let effIn := feedRamsToVexCore (ramTrace₁ t).cache (feedVexCoreBusEnv (coreEnv₁ t) vexIn₁)
      let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := effIn
      qget((Core.combEval Core.stepCpuAclk
        (qget(_st₁.vexCore.cpuAclk),
          (rst, rv, irq, ib, db, sr, dbgMoore, qget(_st₁.vexCore.jtagTckNeg.tdoReg), ())))
        .dbgTap.pipe.execEbreak) = 0#1)
    (hAwM2₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _st₁ := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t
      let _ao := combEval DbusAxi.dbusAxiFullOut qget(_st₁.vexCore.cpuAclk.dbusAxi)
      qget(_ao.axiAw.valid) = 1#1 → InM2Addr qget(_ao.axiAw.addr))
    (hExBare :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _c₁ := qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.cpuAclk)
      let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages _c₁)).ex
      ex.valid = 1#1 →
        ex.ctrl.mem.isCsr = 0#1 ∧ ex.ctrl.memMgmt = 0#1 ∧
        (ex.ctrl.mem.wb.memEn = 1#1 → ex.ctrl.aluCtrl = AluCtrl.addSub.toQ))
    (hMemBare :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _c₁ := qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.cpuAclk)
      let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages _c₁)).mem
      mem.valid = 1#1 → mem.ctrl.wb.memEn = 1#1 →
        mem.ctrl.isCsr = 0#1 ∧ mem.ctrl.isDiv = 0#1 ∧
        mem.ctrl.shiftCtrl = ShiftCtrl.disable.toQ)
    (hExLeakNS :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      let _c₁ := qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t) .vexCore.cpuAclk)
      let _c₂ := qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t) .vexCore.cpuAclk)
      let mem₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages _c₁)).mem
      let ex₁ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages _c₁)).ex
      let ex₂ := (StageRegs.PipeStagesStateRec.ofQ (cpuStages _c₂)).ex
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
        br₁.1 = br₂.1 ∧ (br₁.1 = 1#1 → br₁.2.1 = br₂.2.1))) :
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let st₁' := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ (t + 1)
    let st₂' := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ (t + 1)
    let out₁ := qBaochip1xSiliconWrap.outAt q0₁ eff₁ t
    let out₂ := qBaochip1xSiliconWrap.outAt q0₂ eff₂ t
    ChipPubStateEqNS (st₁', ramTrace₁ (t + 1)) (envTrace₁ (t + 1)) (coreEnv₁ (t + 1))
                     (st₂', ramTrace₂ (t + 1)) (envTrace₂ (t + 1)) (coreEnv₂ (t + 1)) ∧
    CrossbarChipInv qget(st₁'.vexCore.cpuAclk.dbusAxi) qget(st₁'.soc.crossbar) ∧
    DebugAclkIdle qget(st₁'.vexCore.debugAclk) ∧
    DebugAclkIdle qget(st₂'.vexCore.debugAclk) ∧
    qget(st₁'.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    qget(st₂'.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    qget(st₁'.vexCore.cpuAclk.mmu.ptw.rsp.valid) = 0#1 ∧
    chipTimingObsOfChipOut out₁ = chipTimingObsOfChipOut out₂ := by
  have hGen := quartzChipStep_pubStateEq_lockstep_2k_of_vexLock ht ht
    hRun₁ hRun₂ hPins₁ hPins₂ hCoup₁ hCoup₂ hPub hCbInv₁ hDbgIdle₁ hSync₁ hSync₂
    hPinsEq hRdw hAwM2₁
    (fun hTks hTk1 hR1 hR2 hDr hRv hIrq hJ hRdwC hS1 hS2 =>
      vexCoreBusStep_pubStateEqNS_lockstep hPub.vexPub hDbgIdle₁ hBare₁ hBare₂ hPtwRsp0
        hTks hTk1 hFcc₁ hNoEb₁ hR1 hR2 hDr hRv hIrq hJ hRdwC hExBare hMemBare hExLeakNS hS1 hS2)
  exact ⟨hGen.1, hGen.2.1, hGen.2.2.1, hGen.2.2.2.1, hGen.2.2.2.2.1, hGen.2.2.2.2.2.1,
    hGen.2.2.2.2.2.2.1, hGen.2.2.2.2.2.2.2.1⟩

/-! ## 3. 100% Kraken-Free Public CT-2 / CT-3 Bundles & Axiom Hygiene Audit (`<= std3`) -/

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **100% Kraken-Free Public 3-Domain VexCore Initial-State Bundle (`Bao1xCtVexPubInit`):**
Packages public microarchitectural agreement (`VexPubStateEq`) and `ptw.rsp.valid = 0#1` across
two clean `VexRiscvCore` entry states while allowing ARBITRARILY DIFFERENT secret registers,
`dcacheData`, and `extMem` data bytes. -/
structure Bao1xCtVexPubInit
    (s₁ s₂ : CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env₁ env₂ : Bao1xBusEnvState) : Prop where
  vexPub  : VexPubStateEq s₁ env₁ s₂ env₂
  ptwRsp0 : qget((cpuMmu qget(s₁.1 .cpuAclk)) .ptw.rsp.valid) = 0#1

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **100% Kraken-Free Public 3-Domain VexCore Input-Schedule Agreement
(`Bao1xCtVexPubInputsEq`):**
Packages matching public `VexCoreIn` clocks/reset/IRQ/JTAG pins and deterministic RDW resolution
on the 12 public cache SRAMs across cycles `k < t`. -/
structure Bao1xCtVexPubInputsEq
    (s₁ s₂ : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env₁ env₂ : Nat → Bao1xBusEnvState)
    (inps₁ inps₂ : Nat → Core.VexCoreIn.interp) (t : Nat) : Prop where
  ticksEq  : ∀ k < t, qget((inps₁ k) .ticks) = qget((inps₂ k) .ticks)
  rvEq     : ∀ k < t, qget((inps₁ k) .externalResetVector) = qget((inps₂ k) .externalResetVector)
  irqEq    : ∀ k < t, qget((inps₁ k) .extIrq) = qget((inps₂ k) .extIrq)
  jtagEq   : ∀ k < t, qget((inps₁ k) .jtag) = qget((inps₂ k) .jtag)
  rdwEq    : ∀ k < t,
    let out₁ := (Core.qVexRiscvCore.stepFn (s₁ k).1
      (feedRamsToVexCore (s₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k)))).2
    PublicSramRdwAgree (s₁ (k + 1)).2 (s₂ (k + 1)).2 (projCmdsFromCoreOut out₁)

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **100% Kraken-Free Public Whole-Chip Initial-State Bundle (`Bao1xCtChipPubInit`):**
Packages public microarchitectural agreement (`ChipPubStateEq`), equal initial mailbox SRAMs,
bus-FSM public counters (`rRem`/`rId`/`bId`), `ptw.rsp.valid = 0#1`, and `CrossbarChipInv` across
two clean `11,548`-FF chip entry states while allowing ARBITRARILY DIFFERENT secret registers,
`dcacheData` SRAMs, `extMem` data bytes, and `cacheSrams` ATPG shadow flops! -/
structure Bao1xCtChipPubInit
    (s₁ s₂ : Baochip1xState.interp × ChipRams18)
    (env₁ env₂ : Bao1xBusEnvState) : Prop where
  chipPub    : ChipPubStateEq s₁ env₁ s₂ env₂
  mboxRamsEq : s₁.2.mbox = s₂.2.mbox
  rRemEq     : env₁.rRem = env₂.rRem
  rIdEq      : env₁.rId = env₂.rId
  bIdEq      : env₁.bId = env₂.bId
  ptwRsp0    : qget(s₁.1 .vexCore.cpuAclk.mmu.ptw.rsp.valid) = 0#1
  cbInv₁     : CrossbarChipInv qget(s₁.1 .vexCore.cpuAclk.dbusAxi) qget(s₁.1 .soc.crossbar)

/-- Construct `Bao1xCtChipPubInit` from any `Bao1xCleanChipEntry`, discharging `cbInv₁`
automatically from `socFabricIdle` via `CrossbarChipInv.of_fabricIdle`! -/
private theorem Bao1xCtChipPubInit.of_cleanChipEntry
    {img : ByteArray} {baseAddr pc0 : BitVec 32}
    {s₁ s₂ : Baochip1xState.interp × ChipRams18} {env₁ env₂ : Bao1xBusEnvState}
    (hClean₁ : Bao1xCleanChipEntry img baseAddr s₁ env₁ pc0)
    (hPub : ChipPubStateEq s₁ env₁ s₂ env₂)
    (hMbox : s₁.2.mbox = s₂.2.mbox)
    (hRRem : env₁.rRem = env₂.rRem) (hRId : env₁.rId = env₂.rId) (hBId : env₁.bId = env₂.bId)
    (hPtw : qget(s₁.1 .vexCore.cpuAclk.mmu.ptw.rsp.valid) = 0#1) :
    Bao1xCtChipPubInit s₁ s₂ env₁ env₂ where
  chipPub    := hPub
  mboxRamsEq := hMbox
  rRemEq     := hRRem
  rIdEq      := hRId
  bIdEq      := hBId
  ptwRsp0    := hPtw
  cbInv₁     := CrossbarChipInv.of_fabricIdle _ hClean₁.socFabricIdle

theorem Bao1xCtChipPubInit.toNS
    {s₁ s₂ : Baochip1xState.interp × ChipRams18} {env₁ env₂ : Bao1xBusEnvState}
    (h : Bao1xCtChipPubInit s₁ s₂ env₁ env₂) :
    ChipPubStateEqNS s₁ env₁ env₁ s₂ env₂ env₂ :=
  h.chipPub.toNS h.mboxRamsEq h.rRemEq h.rIdEq h.bIdEq

/-- **100% Kraken-Free Public Gate-Level Silicon Initial-State Bundle (`Bao1xCtSiliconPubInit`):**
Lifts `Bao1xCtChipPubInit` directly to packed `11,548`-bit silicon state vectors `(a₁, a₂)` via
`unpackSiliconState hBij invBit`. -/
@[expose] def Bao1xCtSiliconPubInit
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool)
    (a₁ a₂ : BitVec Baochip1xState.size) (rams₁ rams₂ : ChipRams18)
    (env₁ env₂ : Bao1xBusEnvState) : Prop :=
  Bao1xCtChipPubInit
    (unpackSiliconState hBij invBit a₁, rams₁)
    (unpackSiliconState hBij invBit a₂, rams₂) env₁ env₂

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **100% Kraken-Free Public Whole-Chip Input-Schedule Agreement (`Bao1xCtChipPubInputsEq`):**
Packages matching public external chip pins (`ChipPubPinsEq`) and deterministic RDW resolution on
the 14 public chip SRAMs (`PublicChipSramRdwAgree`) across cycles `t < k`. -/
structure Bao1xCtChipPubInputsEq
    (q0₁ : Baochip1xState.interp)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ : Nat → Bao1xBusEnvState) (k : Nat) : Prop where
  pinsEq : ∀ t < k, ChipPubPinsEq (inputs₁ t) (inputs₂ t)
  rdwEq  : ∀ t < k,
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let out₁ := qBaochip1xSiliconWrap.outAt q0₁ eff₁ t
    PublicChipSramRdwAgree (ramTrace₁ (t + 1)) (ramTrace₂ (t + 1)) (projChipRams18Cmd out₁)

section AxiomAudit

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.vexCoreBusStep_pubStateEqNS_lockstep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms vexCoreBusStep_pubStateEqNS_lockstep

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.quartzChipStep_pubStateEq_lockstep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quartzChipStep_pubStateEq_lockstep

end AxiomAudit

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines
