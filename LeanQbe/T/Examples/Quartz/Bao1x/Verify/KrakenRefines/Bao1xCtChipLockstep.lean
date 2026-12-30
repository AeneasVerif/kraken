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
  rcases d₁ with ⟨⟨bps1, br1, rest1⟩, tail1⟩
  rcases d₂ with ⟨⟨bps2, br2, rest2⟩, tail2⟩
  rcases h with ⟨hB, _, hR, hT⟩
  dsimp only at hB hR hT; subst hB hR hT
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

private theorem dbgWrite_valid_zero (sd : Debug.SystemDebuggerState.interp)
    (hDLd : qget(sd.dataLoaded) = 0#1) :
    qget((Debug.dbgWriteOf (var := QType.interp) (fn := QType.interpFn)
      (.var (Debug.dbgPacketOf (var := QType.interp) (fn := QType.interpFn)
        (.var sd)).interp)).interp .valid) = 0#1 := by
  rcases sd with ⟨dSh, hSh, cnt, dLd, hLd, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hDLd; subst hDLd
  dsimp only [Debug.dbgWriteOf, Debug.dbgPacketOf, Debug.DebugBusCmd, Debug.DebugBusCmdRec.qtype,
    Debug.DbgWrite, Debug.DbgWriteRec.qtype, Debug.SystemDebuggerState,
    Debug.SystemDebuggerStateRec.qtype, QEExpr.interp, QExpr.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  exact bv1_and_z_l _

private theorem stepDebugPlugin_pubEq
    (dbgRst : BitVec 1) (fsm : BitVec 3) (stepInh : BitVec 1)
    (cFetch : Debug.DebugFetchStatus.interp) (cPipe : Debug.DebugPipeCtrlIn.interp)
    (wbF₁ wbF₂ : BitVec 32) (wr : Debug.DbgWrite.interp) (hWrV : qget(wr.valid) = 0#1)
    (bps : (HwBreakpointRec.qtype.array 4).interp) (br₁ br₂ : BitVec 32)
    (dU dEb gm hIt hBrk pB rIt rItN sIt cF rLo : BitVec 1) :
    let rest := (dU, dEb, gm, hIt, hBrk, pB, rIt, rItN, sIt, cF, rLo, ())
    let p₁ : Debug.DebugPluginState.interp := (bps, br₁, rest)
    let p₂ : Debug.DebugPluginState.interp := (bps, br₂, rest)
    let r₁ := (Debug.stepDebugPluginBody (var := QType.interp) (fn := QType.interpFn)
      (.var dbgRst) (.var fsm) (.var stepInh) (.var (cFetch, cPipe, wbF₁, ())) (.var wr)
      (.var p₁)).interp
    let r₂ := (Debug.stepDebugPluginBody (var := QType.interp) (fn := QType.interpFn)
      (.var dbgRst) (.var fsm) (.var stepInh) (.var (cFetch, cPipe, wbF₂, ())) (.var wr)
      (.var p₂)).interp
    r₁.1.1 = r₂.1.1 ∧ r₁.1.2.2 = r₂.1.2.2 ∧
    qget(r₁.1 .busCmdFireReg) = 0#1 ∧ r₁.2.1 = r₂.2.1 ∧
    r₁.2.2.1 = cF ∧ r₂.2.2.1 = cF ∧
    (br₁ = br₂ → r₁.2.2 = r₂.2.2) := by
  rcases wr with ⟨wf, wi, wb, bi, wd, wv, wwr, wlo, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hWrV; subst hWrV
  dsimp only [Debug.stepDebugPluginBody, Debug.DebugPluginState, Debug.DebugPluginStateRec.qtype,
    Debug.DbgWrite, Debug.DbgWriteRec.qtype, Debug.DebugCoreTapIn, Debug.DebugCoreTapInRec.qtype,
    Debug.DebugFetchStatus, Debug.DebugFetchStatusRec.qtype, Debug.DebugPipeCtrlIn,
    Debug.DebugPipeCtrlInRec.qtype, Debug.DebugMemRsp, Debug.DebugMemRspRec.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, fun h => by subst h; rfl⟩
  simp only [bv1_and_z_l, bv1_and_z_r]

private theorem stepJtagBridgeAclk_pubEq
    (dbgRst : BitVec 1) (fcc : Debug.ToggleSyncSrcState.interp)
    (ja : Debug.JtagBridgeAclkState.interp) (r₁ r₂ : Debug.DebugMemRsp.interp)
    (h1 : r₁.1 = 0#1) (h2 : r₂.1 = 0#1) :
    (Debug.stepJtagBridgeAclkBody (var := QType.interp) (fn := QType.interpFn)
      (.var dbgRst) (.var fcc) (.var r₁) (.var ja)).interp =
    (Debug.stepJtagBridgeAclkBody (var := QType.interp) (fn := QType.interpFn)
      (.var dbgRst) (.var fcc) (.var r₂) (.var ja)).interp := by
  rcases r₁ with ⟨v1, d1, ⟨⟩⟩; rcases r₂ with ⟨v2, d2, ⟨⟩⟩
  dsimp only at h1 h2; subst h1 h2
  dsimp only [Debug.stepJtagBridgeAclkBody, Debug.DebugMemRsp, Debug.DebugMemRspRec.qtype,
    Debug.JtagBridgeAclkState, Debug.JtagBridgeAclkStateRec.qtype, Debug.JtagRspChan,
    Debug.JtagRspChanRec.qtype, Debug.ToggleSyncDstState, Debug.ToggleSyncDstStateRec.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QExpr.bfalse]
  simp only [bv1_or_z_l, show ((0#1 : BitVec 1) != 0#1) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem stepDebugInject_pubEq
    (rst dbgRst wrInj : BitVec 1) (sysData : BitVec 32)
    (decSt₁ decSt₂ decFi₁ decFi₂ : BitVec 1)
    (inj : Debug.DebugInjectState.interp) (hFsm : qget(inj.injectFsm) = 0#3) :
    (Debug.stepDebugInjectBody (var := QType.interp) (fn := QType.interpFn)
      (.var rst) (.var dbgRst) (.var wrInj) (.var sysData) (.var 0#1)
      (.var decSt₁) (.var decFi₁) (.var inj)).interp =
    (Debug.stepDebugInjectBody (var := QType.interp) (fn := QType.interpFn)
      (.var rst) (.var dbgRst) (.var wrInj) (.var sysData) (.var 0#1)
      (.var decSt₂) (.var decFi₂) (.var inj)).interp := by
  rcases inj with ⟨fsm, si, ii, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hFsm; subst hFsm
  dsimp only [Debug.stepDebugInjectBody, Debug.DebugInjectState, Debug.DebugInjectStateRec.qtype,
    Debug.InjectFsm.toQ, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  simp only [bv1_and_z_l, bv1_and_z_r, show (BitVec.ofBool (0#3 == 0#3) != 0#1) = true by decide,
    ↓reduceIte]
  rfl

private theorem qeexpr_letE_elim {nm : String} {a b : QType}
    {e : QExpr QType.interp QType.interpFn a}
    {k : a.interp → QEExpr QType.interp QType.interpFn b}
    {P : b.interp → Prop}
    (h : ∀ v : a.interp, v = e.interp → P (k v).interp) :
    P (QEExpr.letE nm e k).interp := h e.interp rfl

private theorem qeexpr_bind_elim {nm : String} {a b : QType}
    {e : QEExpr QType.interp QType.interpFn a}
    {k : a.interp → QEExpr QType.interp QType.interpFn b}
    {P : b.interp → Prop}
    (h : ∀ v : a.interp, v = e.interp → P (k v).interp) :
    P (QEExpr.bind nm e k).interp := h e.interp rfl

private theorem qexpr_var_stepDebugPlugin
    (e1 e3 : QExpr QType.interp QType.interpFn .bool)
    (e2 : QExpr QType.interp QType.interpFn (.bits 3))
    (e4 : QExpr QType.interp QType.interpFn Debug.DebugCoreTapIn)
    (e5 : QExpr QType.interp QType.interpFn Debug.DbgWrite)
    (e6 : QExpr QType.interp QType.interpFn Debug.DebugPluginState) :
    (Debug.stepDebugPluginBody e1 e2 e3 e4 e5 e6).interp =
    (Debug.stepDebugPluginBody (.var e1.interp) (.var e2.interp) (.var e3.interp)
      (.var e4.interp) (.var e5.interp) (.var e6.interp)).interp := rfl

private theorem qexpr_var_stepSysDbg
    (e1 : QExpr QType.interp QType.interpFn .bool)
    (e2 : QExpr QType.interp QType.interpFn Debug.JtagCmdChan)
    (e3 : QExpr QType.interp QType.interpFn .bool)
    (e4 : QExpr QType.interp QType.interpFn Debug.SystemDebuggerState) :
    (Debug.stepSystemDebuggerBody e1 e2 e3 e4).interp =
    (Debug.stepSystemDebuggerBody (.var e1.interp) (.var e2.interp) (.var e3.interp)
      (.var e4.interp)).interp := by
  dsimp only [Debug.stepSystemDebuggerBody, QEExpr.interp, QExpr.interp]

private theorem qexpr_var_stepJtagBridge
    (e1 : QExpr QType.interp QType.interpFn .bool)
    (e2 : QExpr QType.interp QType.interpFn Debug.ToggleSyncSrcState)
    (e3 : QExpr QType.interp QType.interpFn Debug.DebugMemRsp)
    (e4 : QExpr QType.interp QType.interpFn Debug.JtagBridgeAclkState) :
    (Debug.stepJtagBridgeAclkBody e1 e2 e3 e4).interp =
    (Debug.stepJtagBridgeAclkBody (.var e1.interp) (.var e2.interp) (.var e3.interp)
      (.var e4.interp)).interp := by
  dsimp only [Debug.stepJtagBridgeAclkBody, QEExpr.interp, QExpr.interp]

private theorem qexpr_var_stepDebugInject
    (e1 e2 e3 : QExpr QType.interp QType.interpFn .bool)
    (e4 : QExpr QType.interp QType.interpFn (.bits 32))
    (e5 e6 e7 : QExpr QType.interp QType.interpFn .bool)
    (e8 : QExpr QType.interp QType.interpFn Debug.DebugInjectState) :
    (Debug.stepDebugInjectBody e1 e2 e3 e4 e5 e6 e7 e8).interp =
    (Debug.stepDebugInjectBody (.var e1.interp) (.var e2.interp) (.var e3.interp)
      (.var e4.interp) (.var e5.interp) (.var e6.interp) (.var e7.interp)
      (.var e8.interp)).interp := by
  dsimp only [Debug.stepDebugInjectBody, QEExpr.interp, QExpr.interp]
  rfl

private theorem stepDebugAclk_elim (d : Debug.DebugAclkState.interp)
    (inp : Debug.DebugAclkIn.interp) (m : Debug.DebugAclkMooreOut.interp)
    (hm : m = Debug.debugAclkMooreOut.eval d) (P : Debug.DebugAclkState.interp → Prop)
    (h : let wr := (Debug.dbgWriteOf (var := QType.interp) (fn := QType.interpFn)
            (.var qget(m.busCmd))).interp
         ∀ (dp : Debug.DebugPluginState.interp × BitVec 1 × Debug.DebugMemRsp.interp),
           dp = (Debug.stepDebugPluginBody (var := QType.interp) (fn := QType.interpFn)
             (.var inp.2.1) (.var d.2.2.2.1.1) (.var d.2.2.2.1.2.1) (.var inp.2.2.2.1) (.var wr)
             (.var d.1)).interp →
           P (dp.1,
             (Debug.stepSystemDebuggerBody (var := QType.interp) (fn := QType.interpFn)
               (.var inp.2.1) (.var (d.2.2.1.1.2.2.2.1, d.2.2.1.1.2.2.2.2.1, ())) (.var dp.2.1)
               (.var d.2.1)).interp,
             (Debug.stepJtagBridgeAclkBody (var := QType.interp) (fn := QType.interpFn)
               (.var inp.2.1) (.var inp.2.2.1) (.var dp.2.2) (.var d.2.2.1)).interp,
             (Debug.stepDebugInjectBody (var := QType.interp) (fn := QType.interpFn)
               (.var inp.1) (.var inp.2.1) (.var wr.2.1) (.var m.2.2.2.1.2.1)
               (.var d.1.2.2.2.2.2.2.2.2.2.2.1) (.var inp.2.2.2.2.1) (.var inp.2.2.2.2.2.1)
               (.var d.2.2.2.1)).interp, ())) :
    P (Debug.stepDebugAclk.eval (d, inp)).1 := by
  let Q : (QType.pair Debug.DebugAclkState Debug.DebugAclkOut).interp → Prop := fun x => P x.1
  dsimp only [QCombModule.eval, Debug.stepDebugAclk, mkCombE, QFns.interp]
  change Q (Debug.stepDebugAclkBody (var := QType.interp) (fn := QType.interpFn) (d, inp)).interp
  unfold Debug.stepDebugAclkBody
  refine qeexpr_letE_elim (P := Q) fun st hst => qeexpr_letE_elim (P := Q) fun inp' hinp => ?_
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt] at hst hinp
  subst st inp'
  refine qeexpr_bind_elim (P := Q) fun moore hmoore =>
    qeexpr_bind_elim (P := Q) fun wr hwr =>
    qeexpr_bind_elim (P := Q) fun dp hdp =>
    qeexpr_letE_elim (P := Q) fun cmdRdy hcr =>
    qeexpr_letE_elim (P := Q) fun busRsp hbr =>
    qeexpr_bind_elim (P := Q) fun remCmd hrc =>
    qeexpr_bind_elim (P := Q) fun sdNext hsd =>
    qeexpr_bind_elim (P := Q) fun jaNext hja =>
    qeexpr_bind_elim (P := Q) fun injNext hinj => ?_
  dsimp only [Q, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Debug.DebugAclkState, Debug.DebugAclkStateRec.qtype, Debug.DebugAclkOut,
    Debug.DebugAclkOutRec.qtype, Debug.JtagCmdChan, Debug.JtagCmdChanRec.qtype,
    Debug.JtagBridgeAclkState, Debug.JtagBridgeAclkStateRec.qtype, Debug.ToggleSyncDstState,
    Debug.ToggleSyncDstStateRec.qtype] at hcr hbr hrc ⊢
  replace hdp := hdp.trans (qexpr_var_stepDebugPlugin _ _ _ _ _ _)
  replace hsd := hsd.trans (qexpr_var_stepSysDbg _ _ _ _)
  replace hja := hja.trans (qexpr_var_stepJtagBridge _ _ _ _)
  replace hinj := hinj.trans (qexpr_var_stepDebugInject _ _ _ _ _ _ _ _)
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, Debug.DebugAclkIn,
    Debug.DebugAclkInRec.qtype, Debug.DebugAclkState, Debug.DebugAclkStateRec.qtype,
    Debug.DebugInjectState, Debug.DebugInjectStateRec.qtype, Debug.DebugPluginState,
    Debug.DebugPluginStateRec.qtype, Debug.DebugAclkMooreOut, Debug.DebugAclkMooreOutRec.qtype,
    Debug.DbgWrite, Debug.DbgWriteRec.qtype, Debug.DebugBusCmd, Debug.DebugBusCmdRec.qtype]
    at hdp hsd hja hinj
  have hm' : moore = m := hmoore.trans hm.symm
  subst hm' cmdRdy busRsp remCmd wr sdNext jaNext injNext
  exact h dp hdp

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
  have hMoore : Debug.debugAclkMooreOut.eval d₁ = Debug.debugAclkMooreOut.eval d₂ := hPub.moore_eq
  rcases d₁ with ⟨⟨bps1, br1, dU, dEb, gm, hIt, hBrk, pB, rIt, rItN, sIt, cF, rLo, ⟨⟩⟩,
    sys1, ja1, inj1, ⟨⟩⟩
  rcases d₂ with ⟨⟨bps2, br2, rest2⟩, sys2, ja2, inj2, ⟨⟩⟩
  rcases hPub with ⟨hBps, hBr, hRest, hTail⟩
  rcases hIdle with ⟨⟨_, _, _, _, _, _, _, hSIt0⟩, hDLd0, _, ⟨hFsm0, _⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hBps hBr hRest hTail hSIt0 hDLd0 hFsm0
  injection hTail with hSys hTail; injection hTail with hJa hTail; injection hTail with hInj _
  subst hBps hRest hSys hJa hInj hSIt0
  let m := Debug.debugAclkMooreOut.eval
    ((bps1, br1, dU, dEb, gm, hIt, hBrk, pB, rIt, rItN, 0#1, cF, rLo, ()), sys1, ja1, inj1, ())
  have hWrV : qget((Debug.dbgWriteOf (var := QType.interp) (fn := QType.interpFn)
      (.var qget(m.busCmd))).interp .valid) = 0#1 := dbgWrite_valid_zero sys1 hDLd0
  refine stepDebugAclk_elim _ _ m rfl (fun s₁ => DebugAclkPubEq s₁ _) fun dp1 hdp1 => ?_
  refine stepDebugAclk_elim _ _ m hMoore (fun s₂ => DebugAclkPubEq _ s₂) fun dp2 hdp2 => ?_
  have hDp := stepDebugPlugin_pubEq dbgRst inj1.1 inj1.2.1 cFetch cPipe wbF₁ wbF₂ _ hWrV
    bps1 br1 br2 dU dEb gm hIt hBrk pB rIt rItN 0#1 cF rLo
  dsimp only at hDp hdp1 hdp2
  rw [← hdp1, ← hdp2] at hDp
  refine ⟨hDp.1, fun hCf' => absurd (hDp.2.2.1.symm.trans hCf') (by decide), hDp.2.1, ?_⟩
  refine Prod.ext (congrArg (fun cr =>
      (Debug.stepSystemDebuggerBody (var := QType.interp) (fn := QType.interpFn)
        (.var dbgRst) (.var (ja1.1.2.2.2.1, ja1.1.2.2.2.2.1, ())) (.var cr) (.var sys1)).interp)
      hDp.2.2.2.1)
    (Prod.ext ?_ (Prod.ext ?_ rfl))
  · rcases bv1_cases cF with hCf0 | hCf1
    · exact stepJtagBridgeAclk_pubEq dbgRst fcc ja1 dp1.2.2 dp2.2.2
        (hDp.2.2.2.2.1.trans hCf0) (hDp.2.2.2.2.2.1.trans hCf0)
    · rw [hDp.2.2.2.2.2.2 (hBr hCf1)]
  · exact stepDebugInject_pubEq rst dbgRst _ m.2.2.2.1.2.1 decSt₁ decSt₂ decFi₁ decFi₂
      inj1 hFsm0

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

private theorem feedRams_feedBus_pub_projs (ram : CacheRams16) (env : Bao1xBusEnvState)
    (inp : Core.VexCoreIn.interp) :
    let _e := feedRamsToVexCore ram (feedVexCoreBusEnv env inp)
    qget(_e.ticks) = qget(inp.ticks) ∧ qget(_e.ticks.tickAclkPos) = qget(inp.ticks.tickAclkPos) ∧
    qget(_e.rst) = qget(inp.rst) ∧ qget(_e.debugReset) = qget(inp.debugReset) ∧
    qget(_e.jtag) = qget(inp.jtag) := by
  rcases inp with ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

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
      qget(s₂.1 .jtagTckPos.flowCcSrc.target) = qget(s₂.1 .debugAclk.jtagAclk.flowCcDst.buf0) :=
    (congrArg (fun x : Debug.JtagTckPosState.interp => x.2.1.1) hPub.jtagTckPosEq).symm.trans
      (hFcc₁.trans (congrArg (fun x => x.2.1.1.1) hPub.debugAclkPub.2.2.2))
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
  have hP1 := feedRams_feedBus_pub_projs s₁.2 env₁ inp₁
  have hP2 := feedRams_feedBus_pub_projs s₂.2 env₂ inp₂
  have hNonCpu := vexCore_step_nonCpu_pubEq hPub hIdle₁
    (e₁ := feedRamsToVexCore s₁.2 (feedVexCoreBusEnv env₁ inp₁))
    (e₂ := feedRamsToVexCore s₂.2 (feedVexCoreBusEnv env₂ inp₂))
    (hP1.1.trans (hTicks.trans hP2.1.symm))
    (hP1.2.1.trans hTick₁)
    (hP1.2.2.1.trans ((hRst₁.trans hRst₂.symm).trans hP2.2.2.1.symm))
    (hP1.2.2.2.1.trans (hDbgRst.trans hP2.2.2.2.1.symm))
    (hP1.2.2.2.2.trans (hJtag.trans hP2.2.2.2.2.symm))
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
        (t1, r1, dr1, rv1, irq1, j1, ib1, db1, sr1, ()))) hIdle₁ hTick₁ hFcc₁ hNoEb₁).2.2.1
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
        (t2, r2, dr2, rv2, irq2, j2, ib2, db2, sr2, ()))) hIdle₂ hTick₂ hFcc₂ hNoEb₂).2.2.1
  have hDbgEq : Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk) =
                Core.combEval Debug.debugAclkMooreOut qget(s₂.1 .debugAclk) :=
    hPub.debugAclkPub.moore_eq
  have hGod0 : (Core.combEval Debug.debugAclkMooreOut qget(s₁.1 .debugAclk)).1.2.2.1 = 0#1 :=
    congrArg (fun x => x.2.2.1) hDec₁.2.1.1
  have hCore := coreBusStep_pubStateEqNS_lockstep hPub.corePub hBare₁ hBare₂ hPtwRsp0
    hRst₁ hRst₂ hRv hIrq hDbgEq hGod0 (by rw [← hOutEq₁]; exact hRdw)
    hExBare hMemBare hExLeakNS hDec₁.2.2 hDec₂.2.2
  exact ⟨⟨hCore.1, hDbgN, hTckPosN, hTckNegN⟩, hDec₁.1, hDec₂.1, hCore.2.1,
    by rw [hOutEq₁, hOutEq₂]; exact hCore.2.2⟩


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
      qget(_ao.axiAw.valid) = 1#1 → InM2Addr qget(_ao.axiAw.addr))
    {P : Prop}
    (k :
      let f₁ := qget((feedChipRams18 rams₁ (feedChipBusEnv env₁ w₁)) .func)
      let f₂ := qget((feedChipRams18 rams₂ (feedChipBusEnv env₂ w₂)) .func)
      let socIn₁ := mkSocInFromMoore qget(st₁.vexCore.cpuAclk)
        (DbusAxi.dbusAxiFullOut.eval qget(st₁.vexCore.cpuAclk.dbusAxi))
        (combEval Debug.debugAclkMooreOut qget(st₁.vexCore.debugAclk)) ClockTicks5.allActive f₁
      let socIn₂ := mkSocInFromMoore qget(st₂.vexCore.cpuAclk)
        (DbusAxi.dbusAxiFullOut.eval qget(st₂.vexCore.cpuAclk.dbusAxi))
        (combEval Debug.debugAclkMooreOut qget(st₂.vexCore.debugAclk)) ClockTicks5.allActive f₂
      let r₁ := qCramAxiSoc.stepFn qget(st₁.soc) socIn₁
      let r₂ := qCramAxiSoc.stepFn qget(st₂.soc) socIn₂
      SocPubEq r₁.1 r₂.1 →
      qget(r₁.2 .externalResetVector) = qget(r₂.2 .externalResetVector) →
      qget(r₁.2 .cpuIrq) = qget(r₂.2 .cpuIrq) →
      qget(r₁.2 .mboxRam0) = qget(r₂.2 .mboxRam0) →
      qget(r₁.2 .mboxRam1) = qget(r₂.2 .mboxRam1) →
      qget(r₁.2 .m2Bready) = qget(r₂.2 .m2Bready) →
      qget(r₁.2 .m2Rready) = qget(r₂.2 .m2Rready) →
      qget(r₁.2 .m2Aw.valid) = qget(r₂.2 .m2Aw.valid) →
      (qget(r₁.2 .m2Aw.valid) = 1#1 → qget(r₁.2 .m2Aw) = qget(r₂.2 .m2Aw)) →
      qget(r₁.2 .m2W.valid) = qget(r₂.2 .m2W.valid) →
      (qget(r₁.2 .m2W.valid) = 1#1 → AxiWPayPubEq qget(r₁.2 .m2W.payload) qget(r₂.2 .m2W.payload)) →
      qget(r₁.2 .m2Ar.valid) = qget(r₂.2 .m2Ar.valid) →
      (qget(r₁.2 .m2Ar.valid) = 1#1 → qget(r₁.2 .m2Ar) = qget(r₂.2 .m2Ar)) →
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
          qget((qvec3Get qget(r₁.1 .crossbar.wr.masters) i) .w.temp.valid) = 0#1)) →
      (∀ Q : Prop,
        ((qget(st₁.soc.crossbar.rd.addr.ctrl.mAvalid) = 1#1 ∨
          qget(st₁.soc.crossbar.rd.addr.ctrl.mRcValid) = 1#1) →
            qget(st₁.soc.crossbar.rd.addr.ctrl.state) = 1#1 ∧
            qget(st₁.soc.crossbar.rd.addr.ctrl.sAready) = 0#1 ∧ Q) →
        (qget(socIn₁.dbusAr.valid) = 1#1 → Q) →
        (qget(r₁.1 .crossbar.rd.addr.ctrl.mAvalid) = 1#1 ∨
         qget(r₁.1 .crossbar.rd.addr.ctrl.mRcValid) = 1#1) →
          qget(r₁.1 .crossbar.rd.addr.ctrl.state) = 1#1 ∧
          qget(r₁.1 .crossbar.rd.addr.ctrl.sAready) = 0#1 ∧
          qget(r₁.2 .dbusArready) = 0#1 ∧ Q) →
      (∀ Q : Prop,
        ((qget(st₁.soc.crossbar.wr.addr.ctrl.mAvalid) = 1#1 ∨
          qget(st₁.soc.crossbar.wr.addr.ctrl.mRcValid) = 1#1) →
            qget(st₁.soc.crossbar.wr.addr.ctrl.state) = 1#1 ∧
            qget(st₁.soc.crossbar.wr.addr.ctrl.sAready) = 0#1 ∧ Q) →
        (qget(socIn₁.dbusAw.valid) = 1#1 → Q) →
        (qget(r₁.1 .crossbar.wr.addr.ctrl.mAvalid) = 1#1 ∨
         qget(r₁.1 .crossbar.wr.addr.ctrl.mRcValid) = 1#1) →
          qget(r₁.1 .crossbar.wr.addr.ctrl.state) = 1#1 ∧
          qget(r₁.1 .crossbar.wr.addr.ctrl.sAready) = 0#1 ∧
          qget(r₁.2 .dbusAwready) = 0#1 ∧ Q) → P) : P := by
  have hDbgM : combEval Debug.debugAclkMooreOut qget(st₁.vexCore.debugAclk) =
               combEval Debug.debugAclkMooreOut qget(st₂.vexCore.debugAclk) :=
    hPub.vexPub.debugAclkPub.moore_eq
  have hAxiP := dbusAxiFullOut_pubEq
    (a₁ := qget(st₁.vexCore.cpuAclk.dbusAxi)) (a₂ := qget(st₂.vexCore.cpuAclk.dbusAxi))
    hPub.vexPub.corePub.dbusAxiEq
  have hAxiC := dbusAxiFullOut_chan_props
    (a₁ := qget(st₁.vexCore.cpuAclk.dbusAxi)) (a₂ := qget(st₂.vexCore.cpuAclk.dbusAxi))
    hPub.vexPub.corePub.dbusAxiEq
  have hEnv := busEnvChipPubEq_m2_and_ibus hPub.chipEnvPub
  rcases hClean₁ with ⟨_, _, hRst₁, hTrst₁, _, _, _⟩
  rcases hClean₂ with ⟨_, _, hRst₂, hTrst₂, _, _, _⟩
  rcases hPinsEq with ⟨_, hPRsp, hIrq, hEMb, hDU, hDMm, hTrim, hMAc, hMTrm, hMBist, hMAtpg,
    hMRc, hMRcb, hMR0, hMR1⟩
  let ef₁ := qget((feedChipRams18 rams₁ (feedChipBusEnv env₁ w₁)) .func)
  let ef₂ := qget((feedChipRams18 rams₂ (feedChipBusEnv env₂ w₂)) .func)
  have hMbox : qget(ef₁.mboxSramExt) = qget(ef₂.mboxSramExt) := by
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
  have hF :
      qget(ef₁.rst) = 0#1 ∧ qget(ef₂.rst) = 0#1 ∧ qget(ef₁.jtagTrstN) = qget(ef₂.jtagTrstN) ∧
      qget(ef₁.pAxiRsp) = qget(ef₂.pAxiRsp) ∧ qget(ef₁.m2WrIn) = qget(ef₂.m2WrIn) ∧
      (qget(ef₁.m2RdIn.arready) = qget(ef₂.m2RdIn.arready) ∧
       qget(ef₁.m2RdIn.rid) = qget(ef₂.m2RdIn.rid) ∧
       qget(ef₁.m2RdIn.rresp) = qget(ef₂.m2RdIn.rresp) ∧
       qget(ef₁.m2RdIn.rlast) = qget(ef₂.m2RdIn.rlast) ∧
       qget(ef₁.m2RdIn.ruser) = qget(ef₂.m2RdIn.ruser) ∧
       qget(ef₁.m2RdIn.rvalid) = qget(ef₂.m2RdIn.rvalid)) ∧
      qget(ef₁.irqBanks) = qget(ef₂.irqBanks) ∧ qget(ef₁.extMbox) = qget(ef₂.extMbox) ∧
      qget(ef₁.defaultUser) = qget(ef₂.defaultUser) ∧ qget(ef₁.defaultMm) = qget(ef₂.defaultMm) ∧
      qget(ef₁.trimmingReset) = qget(ef₂.trimmingReset) ∧
      qget(ef₁.ibusRsp.rspValid) = qget(ef₂.ibusRsp.rspValid) ∧
      qget(ef₁.ibusMon.rlast) = qget(ef₂.ibusMon.rlast) ∧
      qget(ef₁.mboxSramExt) = qget(ef₂.mboxSramExt) :=
    ⟨hRst₁, hRst₂, hTrst₁.trans hTrst₂.symm, hPRsp, hEnv.1,
     ⟨hEnv.2.1, hEnv.2.2.1, hEnv.2.2.2.1, hEnv.2.2.2.2.1, hEnv.2.2.2.2.2.1, hEnv.2.2.2.2.2.2.1⟩,
     hIrq, hEMb, hDU, hDMm, hTrim, hEnv.2.2.2.2.2.2.2.1,
     congrArg (fun x : IBusExtMonIn.qtype.interp => qget(x.rlast)) hEnv.2.2.2.2.2.2.2.2, hMbox⟩
  have hCsr : qget(st₁.vexCore.cpuAclk.csrTrap) = qget(st₂.vexCore.cpuAclk.csrTrap) :=
    hPub.vexPub.corePub.csrTrapEq
  have hIc : qget(st₁.vexCore.cpuAclk.icache) = qget(st₂.vexCore.cpuAclk.icache) :=
    hPub.vexPub.corePub.icacheEq
  have hExV : qget(st₁.vexCore.cpuAclk.stages.ex.valid) =
      qget(st₂.vexCore.cpuAclk.stages.ex.valid) :=
    hPub.vexPub.corePub.stagesEq.1.1
  have hEnvC : qget(st₁.vexCore.cpuAclk.stages.ex.ctrl.mem.wb.envCtrl) =
      qget(st₂.vexCore.cpuAclk.stages.ex.ctrl.mem.wb.envCtrl) :=
    congrArg (fun c : StageRegs.ExCtrlRec => c.mem.wb.envCtrl)
      hPub.vexPub.corePub.stagesEq.1.2.2.2.2
  have hAwM2₁' :
      let _ao := DbusAxi.dbusAxiFullOut.eval qget(st₁.vexCore.cpuAclk.dbusAxi)
      qget(_ao.axiAw.valid) = 1#1 → InM2Addr qget(_ao.axiAw.addr) := hAwM2₁
  dsimp only [ef₁, ef₂] at hF
  dsimp only at hAwM2₁'
  generalize DbusAxi.dbusAxiFullOut.eval qget(st₁.vexCore.cpuAclk.dbusAxi) = ao₁
    at hAxiP hAxiC hAwM2₁' k
  generalize DbusAxi.dbusAxiFullOut.eval qget(st₂.vexCore.cpuAclk.dbusAxi) = ao₂
    at hAxiP hAxiC k
  generalize combEval Debug.debugAclkMooreOut qget(st₁.vexCore.debugAclk) = dm₁ at hDbgM k
  generalize combEval Debug.debugAclkMooreOut qget(st₂.vexCore.debugAclk) = dm₂ at hDbgM k
  generalize qget((feedChipRams18 rams₁ (feedChipBusEnv env₁ w₁)) .func) = f₁ at hF k
  generalize qget((feedChipRams18 rams₂ (feedChipBusEnv env₂ w₂)) .func) = f₂ at hF k
  subst hDbgM
  rcases hF with
    ⟨hER1, hER2, hETr, hEPR, hEMW, hEMR, hEIq, hEMb', hEDU, hEDM, hETm, hERv, hERl, hMb⟩
  let socIn₁ := mkSocInFromMoore qget(st₁.vexCore.cpuAclk) ao₁ dm₁ ClockTicks5.allActive f₁
  let socIn₂ := mkSocInFromMoore qget(st₂.vexCore.cpuAclk) ao₂ dm₁ ClockTicks5.allActive f₂
  have hCU : qget(socIn₁.coreUserExt) = qget(socIn₂.coreUserExt) :=
    Prod.ext (congrArg (fun c : CsrTrap.CsrTrapState.interp => qget(c.file.satp.asid)) hCsr)
      (Prod.ext
        (congrArg (fun c : CsrTrap.CsrTrapState.interp =>
          if (qget(dm₁.cpuCtrl.godmode) != 0#1) = true then 3#2 else qget(c.file.privilege)) hCsr)
        (Prod.ext hEDU (Prod.ext hEDM rfl)))
  have hId : qget(socIn₁.idleExt) = qget(socIn₂.idleExt) :=
    Prod.ext
      ((congrArg (fun v : BitVec 1 =>
          v &&& BitVec.ofBool (qget(st₁.vexCore.cpuAclk.stages.ex.ctrl.mem.wb.envCtrl) ==
            EnvCtrl.wfi.toQ)) hExV).trans
        (congrArg (fun ec : BitVec 3 =>
          qget(st₂.vexCore.cpuAclk.stages.ex.valid) &&&
            BitVec.ofBool (ec == EnvCtrl.wfi.toQ)) hEnvC))
      (Prod.ext
        (congrArg (fun ic : ICache.ICacheStateRec.qtype.interp =>
          qget(ic.loader.valid) &&& BitVec.ofBool (qget(ic.loader.cmdSent) == 0#1)) hIc)
        (Prod.ext hERv (Prod.ext rfl (Prod.ext hERl rfl))))
  rcases qCramAxiSoc_pubEq_step (inp₁ := socIn₁) (inp₂ := socIn₂) hPub.socPub
      rfl hER1 rfl hER2 hETr
      hAxiP.2.2.2.2.2.2.2.1 hAxiP.2.2.2.2.2.2.2.2.2.2
      hEPR hEMW hEMR hEIq hEMb' hCU hETm rfl hId hMb
      hAxiP.2.2.2.1
      (fun hOr => (hAxiC.2.2 (hOr.elim
        (fun h => (hAxiC.2.1 h).1) (fun h => (hCbInv₁.wrCtrlInv h).2.2.1))).2)
      hAwM2₁'
      hAxiP.2.2.2.2.2.1 hAxiP.2.2.2.2.2.2.1
      hAxiP.2.2.2.2.2.2.2.2.1
      (fun hOr => (hAxiC.2.2 (hOr.elim
        (fun h => (hAxiC.1 h).1) (fun h => (hCbInv₁.rdCtrlInv h).2.2.1))).1)
      hCbInv₁.wrM01Unused with
    ⟨hSocPub, _, _, hSocRv, hSocIq, hSocMb0, hSocMb1, hSocBr, hSocRr,
     hSocAwV, hSocAwP, hSocWV, hSocWP, hSocArV, hSocArP, hSocWrU, hSocRdC, hSocWrC⟩
  exact k hSocPub hSocRv hSocIq hSocMb0 hSocMb1 hSocBr hSocRr
    hSocAwV hSocAwP hSocWV hSocWP hSocArV hSocArP hSocWrU hSocRdC hSocWrC

private theorem ite_eq1_congr {α : Type} {v₁ v₂ : BitVec 1} {a₁ a₂ z : α}
    (hv : v₁ = v₂) (hp : v₁ = 1#1 → a₁ = a₂) :
    (if (v₁ == 1#1) = true then a₁ else z) = (if (v₂ == 1#1) = true then a₂ else z) := by
  subst hv
  by_cases h : (v₁ == 1#1) = true
  · simp only [h, ↓reduceIte]; exact hp (beq_iff_eq.mp h)
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

private theorem chipTimingObs_mk_eq
    {iv₁ iv₂ : BitVec 1} {ia₁ ia₂ : BitVec 32} {awv₁ awv₂ : BitVec 1}
    {awa₁ awa₂ : BitVec 32} {awl₁ awl₂ : BitVec 8} {aws₁ aws₂ : BitVec 3}
    {wv₁ wv₂ : BitVec 1} {ws₁ ws₂ : BitVec 4} {wl₁ wl₂ : BitVec 1}
    {arv₁ arv₂ : BitVec 1} {ara₁ ara₂ : BitVec 32} {arl₁ arl₂ : BitVec 8}
    {ars₁ ars₂ : BitVec 3} {rr₁ rr₂ br₁ br₂ : BitVec 1}
    (h1 : iv₁ = iv₂) (h2 : ia₁ = ia₂) (h3 : awv₁ = awv₂) (h4 : awa₁ = awa₂) (h5 : awl₁ = awl₂)
    (h6 : aws₁ = aws₂) (h7 : wv₁ = wv₂) (h8 : ws₁ = ws₂) (h9 : wl₁ = wl₂) (h10 : arv₁ = arv₂)
    (h11 : ara₁ = ara₂) (h12 : arl₁ = arl₂) (h13 : ars₁ = ars₂) (h14 : rr₁ = rr₂)
    (h15 : br₁ = br₂) :
    ChipTimingObs.mk iv₁ ia₁ awv₁ awa₁ awl₁ aws₁ wv₁ ws₁ wl₁ arv₁ ara₁ arl₁ ars₁ rr₁ br₁ =
    ChipTimingObs.mk iv₂ ia₂ awv₂ awa₂ awl₂ aws₂ wv₂ ws₂ wl₂ arv₂ ara₂ arl₂ ars₂ rr₂ br₂ := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15; rfl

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
    chipTimingObsOfChipOut o₁ = chipTimingObsOfChipOut o₂ :=
  chipTimingObs_mk_eq hIv hIa hAwV
    (ite_eq1_congr hAwV fun h =>
      congrArg (fun _x : AxiAddrChan.qtype.interp => qget(_x.payload.addr)) (hAwP h))
    (ite_eq1_congr hAwV fun h =>
      congrArg (fun _x : AxiAddrChan.qtype.interp => qget(_x.payload.len)) (hAwP h))
    (ite_eq1_congr hAwV fun h =>
      congrArg (fun _x : AxiAddrChan.qtype.interp => qget(_x.payload.size)) (hAwP h))
    hWV
    (ite_eq1_congr hWV fun h => (hWP h).1)
    (ite_eq1_congr hWV fun h => (hWP h).2)
    hArV
    (ite_eq1_congr hArV fun h =>
      congrArg (fun _x : AxiAddrChan.qtype.interp => qget(_x.payload.addr)) (hArP h))
    (ite_eq1_congr hArV fun h =>
      congrArg (fun _x : AxiAddrChan.qtype.interp => qget(_x.payload.len)) (hArP h))
    (ite_eq1_congr hArV fun h =>
      congrArg (fun _x : AxiAddrChan.qtype.interp => qget(_x.payload.size)) (hArP h))
    hRr hBr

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

private theorem step_decomp_cps (st : Baochip1xState.interp) (e : Baochip1xSiliconWrapIn.interp)
    (hTk : qget(e.ticks) = ClockTicks5.allActive) (hSe : qget(e.testSe) = 0#1)
    (hCa : qget(e.func.cacheSramExt.cmAtpg) = 0#1) {P : Prop}
    (k : let _r := qBaochip1xSiliconWrap.stepFn st e
         let _sr := qCramAxiSoc.stepFn qget(st.soc)
           (socInOfBaochip1x st ClockTicks5.allActive qget(e.func))
         let _vr := Core.qVexRiscvCore.stepFn qget(st.vexCore) (vexInOfBaochip1x st e)
         qget(_r.1 .soc) = _sr.1 →
         qget(_r.2 .ibusCmd) = qget(_vr.2 .ibusCmd) →
         qget(_r.2 .m2Aw) = qget(_sr.2 .m2Aw) →
         qget(_r.2 .m2W) = qget(_sr.2 .m2W) →
         qget(_r.2 .m2Bready) = qget(_sr.2 .m2Bready) →
         qget(_r.2 .m2Ar) = qget(_sr.2 .m2Ar) →
         qget(_r.2 .m2Rready) = qget(_sr.2 .m2Rready) →
         qget(_r.2 .mboxRam0) = qget(_sr.2 .mboxRam0) →
         qget(_r.2 .mboxRam1) = qget(_sr.2 .mboxRam1) → P) : P := by
  rcases baochip1x_step_full_decomp st e hTk hSe hCa with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact k h1 h2 h3 h4 h5 h6 h7 h8 h9

private theorem vexIn_projs_cps (st : Baochip1xState.interp) (e : Baochip1xSiliconWrapIn.interp)
    (hTk : qget(e.ticks) = ClockTicks5.allActive) {P : Prop}
    (k : let _v := vexInOfBaochip1x st e
         let _sr := (qCramAxiSoc.stepFn qget(st.soc)
           (socInOfBaochip1x st ClockTicks5.allActive qget(e.func))).2
         qget(_v.ticks) = (1#1, 1#1, 1#1, ()) →
         qget(_v.externalResetVector) = qget(_sr.externalResetVector) →
         qget(_v.extIrq) = qget(_sr.cpuIrq) →
         qget(_v.jtag) = qget(e.func.jtag) →
         qget(_v.dbusAxi.arReady) = qget(_sr.dbusArready) →
         qget(_v.dbusAxi.awReady) = qget(_sr.dbusAwready) → P) : P := by
  have hV : vexInOfBaochip1x st e = mkVexInFromSocOut ClockTicks5.allActive qget(e.func)
      qget(e.func.cacheSramExt)
      (qCramAxiSoc.stepFn qget(st.soc)
        (socInOfBaochip1x st ClockTicks5.allActive qget(e.func))).2 := by
    unfold vexInOfBaochip1x; rw [hTk]
  dsimp only at k
  rw [hV] at k
  generalize (qCramAxiSoc.stepFn qget(st.soc)
    (socInOfBaochip1x st ClockTicks5.allActive qget(e.func))).2 = sr at k
  exact k rfl rfl rfl rfl rfl rfl

private theorem extract_vexStep_cps (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp) (ramTrace : Nat → ChipRams18)
    (envTrace : Nat → Bao1xBusEnvState) (k t : Nat)
    (hRun : QuartzChipClosedRun q0 inputs ramTrace envTrace k)
    (hPins : Bao1xCleanPinSchedule inputs k) (ht : t < k) {P : Prop}
    (f : let eff := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
         let st := qBaochip1xSiliconWrap.stateAt q0 eff t
         let _st' := qBaochip1xSiliconWrap.stateAt q0 eff (t + 1)
         let vexIn := vexInOfBaochip1x st (eff t)
         let vexRes := Core.qVexRiscvCore.stepFn qget(st.vexCore) vexIn
         qget(_st'.vexCore) = vexRes.1 →
         CacheRams16Step (projCmdsFromCoreOut vexRes.2) (ramTrace t).cache
           (ramTrace (t + 1)).cache →
         qget(vexIn.ticks.tickAclkPos) = 1#1 →
         qget(vexIn.debugReset) = 0#1 →
         (qget(st.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) →
           DebugAclkIdle qget(st.vexCore.debugAclk) →
           qget(vexIn.rst) = 0#1 ∧
           qget(_st'.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ())) → P) : P := by
  rcases quartzChipClosedRun_extract_vexStep q0 inputs ramTrace envTrace k hRun hPins t ht with
    ⟨_, hVex, hCache, _, hTk, hDr, _, _, hSync⟩
  exact f hVex hCache hTk hDr hSync

private theorem crossbarChipInv_of_projs {st : Baochip1xStateRec.qtype.interp}
    {s : CramAxiSocState.interp} {v : Core.VexCoreState.interp}
    (hs : qget(st.soc) = s) (hv : qget(st.vexCore) = v)
    (h : CrossbarChipInv qget(v.cpuAclk.dbusAxi) qget(s.crossbar)) :
    CrossbarChipInv qget(st.vexCore.cpuAclk.dbusAxi) qget(st.soc.crossbar) := by
  have hs' : qget(st.soc.crossbar) = qget(s.crossbar) :=
    congrArg (fun x : CramAxiSocState.interp => qget(x.crossbar)) hs
  have hv' : qget(st.vexCore.cpuAclk.dbusAxi) = qget(v.cpuAclk.dbusAxi) :=
    congrArg (fun x : Core.VexCoreState.interp => qget(x.cpuAclk.dbusAxi)) hv
  rw [hs', hv']; exact h

private theorem mboxRam_cmds_eq {o₁ o₂ : Baochip1xOutRec.qtype.interp}
    (hMb0 : qget(o₁.mboxRam0) = qget(o₂.mboxRam0))
    (hMb1 : qget(o₁.mboxRam1) = qget(o₂.mboxRam1)) :
    (projChipRams18Cmd o₁).mbox = (projChipRams18Cmd o₂).mbox := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact congrArg projRamCmdUnmasked hMb0
  | 1, _ => exact congrArg projRamCmdUnmasked hMb1
  | k + 2, hi => exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 2 k))

private theorem axiAddrChan_valid_eq_and_imp
    {a₁ a₂ b₁ b₂ : AxiAddrChan.qtype.interp}
    (h1 : a₁ = b₁) (h2 : a₂ = b₂)
    (hV : qget(b₁.valid) = qget(b₂.valid))
    (hP : qget(b₁.valid) = 1#1 → b₁ = b₂) :
    qget(a₁.valid) = qget(a₂.valid) ∧ (qget(a₁.valid) = 1#1 → a₁ = a₂) := by
  subst h1 h2; exact ⟨hV, hP⟩

private theorem axiWChan_valid_eq_and_imp
    {a₁ a₂ b₁ b₂ : AxiWChan.qtype.interp}
    (h1 : a₁ = b₁) (h2 : a₂ = b₂)
    (hV : qget(b₁.valid) = qget(b₂.valid))
    (hP : qget(b₁.valid) = 1#1 → AxiWPayPubEq qget(b₁.payload) qget(b₂.payload)) :
    qget(a₁.valid) = qget(a₂.valid) ∧
      (qget(a₁.valid) = 1#1 → AxiWPayPubEq qget(a₁.payload) qget(a₂.payload)) := by
  subst h1 h2; exact ⟨hV, hP⟩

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
  refine extract_vexStep_cps q0₁ inputs₁ ramTrace₁ envTrace₁ k₁ t hRun₁ hPins₁ ht₁
    fun hExtVex1 hExtCache1 hExtTk1 hExtDr1 hExtSync1 => ?_
  refine extract_vexStep_cps q0₂ inputs₂ ramTrace₂ envTrace₂ k₂ t hRun₂ hPins₂ ht₂
    fun hExtVex2 hExtCache2 _ hExtDr2 hExtSync2 => ?_
  have hSyncStep₁ := hExtSync1 hSync₁ hDbgIdle₁
  have hSyncStep₂ := hExtSync2 hSync₂ hDbgIdle₂
  have hEffTks₁ : qget((eff₁ t) .ticks) = ClockTicks5.allActive := (hPins₁ t ht₁).2.1
  have hEffTks₂ : qget((eff₂ t) .ticks) = ClockTicks5.allActive := (hPins₂ t ht₂).2.1
  refine step_decomp_cps st₁ (eff₁ t) hEffTks₁ (hPins₁ t ht₁).1.1 (hPins₁ t ht₁).1.2.2.2.2.1
    fun hD1Soc hD1Ib hD1Aw hD1W hD1Br hD1Ar hD1Rr hD1Mb0 hD1Mb1 => ?_
  refine step_decomp_cps st₂ (eff₂ t) hEffTks₂ (hPins₂ t ht₂).1.1 (hPins₂ t ht₂).1.2.2.2.2.1
    fun hD2Soc hD2Ib hD2Aw hD2W hD2Br hD2Ar hD2Rr hD2Mb0 hD2Mb1 => ?_
  refine baochip1x_soc_pubEq_step_aux hPub hCbInv₁ (hPins₁ t ht₁) (hPins₂ t ht₂) hPinsEq hAwM2₁
    fun hSocPub hSocRv hSocIq hSocMb0 hSocMb1 hSocBr hSocRr
        hSocAwV hSocAwP hSocWV hSocWP hSocArV hSocArP hSocWrU hSocRdC hSocWrC => ?_
  have hCoupEq₁ := hCoup₁.coreStepEquiv t ht₁
  have hCoupEq₂ := hCoup₂.coreStepEquiv t ht₂
  have hVexStep₁ : VexCoreBusStep
      (qget(st₁.vexCore), (ramTrace₁ t).cache) (coreEnv₁ t) vexIn₁
      (qget(st₁'.vexCore), (ramTrace₁ (t + 1)).cache) (coreEnv₁ (t + 1)) :=
    ⟨⟨by rw [hCoupEq₁]; exact hExtVex1, by rw [hCoupEq₁]; exact hExtCache1⟩,
     by rw [hCoupEq₁]; exact hCoup₁.coreEnvStep t ht₁⟩
  have hVexStep₂ : VexCoreBusStep
      (qget(st₂.vexCore), (ramTrace₂ t).cache) (coreEnv₂ t) vexIn₂
      (qget(st₂'.vexCore), (ramTrace₂ (t + 1)).cache) (coreEnv₂ (t + 1)) :=
    ⟨⟨by rw [hCoupEq₂]; exact hExtVex2, by rw [hCoupEq₂]; exact hExtCache2⟩,
     by rw [hCoupEq₂]; exact hCoup₂.coreEnvStep t ht₂⟩
  refine vexIn_projs_cps st₁ (eff₁ t) hEffTks₁ fun hP1Tk hP1Rv hP1Iq hP1J hP1ArR hP1AwR => ?_
  refine vexIn_projs_cps st₂ (eff₂ t) hEffTks₂ fun hP2Tk hP2Rv hP2Iq hP2J _ _ => ?_
  have hJ : qget((eff₁ t) .func.jtag) = qget((eff₂ t) .func.jtag) := hPinsEq.1
  have hCacheCmdEq :
      projCmdsFromCoreOut
        (Core.qVexRiscvCore.stepFn qget(st₁.vexCore)
          (feedRamsToVexCore (ramTrace₁ t).cache (feedVexCoreBusEnv (coreEnv₁ t) vexIn₁))).2 =
      (projChipRams18Cmd out₁).cache := by
    rw [hCoupEq₁]
    exact (baochip1x_step_core_and_m2 st₁ (ramTrace₁ t) (envTrace₁ t) (inputs₁ t)
      (hPins₁ t ht₁)).2.2.1.symm
  have hVexLock := hVexStepLock (hP1Tk.trans hP2Tk.symm) hExtTk1
    hSyncStep₁.1 hSyncStep₂.1 (hExtDr1.trans hExtDr2.symm)
    (hP1Rv.trans (hSocRv.trans hP2Rv.symm))
    (hP1Iq.trans (hSocIq.trans hP2Iq.symm))
    (hP1J.trans (hJ.trans hP2J.symm))
    (by rw [hCacheCmdEq]; exact hRdw.1)
    hVexStep₁ hVexStep₂
  have hRunOut₁ :=
    (quartzChipClosedRun_iff_chipOut q0₁ inputs₁ ramTrace₁ envTrace₁ k₁).mp hRun₁ t ht₁
  have hRunOut₂ :=
    (quartzChipClosedRun_iff_chipOut q0₂ inputs₂ ramTrace₂ envTrace₂ k₂).mp hRun₂ t ht₂
  have hCoreObs' : coreTimingObsOfCoreOut qget(st₁.vexCore.cpuAclk) vexRes₁.2 =
      coreTimingObsOfCoreOut qget(st₂.vexCore.cpuAclk) vexRes₂.2 := by
    have hCo := hVexLock.2.2.2.2; rwa [hCoupEq₁, hCoupEq₂] at hCo
  have hWbFireEq : qget((coreWbCommit qget(st₁.vexCore.cpuAclk)) .fire) =
      qget((coreWbCommit qget(st₂.vexCore.cpuAclk)) .fire) :=
    congrArg CoreTimingObs.wbFire hCoreObs'
  have hIbusEq : qget(out₁.ibusCmd.cmdValid) = qget(out₂.ibusCmd.cmdValid) ∧
      qget(out₁.ibusCmd.cmdAddr) = qget(out₂.ibusCmd.cmdAddr) := by
    have hV := congrArg CoreTimingObs.ibusCmdValid hCoreObs'
    have hA := congrArg CoreTimingObs.ibusCmdAddr hCoreObs'
    exact ⟨(congrArg (fun x : Core.IBusMemCmdOutRec.qtype.interp => qget(x.cmdValid)) hD1Ib).trans
        (hV.trans
          (congrArg (fun x : Core.IBusMemCmdOutRec.qtype.interp => qget(x.cmdValid)) hD2Ib).symm),
      (congrArg (fun x : Core.IBusMemCmdOutRec.qtype.interp => qget(x.cmdAddr)) hD1Ib).trans
        (hA.trans
          (congrArg (fun x : Core.IBusMemCmdOutRec.qtype.interp => qget(x.cmdAddr)) hD2Ib).symm)⟩
  have hSocPub' : SocPubEq qget(st₁'.soc) qget(st₂'.soc) := by
    change SocPubEq qget((qBaochip1xSiliconWrap.stepFn st₁ (eff₁ t)).1 .soc)
                    qget((qBaochip1xSiliconWrap.stepFn st₂ (eff₂ t)).1 .soc)
    rw [hD1Soc, hD2Soc]; exact hSocPub
  have hMboxCmdEq : (projChipRams18Cmd out₁).mbox = (projChipRams18Cmd out₂).mbox :=
    mboxRam_cmds_eq (hD1Mb0.trans (hSocMb0.trans hD2Mb0.symm))
      (hD1Mb1.trans (hSocMb1.trans hD2Mb1.symm))
  have hMboxRams' : (ramTrace₁ (t + 1)).mbox = (ramTrace₂ (t + 1)).mbox := by
    funext c
    have hS1 := hRunOut₁.1.2 c; have hS2 := hRunOut₂.1.2 c
    rw [← hPub.mboxRamsEq, ← hMboxCmdEq] at hS2
    exact syncRamStep_eq_of_cmdPubEq (ramCmdPubEq_refl _) hS1 hS2 (hRdw.2 c)
  have hM2AwEq := axiAddrChan_valid_eq_and_imp hD1Aw hD2Aw hSocAwV hSocAwP
  have hM2WEq := axiWChan_valid_eq_and_imp hD1W hD2W hSocWV hSocWP
  have hM2BrEq : qget(out₁.m2Bready) = qget(out₂.m2Bready) :=
    hD1Br.trans (hSocBr.trans hD2Br.symm)
  have hM2ArEq := axiAddrChan_valid_eq_and_imp hD1Ar hD2Ar hSocArV hSocArP
  have hM2RrEq : qget(out₁.m2Rready) = qget(out₂.m2Rready) :=
    hD1Rr.trans (hSocRr.trans hD2Rr.symm)
  have hChipEnv' : BusEnvChipPubEq (envTrace₁ (t + 1)) (envTrace₂ (t + 1)) := by
    rw [hRunOut₁.2, hRunOut₂.2]
    exact busEnvChipPubEq_step_of_chipOut (o₁ := out₁) (o₂ := out₂)
      hPub.chipEnvPub hIbusEq.1 hIbusEq.2 hM2AwEq.1 hM2AwEq.2
      hM2WEq.1 hM2BrEq hM2ArEq.1 hM2ArEq.2 hM2RrEq
  have hCbInv' : CrossbarChipInv qget(st₁'.vexCore.cpuAclk.dbusAxi) qget(st₁'.soc.crossbar) := by
    have hAxiC1 := dbusAxiFullOut_chan_props hPub.vexPub.corePub.dbusAxiEq
    refine crossbarChipInv_of_projs hD1Soc hExtVex1 ⟨?_, ?_, hSocWrU⟩
    · intro hAct
      let P : Prop :=
        qget(st₁.vexCore.cpuAclk.dbusAxi.s2m.valid) = 1#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.s2m.payload.wr) = 0#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.forkAddrEn) = 1#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.inBurst) = 0#1
      obtain ⟨hSt1, hAr0, hDAr0, hSv, hWr0, hFa, hIb⟩ :=
        hSocRdC P hCbInv₁.rdCtrlInv hAxiC1.1 hAct
      have hHold := qVexRiscvCore_stepFn_dbusAxi_holds_s2m_of_not_ready qget(st₁.vexCore) vexIn₁
        hExtTk1 hSyncStep₁.1 hSv hFa hIb (Or.inl ⟨hWr0, hP1ArR.trans hDAr0⟩)
      exact ⟨hSt1, hAr0, hHold.1, hHold.2.1.trans hWr0, hHold.2.2.1, hHold.2.2.2⟩
    · intro hAct
      let P : Prop :=
        qget(st₁.vexCore.cpuAclk.dbusAxi.s2m.valid) = 1#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.s2m.payload.wr) = 1#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.forkAddrEn) = 1#1 ∧
        qget(st₁.vexCore.cpuAclk.dbusAxi.inBurst) = 0#1
      obtain ⟨hSt1, hAw0, hDAw0, hSv, hWr1, hFa, hIb⟩ :=
        hSocWrC P hCbInv₁.wrCtrlInv hAxiC1.2.1 hAct
      have hHold := qVexRiscvCore_stepFn_dbusAxi_holds_s2m_of_not_ready qget(st₁.vexCore) vexIn₁
        hExtTk1 hSyncStep₁.1 hSv hFa hIb (Or.inr ⟨hWr1, hP1AwR.trans hDAw0⟩)
      exact ⟨hSt1, hAw0, hHold.1, hHold.2.1.trans hWr1, hHold.2.2.1, hHold.2.2.2⟩
  have hObsEq : chipTimingObsOfChipOut out₁ = chipTimingObsOfChipOut out₂ :=
    chipTimingObsOfChipOut_congr (o₁ := out₁) (o₂ := out₂)
      hIbusEq.1 hIbusEq.2 hM2AwEq.1 hM2AwEq.2 hM2WEq.1 hM2WEq.2
      hM2ArEq.1 hM2ArEq.2 hM2RrEq hM2BrEq
  exact ⟨⟨hVexLock.1, hSocPub', hMboxRams', hChipEnv'⟩, hCbInv',
    hVexLock.2.1, hVexLock.2.2.1, hSyncStep₁.2, hSyncStep₂.2, hVexLock.2.2.2.1, hObsEq, hWbFireEq⟩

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
  let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
  let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
  let st₁ := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t
  let st₂ := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t
  let st₁' := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ (t + 1)
  let st₂' := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ (t + 1)
  have hGen := @quartzChipStep_pubStateEq_lockstep_2k_of_vexLock
    q0₁ q0₂ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ k k t
    ht ht hRun₁ hRun₂ hPins₁ hPins₂ hCoup₁ hCoup₂ hPub hCbInv₁ hDbgIdle₁ hSync₁ hSync₂
    hPinsEq hRdw hAwM2₁
    (fun hTks hTk1 hR1 hR2 hDr hRv hIrq hJ hRdwC hS1 hS2 =>
      @vexCoreBusStep_pubStateEqNS_lockstep
        (qget(st₁.vexCore), (ramTrace₁ t).cache) (qget(st₁'.vexCore), (ramTrace₁ (t + 1)).cache)
        (qget(st₂.vexCore), (ramTrace₂ t).cache) (qget(st₂'.vexCore), (ramTrace₂ (t + 1)).cache)
        (coreEnv₁ t) (coreEnv₁ (t + 1)) (coreEnv₂ t) (coreEnv₂ (t + 1))
        (vexInOfBaochip1x st₁ (eff₁ t)) (vexInOfBaochip1x st₂ (eff₂ t))
        hPub.vexPub hDbgIdle₁ hBare₁ hBare₂ hPtwRsp0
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
