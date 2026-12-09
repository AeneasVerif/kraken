/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Debug
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

@[expose] public section

/-!
# Functional Specifications & Inductive Invariants for `Debug` (`412` FF)
  (`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs`)

Plain-Lean specifications and zero-sorry (`<= std3`) proofs targeting the CEC-verified
3-clock-domain
Quartz RTL in `LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Debug`:

1. **`DebugAclkIdle` & `stepDebugAclk_preserves_debugIdle`:**
   Explicitly includes `resetIt = 0#1 ∧ resetItRegNext = 0#1`, `inject.injectFsm = InjectFsm.idle`,
   `inject.stepInhibit = 0#1`, `¬debugUsed`, `¬disableEbreak`, `¬godmode`, `¬haltIt`, `¬stepIt`,
   `¬dataLoaded`, `¬flowCcDst.m2sValid`, `buf0 = buf1 = hit`, and `∀ i < 4, breakpoints[i].valid =
   0#1`.
   Proves `stepDebugAclk` preserves `DebugAclkIdle` and `debugAclkMooreOut` outputs `cpuCtrl = 0`,
   `debugResetOut = 0#1`, `busCmd.valid = 0#1`, `injectValid = 0#1`, and `anyBpHit = 0#1`
   (completely decoupling all 412 debug/JTAG flops from `stepCpuAclk`).
2. **`debugReset_establishes_debugAclkIdle`:**
   Proves from ANY arbitrary power-on `DebugAclkState` that holding `rst = 1#1 ∧ debugReset = 1#1`
   with constant `flowCcSrc.target` for 3 `aclk↑` cycles establishes full `DebugAclkIdle`
   (matching silicon's 2-FF CDC synchronizer flush + `resetIt → resetItRegNext` pipeline).
3. **`stepJtagTckPos_5tick_reset`:**
   Proves ≥5 `stepJtagTckPos` ticks with `tms = 1#1` forces `tap.fsmState = TapState.reset`.
4. **`debugJtagTickWrap_aclk_quiescent` & `debugJtagTickWrap_tck_quiescent`:**
   Proves exact clock-domain isolation when `tickAclkPos = 0#1`, `tickTckPos = 0#1`, or `tickTckNeg
   = 0#1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Debug

/-! ## 1. `DebugAclkIdle` Predicate & Moore Quiescence Views -/

/-- All 4 hardware breakpoints in `QVec HwBreakpoint.interp 4` have `valid = 0#1`. -/
def AllBpsInvalid (bps : QVec HwBreakpoint.interp 4) : Prop :=
  match bps with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 .nil))) =>
      b0.1 = 0#1 ∧ b1.1 = 0#1 ∧ b2.1 = 0#1 ∧ b3.1 = 0#1

/-- All-zero `DebugCoreCtrl` (`debugUsed = disableEbreak = godmode = haltIt = stepIt = 0#1`). -/
abbrev debugCoreCtrlZero : DebugCoreCtrl.interp := (0#1, 0#1, 0#1, 0#1, 0#1, ())

/-- Idle predicate on `DebugPluginState` (`171` FF), explicitly including `resetIt = 0#1` and
`resetItRegNext = 0#1`. -/
def DebugPluginIdle (p : DebugPluginState.interp) : Prop :=
  let (bps, _, dUsed, dDisEb, dGod, dHalt, _, _, rIt, rItN, dStep, _, _, _) := p
  AllBpsInvalid bps ∧
  dUsed = 0#1 ∧ dDisEb = 0#1 ∧ dGod = 0#1 ∧ dHalt = 0#1 ∧
  rIt = 0#1 ∧ rItN = 0#1 ∧ dStep = 0#1

/-- Full idle invariant for `DebugAclkState` (`327` FF = `DebugPlugin` + `SystemDebugger` +
`JtagBridgeAclk` + `DebugInject`). -/
def DebugAclkIdle (st : DebugAclkState.interp) : Prop :=
  DebugPluginIdle qget(st.plugin) ∧
  qget(st.sysDbg.dataLoaded) = 0#1 ∧
  (qget(st.jtagAclk.flowCcDst.buf0) = qget(st.jtagAclk.flowCcDst.buf1) ∧
   qget(st.jtagAclk.flowCcDst.buf1) = qget(st.jtagAclk.flowCcDst.hit) ∧
   qget(st.jtagAclk.flowCcDst.m2sValid) = 0#1) ∧
  (qget(st.inject.injectFsm) = InjectFsm.idle.toQ ∧ qget(st.inject.stepInhibit) = 0#1)

/-- Debug-injection active predicate (`injectFsm = wait2 ∨ injectFsm = issue`). -/
def injectValidOf (inj : DebugInjectState.interp) : BitVec 1 :=
  let fsm : BitVec 3 := inj.1
  BitVec.ofBool (fsm == InjectFsm.wait2.toQ || fsm == InjectFsm.issue.toQ)

/-- `AllBpsInvalid` implies `anyBpHit` evaluates to `0#1` for every 32-bit PC. -/
theorem anyBpHit_eq_zero_of_allBpsInvalid
    (bps : QVec HwBreakpoint.interp 4) (pc : BitVec 32)
    (hBps : AllBpsInvalid bps) :
    (anyBpHit (var := QType.interp) (fn :=
      QType.interpFn) (.const bps) (.const pc)).interp = 0#1 := by
  cases bps with | cons b0 tl1 => cases tl1 with | cons b1 tl2 =>
  cases tl2 with | cons b2 tl3 => cases tl3 with | cons b3 tl4 => cases tl4 with | nil =>
  rcases b0 with ⟨v0, p0, ⟨⟩⟩; rcases b1 with ⟨v1, p1, ⟨⟩⟩
  rcases b2 with ⟨v2, p2, ⟨⟩⟩; rcases b3 with ⟨v3, p3, ⟨⟩⟩
  rcases hBps with ⟨hv0, hv1, hv2, hv3⟩
  subst hv0 hv1 hv2 hv3
  change (0#1 &&& BitVec.ofBool (p0 == BitVec.extractLsb' 1 31 pc)) |||
         ((0#1 &&& BitVec.ofBool (p1 == BitVec.extractLsb' 1 31 pc)) |||
          ((0#1 &&& BitVec.ofBool (p2 == BitVec.extractLsb' 1 31 pc)) |||
           (0#1 &&& BitVec.ofBool (p3 == BitVec.extractLsb' 1 31 pc)))) = 0#1
  simp

/-- Wave-1 `debugAclkMooreOut` emits all-zero debug control, `debugResetOut = 0#1`,
`busCmd.valid = 0#1`, `injectValid = 0#1`, and `anyBpHit = 0#1` whenever `DebugAclkIdle st`. -/
theorem debugAclkMooreOut_quiescent
    (st : DebugAclkState.interp) (hIdle : DebugAclkIdle st) :
    let m := debugAclkMooreOut.eval st
    m.1 = debugCoreCtrlZero ∧
    qget(m.debugResetOut) = 0#1 ∧
    qget(m.busCmd.valid) = 0#1 ∧
    injectValidOf qget(m.inject) = 0#1 ∧
    AllBpsInvalid qget(m.breakpoints) ∧
    (∀ pc : BitVec 32,
      (anyBpHit (var := QType.interp) (fn :=
        QType.interpFn) (.const qget(m.breakpoints)) (.const pc)).interp = 0#1) := by
  rcases st with ⟨⟨bps, busD, dU, dEb, gm, hIt, hBrk, pB, rIt, rItN, sIt, cF, rLo, ⟨⟩⟩,
                  ⟨dSh, hSh, cnt, dLd, hLd, ⟨⟩⟩,
                  ⟨⟨b0, b1, hit, m2sV, m2sP, ⟨⟩⟩, rsp, ⟨⟩⟩,
                  ⟨fsm, stepInh, injInst, ⟨⟩⟩, ⟨⟩⟩
  rcases hIdle with ⟨⟨hBps, hdU, hdEb, hgm, hhIt, hrIt, hrItN, hsIt⟩, hdLd, ⟨_, _, _⟩, ⟨hfsm, _⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hBps hdU hdEb hgm hhIt hrIt hrItN hsIt hdLd hfsm
  subst hdU hdEb hgm hhIt hrIt hrItN hsIt hdLd hfsm
  refine ⟨rfl, rfl, ?_, rfl, hBps, fun pc => anyBpHit_eq_zero_of_allBpsInvalid bps pc hBps⟩
  change 0#1 &&& BitVec.ofBool (hSh == 0#8) = 0#1
  simp

/-! ## 2. `stepDebugAclk_preserves_debugIdle` (Core Decoupling Theorem) -/

private theorem stepDebugPluginBody_idle
    (dbgRst : BitVec 1) (fsm : BitVec 3) (stepInh : BitVec 1)
    (core : DebugCoreTapIn.interp) (wr : DbgWrite.interp) (plug : DebugPluginState.interp)
    (hPlug : DebugPluginIdle plug)
    (hWrFlags : wr.1 = 0#1) (hWrBp : wr.2.2.1 = 0#1) (hWrVal : wr.2.2.2.2.2.1 = 0#1)
    (hEb : core.2.1.1 = 0#1) :
    DebugPluginIdle
      (stepDebugPluginBody (var := QType.interp) (fn := QType.interpFn)
        (.const dbgRst) (.const fsm) (.const stepInh) (.const core) (.const wr) (.const
          plug)).interp.1 := by
  rcases plug with ⟨bps, busD, dU, dEb, gm, hIt, hBrk, pB, rIt, rItN, sIt, cF, rLo, ⟨⟩⟩
  cases bps with | cons bp0 tl1 => cases tl1 with | cons bp1 tl2 =>
  cases tl2 with | cons bp2 tl3 => cases tl3 with | cons bp3 tl4 => cases tl4 with | nil =>
  rcases bp0 with ⟨v0, p0, ⟨⟩⟩; rcases bp1 with ⟨v1, p1, ⟨⟩⟩
  rcases bp2 with ⟨v2, p2, ⟨⟩⟩; rcases bp3 with ⟨v3, p3, ⟨⟩⟩
  rcases wr with ⟨wF00, wInj, wBp, bpIdx, wDat, wVal, wWr, wLo, ⟨⟩⟩
  rcases core with ⟨⟨fBufV, fThrow, fPay1, fM2sV, fMiss, fD17, fErr, fMmuE, fMmuR, ⟨⟩⟩,
                    ⟨exEb, exPc, exV, wbV, memV, ib1, ⟨⟩⟩, wbF, ⟨⟩⟩
  rcases hPlug with ⟨⟨hv0, hv1, hv2, hv3⟩, hdU, hdEb, hgm, hhIt, hrIt, hrItN, hsIt⟩
  change wF00 = 0#1 at hWrFlags
  change wBp = 0#1 at hWrBp
  change wVal = 0#1 at hWrVal
  change exEb = 0#1 at hEb
  subst hv0 hv1 hv2 hv3 hdU hdEb hgm hhIt hrIt hrItN hsIt hWrFlags hWrBp hWrVal hEb
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · -- bp0.valid
    change BitVec.ofBool (dbgRst == 0#1) &&&
      (if (0#1 &&&
        BitVec.ofBool (bpIdx == 0#2)) != 0#1 then BitVec.extractLsb' 0 1 wDat else 0#1) = 0#1
    simp
  · -- bp1.valid
    change BitVec.ofBool (dbgRst == 0#1) &&&
      (if (0#1 &&&
        BitVec.ofBool (bpIdx == 1#2)) != 0#1 then BitVec.extractLsb' 0 1 wDat else 0#1) = 0#1
    simp
  · -- bp2.valid
    change BitVec.ofBool (dbgRst == 0#1) &&&
      (if (0#1 &&&
        BitVec.ofBool (bpIdx == 2#2)) != 0#1 then BitVec.extractLsb' 0 1 wDat else 0#1) = 0#1
    simp
  · -- bp3.valid
    change BitVec.ofBool (dbgRst == 0#1) &&&
      (if (0#1 &&&
        BitVec.ofBool (bpIdx == 3#2)) != 0#1 then BitVec.extractLsb' 0 1 wDat else 0#1) = 0#1
    simp
  · -- debugUsed
    change BitVec.ofBool (dbgRst == 0#1) &&& (0#1 ||| 0#1) = 0#1
    simp
  · -- disableEbreak
    change BitVec.ofBool (dbgRst == 0#1) &&&
      ((0#1 ||| (0#1 &&& BitVec.extractLsb' 18 1 wDat)) &&&
       BitVec.ofBool ((0#1 &&& BitVec.extractLsb' 26 1 wDat) == 0#1)) = 0#1
    simp
  · -- godmode
    change BitVec.ofBool (dbgRst == 0#1) &&&
      (BitVec.ofBool ((0#1 &&& BitVec.extractLsb' 25 1 wDat) == 0#1) &&&
       (0#1 ||| (0#1 &&& BitVec.ofBool (pB == 0#1)))) = 0#1
    simp
  · -- haltIt
    change BitVec.ofBool (dbgRst == 0#1) &&&
      (((exV &&& 0#1) &&& (BitVec.ofBool (memV == 0#1) &&& BitVec.ofBool (wbV == 0#1))) |||
       (((BitVec.ofBool (stepInh == 0#1) &&&
          ((BitVec.ofBool (BitVec.extractLsb' 2 1 fsm == 0#1) &&& BitVec.extractLsb' 1 1 fsm) |||
           ((fM2sV &&& (BitVec.ofBool (fMiss == 0#1) &&&
             (BitVec.ofBool (fMmuR == 0#1) &&&
              (BitVec.ofBool (fMmuE == 0#1) &&& BitVec.ofBool (fErr == 0#1))))) &&&
            BitVec.ofBool ((BitVec.ofBool (fD17 == 3#2) &&&
              (BitVec.ofBool (fBufV == 0#1) &&& (fPay1 ||| fThrow))) == 0#1)))) &&&
         ((ib1 ||| fM2sV) &&& 0#1)) |||
        ((0#1 ||| (0#1 &&& BitVec.extractLsb' 17 1 wDat)) &&&
         BitVec.ofBool ((0#1 &&& BitVec.extractLsb' 25 1 wDat) == 0#1)))) = 0#1
    simp
  · -- resetIt
    change BitVec.ofBool (dbgRst == 0#1) &&&
      ((0#1 ||| (0#1 &&& BitVec.extractLsb' 16 1 wDat)) &&&
       BitVec.ofBool ((0#1 &&& BitVec.extractLsb' 24 1 wDat) == 0#1)) = 0#1
    simp
  · -- stepIt
    change BitVec.ofBool (dbgRst == 0#1) &&&
      (if (0#1 : BitVec 1) != 0#1 then BitVec.extractLsb' 4 1 wDat else 0#1) = 0#1
    simp

/-- **Preservation Theorem:** whenever `DebugAclkIdle st`, JTAG `flowCcSrc.target` is
quiescent (`inp.flowCcSrc.target = st.jtagAclk.flowCcDst.buf0`), and `execEbreak = 0#1`,
`stepDebugAclk` preserves `DebugAclkIdle` and outputs completely quiescent Moore signals
(`cpuCtrl = 0`, `debugResetOut = 0#1`, `busCmd.valid = 0#1`, `injectValid = 0#1`, `anyBpHit = 0#1`).
-/
theorem stepDebugAclk_preserves_debugIdle
    (st : DebugAclkState.interp) (inp : DebugAclkIn.interp)
    (hIdle : DebugAclkIdle st)
    (hFccQuiescent : inp.2.2.1.1 = st.2.2.1.1.1)
    (hEb : inp.2.2.2.1.2.1.1 = 0#1) :
    let (st', out) := stepDebugAclk.eval (st, inp)
    DebugAclkIdle st' ∧
    out.1 = debugAclkMooreOut.eval st ∧
    out.1.1 = debugCoreCtrlZero ∧
    out.1.2.2.2.2.1 = 0#1 ∧
    out.1.2.2.2.1.2.2.2.1 = 0#1 ∧
    injectValidOf out.1.2.2.1 = 0#1 ∧
    AllBpsInvalid out.1.2.1 ∧
    (∀ pc : BitVec 32,
      (anyBpHit (var := QType.interp) (fn :=
        QType.interpFn) (.const out.1.2.1) (.const pc)).interp = 0#1) := by
  have hMoore := debugAclkMooreOut_quiescent st hIdle
  rcases st with ⟨plug, ⟨dSh, hSh, cnt, dLd, hLd, ⟨⟩⟩,
                  ⟨⟨b0, b1, hit, m2sV, m2sP, ⟨⟩⟩, rsp, ⟨⟩⟩,
                  ⟨fsm, stepInh, injInst, ⟨⟩⟩, ⟨⟩⟩
  rcases inp with ⟨rst, dbgRst, ⟨srcTgt, srcDat, ⟨⟩⟩, core, decStuck, decFiring, ⟨⟩⟩
  rcases hIdle with ⟨hPlug, hdLd, ⟨hb01, hb1h, hm2s⟩, ⟨hfsm, hstepInh⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hPlug hdLd hb01 hb1h hm2s hfsm hstepInh
  change srcTgt = b0 at hFccQuiescent
  subst hdLd hb01 hb1h hm2s hfsm hstepInh hFccQuiescent
  let busCmd : DebugBusCmd.interp :=
    (BitVec.extractLsb' 2 6 dSh, BitVec.extractLsb' 32 32 dSh, BitVec.extractLsb' 64 1 dSh,
     0#1 &&& BitVec.ofBool (hSh == 0#8), ())
  let wr : DbgWrite.interp :=
    (dbgWriteOf (var := QType.interp) (fn := QType.interpFn) (.const busCmd)).interp
  have hWrFlags : wr.1 = 0#1 := by
    change ((0#1 &&& BitVec.ofBool (hSh == 0#8)) &&& BitVec.extractLsb' 64 1 dSh) &&&
           BitVec.ofBool (BitVec.extractLsb' 2 6 dSh == 0#6) = 0#1
    simp
  have hWrInj : wr.2.1 = 0#1 := by
    change ((0#1 &&& BitVec.ofBool (hSh == 0#8)) &&& BitVec.extractLsb' 64 1 dSh) &&&
           BitVec.ofBool (BitVec.extractLsb' 2 6 dSh == 1#6) = 0#1
    simp
  have hWrBp : wr.2.2.1 = 0#1 := by
    change ((0#1 &&& BitVec.ofBool (hSh == 0#8)) &&& BitVec.extractLsb' 64 1 dSh) &&&
           BitVec.ofBool (BitVec.extractLsb' 2 4 (BitVec.extractLsb' 2 6 dSh) == 4#4) = 0#1
    simp
  have hWrVal : wr.2.2.2.2.2.1 = 0#1 := by
    change 0#1 &&& BitVec.ofBool (hSh == 0#8) = 0#1
    simp
  have hPlug' := stepDebugPluginBody_idle dbgRst InjectFsm.idle.toQ 0#1 core wr plug
                   hPlug hWrFlags hWrBp hWrVal hEb
  have hStepIt0 : plug.2.2.2.2.2.2.2.2.2.2.1 = 0#1 := hPlug.2.2.2.2.2.2.2
  refine ⟨⟨hPlug', ?_, ⟨rfl, rfl, ?_⟩, ⟨?_, ?_⟩⟩,
          rfl, hMoore.1, hMoore.2.1, hMoore.2.2.1, hMoore.2.2.2.1, hMoore.2.2.2.2.1,
            hMoore.2.2.2.2.2⟩
  · -- sysDbg.dataLoaded
    change BitVec.ofBool (dbgRst == 0#1) &&&
      (BitVec.ofBool ((hLd &&& (0#1 &&&
        ((stepDebugPluginBody (var := QType.interp) (fn := QType.interpFn)
            (.const dbgRst) (.const InjectFsm.idle.toQ) (.const 0#1)
            (.const core) (.const wr) (.const plug)).interp.2.1 |||
         BitVec.ofBool (BitVec.ofBool (hSh == 0#8) == 0#1)))) == 0#1) &&&
       ((0#1 &&& m2sP.1) ||| 0#1)) = 0#1
    simp
  · -- flowCcDst.m2sValid
    change BitVec.ofBool (BitVec.ofBool (srcTgt == srcTgt) == 0#1) &&&
      BitVec.ofBool (dbgRst == 0#1) = 0#1
    simp
  · -- inject.injectFsm
    change (if rst != 0#1 then 0#3 else
      if 0#3 == 0#3 then (if wr.2.1 != 0#1 then 1#3 else 0#3)
      else if 0#3 == 1#3 then 2#3
      else if 0#3 == 2#3 then 3#3
      else if 0#3 == 3#3 then (if BitVec.ofBool (decStuck == 0#1) != 0#1 then 4#3 else 3#3)
      else if 0#3 == 4#3 then 0#3
      else if 0#3 == 5#3 then 5#3
      else if 0#3 == 6#3 then 6#3
      else if 0#3 == 7#3 then 7#3
      else 0#3) = 0#3
    rw [hWrInj]
    rcases QType.bool_cases rst with rfl | rfl <;> simp
  · -- inject.stepInhibit
    change BitVec.ofBool (dbgRst == 0#1) &&& (plug.2.2.2.2.2.2.2.2.2.2.1 &&& decFiring) = 0#1
    rw [hStepIt0]; simp

/-! ## 3. `debugReset_establishes_debugAclkIdle` (From Arbitrary Power-On State) -/

/-- One cycle of `rst = 1#1 ∧ debugReset = 1#1` clears every synchronously resettable flag in
`DebugAclkState` (including `resetIt = 0#1`, `AllBpsInvalid`, `dataLoaded = 0#1`, `m2sValid = 0#1`,
`injectFsm = idle`, `stepInhibit = 0#1`), shifts `flowCcSrc.target` into `buf0`, and shifts
`resetIt`
into `resetItRegNext`. -/
theorem debugReset_1cycle_clears
    (st : DebugAclkState.interp) (inp : DebugAclkIn.interp)
    (hRst : inp.1 = 1#1) (hDbgRst : inp.2.1 = 1#1) :
    let st' := (stepDebugAclk.eval (st, inp)).1
    AllBpsInvalid st'.1.1 ∧
    st'.1.2.2.1 = 0#1 ∧
    st'.1.2.2.2.1 = 0#1 ∧
    st'.1.2.2.2.2.1 = 0#1 ∧
    st'.1.2.2.2.2.2.1 = 0#1 ∧
    st'.1.2.2.2.2.2.2.2.2.1 = 0#1 ∧
    st'.1.2.2.2.2.2.2.2.2.2.1 = st.1.2.2.2.2.2.2.2.2.1 ∧
    st'.1.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧
    st'.2.1.2.2.2.1 = 0#1 ∧
    st'.2.2.1.1.1 = inp.2.2.1.1 ∧
    st'.2.2.1.1.2.1 = st.2.2.1.1.1 ∧
    st'.2.2.1.1.2.2.1 = st.2.2.1.1.2.1 ∧
    st'.2.2.1.1.2.2.2.1 = 0#1 ∧
    st'.2.2.2.1.1 = InjectFsm.idle.toQ ∧
    st'.2.2.2.1.2.1 = 0#1 := by
  rcases st with ⟨⟨bps, busD, dU, dEb, gm, hIt, hBrk, pB, rIt, rItN, sIt, cF, rLo, ⟨⟩⟩,
                  ⟨dSh, hSh, cnt, dLd, hLd, ⟨⟩⟩,
                  ⟨⟨b0, b1, hit, m2sV, m2sP, ⟨⟩⟩, rsp, ⟨⟩⟩,
                  ⟨fsm, stepInh, injInst, ⟨⟩⟩, ⟨⟩⟩
  cases bps with | cons bp0 tl1 => cases tl1 with | cons bp1 tl2 =>
  cases tl2 with | cons bp2 tl3 => cases tl3 with | cons bp3 tl4 => cases tl4 with | nil =>
  rcases bp0 with ⟨v0, p0, ⟨⟩⟩; rcases bp1 with ⟨v1, p1, ⟨⟩⟩
  rcases bp2 with ⟨v2, p2, ⟨⟩⟩; rcases bp3 with ⟨v3, p3, ⟨⟩⟩
  rcases inp with ⟨rst, dbgRst, ⟨srcTgt, srcDat, ⟨⟩⟩, core, decStuck, decFiring, ⟨⟩⟩
  change rst = 1#1 at hRst
  change dbgRst = 1#1 at hDbgRst
  subst hRst hDbgRst
  have hAnd0 : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by
    intro x; rcases QType.bool_cases x with rfl | rfl <;> decide
  have hAndR0 : ∀ x : BitVec 1, (x &&& 0#1) = 0#1 := by
    intro x; rcases QType.bool_cases x with rfl | rfl <;> decide
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · exact hAnd0 _
  · exact hAnd0 _
  · exact hAnd0 _
  · exact hAnd0 _
  · exact hAnd0 _
  · exact hAnd0 _
  · exact hAnd0 _
  · exact hAnd0 _
  · exact hAnd0 _
  · exact hAnd0 _
  · exact hAnd0 _
  · exact hAndR0 _
  · exact hAnd0 _

/-- **Power-On Reset Establishment Theorem:** from ANY arbitrary power-on `DebugAclkState`,
3 cycles of `rst = 1#1 ∧ debugReset = 1#1` with constant `flowCcSrc.target` establishes full
`DebugAclkIdle` (flushing the 2-FF `ToggleSync` CDC chain `target → buf0 → buf1 → hit` and
`resetIt → resetItRegNext = 0#1`). -/
theorem debugReset_establishes_debugAclkIdle
    (st0 : DebugAclkState.interp)
    (i0 i1 i2 : DebugAclkIn.interp)
    (hR0 : i0.1 = 1#1) (hD0 : i0.2.1 = 1#1)
    (hR1 : i1.1 = 1#1) (hD1 : i1.2.1 = 1#1)
    (hR2 : i2.1 = 1#1) (hD2 : i2.2.1 = 1#1)
    (hT01 : i0.2.2.1.1 = i1.2.2.1.1)
    (hT12 : i1.2.2.1.1 = i2.2.2.1.1) :
    let st1 := (stepDebugAclk.eval (st0, i0)).1
    let st2 := (stepDebugAclk.eval (st1, i1)).1
    let st3 := (stepDebugAclk.eval (st2, i2)).1
    DebugAclkIdle st3 := by
  dsimp only
  have c1 := debugReset_1cycle_clears st0 i0 hR0 hD0
  generalize (stepDebugAclk.eval (st0, i0)).1 = st1 at c1 ⊢
  have c2 := debugReset_1cycle_clears st1 i1 hR1 hD1
  generalize (stepDebugAclk.eval (st1, i1)).1 = st2 at c2 ⊢
  have c3 := debugReset_1cycle_clears st2 i2 hR2 hD2
  generalize (stepDebugAclk.eval (st2, i2)).1 = st3 at c3 ⊢
  rcases c1 with ⟨_, _, _, _, _, _, _, _, _, hb0_1, _, _, _, _, _⟩
  rcases c2 with ⟨_, _, _, _, _, hrIt_2, _, _, _, hb0_2, hb1_2, _, _, _, _⟩
  rcases c3 with ⟨hBps3, hdU3, hdEb3, hgm3, hhIt3, hrIt3, hrItN3, hsIt3,
                  hdLd3, hb0_3, hb1_3, hhit_3, hm2s3, hfsm3, hinh3⟩
  have hResetN : st3.1.2.2.2.2.2.2.2.2.2.1 = 0#1 := hrItN3.trans hrIt_2
  have hb01 : st3.2.2.1.1.1 = st3.2.2.1.1.2.1 := by
    rw [hb0_3, hb1_3, hb0_2, hT12]
  have hb1h : st3.2.2.1.1.2.1 = st3.2.2.1.1.2.2.1 := by
    rw [hb1_3, hb0_2, hhit_3, hb1_2, hb0_1, hT01]
  exact ⟨⟨hBps3, hdU3, hdEb3, hgm3, hhIt3, hrIt3, hResetN, hsIt3⟩,
         hdLd3, ⟨hb01, hb1h, hm2s3⟩, ⟨hfsm3, hinh3⟩⟩

/-! ## 4. IEEE 1149.1 JTAG TAP 5-Tick `TMS = 1` Reset (`stepJtagTckPos_5tick_reset`) -/

/-- Plain-Lean IEEE 1149.1 TAP FSM transition table. -/
def tapFsmStep (fsm : BitVec 4) (tms : Bool) : BitVec 4 :=
  match fsm.toNat with
  | 0  => if tms then 0#4  else 1#4
  | 1  => if tms then 9#4  else 1#4
  | 2  => if tms then 0#4  else 3#4
  | 3  => if tms then 5#4  else 4#4
  | 4  => if tms then 5#4  else 4#4
  | 5  => if tms then 8#4  else 6#4
  | 6  => if tms then 7#4  else 6#4
  | 7  => if tms then 8#4  else 4#4
  | 8  => if tms then 9#4  else 1#4
  | 9  => if tms then 2#4  else 10#4
  | 10 => if tms then 12#4 else 11#4
  | 11 => if tms then 12#4 else 11#4
  | 12 => if tms then 15#4 else 13#4
  | 13 => if tms then 14#4 else 13#4
  | 14 => if tms then 15#4 else 11#4
  | _  => if tms then 9#4  else 1#4

def iterTms1 : Nat → BitVec 4 → BitVec 4
  | 0, s => s
  | k + 1, s => tapFsmStep (iterTms1 k s) true

/-- Iterated `stepJtagTckPos` state after `T` `tck↑` edges. -/
def tckPosStateAt (s0 : JtagTckPosState.interp) (inputs : Nat → JtagTckPosIn.interp) :
    Nat → JtagTckPosState.interp
  | 0 => s0
  | t + 1 => stepJtagTckPos.eval (tckPosStateAt s0 inputs t, inputs t)

private theorem tapFsmNext_interp (fsm : BitVec 4) (tms : BitVec 1) :
    (tapFsmNext (var := QType.interp) (fn := QType.interpFn) (.const fsm) (.const tms)).interp =
      tapFsmStep fsm (tms == 1#1) := by
  revert fsm tms; decide

private theorem stepJtagTckPos_fsm (st : JtagTckPosState.interp) (inp : JtagTckPosIn.interp) :
    (stepJtagTckPos.eval (st, inp)).1.1 = tapFsmStep st.1.1 (inp.1.1 == 1#1) := by
  rcases st with ⟨⟨fsm, ir, irSh, byp, idSh, rdSh, wrD, wrV, ⟨⟩⟩, fccSrc, ⟨⟩⟩
  rcases inp with ⟨⟨tms, tdi, ⟨⟩⟩, rsp, ⟨⟩⟩
  exact tapFsmNext_interp fsm tms

private theorem iterTms1_ge_five (n : Nat) (s : BitVec 4) (h : 5 ≤ n) :
    iterTms1 n s = TapState.reset.toQ := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 5 + d := ⟨n - 5, by omega⟩
  induction d with
  | zero => change iterTms1 5 s = 0#4; revert s; decide
  | succ k ih =>
    change tapFsmStep (iterTms1 (5 + k) s) true = 0#4
    rw [ih (by omega)]; decide

/-- **IEEE 1149.1 5-Tick Reset on `stepJtagTckPos`:** ≥5 `tck↑` steps with `tms = 1#1` forces
`tap.fsmState = TapState.reset.toQ` from any starting state. -/
theorem stepJtagTckPos_5tick_reset
    (s0 : JtagTckPosState.interp) (inputs : Nat → JtagTckPosIn.interp) (T : Nat)
    (hTms : ∀ t < T, (inputs t).1.1 = 1#1)
    (hGe5 : 5 ≤ T) :
    (tckPosStateAt s0 inputs T).1.1 = TapState.reset.toQ := by
  have hIter : ∀ k ≤ T, (tckPosStateAt s0 inputs k).1.1 = iterTms1 k s0.1.1 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ t ih =>
      simp only [tckPosStateAt, stepJtagTckPos_fsm, iterTms1]
      rw [hTms t (by omega), ih (by omega)]
      rfl
  rw [hIter T (Nat.le_refl T)]
  exact iterTms1_ge_five T s0.1.1 hGe5

/-! ## 5. Clock-Domain Quiescence Theorems (`debugJtagTickWrap`) -/

/-- When `tickAclkPos = 0#1`, `debugJtagTickWrap` holds `DebugAclkState` (`327` FF) unchanged. -/
theorem debugJtagTickWrap_aclk_quiescent
    (st : DebugState.interp) (inp : DebugIn.interp)
    (hTick : inp.1.2.2.1 = 0#1) :
    (debugJtagTickWrap.stepFn st inp).1.1 = st.1 := by
  rcases st with ⟨aclk, tckPos, tckNeg, ⟨⟩⟩
  rcases inp with ⟨⟨tPos, tNeg, tAcl, ⟨⟩⟩, jtag, rst, dbgRst, core, decSt, decFi, ⟨⟩⟩
  change tAcl = 0#1 at hTick
  subst hTick
  rfl

/-- When `tickTckPos = 0#1` (resp. `tickTckNeg = 0#1`), `debugJtagTickWrap` holds `JtagTckPosState`
(`84` FF) (resp. `JtagTckNegState`, `1` FF) unchanged. -/
theorem debugJtagTickWrap_tck_quiescent
    (st : DebugState.interp) (inp : DebugIn.interp) :
    (inp.1.1 = 0#1 → (debugJtagTickWrap.stepFn st inp).1.2.1 = st.2.1) ∧
    (inp.1.2.1 = 0#1 → (debugJtagTickWrap.stepFn st inp).1.2.2.1 = st.2.2.1) := by
  rcases st with ⟨aclk, tckPos, tckNeg, ⟨⟩⟩
  rcases inp with ⟨⟨tPos, tNeg, tAcl, ⟨⟩⟩, jtag, rst, dbgRst, core, decSt, decFi, ⟨⟩⟩
  constructor
  · intro hPos; change tPos = 0#1 at hPos; subst hPos; rfl
  · intro hNeg; change tNeg = 0#1 at hNeg; subst hNeg; rfl


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs

end
