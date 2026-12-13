/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.CoreRefinesKraken
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Baochip1xRefinesKraken
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xFetchLockstep
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x Milestone 4 Joint-Induction Core, Whole-Chip & Silicon Refinement Engine
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEndCore`)

Internal proof-composition infrastructure (NOT publicly imported by `Bao1xEndToEnd.lean`, so
`Kraken.RISCV` stays 100% outside the M4 public TCB) eliminating `CoreStepGuard`, `PipeGhost`,
and `hNoEbreakAll` across all four Baochip-1x hardware tiers:

1. **Debug Decoupling from `coreInvConcrete.debugIdleInv`
   (`vexCoreBusStep_to_coreBusStep_noEbOn`):**
   Discharges `DebugAclkIdle` preservation directly from `ex.valid = 1 → ex.ctrl.doEbreak = 0`
   (already inside `FullCoreInv`), removing `hNoEbreakAll` completely.
2. **Prefix Weakening, Kraken `dmem` Domain Preservation & Non-Speculative Lookahead:**
   `pipeGhostInv_append_left`, `byteStep1_preserves_dmemInM2`, `kraken_step_one_ghost`, and
   `decAccessOk_of_nonSpec_lookahead`.
3. **Generic Joint-Induction Drivers (`Bao1xProgGuardPolicy`):**
   `bao1xCore_joint_sound`, `bao1xVexCore_joint_sound`, `bao1xQuartz_joint_sound`, and
   `bao1xSilicon_joint_sound`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open Kraken.RISCV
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

/-! ## 1. `DebugAclkIdle` Decoupling Without `hNoEbreak` (`ex.valid = 1 → doEbreak = 0`) -/

private theorem stepDebugPluginBody_idle_of_and_zero
    (dbgRst : BitVec 1) (fsm : BitVec 3) (stepInh : BitVec 1)
    (core : Debug.DebugCoreTapIn.interp) (wr : Debug.DbgWrite.interp)
    (plug : Debug.DebugPluginState.interp)
    (hPlug : DebugPluginIdle plug)
    (hWrFlags : wr.1 = 0#1) (hWrBp : wr.2.2.1 = 0#1) (hWrVal : wr.2.2.2.2.2.1 = 0#1)
    (hEbOn : (core.2.1.2.2.1 &&& core.2.1.1) = 0#1) :
    DebugPluginIdle
      (Debug.stepDebugPluginBody (var := QType.interp) (fn := QType.interpFn)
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
  change (exV &&& exEb) = 0#1 at hEbOn
  subst hv0 hv1 hv2 hv3 hdU hdEb hgm hhIt hrIt hrItN hsIt hWrFlags hWrBp hWrVal
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · change BitVec.ofBool (dbgRst == 0#1) &&&
      (if (0#1 &&&
        BitVec.ofBool (bpIdx == 0#2)) != 0#1 then BitVec.extractLsb' 0 1 wDat else 0#1) = 0#1
    simp
  · change BitVec.ofBool (dbgRst == 0#1) &&&
      (if (0#1 &&&
        BitVec.ofBool (bpIdx == 1#2)) != 0#1 then BitVec.extractLsb' 0 1 wDat else 0#1) = 0#1
    simp
  · change BitVec.ofBool (dbgRst == 0#1) &&&
      (if (0#1 &&&
        BitVec.ofBool (bpIdx == 2#2)) != 0#1 then BitVec.extractLsb' 0 1 wDat else 0#1) = 0#1
    simp
  · change BitVec.ofBool (dbgRst == 0#1) &&&
      (if (0#1 &&&
        BitVec.ofBool (bpIdx == 3#2)) != 0#1 then BitVec.extractLsb' 0 1 wDat else 0#1) = 0#1
    simp
  · change BitVec.ofBool (dbgRst == 0#1) &&& (0#1 ||| 0#1) = 0#1; simp
  · change BitVec.ofBool (dbgRst == 0#1) &&&
      ((0#1 ||| (0#1 &&& BitVec.extractLsb' 18 1 wDat)) &&&
       BitVec.ofBool ((0#1 &&& BitVec.extractLsb' 26 1 wDat) == 0#1)) = 0#1; simp
  · change BitVec.ofBool (dbgRst == 0#1) &&&
      (BitVec.ofBool ((0#1 &&& BitVec.extractLsb' 25 1 wDat) == 0#1) &&&
       (0#1 ||| (0#1 &&& BitVec.ofBool (pB == 0#1)))) = 0#1; simp
  · change BitVec.ofBool (dbgRst == 0#1) &&&
      (((exV &&& exEb) &&& (BitVec.ofBool (memV == 0#1) &&& BitVec.ofBool (wbV == 0#1))) |||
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
    rw [hEbOn]; simp
  · change BitVec.ofBool (dbgRst == 0#1) &&&
      ((0#1 ||| (0#1 &&& BitVec.extractLsb' 16 1 wDat)) &&&
       BitVec.ofBool ((0#1 &&& BitVec.extractLsb' 24 1 wDat) == 0#1)) = 0#1; simp
  · change BitVec.ofBool (dbgRst == 0#1) &&&
      (if (0#1 : BitVec 1) != 0#1 then BitVec.extractLsb' 4 1 wDat else 0#1) = 0#1; simp

private theorem stepDebugAclk_preserves_debugIdle_of_and_zero
    (st : Debug.DebugAclkState.interp) (inp : Debug.DebugAclkIn.interp)
    (hIdle : DebugAclkIdle st)
    (hFccQuiescent : inp.2.2.1.1 = st.2.2.1.1.1)
    (hEbOn : (inp.2.2.2.1.2.1.2.2.1 &&& inp.2.2.2.1.2.1.1) = 0#1) :
    DebugAclkIdle (Debug.stepDebugAclk.eval (st, inp)).1 := by
  rcases st with ⟨plug, ⟨dSh, hSh, cnt, dLd, hLd, ⟨⟩⟩,
                  ⟨⟨b0, b1, hit, m2sV, m2sP, ⟨⟩⟩, rsp, ⟨⟩⟩,
                  ⟨fsm, stepInh, injInst, ⟨⟩⟩, ⟨⟩⟩
  rcases inp with ⟨rst, dbgRst, ⟨srcTgt, srcDat, ⟨⟩⟩, core, decStuck, decFiring, ⟨⟩⟩
  rcases hIdle with ⟨hPlug, hdLd, ⟨hb01, hb1h, hm2s⟩, ⟨hfsm, hstepInh⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hPlug hdLd hb01 hb1h hm2s hfsm hstepInh
  change srcTgt = b0 at hFccQuiescent
  subst hdLd hb01 hb1h hm2s hfsm hstepInh hFccQuiescent
  let busCmd : Debug.DebugBusCmd.interp :=
    (BitVec.extractLsb' 2 6 dSh, BitVec.extractLsb' 32 32 dSh, BitVec.extractLsb' 64 1 dSh,
     0#1 &&& BitVec.ofBool (hSh == 0#8), ())
  let wr : Debug.DbgWrite.interp :=
    (Debug.dbgWriteOf (var := QType.interp) (fn := QType.interpFn) (.const busCmd)).interp
  have hWrFlags : wr.1 = 0#1 := by
    change ((0#1 &&& BitVec.ofBool (hSh == 0#8)) &&& BitVec.extractLsb' 64 1 dSh) &&&
           BitVec.ofBool (BitVec.extractLsb' 2 6 dSh == 0#6) = 0#1; simp
  have hWrInj : wr.2.1 = 0#1 := by
    change ((0#1 &&& BitVec.ofBool (hSh == 0#8)) &&& BitVec.extractLsb' 64 1 dSh) &&&
           BitVec.ofBool (BitVec.extractLsb' 2 6 dSh == 1#6) = 0#1; simp
  have hWrBp : wr.2.2.1 = 0#1 := by
    change ((0#1 &&& BitVec.ofBool (hSh == 0#8)) &&& BitVec.extractLsb' 64 1 dSh) &&&
           BitVec.ofBool (BitVec.extractLsb' 2 4 (BitVec.extractLsb' 2 6 dSh) == 4#4) = 0#1; simp
  have hWrVal : wr.2.2.2.2.2.1 = 0#1 := by
    change 0#1 &&& BitVec.ofBool (hSh == 0#8) = 0#1; simp
  have hPlug' := stepDebugPluginBody_idle_of_and_zero dbgRst Debug.InjectFsm.idle.toQ 0#1 core wr
    plug hPlug hWrFlags hWrBp hWrVal hEbOn
  have hStepIt0 : plug.2.2.2.2.2.2.2.2.2.2.1 = 0#1 := hPlug.2.2.2.2.2.2.2
  refine ⟨hPlug', ?_, ⟨rfl, rfl, ?_⟩, ⟨?_, ?_⟩⟩
  · change BitVec.ofBool (dbgRst == 0#1) &&&
      (BitVec.ofBool ((hLd &&& (0#1 &&&
        ((Debug.stepDebugPluginBody (var := QType.interp) (fn := QType.interpFn)
            (.const dbgRst) (.const Debug.InjectFsm.idle.toQ) (.const 0#1)
            (.const core) (.const wr) (.const plug)).interp.2.1 |||
         BitVec.ofBool (BitVec.ofBool (hSh == 0#8) == 0#1)))) == 0#1) &&&
       ((0#1 &&& m2sP.1) ||| 0#1)) = 0#1; simp
  · change BitVec.ofBool (BitVec.ofBool (srcTgt == srcTgt) == 0#1) &&&
      BitVec.ofBool (dbgRst == 0#1) = 0#1; simp
  · change (if rst != 0#1 then 0#3 else
      if 0#3 == 0#3 then (if wr.2.1 != 0#1 then 1#3 else 0#3)
      else if 0#3 == 1#3 then 2#3
      else if 0#3 == 2#3 then 3#3
      else if 0#3 == 3#3 then (if BitVec.ofBool (decStuck == 0#1) != 0#1 then 4#3 else 3#3)
      else if 0#3 == 4#3 then 0#3
      else if 0#3 == 5#3 then 5#3
      else if 0#3 == 6#3 then 6#3
      else if 0#3 == 7#3 then 7#3
      else 0#3) = 0#3
    rw [hWrInj]; rcases QType.bool_cases rst with rfl | rfl <;> simp
  · change BitVec.ofBool (dbgRst == 0#1) &&& (plug.2.2.2.2.2.2.2.2.2.2.1 &&& decFiring) = 0#1
    rw [hStepIt0]; simp

private theorem bindQFns_elim_core {a b t1 t2 : QType}
    {f : QFns QType.interp QType.interpFn t1 t2}
    {body : (t1.interp → t2.interp) → QFns QType.interp QType.interpFn a b}
    {x : a.interp} {P : b.interp → Prop}
    (h : ∀ g : t1.interp → t2.interp, P ((body g).interp x)) :
    P ((bindQFns f body).interp x) := by
  rw [FastWf.bindQFns_interp]; exact h f.interp

/-- `stepCpuAclk`'s `dbgTap.pipe.{execValid, execEbreak}` project directly from `cpu.stages.ex`. -/
private theorem stepCpuAclk_dbgTap_exec_eq (cpu : Core.CpuAclkState.interp)
    (inp : Core.CpuAclkIn.interp) :
    let o := Core.combEval Core.stepCpuAclk (cpu, inp)
    o.2.2.1.2.1.2.2.1 = (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).ex.valid ∧
    o.2.2.1.2.1.1 = (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).ex.ctrl.doEbreak := by
  dsimp only [Core.combEval, Core.stepCpuAclk]
  let P : CpuAclkStepOut.interp → Prop := fun o =>
    o.2.2.1.2.1.2.2.1 = (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).ex.valid ∧
    o.2.2.1.2.1.1 = (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).ex.ctrl.doEbreak
  change P _
  repeat (apply bindQFns_elim_core; intro _)
  exact ⟨rfl, rfl⟩

/-- Decouple `VexCoreBusStep` down to `CoreBusStep` using ONLY `coreInvConcrete.debugIdleInv`
(`ex.valid = 1 → ex.ctrl.doEbreak = 0`), requiring ZERO `hNoEbreak` hypothesis! -/
theorem vexCoreBusStep_to_coreBusStep_noEbOn
    (s s' : CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env env' : Bao1xBusEnvState) (inp : Core.VexCoreIn.interp)
    (hIdle : DebugAclkIdle qget(s.1 .debugAclk))
    (hTickAclk : qget(inp.ticks.tickAclkPos) = 1#1)
    (hFccQuiescent :
      qget(s.1 .jtagTckPos.flowCcSrc.target) = qget(s.1 .debugAclk.jtagAclk.flowCcDst.buf0))
    (hDbgInv :
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s.1 .cpuAclk))).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages qget(s.1 .cpuAclk))).ex.ctrl.doEbreak = 0#1)
    (hStep : VexCoreBusStep s env inp s' env') :
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(s.1 .debugAclk)
    let (_ticks, rst, _debugReset, resetVec, extIrq, _jtag, ibusRsp, dbusAxi, sramRd, ()) := inp
    let cpuIn : Core.CpuAclkIn.interp :=
      (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore, qget(s.1 .jtagTckNeg.tdoReg), ())
    DebugAclkIdle qget(s'.1 .debugAclk) ∧ DebugMooreQuiescent dbgMoore ∧
    CoreBusStep (qget(s.1 .cpuAclk), s.2) env cpuIn (qget(s'.1 .cpuAclk), s'.2) env' := by
  rcases hStep with ⟨⟨hVexSt, hRams⟩, hEnv⟩
  rcases s with ⟨⟨cpuSt, dbgSt, tckPosSt, ⟨tdoReg, ⟨⟩⟩, ⟨⟩⟩, rams⟩
  rcases inp with ⟨⟨tkP, tkN, tkA, ⟨⟩⟩, rst, dbgRst, resetVec, extIrq, jtag, ibusRsp, dbusAxi,
    sramRd, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hIdle hTickAclk hFccQuiescent hDbgInv
  subst hTickAclk
  let stV : Core.VexCoreState.interp := (cpuSt, dbgSt, tckPosSt, (tdoReg, ()), ())
  let inpV : Core.VexCoreIn.interp :=
    ((tkP, tkN, 1#1, ()), rst, dbgRst, resetVec, extIrq, jtag, ibusRsp, dbusAxi, sramRd, ())
  let effVex : Core.VexCoreIn.interp := feedRamsToVexCore rams (feedVexCoreBusEnv env inpV)
  let dbgMoore := Core.combEval Debug.debugAclkMooreOut dbgSt
  let cpuIn : Core.CpuAclkIn.interp :=
    (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore, tdoReg, ())
  let effCpuIn : Core.CpuAclkIn.interp := feedRamsToCpuAclk rams (feedCoreBusEnv env cpuIn)
  have hStepV := qVexRiscvCore_stepFn_eq stV effVex
  have hTapEq := stepCpuAclk_dbgTap_exec_eq cpuSt effCpuIn
  have hEbOn : ((Core.combEval Core.stepCpuAclk (cpuSt, effCpuIn)).2.2.1.2.1.2.2.1 &&&
      (Core.combEval Core.stepCpuAclk (cpuSt, effCpuIn)).2.2.1.2.1.1) = 0#1 := by
    rw [hTapEq.1, hTapEq.2]
    rcases bv1_cases (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuSt)).ex.valid with h0 | h1
    · rw [h0]; simp
    · rw [h1, hDbgInv h1]; decide
  have hAux : ∀ (cpuOut : CpuAclkStepOut.interp),
      (cpuOut.2.2.1.2.1.2.2.1 &&& cpuOut.2.2.1.2.1.1) = 0#1 →
      let (cpuNext, coreOut, dbgTap, decStuck, decFiring, ()) := cpuOut
      DebugAclkIdle
        (Core.combEval Debug.stepDebugAclk
          (dbgSt, (rst, dbgRst, tckPosSt.2.1, dbgTap, decStuck, decFiring, ()))).1 := by
    intro ⟨cpuNext, coreOut, dbgTap, decStuck, decFiring, ⟨⟩⟩ hEb
    exact stepDebugAclk_preserves_debugIdle_of_and_zero dbgSt
      (rst, dbgRst, tckPosSt.2.1, dbgTap, decStuck, decFiring, ()) hIdle hFccQuiescent hEb
  have hIdleNext := hAux (Core.combEval Core.stepCpuAclk (cpuSt, effCpuIn)) hEbOn
  have hVexSplit :
      qget((qVexRiscvCore.stepFn stV effVex).1 .debugAclk) =
        (Core.combEval Debug.stepDebugAclk (dbgSt, (rst, dbgRst, tckPosSt.2.1,
          (Core.combEval Core.stepCpuAclk (cpuSt, effCpuIn)).2.2.1,
          (Core.combEval Core.stepCpuAclk (cpuSt, effCpuIn)).2.2.2.1,
          (Core.combEval Core.stepCpuAclk (cpuSt, effCpuIn)).2.2.2.2.1, ()))).1 ∧
      qget((qVexRiscvCore.stepFn stV effVex).1 .cpuAclk) = (cpuAclkStepFn cpuSt effCpuIn).1 ∧
      (qVexRiscvCore.stepFn stV effVex).2 = (cpuAclkStepFn cpuSt effCpuIn).2 := by
    change _ ∧ _ ∧ _; rw [hStepV]
    exact ⟨rfl, rfl, rfl⟩
  have hVexSt' : s'.1 = (qVexRiscvCore.stepFn stV effVex).1 := hVexSt
  have hRams' : CacheRams16Step (projCmdsFromCoreOut (qVexRiscvCore.stepFn stV effVex).2)
      rams s'.2 := hRams
  have hEnv' : Bao1xBusEnvStep (busCmdOfCoreOut (qVexRiscvCore.stepFn stV effVex).2) env env' :=
    hEnv
  refine ⟨?_, debugMooreQuiescent_of_debugAclkIdle dbgSt hIdle, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [hVexSt', hVexSplit.1]; exact hIdleNext
  · change qget(s'.1 .cpuAclk) = (cpuAclkStepFn cpuSt effCpuIn).1
    rw [hVexSt', hVexSplit.2.1]
  · change CacheRams16Step (projCmdsFromCoreOut (cpuAclkStepFn cpuSt effCpuIn).2) rams s'.2
    rw [← hVexSplit.2.2]; exact hRams'
  · change Bao1xBusEnvStep (busCmdOfCoreOut (cpuAclkStepFn cpuSt effCpuIn).2) env env'
    rw [← hVexSplit.2.2]; exact hEnv'

/-! ## 2. Prefix Weakening, Kraken `dmem` Domain Preservation & Non-Speculative Lookahead -/

/-- `PhysMemHasBytes` on `img ++ pad` implies `PhysMemHasBytes` on `img`. -/
theorem physMemHasBytes_append_left {mem : PhysMem} {baseAddr : BitVec 32} {img pad : ByteArray}
    (h : PhysMemHasBytes mem baseAddr (img ++ pad)) : PhysMemHasBytes mem baseAddr img := by
  intro i hi
  have hi' : i < (img ++ pad).size := by rw [ByteArray.size_append]; omega
  have hEq := h i hi'
  have hGet : (img ++ pad)[i]'hi' = img[i]'hi := by simp [ByteArray.getElem_append_left hi]
  rwa [hGet] at hEq

/-- `ICacheCodeCoherent` on `img ++ pad` implies `ICacheCodeCoherent` on `img`. -/
private theorem icacheCodeCoherent_append_left {img pad : ByteArray} {baseAddr : BitVec 32}
    {s : CoreBridge.CoreWithRams} (h : ICacheCodeCoherent (img ++ pad) baseAddr s) :
    ICacheCodeCoherent img baseAddr s where
  validBanksCoherent w set beat hV hNot j i hi hEq := by
    have hi' : i < (img ++ pad).size := by rw [ByteArray.size_append]; omega
    have hR := h.validBanksCoherent w set beat hV hNot j i hi' hEq
    have hGet : (img ++ pad)[i]'hi' = img[i]'hi := by simp [ByteArray.getElem_append_left hi]
    rwa [hGet] at hR
  activeLoaderCoherent hL :=
    ⟨(h.activeLoaderCoherent hL).1, fun b hb j i hi hEq => by
      have hi' : i < (img ++ pad).size := by rw [ByteArray.size_append]; omega
      have hR := (h.activeLoaderCoherent hL).2 b hb j i hi' hEq
      have hGet : (img ++ pad)[i]'hi' = img[i]'hi := by simp [ByteArray.getElem_append_left hi]
      rwa [hGet] at hR⟩
  decodeLatchCoherent hS2 hHv :=
    ⟨(h.decodeLatchCoherent hS2 hHv).1, fun j i hi hEq => by
      have hi' : i < (img ++ pad).size := by rw [ByteArray.size_append]; omega
      have hR := (h.decodeLatchCoherent hS2 hHv).2 j i hi' hEq
      have hGet : (img ++ pad)[i]'hi' = img[i]'hi := by simp [ByteArray.getElem_append_left hi]
      rwa [hGet] at hR⟩

/-- `PipeGhostInv` on `img ++ pad` implies `PipeGhostInv` on `img`. -/
theorem pipeGhostInv_append_left {img pad : ByteArray} {baseAddr : BitVec 32}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    (h : PipeGhostInv (img ++ pad) baseAddr s env g) :
    PipeGhostInv img baseAddr s env g :=
  { h with
    icacheCoherent := icacheCodeCoherent_append_left h.icacheCoherent
    codeMemHasImg := physMemHasBytes_append_left h.codeMemHasImg }

/-- M2 data-memory domain containment predicate on `Kraken.RISCV.MachineState 32`. -/
@[expose] def KrakenDmemInM2 (ks : Kraken.RISCV.MachineState 32) : Prop :=
  ∀ a : BitVec 32, ks.data.dmem.get? a ≠ none → InM2Addr a

private theorem mapM_id_mem_some {α : Type} {f : Nat → Option α} :
    ∀ {xs : List Nat} {ys : List α}, (xs.map f).mapM id = some ys →
      ∀ x ∈ xs, f x ≠ none
  | [], _, _, _, hx => nomatch hx
  | a :: xs, ys, h, x, hx => by
    simp only [List.map_cons, List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind] at h
    cases hfa : f a with
    | none => rw [hfa] at h; cases h
    | some v =>
      rw [hfa] at h
      cases hr : (xs.map f).mapM id with
      | none => rw [hr] at h; cases h
      | some vs =>
        rcases List.mem_cons.mp hx with rfl | hmem
        · rw [hfa]; simp
        · exact mapM_id_mem_some hr x hmem

private theorem mem_loadInt_some_range {m : Mem 32} {a : BitVec 32} {n : Nat} {v : Int}
    (h : Mem.loadInt m a n = some v) (i : Nat) (hi : i < n) :
    m.get? (a + BitVec.ofNat 32 i) ≠ none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h
  cases hlb : ((List.range n).map (fun j => m.get? (a + BitVec.ofNat 32 j))).mapM id with
  | none => rw [hlb] at h; cases h
  | some bs => exact mapM_id_mem_some hlb i (List.mem_range.mpr hi)

private theorem mem_storeInt_preserves_dom {m : Mem 32} {a : BitVec 32} {n : Nat} {v0 v : Int}
    (hLd : Mem.loadInt m a n = some v0) (hDom : ∀ k, m.get? k ≠ none → InM2Addr k)
    (k : BitVec 32) (hk : (Mem.storeInt m a n v).get? k ≠ none) : InM2Addr k := by
  rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union] at hk
  cases hAt : ((Int.toBytes n v).At a)[k]? with
  | some b =>
    have hMem : k ∈ (Int.toBytes n v).At a :=
      Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hAt])
    rw [mem_At_iff] at hMem
    rcases hMem with ⟨i, hi, rfl⟩
    rw [Int.toBytes_length] at hi
    exact hDom _ (mem_loadInt_some_range hLd i hi)
  | none =>
    rw [hAt, Option.none_or, ← Std.ExtHashMap.get?_eq_getElem?] at hk
    exact hDom k hk

private theorem machineData_load_preserves_dom (addr : BitVec 32) (mw : MemWidth)
    {d : MachineData 32} (hDom : ∀ k, d.dmem.get? k ≠ none → InM2Addr k)
    {ret : mw.type → MachineData 32 → Kraken.RISCV.Effects 32}
    {Q : MachineState 32 → Prop}
    (hret : ∀ v d', (∀ k, d'.dmem.get? k ≠ none → InM2Addr k) →
      (ret v d').All Q → (ret v d').All (fun s => Q s ∧ KrakenDmemInM2 s))
    (h : (d.load addr mw ret).All Q) :
    (d.load addr mw ret).All (fun s => Q s ∧ KrakenDmemInM2 s) := by
  unfold MachineData.load at h ⊢
  split at h
  · exact False.elim h
  · rename_i hnal; simp only [hnal, Bool.false_eq_true, ↓reduceIte]
    unfold Kraken.require_access at h ⊢; dsimp only at h ⊢
    split at h
    · rename_i hs; simp only [hs, ↓reduceDIte]
      cases hld : Mem.loadInt d.dmem addr mw.bytes with
      | none => rw [hld] at h; exact False.elim h
      | some v => rw [hld] at h; exact hret _ d hDom h
    · rename_i hs; simp only [hs, ↓reduceDIte]
      cases hld : Mem.loadInt d.dmem addr mw.bytes with
      | none => rw [hld] at h; exact False.elim h
      | some v => rw [hld] at h; exact hret _ d hDom h

private theorem machineData_store_preserves_dom (addr : BitVec 32) {mw : MemWidth} (v : mw.type)
    {d : MachineData 32} (hDom : ∀ k, d.dmem.get? k ≠ none → InM2Addr k)
    {ret : MachineData 32 → Kraken.RISCV.Effects 32}
    {Q : MachineState 32 → Prop}
    (hret : ∀ d', (∀ k, d'.dmem.get? k ≠ none → InM2Addr k) →
      (ret d').All Q → (ret d').All (fun s => Q s ∧ KrakenDmemInM2 s))
    (h : (d.store addr v ret).All Q) :
    (d.store addr v ret).All (fun s => Q s ∧ KrakenDmemInM2 s) := by
  unfold MachineData.store at h ⊢
  split at h
  · exact False.elim h
  · rename_i hnal; simp only [hnal, Bool.false_eq_true, ↓reduceIte]
    unfold Kraken.require_access at h ⊢; dsimp only at h ⊢
    split at h
    · rename_i hs; simp only [hs, ↓reduceDIte]
      cases hld : Mem.loadInt d.dmem addr mw.bytes with
      | none => rw [hld] at h; exact False.elim h
      | some v0 => rw [hld] at h; exact hret _ (mem_storeInt_preserves_dom hld hDom) h
    · rename_i hs; simp only [hs, ↓reduceDIte]
      cases hld : Mem.loadInt d.dmem addr mw.bytes with
      | none => rw [hld] at h; exact False.elim h
      | some v0 => rw [hld] at h; exact hret _ (mem_storeInt_preserves_dom hld hDom) h

private theorem opInterp_preserves_dmem_dom [Kraken.Labels] (op : Operation) (p : Std.Rco Int64)
    {d : MachineData 32} (hDom : ∀ k, d.dmem.get? k ≠ none → InM2Addr k)
    {next : MachineData 32 → Kraken.RISCV.Effects 32}
    {jmp : Int64 → MachineData 32 → Kraken.RISCV.Effects 32}
    {Q : MachineState 32 → Prop}
    (hNext : ∀ d', (∀ k, d'.dmem.get? k ≠ none → InM2Addr k) →
      (next d').All Q → (next d').All (fun s => Q s ∧ KrakenDmemInM2 s))
    (hJmp : ∀ t d', (∀ k, d'.dmem.get? k ≠ none → InM2Addr k) →
      (jmp t d').All Q → (jmp t d').All (fun s => Q s ∧ KrakenDmemInM2 s))
    (h : (op.interp .rv32im p d next jmp).All Q) :
    (op.interp .rv32im p d next jmp).All (fun s => Q s ∧ KrakenDmemInM2 s) := by
  rcases d with ⟨regs, dmem, csrs⟩; dsimp only at hDom h ⊢
  cases op <;> dsimp only [Operation.interp, MachineData.setReg, MemExpr.eval,
    Config.rv32im, Config.bits, Xlen.bits] at h ⊢
  all_goals first
    | exact hNext _ hDom h
    | exact hJmp _ _ hDom h
    | exact False.elim h
    | (rename_i _ _ shamt
       cases hdec : decide (shamt < 32) <;> simp only [hdec] at h ⊢
       · exact False.elim h
       · exact hNext _ hDom h)
    | (split at h <;> rename_i hb <;>
       first
       | exact False.elim h
       | (simp only [hb]; exact hJmp _ _ hDom h)
       | (simp only [hb]; exact hNext _ hDom h))
    | exact machineData_load_preserves_dom _ _ (d := ⟨regs, dmem, csrs⟩) hDom
        (fun _ _ hD' h0 => hNext _ hD' h0) h
    | exact machineData_store_preserves_dom _ _ (d := ⟨regs, dmem, csrs⟩) hDom hNext h

/-- Every `Kraken.RISCV.byteStep1 .rv32im` step preserves `KrakenDmemInM2`. -/
theorem byteStep1_preserves_dmemInM2 {img : ByteArray} {baseAddr : BitVec 32}
    {ks : Kraken.RISCV.MachineState 32} {Q : Kraken.RISCV.MachineState 32 → Prop}
    (hDom : KrakenDmemInM2 ks) (hStep : byteStep1 .rv32im img baseAddr ks Q) :
    byteStep1 .rv32im img baseAddr ks (fun ks' => Q ks' ∧ KrakenDmemInM2 ks') := by
  unfold byteStep1 stepB at hStep ⊢
  by_cases hIn : pcInImage baseAddr img.size ks.pc
  · simp only [hIn, Config.rv32im, Config.ialign, Bool.false_eq_true, ↓reduceIte] at hStep ⊢
    split at hStep <;> try exact False.elim hStep
    rename_i h1; simp only [h1, ↓reduceIte]
    split at hStep <;> try exact False.elim hStep
    rename_i h2; simp only [h2, ↓reduceIte]
    split at hStep <;> try exact False.elim hStep
    rename_i h3; simp only [h3, ↓reduceIte]
    split at hStep <;> try exact False.elim hStep
    rename_i h4; simp only [h4, ↓reduceIte]
    cases hdec : decode32 .RV32 (readU32LE img (ks.pc.toUInt64.toNat - baseAddr.toNat)) with
    | none => rw [hdec] at hStep; exact False.elim hStep
    | some ins =>
      rw [hdec] at hStep
      dsimp only [execDecoded, Instr.interp, Config.rv32im, Config.bits, Config.ialign,
        Xlen.bits] at hStep ⊢
      letI : Kraken.Labels := ⟨fun _ => none⟩
      refine opInterp_preserves_dmem_dom ins.op _ hDom
        (fun d' hD' hQ => ⟨hQ, hD'⟩)
        (fun tgt d' hD' hJ => ?_) hStep
      simp only [Bool.false_eq_true, ↓reduceIte] at hJ ⊢
      split at hJ
      · rename_i ha; simp only [ha, ↓reduceIte]; exact ⟨hJ, hD'⟩
      · exact False.elim hJ
  · simp only [hIn, ↓reduceIte] at hStep ⊢
    exact ⟨hStep, hDom⟩

private theorem step_of_eventually_ne_core {img : ByteArray} {baseAddr : BitVec 32}
    {ra : Int64} {P : MachineState 32 → Prop} {ks : MachineState 32}
    (hev : Eventually (byteStep1 .rv32im img baseAddr) (fun st => st.pc = ra ∧ P st) ks)
    (hne : ks.pc ≠ ra) :
    ∃ mid_p, byteStep1 .rv32im img baseAddr ks mid_p ∧
      ∀ m, mid_p m →
        Eventually (byteStep1 .rv32im img baseAddr) (fun st => st.pc = ra ∧ P st) m := by
  cases hev with
  | done _ hp => exact absurd hp.1 hne
  | step _ mid_p hs hcont => exact ⟨mid_p, hs, hcont⟩

theorem int64_zeroExtend_ne_of_ne32 {a b : BitVec 32} (h : a ≠ b) :
    Int64.ofBitVec (a.zeroExtend 64) ≠ Int64.ofBitVec (b.zeroExtend 64) := by
  intro heq; apply h
  have h32 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) heq
  have hSW : ∀ x : BitVec 32, (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
    intro x; apply BitVec.eq_of_toNat_eq
    rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := x.isLt; omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt x.isLt]
  simpa [hSW] using h32

theorem addrInRange_weaken {baseAddr pc : BitVec 32} {n m : Nat}
    (h : AddrInRange baseAddr n pc) (hle : n ≤ m) : AddrInRange baseAddr m pc :=
  ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left hle _)⟩

theorem regFileWrite_eq (regs : Fin 32 → BitVec 32) (r : Fin 32) (v : BitVec 32)
    (hne : r ≠ ⟨0, by decide⟩) : regFileWrite regs r v r = v := by
  unfold regFileWrite
  split
  · rfl
  · rename_i hc; exact absurd ⟨rfl, fun h0 => hne (Fin.ext h0)⟩ hc

theorem regFileWrite_ne (regs : Fin 32 → BitVec 32) (r r' : Fin 32) (v : BitVec 32)
    (hne : r ≠ r') : regFileWrite regs r v r' = regs r' := by
  unfold regFileWrite
  split
  · rename_i hc; exact absurd hc.1 hne.symm
  · rfl

/-- Step one in-flight `StageGhostEntry` forward through `Eventually (byteStep1 .rv32im)` while
preserving `regsAgree32`, `memAgrees32`, `pc`, and `KrakenDmemInM2`. -/
private theorem kraken_step_one_ghost {img : ByteArray} {baseAddr ra : BitVec 32}
    {P : MachineState 32 → Prop} {codeMem : PhysMem}
    {regs : Fin 32 → BitVec 32} {mem : PhysMem} {e : StageGhostEntry}
    {ks : MachineState 32}
    (hImg : PhysMemHasBytes codeMem baseAddr img)
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hFetch : codeMem.readWord32 e.pc = e.inst)
    (hRange : AddrInRange baseAddr img.size e.pc)
    (hAl : e.pc.extractLsb' 0 2 = 0#2)
    (hExec : InstExecMatchesDatapath e.pc e.inst regs mem e.rd e.wbData e.nextPc (e.applyMem mem))
    (hRegs : regsAgree32 regs ks.data.regs)
    (hMem : memAgrees32 mem ks.data.dmem)
    (hPc : ks.pc = Int64.ofBitVec (e.pc.zeroExtend 64))
    (hDom : KrakenDmemInM2 ks)
    (hev : Eventually (byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks) :
    ∃ ks',
      regsAgree32 (e.applyRegs regs) ks'.data.regs ∧
      memAgrees32 (e.applyMem mem) ks'.data.dmem ∧
      ks'.pc = Int64.ofBitVec (e.nextPc.zeroExtend 64) ∧
      KrakenDmemInM2 ks' ∧
      Eventually (byteStep1 .rv32im img baseAddr)
        (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks' := by
  have hNe : e.pc ≠ ra := fun heq => hRaOut.not_in_range (heq ▸ hRange)
  have hKsNe : ks.pc ≠ Int64.ofBitVec (ra.zeroExtend 64) :=
    hPc ▸ int64_zeroExtend_ne_of_ne32 hNe
  obtain ⟨mid_p, hStep, hCont⟩ := step_of_eventually_ne_core hev hKsNe
  have hStepD := byteStep1_preserves_dmemInM2 hDom hStep
  obtain ⟨ks', ⟨hMid', hDom'⟩, hRegs', hMem', hPc'⟩ :=
    instExec_refines_kraken_byteStep1 img baseAddr e.pc e.inst codeMem regs mem
      e.rd e.wbData e.nextPc (e.applyMem mem) ks (fun s => mid_p s ∧ KrakenDmemInM2 s)
      hImg hM2 hFetch hRange (pc_mod4_of_extract02 hAl) hExec hRegs hMem hPc hStepD
  exact ⟨ks', hRegs', hMem', hPc', hDom', hCont ks' hMid'⟩

/-- **Non-Speculative Pipeline Lookahead (`decAccessOk_of_nonSpec_lookahead`):**
Whenever `mem.branchDo = 0`, all in-flight `(wbG, memG, exG)` lie in `img`, `exG` (if present)
predicts `decodePc = exG.nextPc`, and `decodePc ∈ img`, stepping `ks` forward along `Eventually`
through `(wbG, memG, exG)` produces a Kraken state `ks3` at `decodePc` and discharges
`CoreStepGuard.decAccessOk` in one shot via `CoreRefinesKraken.decAccessOk_of_kraken_byteStep1`! -/
theorem decAccessOk_of_nonSpec_lookahead
    {img pad : ByteArray} {baseAddr ra : BitVec 32}
    {P : MachineState 32 → Prop}
    {s : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState} {g : PipeGhost}
    {ks : MachineState 32}
    (hFull : FullCoreInv (img ++ pad) baseAddr s env g)
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hRel : Bao1xKrakenRel s env g ks)
    (hDom : KrakenDmemInM2 ks)
    (hev : Eventually (byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks)
    (hNoMB : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1)
    (hWbIn : ∀ w, g.wbG = some w → AddrInRange baseAddr img.size w.pc)
    (hMemIn : ∀ m, g.memG = some m → AddrInRange baseAddr img.size m.pc)
    (hExIn : ∀ e, g.exG = some e → AddrInRange baseAddr img.size e.pc ∧
      e.nextPc = (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc)
    (hDecIn : AddrInRange baseAddr img.size (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc)
    (hDecFetch : env.codeMem.readWord32 (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc =
      qget((icDecode (cpuICache s.1)) .fetchData))
    (hDecBare : IsBareMModeRv32imInst qget((icDecode (cpuICache s.1)) .fetchData)) :
    let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
    let inst := qget((icDecode (cpuICache s.1)) .fetchData)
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
  have hImg := physMemHasBytes_append_left hFull.pipe.codeMemHasImg
  have hNonSpec : (((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid == 1#1) &&
      ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo == 1#1)) = false := by
    rcases bv1_cases (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid with h0 | h1
    · simp [h0]
    · simp [h1, hNoMB h1]
  have hPc0 : ks.pc = Int64.ofBitVec ((ghostOldestPc s g).zeroExtend 64) :=
    hFull.pipe.absPcEq ▸ hRel.pcEq
  have hStep1 : ∃ ks1,
      regsAgree32 g.archReg1 ks1.data.regs ∧ memAgrees32 g.archMem1 ks1.data.dmem ∧
      ks1.pc = Int64.ofBitVec ((match g.memG, g.exG with
        | some m, _ => m.pc | none, some e => e.pc
        | none, none => (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc).zeroExtend 64) ∧
      KrakenDmemInM2 ks1 ∧
      Eventually (byteStep1 .rv32im img baseAddr)
        (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks1 := by
    cases hWG : g.wbG with
    | none =>
      refine ⟨ks, by simp [PipeGhost.archReg1, hWG, hRel.regsEq],
        by simp [PipeGhost.archMem1, hWG, hRel.memEq], ?_, hDom, hev⟩
      rw [hPc0]; unfold ghostOldestPc; rw [hWG]
      cases g.memG <;> cases g.exG <;> rfl
    | some w =>
      have hWs := hFull.pipe.stageSpec.wbSpec w hWG
      have hChain := hFull.pipe.stageSpec.pcChain.wbToNext w hWG
      obtain ⟨ks1, hR1, hM1, hP1, hD1, hev1⟩ := kraken_step_one_ghost hImg hM2 hRaOut
        hWs.fetchedCode (hWbIn w hWG) hWs.pcAligned hWs.execMatch hRel.regsEq hRel.memEq
        (by rw [hPc0]; unfold ghostOldestPc; rw [hWG]) hDom hev
      refine ⟨ks1, by simp [PipeGhost.archReg1, hWG, hR1], by simp [PipeGhost.archMem1, hWG, hM1],
        ?_, hD1, hev1⟩
      rw [hP1]; cases hMG : g.memG <;> cases hEG : g.exG <;>
        simp only [hMG, hEG] at hChain ⊢ <;> rw [hChain]
  obtain ⟨ks1, hR1, hM1, hP1, hD1, hev1⟩ := hStep1
  have hStep2 : ∃ ks2,
      regsAgree32 g.archReg2 ks2.data.regs ∧ memAgrees32 g.archMem2 ks2.data.dmem ∧
      ks2.pc = Int64.ofBitVec ((match g.exG with
        | some e => e.pc
        | none => (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc).zeroExtend 64) ∧
      KrakenDmemInM2 ks2 ∧
      Eventually (byteStep1 .rv32im img baseAddr)
        (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks2 := by
    cases hMG : g.memG with
    | none =>
      refine ⟨ks1, by simp [PipeGhost.archReg2, hMG, hR1], by simp [PipeGhost.archMem2, hMG, hM1],
        ?_, hD1, hev1⟩
      rw [hP1, hMG]; cases g.exG <;> rfl
    | some m =>
      have hMs := hFull.pipe.stageSpec.memSpec m hMG
      have hM1V : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 1#1 :=
        hFull.pipe.memPresence.mp (by simp [hMG])
      have hChain := hFull.pipe.stageSpec.pcChain.memToNext m hMG (hNoMB hM1V)
      obtain ⟨ks2, hR2, hM2', hP2, hD2, hev2⟩ := kraken_step_one_ghost hImg hM2 hRaOut
        hMs.fetchedCode (hMemIn m hMG) hMs.pcAligned hMs.execMatch hR1 hM1
        (by rw [hP1, hMG]) hD1 hev1
      refine ⟨ks2, by simp [PipeGhost.archReg2, hMG, hR2], by simp [PipeGhost.archMem2, hMG, hM2'],
        ?_, hD2, hev2⟩
      rw [hP2]; cases hEG : g.exG <;> simp only [hEG] at hChain ⊢ <;> rw [hChain]
  obtain ⟨ks2, hR2, hM2', hP2, hD2, hev2⟩ := hStep2
  have hStep3 : ∃ ks3,
      regsAgree32 g.archReg3 ks3.data.regs ∧
      ks3.pc = Int64.ofBitVec
        ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc.zeroExtend 64) ∧
      KrakenDmemInM2 ks3 ∧
      Eventually (byteStep1 .rv32im img baseAddr)
        (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks3 := by
    cases hEG : g.exG with
    | none =>
      exact ⟨ks2, by simp [PipeGhost.archReg3, hEG, hR2], by rw [hP2, hEG], hD2, hev2⟩
    | some e =>
      have hEs := hFull.pipe.stageSpec.exSpec e hEG
      have hNS := hEs.nonSpecMatch hNonSpec
      obtain ⟨hERange, hENpc⟩ := hExIn e hEG
      obtain ⟨ks3, hR3, _, hP3, hD3, hev3⟩ := kraken_step_one_ghost hImg hM2 hRaOut
        hEs.fetchedCode hERange hEs.pcAligned hNS.2.2.2.2 hR2 hM2'
        (by rw [hP2, hEG]) hD2 hev2
      exact ⟨ks3, by simp [PipeGhost.archReg3, hEG, hR3], hENpc ▸ hP3, hD3, hev3⟩
  obtain ⟨ks3, hR3, hP3, hD3, hev3⟩ := hStep3
  have hDecNe : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc ≠ ra := fun heq =>
    hRaOut.not_in_range (heq ▸ hDecIn)
  obtain ⟨mid_p, hKrStep, _⟩ :=
    step_of_eventually_ne_core hev3 (hP3 ▸ int64_zeroExtend_ne_of_ne32 hDecNe)
  exact decAccessOk_of_kraken_byteStep1 hImg hM2 hDecFetch hDecIn
    hFull.pipe.bareMMode.decodePcAligned hDecBare hR3 hP3 hD3 hKrStep

/-! ## 3. Generic Joint-Induction Drivers (Core, VexCore, QuartzChip, Silicon) -/

/-- Program-specific invariant and `CoreStepGuard` discharge policy parameterized over `img`,
`baseAddr`, `ra`, and `P`. Enables one shared joint-induction proof across all 4 hardware tiers. -/
structure Bao1xProgGuardPolicy (img : ByteArray) (baseAddr pc0 ra : BitVec 32)
    (ks0 : MachineState 32) (P : MachineState 32 → Prop) where
  ExtraInv : CoreBridge.CoreWithRams → Bao1xBusEnvState → PipeGhost → Prop
  init_extra : ∀ s env g,
    Bao1xCleanCoreEntry (img ++ nopPad16) baseAddr s env pc0 →
    (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).inc = 0#1 →
    FullCoreInv (img ++ nopPad16) baseAddr s env g →
    g.wbG = none → g.memG = none → g.exG = none → absPc s.1 = pc0 →
    Bao1xKrakenRel s env g ks0 →
    ExtraInv s env g
  guard_of_inv : ∀ s env g ks,
    FullCoreInv (img ++ nopPad16) baseAddr s env g →
    FetchPcLockstepInv s → SpecDecodeBoundInv s g → ExtraInv s env g →
    Bao1xKrakenRel s env g ks → KrakenDmemInM2 ks →
    Eventually (byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks →
    absPc s.1 ≠ ra →
    CoreStepGuard (img ++ nopPad16) baseAddr s env g
  preserve_extra : ∀ s s' env env' inp g g' ks,
    FullCoreInv (img ++ nopPad16) baseAddr s env g →
    FullCoreInv (img ++ nopPad16) baseAddr s' env' g' →
    FetchPcLockstepInv s → FetchPcLockstepInv s' →
    SpecDecodeBoundInv s g → SpecDecodeBoundInv s' g' →
    ExtraInv s env g →
    Bao1xKrakenRel s env g ks → KrakenDmemInM2 ks →
    Eventually (byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks →
    CoreBusStep s env inp s' env' →
    qget(inp.rst) = 0#1 → DebugMooreQuiescent qget(inp.dbgMoore) →
    CoreStepGuard (img ++ nopPad16) baseAddr s env g →
    absPc s.1 ≠ ra → absPc s'.1 ≠ ra →
    (qget((coreWbCommit s.1) .fire) = 1#1 →
      ∃ w, g.wbG = some w ∧ g'.archReg0 = w.applyRegs g.archReg0 ∧
        g'.archMem0 = w.applyMem g.archMem0 ∧ absPc s'.1 = w.nextPc) →
    (qget((coreWbCommit s.1) .fire) = 0#1 →
      g'.archReg0 = g.archReg0 ∧ g'.archMem0 = g.archMem0 ∧ absPc s'.1 = absPc s.1) →
    ExtraInv s' env' g'

theorem pcInImage_of_eventually_ne_core {img : ByteArray} {baseAddr : BitVec 32}
    {ra : Int64} {P : MachineState 32 → Prop} {ks : MachineState 32}
    (hev : Eventually (byteStep1 .rv32im img baseAddr) (fun st => st.pc = ra ∧ P st) ks)
    (hne : ks.pc ≠ ra) : pcInImage baseAddr img.size ks.pc := by
  induction hev with
  | done s hp => exact absurd hp.1 hne
  | step s mid_p hs _ ih =>
    by_cases hin : pcInImage baseAddr img.size s.pc
    · exact hin
    · exfalso
      have hstut : mid_p s := by
        unfold byteStep1 stepB at hs; simp only [hin, ↓reduceIte] at hs; exact hs
      exact hin (ih s hstut hne)

theorem addrInRange_of_pcInImage_core {baseAddr pc : BitVec 32} {len : Nat}
    (h : pcInImage baseAddr len (Int64.ofBitVec (pc.zeroExtend 64))) :
    AddrInRange baseAddr len pc := by
  have hNat : (Int64.ofBitVec (pc.zeroExtend 64)).toUInt64.toNat = pc.toNat := by
    change (Int64.ofBitVec (pc.zeroExtend 64)).toBitVec.toNat = pc.toNat
    rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := pc.isLt; omega : pc.toNat < 2 ^ 64)]
  rcases h with ⟨_, hLo, hHi⟩; rw [hNat] at hLo hHi; exact ⟨hLo, hHi⟩

private theorem not_pcInImage_of_raOutside32_core {baseAddr ra : BitVec 32} {len : Nat}
    (h : RaOutside32 baseAddr len ra) :
    ¬pcInImage baseAddr len (Int64.ofBitVec (ra.zeroExtend 64)) := fun hin =>
  h.not_in_range (addrInRange_of_pcInImage_core hin)

private theorem regsAgree32_x0_core {regs : Fin 32 → BitVec 32} {kr : RegFile 32}
    (h : regsAgree32 regs kr) : regs ⟨0, by decide⟩ = 0#32 :=
  (h .x0).symm.trans (RegFile.get_x0 kr)

/-- **Generic Joint-Induction Core Refinement (`bao1xCore_joint_sound`):**
Zero `CoreStepGuard` and zero `PipeGhost` hypotheses! -/
theorem bao1xCore_joint_sound
    (img : ByteArray) (baseAddr pc0 ra : BitVec 32)
    (P : MachineState 32 → Prop)
    (ks0 : MachineState 32)
    (pol : Bao1xProgGuardPolicy img baseAddr pc0 ra ks0 P)
    (s : Nat → CoreBridge.CoreWithRams) (env : Nat → Bao1xBusEnvState)
    (inps : Nat → Core.CpuAclkIn.interp) (t : Nat)
    (hClean0 : Bao1xCleanCoreEntry (img ++ nopPad16) baseAddr (s 0) (env 0) pc0)
    (hInc0 : (Fetch.FetchStateRec.ofQ (cpuFetch (s 0).1)).inc = 0#1)
    (hIcNoErr0 : ICacheNoTagError (s 0))
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hStepAll : ∀ k < t, CoreBusStep (s k) (env k) (inps k) (s (k + 1)) (env (k + 1)))
    (hNoRstAll : ∀ k < t, qget((inps k) .rst) = 0#1)
    (hDbgAll : ∀ k < t, DebugMooreQuiescent qget((inps k) .dbgMoore))
    (hRegs0 : regsAgree32 (qvecGet (cpuRegFile (s 0).1).2.2.1) ks0.data.regs)
    (hMem0 : memAgrees32 (applyPendingDbusWrites (cpuDbusAxi (s 0).1) (env 0).extMem) ks0.data.dmem)
    (hPc0 : ks0.pc = Int64.ofBitVec (pc0.zeroExtend 64))
    (hDom0 : KrakenDmemInM2 ks0)
    (hev : Eventually (byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks0)
    (hBefore : ∀ k < t, absPc (s k).1 ≠ ra)
    (hat : absPc (s t).1 = ra) :
    (env t).codeMem = (env 0).codeMem ∧
    (qvecGet (cpuRegFile (s t).1).2.2.1) ⟨0, by decide⟩ = 0#32 ∧
    ∃ ks_f, P ks_f ∧
      regsAgree32 (qvecGet (cpuRegFile (s t).1).2.2.1) ks_f.data.regs ∧
      memAgrees32 (applyPendingDbusWrites (cpuDbusAxi (s t).1) (env t).extMem) ks_f.data.dmem ∧
      ks_f.pc = Int64.ofBitVec (ra.zeroExtend 64) := by
  let ra64 : Int64 := Int64.ofBitVec (ra.zeroExtend 64)
  have hReach : ∀ k ≤ t, ∃ g ks,
      FullCoreInv (img ++ nopPad16) baseAddr (s k) (env k) g ∧
      FetchPcLockstepInv (s k) ∧ SpecDecodeBoundInv (s k) g ∧
      (k < t → pol.ExtraInv (s k) (env k) g) ∧
      Bao1xKrakenRel (s k) (env k) g ks ∧ KrakenDmemInM2 ks ∧
      Eventually (byteStep1 .rv32im img baseAddr) (fun st => st.pc = ra64 ∧ P st) ks ∧
      (env k).codeMem = (env 0).codeMem := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨g0, hFull0, hWb0, hMem0G, hEx0, hAbs0⟩ :=
        fullCoreInv_of_cleanEntry (img ++ nopPad16) baseAddr (s 0) (env 0) pc0 hClean0 hIcNoErr0
      have hRel0 : Bao1xKrakenRel (s 0) (env 0) g0 ks0 :=
        { regsEq := hFull0.pipe.archReg0Eq.symm ▸ hRegs0
          memEq  := hFull0.pipe.archMem0Eq.symm ▸ hMem0
          pcEq   := hAbs0.symm ▸ hPc0
          x0Zero := regsAgree32_x0_core (hFull0.pipe.archReg0Eq.symm ▸ hRegs0) }
      exact ⟨g0, ks0, hFull0, fetchPcLockstepInv_of_cleanEntry hClean0 hInc0,
        specDecodeBoundInv_of_cleanEntry hMem0G,
        fun _ => pol.init_extra (s 0) (env 0) g0 hClean0 hInc0 hFull0 hWb0 hMem0G hEx0 hAbs0 hRel0,
        hRel0, hDom0, hev, rfl⟩
    | succ k ih =>
      intro hle
      have hlt : k < t := Nat.lt_of_succ_le hle
      obtain ⟨g, ks, hFull, hLock, hSpec, hExtF, hRel, hDom, hevK, hCodeEq⟩ :=
        ih (Nat.le_of_lt hlt)
      have hExt := hExtF hlt
      have hGuard := pol.guard_of_inv (s k) (env k) g ks hFull hLock hSpec hExt hRel hDom hevK
        (hBefore k hlt)
      obtain ⟨g', hFull', hCm, hSt⟩ := fullCoreInv_preserve (img ++ nopPad16) baseAddr
        (s k) (s (k + 1)) (env k) (env (k + 1)) (inps k) g hFull (hStepAll k hlt)
        (hNoRstAll k hlt) (hDbgAll k hlt) hGuard.decInImg hGuard.decAccessOk hGuard.decUnusedReg
        hGuard.fullWord hGuard.btfnAligned
      have hLS := fetchLockstep_and_specBound_preserve hFull hFull' hLock (hStepAll k hlt)
        (hNoRstAll k hlt) (hDbgAll k hlt) hGuard.decInImg hGuard.btfnAligned
      have hCodeEq' : (env (k + 1)).codeMem = (env 0).codeMem := by
        rw [(hStepAll k hlt).2]; exact hCodeEq
      have hExt' : k + 1 < t → pol.ExtraInv (s (k + 1)) (env (k + 1)) g' := fun hlt' =>
        pol.preserve_extra (s k) (s (k + 1)) (env k) (env (k + 1)) (inps k) g g' ks
          hFull hFull' hLock hLS.1 hSpec hLS.2.1 hExt hRel hDom hevK (hStepAll k hlt)
          (hNoRstAll k hlt) (hDbgAll k hlt) hGuard (hBefore k hlt) (hBefore (k + 1) hlt') hCm hSt
      have hDecNoExc : (Fetch.FetchStateRec.ofQ (cpuFetch (s k).1)).s2Valid = 1#1 →
          qget((icDecode (cpuICache (s k).1)) .hitValid) = 1#1 →
          IsBareMModeRv32imInst qget((icDecode (cpuICache (s k).1)) .fetchData) :=
        fun h1 h2 => (hGuard.decInImg h1 h2).2.2
      rcases bv1_cases qget((coreWbCommit (s k).1) .fire) with hFire0 | hFire1
      · exact ⟨g', ks, hFull', hLS.1, hLS.2.1, hExt',
          coreBusStep_stutter_preserves_kraken_rel img baseAddr (s k) (s (k + 1))
            (env k) (env (k + 1)) (inps k) g g' ks (pipeGhostInv_append_left hFull.pipe)
            (pipeGhostInv_append_left hFull'.pipe) (hStepAll k hlt) (hNoRstAll k hlt)
            (hDbgAll k hlt) hFire0 hDecNoExc hFull'.pipe.bareMMode.hadExcZero
            hFull'.pipe.bareMMode.excValidsZero hRel,
          hDom, hevK, hCodeEq'⟩
      · have hKsNe : ks.pc ≠ ra64 := hRel.pcEq ▸ int64_zeroExtend_ne_of_ne32 (hBefore k hlt)
        have hRangeK : AddrInRange baseAddr img.size (absPc (s k).1) :=
          addrInRange_of_pcInImage_core (hRel.pcEq ▸ pcInImage_of_eventually_ne_core hevK hKsNe)
        obtain ⟨mid_p, hKrStep, hCont⟩ := step_of_eventually_ne_core hevK hKsNe
        obtain ⟨ks', ⟨hMid', hDom'⟩, hRel'⟩ := coreBusStep_commit_refines_kraken_byteStep1
          img baseAddr (s k) (s (k + 1)) (env k) (env (k + 1)) (inps k) g g' ks
          (fun st => mid_p st ∧ KrakenDmemInM2 st) hM2 (pipeGhostInv_append_left hFull.pipe)
          (pipeGhostInv_append_left hFull'.pipe) (hStepAll k hlt) (hNoRstAll k hlt)
          (hDbgAll k hlt) hFire1 hDecNoExc hFull'.pipe.bareMMode.hadExcZero
          hFull'.pipe.bareMMode.excValidsZero hRangeK hRel
          (byteStep1_preserves_dmemInM2 hDom hKrStep)
        exact ⟨g', ks', hFull', hLS.1, hLS.2.1, hExt', hRel', hDom', hCont ks' hMid', hCodeEq'⟩
  obtain ⟨gT, ks_f, hFullT, _, _, _, hRelT, _, hevT, hCodeT⟩ := hReach t (Nat.le_refl t)
  have hPcF : ks_f.pc = ra64 := by rw [hRelT.pcEq, hat]
  have hOut : ¬pcInImage baseAddr img.size ra64 := not_pcInImage_of_raOutside32_core hRaOut
  have hPf : P ks_f := byte_eventually_sound_at_ra hOut hevT (.refl (cfg := .rv32im) ks_f) hPcF
  exact ⟨hCodeT, hFullT.pipe.archReg0Eq ▸ hRelT.x0Zero, ks_f, hPf,
    hFullT.pipe.archReg0Eq ▸ hRelT.regsEq, hFullT.pipe.archMem0Eq ▸ hRelT.memEq, hPcF⟩

/-- **Generic Joint-Induction 3-Clock-Domain `VexCoreBusStep` Refinement
(`bao1xVexCore_joint_sound`):**
Zero `CoreStepGuard`, zero `PipeGhost`, and ZERO `hNoEbreakAll` hypotheses! -/
theorem bao1xVexCore_joint_sound
    (img : ByteArray) (baseAddr pc0 ra : BitVec 32)
    (P : MachineState 32 → Prop)
    (ks0 : MachineState 32)
    (pol : Bao1xProgGuardPolicy img baseAddr pc0 ra ks0 P)
    (vs : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env : Nat → Bao1xBusEnvState) (inps : Nat → Core.VexCoreIn.interp) (t : Nat)
    (hClean0 : Bao1xCleanVexEntry (img ++ nopPad16) baseAddr (vs 0) (env 0) pc0)
    (hInc0 : (Fetch.FetchStateRec.ofQ (cpuFetch qget((vs 0).1 .cpuAclk))).inc = 0#1)
    (hIcNoErr0 : ICacheNoTagError (qget((vs 0).1 .cpuAclk), (vs 0).2))
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hStepAll : ∀ k < t, VexCoreBusStep (vs k) (env k) (inps k) (vs (k + 1)) (env (k + 1)))
    (hTickAclkAll : ∀ k < t, qget((inps k) .ticks.tickAclkPos) = 1#1)
    (hNoRstAll : ∀ k < t, qget((inps k) .rst) = 0#1)
    (hFccAll : ∀ k < t,
      qget((vs k).1 .jtagTckPos.flowCcSrc.target) =
        qget((vs k).1 .debugAclk.jtagAclk.flowCcDst.buf0))
    (hRegs0 : regsAgree32 (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1) ks0.data.regs)
    (hMem0 : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs 0).1 .cpuAclk)) (env 0).extMem) ks0.data.dmem)
    (hPc0 : ks0.pc = Int64.ofBitVec (pc0.zeroExtend 64))
    (hDom0 : KrakenDmemInM2 ks0)
    (hev : Eventually (byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks0)
    (hBefore : ∀ k < t, absPc qget((vs k).1 .cpuAclk) ≠ ra)
    (hat : absPc qget((vs t).1 .cpuAclk) = ra) :
    DebugAclkIdle qget((vs t).1 .debugAclk) ∧
    (env t).codeMem = (env 0).codeMem ∧
    (qvecGet (cpuRegFile qget((vs t).1 .cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32 ∧
    ∃ ks_f, P ks_f ∧
      regsAgree32 (qvecGet (cpuRegFile qget((vs t).1 .cpuAclk)).2.2.1) ks_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (cpuDbusAxi qget((vs t).1 .cpuAclk)) (env t).extMem)
        ks_f.data.dmem ∧
      ks_f.pc = Int64.ofBitVec (ra.zeroExtend 64) := by
  let ra64 : Int64 := Int64.ofBitVec (ra.zeroExtend 64)
  let s : Nat → CoreBridge.CoreWithRams := fun k => (qget((vs k).1 .cpuAclk), (vs k).2)
  let cpuInps : Nat → Core.CpuAclkIn.interp := fun k =>
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs k).1 .debugAclk)
    let (_ticks, rst, _debugReset, resetVec, extIrq, _jtag, ibusRsp, dbusAxi, sramRd, ()) := inps k
    (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore,
      qget((vs k).1 .jtagTckNeg.tdoReg), ())
  have hReach : ∀ k ≤ t, ∃ g ks,
      DebugAclkIdle qget((vs k).1 .debugAclk) ∧
      FullCoreInv (img ++ nopPad16) baseAddr (s k) (env k) g ∧
      FetchPcLockstepInv (s k) ∧ SpecDecodeBoundInv (s k) g ∧
      (k < t → pol.ExtraInv (s k) (env k) g) ∧
      Bao1xKrakenRel (s k) (env k) g ks ∧ KrakenDmemInM2 ks ∧
      Eventually (byteStep1 .rv32im img baseAddr) (fun st => st.pc = ra64 ∧ P st) ks ∧
      (env k).codeMem = (env 0).codeMem := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨g0, hFull0, hWb0, hMem0G, hEx0, hAbs0⟩ :=
        fullCoreInv_of_cleanEntry (img ++ nopPad16) baseAddr (s 0) (env 0) pc0
          hClean0.coreClean hIcNoErr0
      have hRel0 : Bao1xKrakenRel (s 0) (env 0) g0 ks0 :=
        { regsEq := hFull0.pipe.archReg0Eq.symm ▸ hRegs0
          memEq  := hFull0.pipe.archMem0Eq.symm ▸ hMem0
          pcEq   := hAbs0.symm ▸ hPc0
          x0Zero := regsAgree32_x0_core (hFull0.pipe.archReg0Eq.symm ▸ hRegs0) }
      exact ⟨g0, ks0, hClean0.debugIdle, hFull0,
        fetchPcLockstepInv_of_cleanEntry hClean0.coreClean hInc0,
        specDecodeBoundInv_of_cleanEntry hMem0G,
        fun _ => pol.init_extra (s 0) (env 0) g0 hClean0.coreClean hInc0
          hFull0 hWb0 hMem0G hEx0 hAbs0 hRel0,
        hRel0, hDom0, hev, rfl⟩
    | succ k ih =>
      intro hle
      have hlt : k < t := Nat.lt_of_succ_le hle
      obtain ⟨g, ks, hIdleK, hFull, hLock, hSpec, hExtF, hRel, hDom, hevK, hCodeEq⟩ :=
        ih (Nat.le_of_lt hlt)
      have hExt := hExtF hlt
      have hDec := vexCoreBusStep_to_coreBusStep_noEbOn (vs k) (vs (k + 1)) (env k) (env (k + 1))
        (inps k) hIdleK (hTickAclkAll k hlt) (hFccAll k hlt)
        hFull.pipe.bareMMode.coreInv.2.2.2.2.2.2.2.2.2 (hStepAll k hlt)
      have hGuard := pol.guard_of_inv (s k) (env k) g ks hFull hLock hSpec hExt hRel hDom hevK
        (hBefore k hlt)
      obtain ⟨g', hFull', hCm, hSt⟩ := fullCoreInv_preserve (img ++ nopPad16) baseAddr
        (s k) (s (k + 1)) (env k) (env (k + 1)) (cpuInps k) g hFull hDec.2.2
        (hNoRstAll k hlt) hDec.2.1 hGuard.decInImg hGuard.decAccessOk hGuard.decUnusedReg
        hGuard.fullWord hGuard.btfnAligned
      have hLS := fetchLockstep_and_specBound_preserve hFull hFull' hLock hDec.2.2
        (hNoRstAll k hlt) hDec.2.1 hGuard.decInImg hGuard.btfnAligned
      have hCodeEq' : (env (k + 1)).codeMem = (env 0).codeMem := by
        rw [hDec.2.2.2]; exact hCodeEq
      have hExt' : k + 1 < t → pol.ExtraInv (s (k + 1)) (env (k + 1)) g' := fun hlt' =>
        pol.preserve_extra (s k) (s (k + 1)) (env k) (env (k + 1)) (cpuInps k) g g' ks
          hFull hFull' hLock hLS.1 hSpec hLS.2.1 hExt hRel hDom hevK hDec.2.2
          (hNoRstAll k hlt) hDec.2.1 hGuard (hBefore k hlt) (hBefore (k + 1) hlt') hCm hSt
      have hDecNoExc : (Fetch.FetchStateRec.ofQ (cpuFetch (s k).1)).s2Valid = 1#1 →
          qget((icDecode (cpuICache (s k).1)) .hitValid) = 1#1 →
          IsBareMModeRv32imInst qget((icDecode (cpuICache (s k).1)) .fetchData) :=
        fun h1 h2 => (hGuard.decInImg h1 h2).2.2
      rcases bv1_cases qget((coreWbCommit (s k).1) .fire) with hFire0 | hFire1
      · exact ⟨g', ks, hDec.1, hFull', hLS.1, hLS.2.1, hExt',
          coreBusStep_stutter_preserves_kraken_rel img baseAddr (s k) (s (k + 1))
            (env k) (env (k + 1)) (cpuInps k) g g' ks (pipeGhostInv_append_left hFull.pipe)
            (pipeGhostInv_append_left hFull'.pipe) hDec.2.2 (hNoRstAll k hlt)
            hDec.2.1 hFire0 hDecNoExc hFull'.pipe.bareMMode.hadExcZero
            hFull'.pipe.bareMMode.excValidsZero hRel,
          hDom, hevK, hCodeEq'⟩
      · have hKsNe : ks.pc ≠ ra64 := hRel.pcEq ▸ int64_zeroExtend_ne_of_ne32 (hBefore k hlt)
        have hRangeK : AddrInRange baseAddr img.size (absPc (s k).1) :=
          addrInRange_of_pcInImage_core (hRel.pcEq ▸ pcInImage_of_eventually_ne_core hevK hKsNe)
        obtain ⟨mid_p, hKrStep, hCont⟩ := step_of_eventually_ne_core hevK hKsNe
        obtain ⟨ks', ⟨hMid', hDom'⟩, hRel'⟩ := coreBusStep_commit_refines_kraken_byteStep1
          img baseAddr (s k) (s (k + 1)) (env k) (env (k + 1)) (cpuInps k) g g' ks
          (fun st => mid_p st ∧ KrakenDmemInM2 st) hM2 (pipeGhostInv_append_left hFull.pipe)
          (pipeGhostInv_append_left hFull'.pipe) hDec.2.2 (hNoRstAll k hlt)
          hDec.2.1 hFire1 hDecNoExc hFull'.pipe.bareMMode.hadExcZero
          hFull'.pipe.bareMMode.excValidsZero hRangeK hRel
          (byteStep1_preserves_dmemInM2 hDom hKrStep)
        exact ⟨g', ks', hDec.1, hFull', hLS.1, hLS.2.1, hExt', hRel', hDom',
          hCont ks' hMid', hCodeEq'⟩
  obtain ⟨gT, ks_f, hIdleT, hFullT, _, _, _, hRelT, _, hevT, hCodeT⟩ := hReach t (Nat.le_refl t)
  have hPcF : ks_f.pc = ra64 := by rw [hRelT.pcEq, hat]
  have hOut : ¬pcInImage baseAddr img.size ra64 := not_pcInImage_of_raOutside32_core hRaOut
  have hPf : P ks_f := byte_eventually_sound_at_ra hOut hevT (.refl (cfg := .rv32im) ks_f) hPcF
  exact ⟨hIdleT, hCodeT, hFullT.pipe.archReg0Eq ▸ hRelT.x0Zero, ks_f, hPf,
    hFullT.pipe.archReg0Eq ▸ hRelT.regsEq, hFullT.pipe.archMem0Eq ▸ hRelT.memEq, hPcF⟩

/-- **Generic Joint-Induction Whole-Chip `11,548`-FF `QuartzChipClosedRun` Refinement
(`bao1xQuartz_joint_sound`):**
Zero `CoreStepGuard`, zero `PipeGhost`, and ZERO `hNoEbreakAll` hypotheses! -/
theorem bao1xQuartz_joint_sound
    (img : ByteArray) (baseAddr pc0 ra : BitVec 32)
    (P : MachineState 32 → Prop)
    (ks0 : MachineState 32)
    (pol : Bao1xProgGuardPolicy img baseAddr pc0 ra ks0 P)
    (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18)
    (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat)
    (hClean0 : Bao1xCleanChipEntry (img ++ nopPad16) baseAddr (q0, ramTrace 0) (envTrace 0) pc0)
    (hInc0 : (Fetch.FetchStateRec.ofQ (cpuFetch qget(q0.vexCore.cpuAclk))).inc = 0#1)
    (hIcNoErr0 : ICacheNoTagError (qget(q0.vexCore.cpuAclk), (ramTrace 0).cache))
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hPins : Bao1xCleanPinSchedule inputs t)
    (hRun : QuartzChipClosedRun q0 inputs ramTrace envTrace t)
    (hCoupled : ChipM2FabricCoupled q0 inputs ramTrace envTrace coreEnv t)
    (hFccAll : ∀ k < t,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      let _st := qBaochip1xSiliconWrap.stateAt q0 effIn k
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hRegs0 : regsAgree32 (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ks0.data.regs)
    (hMem0 : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0.vexCore.cpuAclk)) (envTrace 0).extMem)
      ks0.data.dmem)
    (hPc0 : ks0.pc = Int64.ofBitVec (pc0.zeroExtend 64))
    (hDom0 : KrakenDmemInM2 ks0)
    (hev : Eventually (byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks0)
    (hBefore : ∀ k < t,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0 effIn k) .vexCore.cpuAclk) ≠ ra)
    (hat :
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0 effIn t) .vexCore.cpuAclk) = ra) :
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let _stT := qBaochip1xSiliconWrap.stateAt q0 effIn t
    DebugAclkIdle qget(_stT.vexCore.debugAclk) ∧
    qget(_stT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    (qvecGet (cpuRegFile qget(_stT.vexCore.cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32 ∧
    ∃ ks_f, P ks_f ∧
      regsAgree32 (qvecGet (cpuRegFile qget(_stT.vexCore.cpuAclk)).2.2.1) ks_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (cpuDbusAxi qget(_stT.vexCore.cpuAclk)) (envTrace t).extMem)
        ks_f.data.dmem ∧
      ks_f.pc = Int64.ofBitVec (ra.zeroExtend 64) := by
  extract_lets effIn _stT
  let st : Nat → Baochip1xState.interp := fun j => qBaochip1xSiliconWrap.stateAt q0 effIn j
  let vs : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp :=
    fun j => (qget((st j) .vexCore), (ramTrace j).cache)
  let s : Nat → CoreBridge.CoreWithRams := fun j => (qget((vs j).1 .cpuAclk), (vs j).2)
  let vexIn : Nat → Core.VexCoreIn.interp := fun j => vexInOfBaochip1x (st j) (effIn j)
  let cpuInps : Nat → Core.CpuAclkIn.interp := fun k =>
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs k).1 .debugAclk)
    let (_ticks, rst, _debugReset, resetVec, extIrq, _jtag, ibusRsp, dbusAxi, sramRd, ()) := vexIn k
    (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore,
      qget((vs k).1 .jtagTckNeg.tdoReg), ())
  have hVexStep : ∀ k < t,
      VexCoreBusStep (vs k) (coreEnv k) (vexIn k) (vs (k + 1)) (coreEnv (k + 1)) := by
    intro k hk
    have hEx := quartzChipClosedRun_extract_vexStep q0 inputs ramTrace envTrace t hRun hPins k hk
    have hEq := hCoupled.coreStepEquiv k hk
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change qget((st (k + 1)) .vexCore) = (Core.qVexRiscvCore.stepFn qget((st k) .vexCore)
        (feedRamsToVexCore (ramTrace k).cache (feedVexCoreBusEnv (coreEnv k) (vexIn k)))).1
      rw [hEq]; exact hEx.2.1
    · change CacheRams16Step (projCmdsFromCoreOut (Core.qVexRiscvCore.stepFn qget((st k) .vexCore)
        (feedRamsToVexCore (ramTrace k).cache (feedVexCoreBusEnv (coreEnv k) (vexIn k)))).2)
        (ramTrace k).cache (ramTrace (k + 1)).cache
      rw [hEq]; exact hEx.2.2.1
    · change Bao1xBusEnvStep (busCmdOfCoreOut (Core.qVexRiscvCore.stepFn qget((st k) .vexCore)
        (feedRamsToVexCore (ramTrace k).cache (feedVexCoreBusEnv (coreEnv k) (vexIn k)))).2)
        (coreEnv k) (coreEnv (k + 1))
      rw [hEq]; exact hCoupled.coreEnvStep k hk
  let ra64 : Int64 := Int64.ofBitVec (ra.zeroExtend 64)
  have hReach : ∀ k ≤ t, ∃ g ks,
      DebugAclkIdle qget((st k) .vexCore.debugAclk) ∧
      qget((st k) .soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
      FullCoreInv (img ++ nopPad16) baseAddr (s k) (coreEnv k) g ∧
      FetchPcLockstepInv (s k) ∧ SpecDecodeBoundInv (s k) g ∧
      (k < t → pol.ExtraInv (s k) (coreEnv k) g) ∧
      Bao1xKrakenRel (s k) (coreEnv k) g ks ∧ KrakenDmemInM2 ks ∧
      Eventually (byteStep1 .rv32im img baseAddr) (fun st => st.pc = ra64 ∧ P st) ks := by
    intro k
    induction k with
    | zero =>
      intro _
      have hCleanCore0 : Bao1xCleanCoreEntry (img ++ nopPad16) baseAddr (s 0) (coreEnv 0) pc0 := by
        rw [hCoupled.initEq]; exact hClean0.vexClean.coreClean
      obtain ⟨g0, hFull0, hWb0, hMem0G, hEx0, hAbs0⟩ :=
        fullCoreInv_of_cleanEntry (img ++ nopPad16) baseAddr (s 0) (coreEnv 0) pc0
          hCleanCore0 hIcNoErr0
      have hMemCore0 : memAgrees32
          (applyPendingDbusWrites (cpuDbusAxi (s 0).1) (coreEnv 0).extMem) ks0.data.dmem := by
        rw [hCoupled.initEq]; exact hMem0
      have hRel0 : Bao1xKrakenRel (s 0) (coreEnv 0) g0 ks0 :=
        { regsEq := hFull0.pipe.archReg0Eq.symm ▸ hRegs0
          memEq  := hFull0.pipe.archMem0Eq.symm ▸ hMemCore0
          pcEq   := hAbs0.symm ▸ hPc0
          x0Zero := regsAgree32_x0_core (hFull0.pipe.archReg0Eq.symm ▸ hRegs0) }
      exact ⟨g0, ks0, hClean0.vexClean.debugIdle, hClean0.debugResetSyncIdle, hFull0,
        fetchPcLockstepInv_of_cleanEntry hCleanCore0 hInc0,
        specDecodeBoundInv_of_cleanEntry hMem0G,
        fun _ => pol.init_extra (s 0) (coreEnv 0) g0 hCleanCore0 hInc0
          hFull0 hWb0 hMem0G hEx0 hAbs0 hRel0,
        hRel0, hDom0, hev⟩
    | succ k ih =>
      intro hle
      have hlt : k < t := Nat.lt_of_succ_le hle
      obtain ⟨g, ks, hIdleK, hSyncK, hFull, hLock, hSpec, hExtF, hRel, hDom, hevK⟩ :=
        ih (Nat.le_of_lt hlt)
      have hExt := hExtF hlt
      have hEx := quartzChipClosedRun_extract_vexStep q0 inputs ramTrace envTrace t hRun hPins k hlt
      have hTickK : qget((vexIn k) .ticks.tickAclkPos) = 1#1 := hEx.2.2.2.2.1
      obtain ⟨hRstK, hSyncK'⟩ := hEx.2.2.2.2.2.2.2.2 hSyncK hIdleK
      have hDec := vexCoreBusStep_to_coreBusStep_noEbOn (vs k) (vs (k + 1)) (coreEnv k)
        (coreEnv (k + 1)) (vexIn k) hIdleK hTickK (hFccAll k hlt)
        hFull.pipe.bareMMode.coreInv.2.2.2.2.2.2.2.2.2 (hVexStep k hlt)
      have hGuard := pol.guard_of_inv (s k) (coreEnv k) g ks hFull hLock hSpec hExt hRel hDom hevK
        (hBefore k hlt)
      obtain ⟨g', hFull', hCm, hSt⟩ := fullCoreInv_preserve (img ++ nopPad16) baseAddr
        (s k) (s (k + 1)) (coreEnv k) (coreEnv (k + 1)) (cpuInps k) g hFull hDec.2.2
        hRstK hDec.2.1 hGuard.decInImg hGuard.decAccessOk hGuard.decUnusedReg
        hGuard.fullWord hGuard.btfnAligned
      have hLS := fetchLockstep_and_specBound_preserve hFull hFull' hLock hDec.2.2
        hRstK hDec.2.1 hGuard.decInImg hGuard.btfnAligned
      have hExt' : k + 1 < t → pol.ExtraInv (s (k + 1)) (coreEnv (k + 1)) g' := fun hlt' =>
        pol.preserve_extra (s k) (s (k + 1)) (coreEnv k) (coreEnv (k + 1)) (cpuInps k) g g' ks
          hFull hFull' hLock hLS.1 hSpec hLS.2.1 hExt hRel hDom hevK hDec.2.2
          hRstK hDec.2.1 hGuard (hBefore k hlt) (hBefore (k + 1) hlt') hCm hSt
      have hDecNoExc : (Fetch.FetchStateRec.ofQ (cpuFetch (s k).1)).s2Valid = 1#1 →
          qget((icDecode (cpuICache (s k).1)) .hitValid) = 1#1 →
          IsBareMModeRv32imInst qget((icDecode (cpuICache (s k).1)) .fetchData) :=
        fun h1 h2 => (hGuard.decInImg h1 h2).2.2
      rcases bv1_cases qget((coreWbCommit (s k).1) .fire) with hFire0 | hFire1
      · exact ⟨g', ks, hDec.1, hSyncK', hFull', hLS.1, hLS.2.1, hExt',
          coreBusStep_stutter_preserves_kraken_rel img baseAddr (s k) (s (k + 1))
            (coreEnv k) (coreEnv (k + 1)) (cpuInps k) g g' ks (pipeGhostInv_append_left hFull.pipe)
            (pipeGhostInv_append_left hFull'.pipe) hDec.2.2 hRstK
            hDec.2.1 hFire0 hDecNoExc hFull'.pipe.bareMMode.hadExcZero
            hFull'.pipe.bareMMode.excValidsZero hRel,
          hDom, hevK⟩
      · have hKsNe : ks.pc ≠ ra64 := hRel.pcEq ▸ int64_zeroExtend_ne_of_ne32 (hBefore k hlt)
        have hRangeK : AddrInRange baseAddr img.size (absPc (s k).1) :=
          addrInRange_of_pcInImage_core (hRel.pcEq ▸ pcInImage_of_eventually_ne_core hevK hKsNe)
        obtain ⟨mid_p, hKrStep, hCont⟩ := step_of_eventually_ne_core hevK hKsNe
        obtain ⟨ks', ⟨hMid', hDom'⟩, hRel'⟩ := coreBusStep_commit_refines_kraken_byteStep1
          img baseAddr (s k) (s (k + 1)) (coreEnv k) (coreEnv (k + 1)) (cpuInps k) g g' ks
          (fun st => mid_p st ∧ KrakenDmemInM2 st) hM2 (pipeGhostInv_append_left hFull.pipe)
          (pipeGhostInv_append_left hFull'.pipe) hDec.2.2 hRstK
          hDec.2.1 hFire1 hDecNoExc hFull'.pipe.bareMMode.hadExcZero
          hFull'.pipe.bareMMode.excValidsZero hRangeK hRel
          (byteStep1_preserves_dmemInM2 hDom hKrStep)
        exact ⟨g', ks', hDec.1, hSyncK', hFull', hLS.1, hLS.2.1, hExt',
          hRel', hDom', hCont ks' hMid'⟩
  obtain ⟨gT, ks_f, hIdleT, hSyncT, hFullT, _, _, _, hRelT, _, hevT⟩ := hReach t (Nat.le_refl t)
  have hatS : absPc (s t).1 = ra := hat
  have hPcF : ks_f.pc = ra64 := by rw [hRelT.pcEq, hatS]
  have hOut : ¬pcInImage baseAddr img.size ra64 := not_pcInImage_of_raOutside32_core hRaOut
  have hPf : P ks_f := byte_eventually_sound_at_ra hOut hevT (.refl (cfg := .rv32im) ks_f) hPcF
  have hMemChipF : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(_stT.vexCore.cpuAclk)) (envTrace t).extMem)
      ks_f.data.dmem := by
    rw [← hCoupled.finalMemEq]; exact hFullT.pipe.archMem0Eq ▸ hRelT.memEq
  exact ⟨hIdleT, hSyncT, hFullT.pipe.archReg0Eq ▸ hRelT.x0Zero, ks_f, hPf,
    hFullT.pipe.archReg0Eq ▸ hRelT.regsEq, hMemChipF, hPcF⟩

/-- **Generic Joint-Induction Silicon Netlist Refinement (`bao1xSilicon_joint_sound`):**
Zero `CoreStepGuard`, zero `PipeGhost`, and ZERO `hNoEbreakAll` hypotheses! -/
theorem bao1xSilicon_joint_sound
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    (img : ByteArray) (baseAddr pc0 ra : BitVec 32)
    (P : MachineState 32 → Prop)
    (ks0 : MachineState 32)
    (pol : Bao1xProgGuardPolicy img baseAddr pc0 ra ks0 P)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18)
    (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat)
    (hClean0 : Bao1xCleanChipEntry (img ++ nopPad16) baseAddr
      (unpackSiliconState hBij invBit a0, ramTrace 0) (envTrace 0) pc0)
    (hInc0 : (Fetch.FetchStateRec.ofQ
      (cpuFetch qget((unpackSiliconState hBij invBit a0) .vexCore.cpuAclk))).inc = 0#1)
    (hIcNoErr0 : ICacheNoTagError
      (qget((unpackSiliconState hBij invBit a0) .vexCore.cpuAclk), (ramTrace 0).cache))
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hPins : Bao1xCleanPinSchedule inputs t)
    (hSiRun : SiliconChipClosedRun siliconStep a0 inputs ramTrace envTrace t)
    (hCoupled : ChipM2FabricCoupled
      (unpackSiliconState hBij invBit a0) inputs ramTrace envTrace coreEnv t)
    (hFccAll : ∀ k < t,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      let _st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k)
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hRegs0 : regsAgree32 (siliconAbsReg hBij invBit a0) ks0.data.regs)
    (hMem0 : memAgrees32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0) (envTrace 0).extMem)
      ks0.data.dmem)
    (hPc0 : ks0.pc = Int64.ofBitVec (pc0.zeroExtend 64))
    (hDom0 : KrakenDmemInM2 ks0)
    (hev : Eventually (byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks0)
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
    ∃ ks_f, P ks_f ∧
      regsAgree32 (siliconAbsReg hBij invBit aT) ks_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (siliconDbusAxiState hBij invBit aT) (envTrace t).extMem)
        ks_f.data.dmem ∧
      ks_f.pc = Int64.ofBitVec (ra.zeroExtend 64) := by
  extract_lets effIn aT _qT
  let q0 := unpackSiliconState hBij invBit a0
  obtain ⟨hIff, hSt, _, _⟩ := siliconChipClosedRun_iff_quartz hStep
    (statesRelated_unpackSiliconState hBij invBit a0) inputs ramTrace envTrace t
    (fun j hj => (hPins j hj).1)
  have hQEq : ∀ j ≤ t,
      qBaochip1xSiliconWrap.stateAt q0 effIn j =
      unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn j) :=
    fun j hj => (unpack_unapplyRMap_of_statesRelated hBij invBit (hSt j hj)).symm
  have hRunQ : QuartzChipClosedRun q0 inputs ramTrace envTrace t := hIff.mp hSiRun
  have hFccQ : ∀ k < t,
      let _st := qBaochip1xSiliconWrap.stateAt q0 effIn k
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0) := by
    intro k hk; dsimp only; rw [hQEq k (Nat.le_of_lt hk)]; exact hFccAll k hk
  have hBeforeQ : ∀ k < t,
      absPc qget((qBaochip1xSiliconWrap.stateAt q0 effIn k) .vexCore.cpuAclk) ≠ ra := by
    intro k hk; rw [hQEq k (Nat.le_of_lt hk)]; exact hBefore k hk
  have hatQ : absPc qget((qBaochip1xSiliconWrap.stateAt q0 effIn t) .vexCore.cpuAclk) = ra := by
    rw [hQEq t (Nat.le_refl t)]; exact hat
  have hRes := bao1xQuartz_joint_sound img baseAddr pc0 ra P ks0 pol q0 inputs ramTrace envTrace
    coreEnv t hClean0 hInc0 hIcNoErr0 hM2 hRaOut hPins hRunQ hCoupled hFccQ
    hRegs0 hMem0 hPc0 hDom0 hev hBeforeQ hatQ
  dsimp only at hRes
  rw [hQEq t (Nat.le_refl t)] at hRes
  exact hRes

/-! ## 4. Strict Axiom Hygiene Audit (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xVexCore_joint_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xVexCore_joint_sound

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xQuartz_joint_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xQuartz_joint_sound

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.bao1xSilicon_joint_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xSilicon_joint_sound

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

end
