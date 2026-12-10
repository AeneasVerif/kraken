/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceEq
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceNeq
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import Lean

/-!
# Shared-Prefix Kernel-Checked Cycles `0..62` for `ctMemEqual32(1)`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemPre0`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

local elab "kernel_rfl" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (α, lhs, _) := ty.consumeMData.eq? | throwError "kernel_rfl: expected Eq, got {ty}"
  let u ← Lean.Meta.getLevel α
  g.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [u]) α lhs)

public section

private theorem feed_trace_irrel (b1 b2 : CacheRams16) (dm1 dm2 : BitVec 10 → BitVec 32)
    (c1 c2 e1 e2 : PhysMem) (icB : BitVec 64) (icT dcT : BitVec 22) (dcD : BitVec 32)
    (bv : BitVec 1) :
    feedRamsToCpuAclk (mkTraceRams b1 dm1 icB icT dcT dcD)
      (feedCoreBusEnv (mkTraceBusEnv c1 e1 bv) addMulBaseCpuIn) =
    feedRamsToCpuAclk (mkTraceRams b2 dm2 icB icT dcT dcD)
      (feedCoreBusEnv (mkTraceBusEnv c2 e2 bv) addMulBaseCpuIn) := by kernel_rfl

private theorem ctPre_mk_both
    (t : Nat) (st0 st1 : BitVec 4213) (out0 : BitVec 1118) (tap : BitVec 79) (ds df : BitVec 1)
    (dmEq dmNeq : BitVec 10 → BitVec 32) (extEq extNeq : PhysMem)
    (icB : BitVec 64) (icT dcT : BitVec 22) (dcD : BitVec 32) (bv : BitVec 1)
    (hStEq0 : ctMemCpuTraceEq t = CpuAclkState.unpack st0)
    (hStNeq0 : ctMemCpuTraceNeq t = CpuAclkState.unpack st0)
    (hStEq1 : ctMemCpuTraceEq (t + 1) = CpuAclkState.unpack st1)
    (hStNeq1 : ctMemCpuTraceNeq (t + 1) = CpuAclkState.unpack st1)
    (hOutEq : ctMemOutTraceEq t = VexCoreOut.unpack out0)
    (hOutNeq : ctMemOutTraceNeq t = VexCoreOut.unpack out0)
    (hRamEq0 : ctMemRamTraceEq t = mkTraceRams ctMemRamsEq0 dmEq icB icT dcT dcD)
    (hRamNeq0 : ctMemRamTraceNeq t = mkTraceRams ctMemRamsNeq0 dmNeq icB icT dcT dcD)
    (hEnvEq0 : ctMemEnvTraceEq t = mkTraceBusEnv ctMemCodeMem extEq bv)
    (hEnvNeq0 : ctMemEnvTraceNeq t = mkTraceBusEnv ctMemCodeMem extNeq bv)
    (hStep : combEval stepCpuAclk
      (ctMemCpuTraceEq t,
        feedRamsToCpuAclk (ctMemRamTraceEq t)
          (feedCoreBusEnv (ctMemEnvTraceEq t) addMulBaseCpuIn)) =
      (ctMemCpuTraceEq (t + 1), ctMemOutTraceEq t,
        Debug.DebugCoreTapIn.unpack tap, ds, df, ()))
    (hEb : qget((Debug.DebugCoreTapIn.unpack tap) .pipe.execEbreak) = 0#1)
    (hPc : absPc (ctMemCpuTraceEq t) ≠ addMulRa)
    (hRamStepEq : CacheRams16Step (projCmdsFromCoreOut (ctMemOutTraceEq t))
      (ctMemRamTraceEq t) (ctMemRamTraceEq (t + 1)))
    (hBusStepEq : Bao1xBusEnvStep (busCmdOfCoreOut (ctMemOutTraceEq t))
      (ctMemEnvTraceEq t) (ctMemEnvTraceEq (t + 1)))
    (hRamStepNeq : CacheRams16Step (projCmdsFromCoreOut (ctMemOutTraceNeq t))
      (ctMemRamTraceNeq t) (ctMemRamTraceNeq (t + 1)))
    (hBusStepNeq : Bao1xBusEnvStep (busCmdOfCoreOut (ctMemOutTraceNeq t))
      (ctMemEnvTraceNeq t) (ctMemEnvTraceNeq (t + 1))) :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa t tap ds df ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa t tap ds df := by
  have hSt0 : ctMemCpuTraceNeq t = ctMemCpuTraceEq t := hStNeq0.trans hStEq0.symm
  have hSt1 : ctMemCpuTraceNeq (t + 1) = ctMemCpuTraceEq (t + 1) := hStNeq1.trans hStEq1.symm
  have hOut : ctMemOutTraceNeq t = ctMemOutTraceEq t := hOutNeq.trans hOutEq.symm
  have hIn :
      feedRamsToCpuAclk (ctMemRamTraceNeq t)
        (feedCoreBusEnv (ctMemEnvTraceNeq t) addMulBaseCpuIn) =
      feedRamsToCpuAclk (ctMemRamTraceEq t)
        (feedCoreBusEnv (ctMemEnvTraceEq t) addMulBaseCpuIn) := by
    rw [hRamEq0, hRamNeq0, hEnvEq0, hEnvNeq0]
    exact feed_trace_irrel ctMemRamsNeq0 ctMemRamsEq0 dmNeq dmEq
      ctMemCodeMem ctMemCodeMem extNeq extEq icB icT dcT dcD bv
  refine ⟨⟨hStep, hEb, hRamStepEq, hBusStepEq, hPc⟩,
    ⟨by rw [hSt0, hSt1, hIn, hOut]; exact hStep, hEb, hRamStepNeq, hBusStepNeq, hSt0 ▸ hPc⟩⟩

theorem ctMemCpuTraceEq_0_eq : ctMemCpuTraceEq 0 = qget(ctMemCore0.cpuAclk) := by
  kernel_rfl

theorem ctMemCpuTraceNeq_0_eq : ctMemCpuTraceNeq 0 = qget(ctMemCore0.cpuAclk) :=
  (by kernel_rfl : ctMemCpuTraceNeq 0 = CpuAclkState.unpack ctMemPreCpuSt_0).trans
    ((by kernel_rfl : ctMemCpuTraceEq 0 = CpuAclkState.unpack ctMemPreCpuSt_0).symm.trans
      ctMemCpuTraceEq_0_eq)

private theorem ctMemPre_cycle_0 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 0 ctMemPreTap_0 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 0 ctMemPreTap_0 0#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_0) = true := by kernel_rfl
  refine ctPre_mk_both 0 ctMemPreCpuSt_0 ctMemPreCpuSt_1 ctMemPreOut_0
    ctMemPreTap_0 0#1 0#1 ctMemDcMemEq_0 ctMemDcMemNeq_0
    ctMemExtMemEq_0 ctMemExtMemNeq_0
    0x0000000000000000#64 0x000000#22 0x000000#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_0
      0x0000000000000000#64 0x000000#22 0x000000#22 0x00000000#32
      0x04112823fa010113#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_0) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_0 0#1
      (VexCoreOut.unpack ctMemPreOut_0) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_0
      0x0000000000000000#64 0x000000#22 0x000000#22 0x00000000#32
      0x04112823fa010113#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_0) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_0 0#1
      (VexCoreOut.unpack ctMemPreOut_0) hBus

private theorem ctMemPre_cycle_1 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 1 ctMemPreTap_1 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 1 ctMemPreTap_1 0#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_1) = true := by kernel_rfl
  refine ctPre_mk_both 1 ctMemPreCpuSt_1 ctMemPreCpuSt_2 ctMemPreOut_1
    ctMemPreTap_1 0#1 0#1 ctMemDcMemEq_0 ctMemDcMemNeq_0
    ctMemExtMemEq_0 ctMemExtMemNeq_0
    0x04112823fa010113#64 0x180001#22 0x000000#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_0
      0x04112823fa010113#64 0x180001#22 0x000000#22 0x00000000#32
      0x04112823fa010113#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_1) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_0 0#1
      (VexCoreOut.unpack ctMemPreOut_1) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_0
      0x04112823fa010113#64 0x180001#22 0x000000#22 0x00000000#32
      0x04112823fa010113#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_1) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_0 0#1
      (VexCoreOut.unpack ctMemPreOut_1) hBus

private theorem ctMemPre_cycle_2 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 2 ctMemPreTap_2 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 2 ctMemPreTap_2 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_2) = true := by kernel_rfl
  refine ctPre_mk_both 2 ctMemPreCpuSt_2 ctMemPreCpuSt_3 ctMemPreOut_2
    ctMemPreTap_2 0#1 1#1 ctMemDcMemEq_0 ctMemDcMemNeq_0
    ctMemExtMemEq_0 ctMemExtMemNeq_0
    0x04112823fa010113#64 0x180001#22 0x000000#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_0
      0x04112823fa010113#64 0x180001#22 0x000000#22 0x00000000#32
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_2) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_0 0#1
      (VexCoreOut.unpack ctMemPreOut_2) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_0
      0x04112823fa010113#64 0x180001#22 0x000000#22 0x00000000#32
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_2) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_0 0#1
      (VexCoreOut.unpack ctMemPreOut_2) hBus

private theorem ctMemPre_cycle_3 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 3 ctMemPreTap_3 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 3 ctMemPreTap_3 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_3) = true := by kernel_rfl
  refine ctPre_mk_both 3 ctMemPreCpuSt_3 ctMemPreCpuSt_4 ctMemPreOut_3
    ctMemPreTap_3 0#1 1#1 ctMemDcMemEq_0 ctMemDcMemNeq_0
    ctMemExtMemEq_0 ctMemExtMemNeq_0
    0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_0
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_3) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_0 0#1
      (VexCoreOut.unpack ctMemPreOut_3) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_0
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_3) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_0 0#1
      (VexCoreOut.unpack ctMemPreOut_3) hBus

private theorem ctMemPre_cycle_4 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 4 ctMemPreTap_4 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 4 ctMemPreTap_4 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_4) = true := by kernel_rfl
  refine ctPre_mk_both 4 ctMemPreCpuSt_4 ctMemPreCpuSt_5 ctMemPreOut_4
    ctMemPreTap_4 0#1 1#1 ctMemDcMemEq_0 ctMemDcMemNeq_0
    ctMemExtMemEq_0 ctMemExtMemNeq_0
    0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_0
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_4) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_0 0#1
      (VexCoreOut.unpack ctMemPreOut_4) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_0
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_4) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_0 0#1
      (VexCoreOut.unpack ctMemPreOut_4) hBus

private theorem ctMemPre_cycle_5 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 5 ctMemPreTap_5 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 5 ctMemPreTap_5 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_5) = true := by kernel_rfl
  refine ctPre_mk_both 5 ctMemPreCpuSt_5 ctMemPreCpuSt_6 ctMemPreOut_5
    ctMemPreTap_5 0#1 1#1 ctMemDcMemEq_0 ctMemDcMemNeq_0
    ctMemExtMemEq_0 ctMemExtMemNeq_0
    0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_0
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_5) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_0 0#1
      (VexCoreOut.unpack ctMemPreOut_5) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_0
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_5) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_0 0#1
      (VexCoreOut.unpack ctMemPreOut_5) hBus

private theorem ctMemPre_cycle_6 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 6 ctMemPreTap_6 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 6 ctMemPreTap_6 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_6) = true := by kernel_rfl
  refine ctPre_mk_both 6 ctMemPreCpuSt_6 ctMemPreCpuSt_7 ctMemPreOut_6
    ctMemPreTap_6 0#1 1#1 ctMemDcMemEq_0 ctMemDcMemNeq_0
    ctMemExtMemEq_0 ctMemExtMemNeq_0
    0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_0
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32 0x3fc#10 0x60001000#32
      0x0041228300512623#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_6) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_0 0#1
      (VexCoreOut.unpack ctMemPreOut_6) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_0
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32 0x3fc#10 0x60001000#32
      0x0041228300512623#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_6) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_0 0#1
      (VexCoreOut.unpack ctMemPreOut_6) hBus

private theorem ctMemPre_cycle_7 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 7 ctMemPreTap_7 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 7 ctMemPreTap_7 0#1 1#1 := by
  have hBus : checkBusWr 0x60001ff0#32 0x60001000#32
      (VexCoreOut.unpack ctMemPreOut_7) = true := by kernel_rfl
  refine ctPre_mk_both 7 ctMemPreCpuSt_7 ctMemPreCpuSt_8 ctMemPreOut_7
    ctMemPreTap_7 0#1 1#1 ctMemDcMemEq_1 ctMemDcMemNeq_1
    ctMemExtMemEq_0 ctMemExtMemNeq_0
    0x0041228300512623#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_1
      0x0041228300512623#64 0x180001#22 0x180005#22 0x00000000#32 0x3e8#10 0x60003000#32
      0x0041228300512623#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_7) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_0 0#1 0x60001ff0#32 0x60001000#32
      (VexCoreOut.unpack ctMemPreOut_7) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_1
      0x0041228300512623#64 0x180001#22 0x180005#22 0x00000000#32 0x3e8#10 0x60003000#32
      0x0041228300512623#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_7) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_0 0#1 0x60001ff0#32 0x60001000#32
      (VexCoreOut.unpack ctMemPreOut_7) hBus

private theorem ctMemPre_cycle_8 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 8 ctMemPreTap_8 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 8 ctMemPreTap_8 1#1 0#1 := by
  have hBus : checkBusWr 0x60001fa0#32 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_8) = true := by kernel_rfl
  refine ctPre_mk_both 8 ctMemPreCpuSt_8 ctMemPreCpuSt_9 ctMemPreOut_8
    ctMemPreTap_8 1#1 0#1 ctMemDcMemEq_2 ctMemDcMemNeq_2
    ctMemExtMemEq_1 ctMemExtMemNeq_1
    0x0041228300512623#64 0x180001#22 0x180005#22 0x00000000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_2
      0x0041228300512623#64 0x180001#22 0x180005#22 0x00000000#32 0x3e9#10 0x60003020#32
      0x0041228300512623#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_8) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_1 1#1 0x60001fa0#32 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_8) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_2
      0x0041228300512623#64 0x180001#22 0x180005#22 0x00000000#32 0x3e9#10 0x60003020#32
      0x0041228300512623#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_8) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_1 1#1 0x60001fa0#32 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_8) hBus

private theorem ctMemPre_cycle_9 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 9 ctMemPreTap_9 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 9 ctMemPreTap_9 1#1 0#1 := by
  have hBus : checkBusWr 0x60001fa4#32 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_9) = true := by kernel_rfl
  refine ctPre_mk_both 9 ctMemPreCpuSt_9 ctMemPreCpuSt_10 ctMemPreOut_9
    ctMemPreTap_9 1#1 0#1 ctMemDcMemEq_3 ctMemDcMemNeq_3
    ctMemExtMemEq_2 ctMemExtMemNeq_2
    0x0041228300512623#64 0x180001#22 0x180005#22 0x60003000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_3
      0x0041228300512623#64 0x180001#22 0x180005#22 0x60003000#32 0x3ea#10 0x00000001#32
      0x0041228300512623#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_9) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_2 1#1 0x60001fa4#32 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_9) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_3
      0x0041228300512623#64 0x180001#22 0x180005#22 0x60003000#32 0x3ea#10 0x00000001#32
      0x0041228300512623#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_9) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_2 1#1 0x60001fa4#32 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_9) hBus

private theorem ctMemPre_cycle_10 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 10 ctMemPreTap_10 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 10 ctMemPreTap_10 0#1 1#1 := by
  have hBus : checkBusWr 0x60001fa8#32 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_10) = true := by kernel_rfl
  refine ctPre_mk_both 10 ctMemPreCpuSt_10 ctMemPreCpuSt_11 ctMemPreOut_10
    ctMemPreTap_10 0#1 1#1 ctMemDcMemEq_4 ctMemDcMemNeq_4
    ctMemExtMemEq_3 ctMemExtMemNeq_3
    0x0041228300512623#64 0x180001#22 0x180005#22 0x60003000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_4
      0x0041228300512623#64 0x180001#22 0x180005#22 0x60003000#32
      0x0000029300512823#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_10) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_3 1#1 0x60001fa8#32 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_10) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_4
      0x0041228300512623#64 0x180001#22 0x180005#22 0x60003000#32
      0x0000029300512823#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_10) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_3 1#1 0x60001fa8#32 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_10) hBus

private theorem ctMemPre_cycle_11 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 11 ctMemPreTap_11 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 11 ctMemPreTap_11 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_11) = true := by kernel_rfl
  refine ctPre_mk_both 11 ctMemPreCpuSt_11 ctMemPreCpuSt_12 ctMemPreOut_11
    ctMemPreTap_11 0#1 1#1 ctMemDcMemEq_4 ctMemDcMemNeq_4
    ctMemExtMemEq_4 ctMemExtMemNeq_4
    0x0000029300512823#64 0x180001#22 0x180005#22 0x60003000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_4
      0x0000029300512823#64 0x180001#22 0x180005#22 0x60003000#32
      0x0000029300512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_11) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_4 1#1
      (VexCoreOut.unpack ctMemPreOut_11) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_4
      0x0000029300512823#64 0x180001#22 0x180005#22 0x60003000#32
      0x0000029300512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_11) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_4 1#1
      (VexCoreOut.unpack ctMemPreOut_11) hBus

private theorem ctMemPre_cycle_12 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 12 ctMemPreTap_12 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 12 ctMemPreTap_12 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_12) = true := by kernel_rfl
  refine ctPre_mk_both 12 ctMemPreCpuSt_12 ctMemPreCpuSt_13 ctMemPreOut_12
    ctMemPreTap_12 1#1 0#1 ctMemDcMemEq_4 ctMemDcMemNeq_4
    ctMemExtMemEq_4 ctMemExtMemNeq_4
    0x0000029300512823#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_4
      0x0000029300512823#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000029300512823#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_12) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_4 0#1
      (VexCoreOut.unpack ctMemPreOut_12) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_4
      0x0000029300512823#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000029300512823#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_12) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_4 0#1
      (VexCoreOut.unpack ctMemPreOut_12) hBus

private theorem ctMemPre_cycle_13 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 13 ctMemPreTap_13 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 13 ctMemPreTap_13 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_13) = true := by kernel_rfl
  refine ctPre_mk_both 13 ctMemPreCpuSt_13 ctMemPreCpuSt_14 ctMemPreOut_13
    ctMemPreTap_13 1#1 0#1 ctMemDcMemEq_4 ctMemDcMemNeq_4
    ctMemExtMemEq_4 ctMemExtMemNeq_4
    0x0000029300512823#64 0x180001#22 0x180005#22 0x60003020#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_4
      0x0000029300512823#64 0x180001#22 0x180005#22 0x60003020#32 0x3eb#10 0x60003000#32
      0x0000029300512823#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_13) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_4 0#1
      (VexCoreOut.unpack ctMemPreOut_13) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_4
      0x0000029300512823#64 0x180001#22 0x180005#22 0x60003020#32 0x3eb#10 0x60003000#32
      0x0000029300512823#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_13) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_4 0#1
      (VexCoreOut.unpack ctMemPreOut_13) hBus

private theorem ctMemPre_cycle_14 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 14 ctMemPreTap_14 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 14 ctMemPreTap_14 0#1 1#1 := by
  have hBus : checkBusWr 0x60001fac#32 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_14) = true := by kernel_rfl
  refine ctPre_mk_both 14 ctMemPreCpuSt_14 ctMemPreCpuSt_15 ctMemPreOut_14
    ctMemPreTap_14 0#1 1#1 ctMemDcMemEq_5 ctMemDcMemNeq_5
    ctMemExtMemEq_4 ctMemExtMemNeq_4
    0x0000029300512823#64 0x180001#22 0x180005#22 0x60003020#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_5
      0x0000029300512823#64 0x180001#22 0x180005#22 0x60003020#32
      0x0000029304512423#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_14) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_4 0#1 0x60001fac#32 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_14) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_5
      0x0000029300512823#64 0x180001#22 0x180005#22 0x60003020#32
      0x0000029304512423#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_14) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_4 0#1 0x60001fac#32 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_14) hBus

private theorem ctMemPre_cycle_15 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 15 ctMemPreTap_15 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 15 ctMemPreTap_15 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_15) = true := by kernel_rfl
  refine ctPre_mk_both 15 ctMemPreCpuSt_15 ctMemPreCpuSt_16 ctMemPreOut_15
    ctMemPreTap_15 0#1 1#1 ctMemDcMemEq_5 ctMemDcMemNeq_5
    ctMemExtMemEq_5 ctMemExtMemNeq_5
    0x0000029304512423#64 0x180001#22 0x180005#22 0x60003020#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_5
      0x0000029304512423#64 0x180001#22 0x180005#22 0x60003020#32
      0x0000029304512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_15) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_5 1#1
      (VexCoreOut.unpack ctMemPreOut_15) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_5
      0x0000029304512423#64 0x180001#22 0x180005#22 0x60003020#32
      0x0000029304512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_15) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_5 1#1
      (VexCoreOut.unpack ctMemPreOut_15) hBus

private theorem ctMemPre_cycle_16 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 16 ctMemPreTap_16 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 16 ctMemPreTap_16 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_16) = true := by kernel_rfl
  refine ctPre_mk_both 16 ctMemPreCpuSt_16 ctMemPreCpuSt_17 ctMemPreOut_16
    ctMemPreTap_16 0#1 1#1 ctMemDcMemEq_5 ctMemDcMemNeq_5
    ctMemExtMemEq_5 ctMemExtMemNeq_5
    0x0000029304512423#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_5
      0x0000029304512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_16) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_5 0#1
      (VexCoreOut.unpack ctMemPreOut_16) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_5
      0x0000029304512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_16) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_5 0#1
      (VexCoreOut.unpack ctMemPreOut_16) hBus

private theorem ctMemPre_cycle_17 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 17 ctMemPreTap_17 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 17 ctMemPreTap_17 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_17) = true := by kernel_rfl
  refine ctPre_mk_both 17 ctMemPreCpuSt_17 ctMemPreCpuSt_18 ctMemPreOut_17
    ctMemPreTap_17 0#1 1#1 ctMemDcMemEq_5 ctMemDcMemNeq_5
    ctMemExtMemEq_5 ctMemExtMemNeq_5
    0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_5
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32 0x3ec#10 0x60003020#32
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_17) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_5 0#1
      (VexCoreOut.unpack ctMemPreOut_17) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_5
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32 0x3ec#10 0x60003020#32
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_17) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_5 0#1
      (VexCoreOut.unpack ctMemPreOut_17) hBus

private theorem ctMemPre_cycle_18 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 18 ctMemPreTap_18 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 18 ctMemPreTap_18 0#1 1#1 := by
  have hBus : checkBusWr 0x60001fb0#32 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_18) = true := by kernel_rfl
  refine ctPre_mk_both 18 ctMemPreCpuSt_18 ctMemPreCpuSt_19 ctMemPreOut_18
    ctMemPreTap_18 0#1 1#1 ctMemDcMemEq_6 ctMemDcMemNeq_6
    ctMemExtMemEq_5 ctMemExtMemNeq_5
    0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_6
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_18) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_5 0#1 0x60001fb0#32 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_18) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_6
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_18) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_5 0#1 0x60001fb0#32 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_18) hBus

private theorem ctMemPre_cycle_19 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 19 ctMemPreTap_19 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 19 ctMemPreTap_19 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_19) = true := by kernel_rfl
  refine ctPre_mk_both 19 ctMemPreCpuSt_19 ctMemPreCpuSt_20 ctMemPreOut_19
    ctMemPreTap_19 0#1 1#1 ctMemDcMemEq_6 ctMemDcMemNeq_6
    ctMemExtMemEq_6 ctMemExtMemNeq_6
    0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_6
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32 0x3fa#10 0x00000000#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_19) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_6 1#1
      (VexCoreOut.unpack ctMemPreOut_19) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_6
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32 0x3fa#10 0x00000000#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_19) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_6 1#1
      (VexCoreOut.unpack ctMemPreOut_19) hBus

private theorem ctMemPre_cycle_20 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 20 ctMemPreTap_20 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 20 ctMemPreTap_20 1#1 0#1 := by
  have hBus : checkBusWr 0x60001fe8#32 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_20) = true := by kernel_rfl
  refine ctPre_mk_both 20 ctMemPreCpuSt_20 ctMemPreCpuSt_21 ctMemPreOut_20
    ctMemPreTap_20 1#1 0#1 ctMemDcMemEq_7 ctMemDcMemNeq_7
    ctMemExtMemEq_6 ctMemExtMemNeq_6
    0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_7
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_20) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_6 0#1 0x60001fe8#32 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_20) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_7
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_20) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_6 0#1 0x60001fe8#32 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_20) hBus

private theorem ctMemPre_cycle_21 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 21 ctMemPreTap_21 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 21 ctMemPreTap_21 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_21) = true := by kernel_rfl
  refine ctPre_mk_both 21 ctMemPreCpuSt_21 ctMemPreCpuSt_22 ctMemPreOut_21
    ctMemPreTap_21 1#1 0#1 ctMemDcMemEq_7 ctMemDcMemNeq_7
    ctMemExtMemEq_7 ctMemExtMemNeq_7
    0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_7
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32 0x3fb#10 0x00000000#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_21) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_7 1#1
      (VexCoreOut.unpack ctMemPreOut_21) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_7
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32 0x3fb#10 0x00000000#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_21) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_7 1#1
      (VexCoreOut.unpack ctMemPreOut_21) hBus

private theorem ctMemPre_cycle_22 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 22 ctMemPreTap_22 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 22 ctMemPreTap_22 0#1 1#1 := by
  have hBus : checkBusWr 0x60001fec#32 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_22) = true := by kernel_rfl
  refine ctPre_mk_both 22 ctMemPreCpuSt_22 ctMemPreCpuSt_23 ctMemPreOut_22
    ctMemPreTap_22 0#1 1#1 ctMemDcMemEq_8 ctMemDcMemNeq_8
    ctMemExtMemEq_7 ctMemExtMemNeq_7
    0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_8
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_22) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_7 0#1 0x60001fec#32 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_22) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_8
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_22) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_7 0#1 0x60001fec#32 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_22) hBus

private theorem ctMemPre_cycle_23 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 23 ctMemPreTap_23 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 23 ctMemPreTap_23 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_23) = true := by kernel_rfl
  refine ctPre_mk_both 23 ctMemPreCpuSt_23 ctMemPreCpuSt_24 ctMemPreOut_23
    ctMemPreTap_23 0#1 1#1 ctMemDcMemEq_8 ctMemDcMemNeq_8
    ctMemExtMemEq_8 ctMemExtMemNeq_8
    0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_8
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_23) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_8 1#1
      (VexCoreOut.unpack ctMemPreOut_23) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_8
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_23) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_8 1#1
      (VexCoreOut.unpack ctMemPreOut_23) hBus

private theorem ctMemPre_cycle_24 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 24 ctMemPreTap_24 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 24 ctMemPreTap_24 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_24) = true := by kernel_rfl
  refine ctPre_mk_both 24 ctMemPreCpuSt_24 ctMemPreCpuSt_25 ctMemPreOut_24
    ctMemPreTap_24 1#1 0#1 ctMemDcMemEq_8 ctMemDcMemNeq_8
    ctMemExtMemEq_8 ctMemExtMemNeq_8
    0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_8
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_24) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_8 0#1
      (VexCoreOut.unpack ctMemPreOut_24) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_8
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_24) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_8 0#1
      (VexCoreOut.unpack ctMemPreOut_24) hBus

private theorem ctMemPre_cycle_25 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 25 ctMemPreTap_25 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 25 ctMemPreTap_25 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_25) = true := by kernel_rfl
  refine ctPre_mk_both 25 ctMemPreCpuSt_25 ctMemPreCpuSt_26 ctMemPreOut_25
    ctMemPreTap_25 1#1 0#1 ctMemDcMemEq_8 ctMemDcMemNeq_8
    ctMemExtMemEq_8 ctMemExtMemNeq_8
    0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_8
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32 0x3ed#10 0x00000000#32
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_25) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_8 0#1
      (VexCoreOut.unpack ctMemPreOut_25) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_8
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32 0x3ed#10 0x00000000#32
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_25) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_8 0#1
      (VexCoreOut.unpack ctMemPreOut_25) hBus

private theorem ctMemPre_cycle_26 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 26 ctMemPreTap_26 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 26 ctMemPreTap_26 0#1 1#1 := by
  have hBus : checkBusWr 0x60001fb4#32 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_26) = true := by kernel_rfl
  refine ctPre_mk_both 26 ctMemPreCpuSt_26 ctMemPreCpuSt_27 ctMemPreOut_26
    ctMemPreTap_26 0#1 1#1 ctMemDcMemEq_9 ctMemDcMemNeq_9
    ctMemExtMemEq_8 ctMemExtMemNeq_8
    0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_9
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_26) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_8 0#1 0x60001fb4#32 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_26) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_9
      0x0040006f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_26) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_8 0#1 0x60001fb4#32 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_26) hBus

private theorem ctMemPre_cycle_27 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 27 ctMemPreTap_27 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 27 ctMemPreTap_27 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_27) = true := by kernel_rfl
  refine ctPre_mk_both 27 ctMemPreCpuSt_27 ctMemPreCpuSt_28 ctMemPreOut_27
    ctMemPreTap_27 0#1 1#1 ctMemDcMemEq_9 ctMemDcMemNeq_9
    ctMemExtMemEq_9 ctMemExtMemNeq_9
    0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_9
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_27) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_9 1#1
      (VexCoreOut.unpack ctMemPreOut_27) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_9
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_27) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_9 1#1
      (VexCoreOut.unpack ctMemPreOut_27) hBus

private theorem ctMemPre_cycle_28 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 28 ctMemPreTap_28 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 28 ctMemPreTap_28 0#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_28) = true := by kernel_rfl
  refine ctPre_mk_both 28 ctMemPreCpuSt_28 ctMemPreCpuSt_29 ctMemPreOut_28
    ctMemPreTap_28 0#1 0#1 ctMemDcMemEq_9 ctMemDcMemNeq_9
    ctMemExtMemEq_9 ctMemExtMemNeq_9
    0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_9
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_28) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_9 0#1
      (VexCoreOut.unpack ctMemPreOut_28) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_9
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_28) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_9 0#1
      (VexCoreOut.unpack ctMemPreOut_28) hBus

private theorem ctMemPre_cycle_29 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 29 ctMemPreTap_29 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 29 ctMemPreTap_29 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_29) = true := by kernel_rfl
  refine ctPre_mk_both 29 ctMemPreCpuSt_29 ctMemPreCpuSt_30 ctMemPreOut_29
    ctMemPreTap_29 0#1 1#1 ctMemDcMemEq_9 ctMemDcMemNeq_9
    ctMemExtMemEq_9 ctMemExtMemNeq_9
    0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_9
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32 0x3ee#10 0x00000000#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_29) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_9 0#1
      (VexCoreOut.unpack ctMemPreOut_29) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_9
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32 0x3ee#10 0x00000000#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_29) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_9 0#1
      (VexCoreOut.unpack ctMemPreOut_29) hBus

private theorem ctMemPre_cycle_30 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 30 ctMemPreTap_30 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 30 ctMemPreTap_30 0#1 1#1 := by
  have hBus : checkBusWr 0x60001fb8#32 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_30) = true := by kernel_rfl
  refine ctPre_mk_both 30 ctMemPreCpuSt_30 ctMemPreCpuSt_31 ctMemPreOut_30
    ctMemPreTap_30 0#1 1#1 ctMemDcMemEq_10 ctMemDcMemNeq_10
    ctMemExtMemEq_9 ctMemExtMemNeq_9
    0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_10
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000000#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_30) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_9 0#1 0x60001fb8#32 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_30) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_10
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000000#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_30) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_9 0#1 0x60001fb8#32 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_30) hBus

private theorem ctMemPre_cycle_31 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 31 ctMemPreTap_31 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 31 ctMemPreTap_31 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_31) = true := by kernel_rfl
  refine ctPre_mk_both 31 ctMemPreCpuSt_31 ctMemPreCpuSt_32 ctMemPreOut_31
    ctMemPreTap_31 1#1 0#1 ctMemDcMemEq_10 ctMemDcMemNeq_10
    ctMemExtMemEq_10 ctMemExtMemNeq_10
    0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_10
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000000#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_31) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_10 1#1
      (VexCoreOut.unpack ctMemPreOut_31) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_10
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000000#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_31) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_10 1#1
      (VexCoreOut.unpack ctMemPreOut_31) hBus

private theorem ctMemPre_cycle_32 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 32 ctMemPreTap_32 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 32 ctMemPreTap_32 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_32) = true := by kernel_rfl
  refine ctPre_mk_both 32 ctMemPreCpuSt_32 ctMemPreCpuSt_33 ctMemPreOut_32
    ctMemPreTap_32 1#1 0#1 ctMemDcMemEq_10 ctMemDcMemNeq_10
    ctMemExtMemEq_10 ctMemExtMemNeq_10
    0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_10
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_32) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_10 0#1
      (VexCoreOut.unpack ctMemPreOut_32) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_10
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_32) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_10 0#1
      (VexCoreOut.unpack ctMemPreOut_32) hBus

private theorem ctMemPre_cycle_33 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 33 ctMemPreTap_33 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 33 ctMemPreTap_33 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_33) = true := by kernel_rfl
  refine ctPre_mk_both 33 ctMemPreCpuSt_33 ctMemPreCpuSt_34 ctMemPreOut_33
    ctMemPreTap_33 0#1 1#1 ctMemDcMemEq_10 ctMemDcMemNeq_10
    ctMemExtMemEq_10 ctMemExtMemNeq_10
    0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_10
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_33) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_10 0#1
      (VexCoreOut.unpack ctMemPreOut_33) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_10
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_33) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_10 0#1
      (VexCoreOut.unpack ctMemPreOut_33) hBus

private theorem ctMemPre_cycle_34 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 34 ctMemPreTap_34 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 34 ctMemPreTap_34 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_34) = true := by kernel_rfl
  refine ctPre_mk_both 34 ctMemPreCpuSt_34 ctMemPreCpuSt_35 ctMemPreOut_34
    ctMemPreTap_34 0#1 1#1 ctMemDcMemEq_10 ctMemDcMemNeq_10
    ctMemExtMemEq_10 ctMemExtMemNeq_10
    0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_10
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_34) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_10 0#1
      (VexCoreOut.unpack ctMemPreOut_34) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_10
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_34) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_10 0#1
      (VexCoreOut.unpack ctMemPreOut_34) hBus

private theorem ctMemPre_cycle_35 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 35 ctMemPreTap_35 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 35 ctMemPreTap_35 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_35) = true := by kernel_rfl
  refine ctPre_mk_both 35 ctMemPreCpuSt_35 ctMemPreCpuSt_36 ctMemPreOut_35
    ctMemPreTap_35 0#1 1#1 ctMemDcMemEq_10 ctMemDcMemNeq_10
    ctMemExtMemEq_10 ctMemExtMemNeq_10
    0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_10
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_35) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_10 0#1
      (VexCoreOut.unpack ctMemPreOut_35) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_10
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_35) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_10 0#1
      (VexCoreOut.unpack ctMemPreOut_35) hBus

private theorem ctMemPre_cycle_36 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 36 ctMemPreTap_36 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 36 ctMemPreTap_36 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_36) = true := by kernel_rfl
  refine ctPre_mk_both 36 ctMemPreCpuSt_36 ctMemPreCpuSt_37 ctMemPreOut_36
    ctMemPreTap_36 1#1 0#1 ctMemDcMemEq_10 ctMemDcMemNeq_10
    ctMemExtMemEq_10 ctMemExtMemNeq_10
    0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_10
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_36) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_10 0#1
      (VexCoreOut.unpack ctMemPreOut_36) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_10
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_36) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_10 0#1
      (VexCoreOut.unpack ctMemPreOut_36) hBus

private theorem ctMemPre_cycle_37 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 37 ctMemPreTap_37 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 37 ctMemPreTap_37 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_37) = true := by kernel_rfl
  refine ctPre_mk_both 37 ctMemPreCpuSt_37 ctMemPreCpuSt_38 ctMemPreOut_37
    ctMemPreTap_37 1#1 0#1 ctMemDcMemEq_10 ctMemDcMemNeq_10
    ctMemExtMemEq_10 ctMemExtMemNeq_10
    0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_10
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32 0x3ef#10 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_37) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_10 0#1
      (VexCoreOut.unpack ctMemPreOut_37) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_10
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32 0x3ef#10 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_37) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_10 0#1
      (VexCoreOut.unpack ctMemPreOut_37) hBus

private theorem ctMemPre_cycle_38 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 38 ctMemPreTap_38 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 38 ctMemPreTap_38 0#1 0#1 := by
  have hBus : checkBusWr 0x60001fbc#32 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_38) = true := by kernel_rfl
  refine ctPre_mk_both 38 ctMemPreCpuSt_38 ctMemPreCpuSt_39 ctMemPreOut_38
    ctMemPreTap_38 0#1 0#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_10 ctMemExtMemNeq_10
    0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_38) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_10 0#1 0x60001fbc#32 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_38) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_38) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_10 0#1 0x60001fbc#32 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_38) hBus

private theorem ctMemPre_cycle_39 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 39 ctMemPreTap_39 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 39 ctMemPreTap_39 0#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_39) = true := by kernel_rfl
  refine ctPre_mk_both 39 ctMemPreCpuSt_39 ctMemPreCpuSt_40 ctMemPreOut_39
    ctMemPreTap_39 0#1 0#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_39) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 1#1
      (VexCoreOut.unpack ctMemPreOut_39) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_39) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 1#1
      (VexCoreOut.unpack ctMemPreOut_39) hBus

private theorem ctMemPre_cycle_40 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 40 ctMemPreTap_40 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 40 ctMemPreTap_40 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_40) = true := by kernel_rfl
  refine ctPre_mk_both 40 ctMemPreCpuSt_40 ctMemPreCpuSt_41 ctMemPreOut_40
    ctMemPreTap_40 0#1 1#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_40) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_40) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_40) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_40) hBus

private theorem ctMemPre_cycle_41 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 41 ctMemPreTap_41 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 41 ctMemPreTap_41 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_41) = true := by kernel_rfl
  refine ctPre_mk_both 41 ctMemPreCpuSt_41 ctMemPreCpuSt_42 ctMemPreOut_41
    ctMemPreTap_41 1#1 0#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_41) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_41) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_41) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_41) hBus

private theorem ctMemPre_cycle_42 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 42 ctMemPreTap_42 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 42 ctMemPreTap_42 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_42) = true := by kernel_rfl
  refine ctPre_mk_both 42 ctMemPreCpuSt_42 ctMemPreCpuSt_43 ctMemPreOut_42
    ctMemPreTap_42 1#1 0#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_42) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_42) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_42) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_42) hBus

private theorem ctMemPre_cycle_43 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 43 ctMemPreTap_43 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 43 ctMemPreTap_43 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_43) = true := by kernel_rfl
  refine ctPre_mk_both 43 ctMemPreCpuSt_43 ctMemPreCpuSt_44 ctMemPreOut_43
    ctMemPreTap_43 0#1 1#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_43) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_43) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_43) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_43) hBus

private theorem ctMemPre_cycle_44 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 44 ctMemPreTap_44 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 44 ctMemPreTap_44 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_44) = true := by kernel_rfl
  refine ctPre_mk_both 44 ctMemPreCpuSt_44 ctMemPreCpuSt_45 ctMemPreOut_44
    ctMemPreTap_44 0#1 1#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_44) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_44) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemPreOut_44) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_44) hBus

private theorem ctMemPre_cycle_45 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 45 ctMemPreTap_45 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 45 ctMemPreTap_45 0#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_45) = true := by kernel_rfl
  refine ctPre_mk_both 45 ctMemPreCpuSt_45 ctMemPreCpuSt_46 ctMemPreOut_45
    ctMemPreTap_45 0#1 0#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x0012b293406282b3#64 0x180001#22 0x180005#22 0x00000001#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0x00000001#32
      0x0141228300008067#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_45) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_45) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0x00000001#32
      0x0141228300008067#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_45) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_45) hBus

private theorem ctMemPre_cycle_46 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 46 ctMemPreTap_46 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 46 ctMemPreTap_46 0#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_46) = true := by kernel_rfl
  refine ctPre_mk_both 46 ctMemPreCpuSt_46 ctMemPreCpuSt_47 ctMemPreOut_46
    ctMemPreTap_46 0#1 0#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x0141228300008067#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x0141228300008067#64 0x180001#22 0x180005#22 0x00000000#32
      0x006292b300200313#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_46) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_46) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x0141228300008067#64 0x180001#22 0x180005#22 0x00000000#32
      0x006292b300200313#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_46) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_46) hBus

private theorem ctMemPre_cycle_47 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 47 ctMemPreTap_47 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 47 ctMemPreTap_47 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_47) = true := by kernel_rfl
  refine ctPre_mk_both 47 ctMemPreCpuSt_47 ctMemPreCpuSt_48 ctMemPreOut_47
    ctMemPreTap_47 0#1 1#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x006292b300200313#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x006292b300200313#64 0x180001#22 0x180005#22 0x00000000#32
      0x006292b300200313#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_47) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_47) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x006292b300200313#64 0x180001#22 0x180005#22 0x00000000#32
      0x006292b300200313#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_47) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_47) hBus

private theorem ctMemPre_cycle_48 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 48 ctMemPreTap_48 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 48 ctMemPreTap_48 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_48) = true := by kernel_rfl
  refine ctPre_mk_both 48 ctMemPreCpuSt_48 ctMemPreCpuSt_49 ctMemPreOut_48
    ctMemPreTap_48 0#1 1#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x006292b300200313#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x006292b300200313#64 0x180001#22 0x180005#22 0x00000000#32
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_48) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_48) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x006292b300200313#64 0x180001#22 0x180005#22 0x00000000#32
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_48) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_48) hBus

private theorem ctMemPre_cycle_49 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 49 ctMemPreTap_49 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 49 ctMemPreTap_49 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_49) = true := by kernel_rfl
  refine ctPre_mk_both 49 ctMemPreCpuSt_49 ctMemPreCpuSt_50 ctMemPreOut_49
    ctMemPreTap_49 1#1 0#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_49) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_49) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_49) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_49) hBus

private theorem ctMemPre_cycle_50 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 50 ctMemPreTap_50 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 50 ctMemPreTap_50 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_50) = true := by kernel_rfl
  refine ctPre_mk_both 50 ctMemPreCpuSt_50 ctMemPreCpuSt_51 ctMemPreOut_50
    ctMemPreTap_50 0#1 1#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_50) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_50) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_50) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_50) hBus

private theorem ctMemPre_cycle_51 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 51 ctMemPreTap_51 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 51 ctMemPreTap_51 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_51) = true := by kernel_rfl
  refine ctPre_mk_both 51 ctMemPreCpuSt_51 ctMemPreCpuSt_52 ctMemPreOut_51
    ctMemPreTap_51 1#1 0#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_51) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_51) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_51) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_51) hBus

private theorem ctMemPre_cycle_52 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 52 ctMemPreTap_52 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 52 ctMemPreTap_52 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_52) = true := by kernel_rfl
  refine ctPre_mk_both 52 ctMemPreCpuSt_52 ctMemPreCpuSt_53 ctMemPreOut_52
    ctMemPreTap_52 0#1 1#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_52) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_52) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x00c1228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_52) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_52) hBus

private theorem ctMemPre_cycle_53 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 53 ctMemPreTap_53 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 53 ctMemPreTap_53 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_53) = true := by kernel_rfl
  refine ctPre_mk_both 53 ctMemPreCpuSt_53 ctMemPreCpuSt_54 ctMemPreOut_53
    ctMemPreTap_53 0#1 1#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_53) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_53) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_53) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_53) hBus

private theorem ctMemPre_cycle_54 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 54 ctMemPreTap_54 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 54 ctMemPreTap_54 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_54) = true := by kernel_rfl
  refine ctPre_mk_both 54 ctMemPreCpuSt_54 ctMemPreCpuSt_55 ctMemPreOut_54
    ctMemPreTap_54 0#1 1#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_11
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_54) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_54) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_11
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_54) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_54) hBus

private theorem ctMemPre_cycle_55 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 55 ctMemPreTap_55 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 55 ctMemPreTap_55 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_55) = true := by kernel_rfl
  refine ctPre_mk_both 55 ctMemPreCpuSt_55 ctMemPreCpuSt_56 ctMemPreOut_55
    ctMemPreTap_55 1#1 0#1 ctMemDcMemEq_11 ctMemDcMemNeq_11
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x0241228302512223#64 0x180001#22 0x180005#22 0x60003000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_11
      0x0241228302512223#64 0x180001#22 0x180005#22 0x60003000#32 0x3f0#10 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_55) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_55) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_11
      0x0241228302512223#64 0x180001#22 0x180005#22 0x60003000#32 0x3f0#10 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_55) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_11 0#1
      (VexCoreOut.unpack ctMemPreOut_55) hBus

private theorem ctMemPre_cycle_56 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 56 ctMemPreTap_56 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 56 ctMemPreTap_56 1#1 0#1 := by
  have hBus : checkBusWr 0x60001fc0#32 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_56) = true := by kernel_rfl
  refine ctPre_mk_both 56 ctMemPreCpuSt_56 ctMemPreCpuSt_57 ctMemPreOut_56
    ctMemPreTap_56 1#1 0#1 ctMemDcMemEq_12 ctMemDcMemNeq_12
    ctMemExtMemEq_11 ctMemExtMemNeq_11
    0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_12
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_56) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_11 0#1 0x60001fc0#32 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_56) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_12
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_56) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_11 0#1 0x60001fc0#32 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_56) hBus

private theorem ctMemPre_cycle_57 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 57 ctMemPreTap_57 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 57 ctMemPreTap_57 0#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_57) = true := by kernel_rfl
  refine ctPre_mk_both 57 ctMemPreCpuSt_57 ctMemPreCpuSt_58 ctMemPreOut_57
    ctMemPreTap_57 0#1 0#1 ctMemDcMemEq_12 ctMemDcMemNeq_12
    ctMemExtMemEq_12 ctMemExtMemNeq_12
    0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_12
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_57) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_12 1#1
      (VexCoreOut.unpack ctMemPreOut_57) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_12
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_57) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_12 1#1
      (VexCoreOut.unpack ctMemPreOut_57) hBus

private theorem ctMemPre_cycle_58 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 58 ctMemPreTap_58 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 58 ctMemPreTap_58 0#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_58) = true := by kernel_rfl
  refine ctPre_mk_both 58 ctMemPreCpuSt_58 ctMemPreCpuSt_59 ctMemPreOut_58
    ctMemPreTap_58 0#1 0#1 ctMemDcMemEq_12 ctMemDcMemNeq_12
    ctMemExtMemEq_12 ctMemExtMemNeq_12
    0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_12
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_58) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_58) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_12
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_58) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_58) hBus

private theorem ctMemPre_cycle_59 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 59 ctMemPreTap_59 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 59 ctMemPreTap_59 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_59) = true := by kernel_rfl
  refine ctPre_mk_both 59 ctMemPreCpuSt_59 ctMemPreCpuSt_60 ctMemPreOut_59
    ctMemPreTap_59 0#1 1#1 ctMemDcMemEq_12 ctMemDcMemNeq_12
    ctMemExtMemEq_12 ctMemExtMemNeq_12
    0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_12
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_59) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_59) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_12
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_59) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_59) hBus

private theorem ctMemPre_cycle_60 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 60 ctMemPreTap_60 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 60 ctMemPreTap_60 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_60) = true := by kernel_rfl
  refine ctPre_mk_both 60 ctMemPreCpuSt_60 ctMemPreCpuSt_61 ctMemPreOut_60
    ctMemPreTap_60 1#1 0#1 ctMemDcMemEq_12 ctMemDcMemNeq_12
    ctMemExtMemEq_12 ctMemExtMemNeq_12
    0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_12
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_60) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_60) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_12
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_60) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_60) hBus

private theorem ctMemPre_cycle_61 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 61 ctMemPreTap_61 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 61 ctMemPreTap_61 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_61) = true := by kernel_rfl
  refine ctPre_mk_both 61 ctMemPreCpuSt_61 ctMemPreCpuSt_62 ctMemPreOut_61
    ctMemPreTap_61 1#1 0#1 ctMemDcMemEq_12 ctMemDcMemNeq_12
    ctMemExtMemEq_12 ctMemExtMemNeq_12
    0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_12
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_61) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_61) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_12
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_61) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_61) hBus

private theorem ctMemPre_cycle_62 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 62 ctMemPreTap_62 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 62 ctMemPreTap_62 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_62) = true := by kernel_rfl
  refine ctPre_mk_both 62 ctMemPreCpuSt_62 ctMemPreCpuSt_63 ctMemPreOut_62
    ctMemPreTap_62 0#1 1#1 ctMemDcMemEq_12 ctMemDcMemNeq_12
    ctMemExtMemEq_12 ctMemExtMemNeq_12
    0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_12
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_62) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_62) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_12
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_62) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_62) hBus

theorem ctMemPre0_all (t : Nat) (hlo : 0 ≤ t) (hhi : t < 63) :
    CtCycleStep ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq addMulRa t ∧
    CtCycleStep ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq addMulRa t := by
  have hEq : t = 0 + (t - 0) := by omega
  have hLt : t - 0 < 63 := by omega
  rw [hEq]
  generalize t - 0 = k at hLt ⊢
  match k, hLt with
  | 0, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_0.1⟩, ⟨_, _, _, ctMemPre_cycle_0.2⟩⟩
  | 1, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_1.1⟩, ⟨_, _, _, ctMemPre_cycle_1.2⟩⟩
  | 2, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_2.1⟩, ⟨_, _, _, ctMemPre_cycle_2.2⟩⟩
  | 3, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_3.1⟩, ⟨_, _, _, ctMemPre_cycle_3.2⟩⟩
  | 4, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_4.1⟩, ⟨_, _, _, ctMemPre_cycle_4.2⟩⟩
  | 5, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_5.1⟩, ⟨_, _, _, ctMemPre_cycle_5.2⟩⟩
  | 6, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_6.1⟩, ⟨_, _, _, ctMemPre_cycle_6.2⟩⟩
  | 7, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_7.1⟩, ⟨_, _, _, ctMemPre_cycle_7.2⟩⟩
  | 8, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_8.1⟩, ⟨_, _, _, ctMemPre_cycle_8.2⟩⟩
  | 9, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_9.1⟩, ⟨_, _, _, ctMemPre_cycle_9.2⟩⟩
  | 10, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_10.1⟩, ⟨_, _, _, ctMemPre_cycle_10.2⟩⟩
  | 11, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_11.1⟩, ⟨_, _, _, ctMemPre_cycle_11.2⟩⟩
  | 12, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_12.1⟩, ⟨_, _, _, ctMemPre_cycle_12.2⟩⟩
  | 13, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_13.1⟩, ⟨_, _, _, ctMemPre_cycle_13.2⟩⟩
  | 14, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_14.1⟩, ⟨_, _, _, ctMemPre_cycle_14.2⟩⟩
  | 15, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_15.1⟩, ⟨_, _, _, ctMemPre_cycle_15.2⟩⟩
  | 16, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_16.1⟩, ⟨_, _, _, ctMemPre_cycle_16.2⟩⟩
  | 17, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_17.1⟩, ⟨_, _, _, ctMemPre_cycle_17.2⟩⟩
  | 18, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_18.1⟩, ⟨_, _, _, ctMemPre_cycle_18.2⟩⟩
  | 19, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_19.1⟩, ⟨_, _, _, ctMemPre_cycle_19.2⟩⟩
  | 20, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_20.1⟩, ⟨_, _, _, ctMemPre_cycle_20.2⟩⟩
  | 21, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_21.1⟩, ⟨_, _, _, ctMemPre_cycle_21.2⟩⟩
  | 22, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_22.1⟩, ⟨_, _, _, ctMemPre_cycle_22.2⟩⟩
  | 23, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_23.1⟩, ⟨_, _, _, ctMemPre_cycle_23.2⟩⟩
  | 24, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_24.1⟩, ⟨_, _, _, ctMemPre_cycle_24.2⟩⟩
  | 25, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_25.1⟩, ⟨_, _, _, ctMemPre_cycle_25.2⟩⟩
  | 26, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_26.1⟩, ⟨_, _, _, ctMemPre_cycle_26.2⟩⟩
  | 27, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_27.1⟩, ⟨_, _, _, ctMemPre_cycle_27.2⟩⟩
  | 28, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_28.1⟩, ⟨_, _, _, ctMemPre_cycle_28.2⟩⟩
  | 29, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_29.1⟩, ⟨_, _, _, ctMemPre_cycle_29.2⟩⟩
  | 30, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_30.1⟩, ⟨_, _, _, ctMemPre_cycle_30.2⟩⟩
  | 31, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_31.1⟩, ⟨_, _, _, ctMemPre_cycle_31.2⟩⟩
  | 32, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_32.1⟩, ⟨_, _, _, ctMemPre_cycle_32.2⟩⟩
  | 33, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_33.1⟩, ⟨_, _, _, ctMemPre_cycle_33.2⟩⟩
  | 34, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_34.1⟩, ⟨_, _, _, ctMemPre_cycle_34.2⟩⟩
  | 35, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_35.1⟩, ⟨_, _, _, ctMemPre_cycle_35.2⟩⟩
  | 36, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_36.1⟩, ⟨_, _, _, ctMemPre_cycle_36.2⟩⟩
  | 37, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_37.1⟩, ⟨_, _, _, ctMemPre_cycle_37.2⟩⟩
  | 38, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_38.1⟩, ⟨_, _, _, ctMemPre_cycle_38.2⟩⟩
  | 39, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_39.1⟩, ⟨_, _, _, ctMemPre_cycle_39.2⟩⟩
  | 40, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_40.1⟩, ⟨_, _, _, ctMemPre_cycle_40.2⟩⟩
  | 41, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_41.1⟩, ⟨_, _, _, ctMemPre_cycle_41.2⟩⟩
  | 42, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_42.1⟩, ⟨_, _, _, ctMemPre_cycle_42.2⟩⟩
  | 43, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_43.1⟩, ⟨_, _, _, ctMemPre_cycle_43.2⟩⟩
  | 44, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_44.1⟩, ⟨_, _, _, ctMemPre_cycle_44.2⟩⟩
  | 45, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_45.1⟩, ⟨_, _, _, ctMemPre_cycle_45.2⟩⟩
  | 46, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_46.1⟩, ⟨_, _, _, ctMemPre_cycle_46.2⟩⟩
  | 47, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_47.1⟩, ⟨_, _, _, ctMemPre_cycle_47.2⟩⟩
  | 48, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_48.1⟩, ⟨_, _, _, ctMemPre_cycle_48.2⟩⟩
  | 49, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_49.1⟩, ⟨_, _, _, ctMemPre_cycle_49.2⟩⟩
  | 50, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_50.1⟩, ⟨_, _, _, ctMemPre_cycle_50.2⟩⟩
  | 51, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_51.1⟩, ⟨_, _, _, ctMemPre_cycle_51.2⟩⟩
  | 52, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_52.1⟩, ⟨_, _, _, ctMemPre_cycle_52.2⟩⟩
  | 53, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_53.1⟩, ⟨_, _, _, ctMemPre_cycle_53.2⟩⟩
  | 54, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_54.1⟩, ⟨_, _, _, ctMemPre_cycle_54.2⟩⟩
  | 55, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_55.1⟩, ⟨_, _, _, ctMemPre_cycle_55.2⟩⟩
  | 56, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_56.1⟩, ⟨_, _, _, ctMemPre_cycle_56.2⟩⟩
  | 57, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_57.1⟩, ⟨_, _, _, ctMemPre_cycle_57.2⟩⟩
  | 58, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_58.1⟩, ⟨_, _, _, ctMemPre_cycle_58.2⟩⟩
  | 59, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_59.1⟩, ⟨_, _, _, ctMemPre_cycle_59.2⟩⟩
  | 60, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_60.1⟩, ⟨_, _, _, ctMemPre_cycle_60.2⟩⟩
  | 61, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_61.1⟩, ⟨_, _, _, ctMemPre_cycle_61.2⟩⟩
  | 62, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_62.1⟩, ⟨_, _, _, ctMemPre_cycle_62.2⟩⟩
  | _ + 63, h => omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
