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
# Shared-Prefix Kernel-Checked Cycles `63..125` for `ctMemEqual32(1)`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemPre1`)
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

private theorem ctMemPre_cycle_63 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 63 ctMemPreTap_63 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 63 ctMemPreTap_63 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_63) = true := by kernel_rfl
  refine ctPre_mk_both 63 ctMemPreCpuSt_63 ctMemPreCpuSt_64 ctMemPreOut_63
    ctMemPreTap_63 0#1 1#1 ctMemDcMemEq_12 ctMemDcMemNeq_12
    ctMemExtMemEq_12 ctMemExtMemNeq_12
    0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_12
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_63) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_63) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_12
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_63) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_63) hBus

private theorem ctMemPre_cycle_64 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 64 ctMemPreTap_64 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 64 ctMemPreTap_64 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_64) = true := by kernel_rfl
  refine ctPre_mk_both 64 ctMemPreCpuSt_64 ctMemPreCpuSt_65 ctMemPreOut_64
    ctMemPreTap_64 0#1 1#1 ctMemDcMemEq_12 ctMemDcMemNeq_12
    ctMemExtMemEq_12 ctMemExtMemNeq_12
    0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_12
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_64) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_64) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_12
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_64) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_64) hBus

private theorem ctMemPre_cycle_65 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 65 ctMemPreTap_65 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 65 ctMemPreTap_65 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_65) = true := by kernel_rfl
  refine ctPre_mk_both 65 ctMemPreCpuSt_65 ctMemPreCpuSt_66 ctMemPreOut_65
    ctMemPreTap_65 1#1 0#1 ctMemDcMemEq_12 ctMemDcMemNeq_12
    ctMemExtMemEq_12 ctMemExtMemNeq_12
    0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_12
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_65) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_65) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_12
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_65) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_65) hBus

private theorem ctMemPre_cycle_66 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 66 ctMemPreTap_66 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 66 ctMemPreTap_66 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_66) = true := by kernel_rfl
  refine ctPre_mk_both 66 ctMemPreCpuSt_66 ctMemPreCpuSt_67 ctMemPreOut_66
    ctMemPreTap_66 1#1 0#1 ctMemDcMemEq_12 ctMemDcMemNeq_12
    ctMemExtMemEq_12 ctMemExtMemNeq_12
    0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_12
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32 0x3f1#10 0x60003000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_66) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_66) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_12
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32 0x3f1#10 0x60003000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_66) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_12 0#1
      (VexCoreOut.unpack ctMemPreOut_66) hBus

private theorem ctMemPre_cycle_67 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 67 ctMemPreTap_67 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 67 ctMemPreTap_67 0#1 0#1 := by
  have hBus : checkBusWr 0x60001fc4#32 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_67) = true := by kernel_rfl
  refine ctPre_mk_both 67 ctMemPreCpuSt_67 ctMemPreCpuSt_68 ctMemPreOut_67
    ctMemPreTap_67 0#1 0#1 ctMemDcMemEq_13 ctMemDcMemNeq_13
    ctMemExtMemEq_12 ctMemExtMemNeq_12
    0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_13
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_67) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_12 0#1 0x60001fc4#32 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_67) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_13
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_67) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_12 0#1 0x60001fc4#32 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_67) hBus

private theorem ctMemPre_cycle_68 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 68 ctMemPreTap_68 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 68 ctMemPreTap_68 0#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_68) = true := by kernel_rfl
  refine ctPre_mk_both 68 ctMemPreCpuSt_68 ctMemPreCpuSt_69 ctMemPreOut_68
    ctMemPreTap_68 0#1 0#1 ctMemDcMemEq_13 ctMemDcMemNeq_13
    ctMemExtMemEq_13 ctMemExtMemNeq_13
    0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_13
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_68) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_13 1#1
      (VexCoreOut.unpack ctMemPreOut_68) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_13
      0x0241228302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_68) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_13 1#1
      (VexCoreOut.unpack ctMemPreOut_68) hBus

private theorem ctMemPre_cycle_69 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 69 ctMemPreTap_69 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 69 ctMemPreTap_69 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_69) = true := by kernel_rfl
  refine ctPre_mk_both 69 ctMemPreCpuSt_69 ctMemPreCpuSt_70 ctMemPreOut_69
    ctMemPreTap_69 0#1 1#1 ctMemDcMemEq_13 ctMemDcMemNeq_13
    ctMemExtMemEq_13 ctMemExtMemNeq_13
    0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_13
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_69) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_13 0#1
      (VexCoreOut.unpack ctMemPreOut_69) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_13
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_69) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_13 0#1
      (VexCoreOut.unpack ctMemPreOut_69) hBus

private theorem ctMemPre_cycle_70 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 70 ctMemPreTap_70 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 70 ctMemPreTap_70 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_70) = true := by kernel_rfl
  refine ctPre_mk_both 70 ctMemPreCpuSt_70 ctMemPreCpuSt_71 ctMemPreOut_70
    ctMemPreTap_70 1#1 0#1 ctMemDcMemEq_13 ctMemDcMemNeq_13
    ctMemExtMemEq_13 ctMemExtMemNeq_13
    0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_13
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_70) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_13 0#1
      (VexCoreOut.unpack ctMemPreOut_70) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_13
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_70) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_13 0#1
      (VexCoreOut.unpack ctMemPreOut_70) hBus

private theorem ctMemPre_cycle_71 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 71 ctMemPreTap_71 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 71 ctMemPreTap_71 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_71) = true := by kernel_rfl
  refine ctPre_mk_both 71 ctMemPreCpuSt_71 ctMemPreCpuSt_72 ctMemPreOut_71
    ctMemPreTap_71 1#1 0#1 ctMemDcMemEq_13 ctMemDcMemNeq_13
    ctMemExtMemEq_13 ctMemExtMemNeq_13
    0x0281228302512423#64 0x180001#22 0x180005#22 0x60003000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_13
      0x0281228302512423#64 0x180001#22 0x180005#22 0x60003000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_71) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_13 0#1
      (VexCoreOut.unpack ctMemPreOut_71) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_13
      0x0281228302512423#64 0x180001#22 0x180005#22 0x60003000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_71) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_13 0#1
      (VexCoreOut.unpack ctMemPreOut_71) hBus

private theorem ctMemPre_cycle_72 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 72 ctMemPreTap_72 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 72 ctMemPreTap_72 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_72) = true := by kernel_rfl
  refine ctPre_mk_both 72 ctMemPreCpuSt_72 ctMemPreCpuSt_73 ctMemPreOut_72
    ctMemPreTap_72 0#1 1#1 ctMemDcMemEq_13 ctMemDcMemNeq_13
    ctMemExtMemEq_13 ctMemExtMemNeq_13
    0x0281228302512423#64 0x180001#22 0x180005#22 0x60003000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_13
      0x0281228302512423#64 0x180001#22 0x180005#22 0x60003000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_72) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_13 0#1
      (VexCoreOut.unpack ctMemPreOut_72) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_13
      0x0281228302512423#64 0x180001#22 0x180005#22 0x60003000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_72) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_13 0#1
      (VexCoreOut.unpack ctMemPreOut_72) hBus

private theorem ctMemPre_cycle_73 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 73 ctMemPreTap_73 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 73 ctMemPreTap_73 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_73) = true := by kernel_rfl
  refine ctPre_mk_both 73 ctMemPreCpuSt_73 ctMemPreCpuSt_74 ctMemPreOut_73
    ctMemPreTap_73 0#1 1#1 ctMemDcMemEq_13 ctMemDcMemNeq_13
    ctMemExtMemEq_13 ctMemExtMemNeq_13
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_13
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_73) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_13 0#1
      (VexCoreOut.unpack ctMemPreOut_73) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_13
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_73) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_13 0#1
      (VexCoreOut.unpack ctMemPreOut_73) hBus

private theorem ctMemPre_cycle_74 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 74 ctMemPreTap_74 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 74 ctMemPreTap_74 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_74) = true := by kernel_rfl
  refine ctPre_mk_both 74 ctMemPreCpuSt_74 ctMemPreCpuSt_75 ctMemPreOut_74
    ctMemPreTap_74 1#1 0#1 ctMemDcMemEq_13 ctMemDcMemNeq_13
    ctMemExtMemEq_13 ctMemExtMemNeq_13
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_13
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_74) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_13 0#1
      (VexCoreOut.unpack ctMemPreOut_74) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_13
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_74) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_13 0#1
      (VexCoreOut.unpack ctMemPreOut_74) hBus

private theorem ctMemPre_cycle_75 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 75 ctMemPreTap_75 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 75 ctMemPreTap_75 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_75) = true := by kernel_rfl
  refine ctPre_mk_both 75 ctMemPreCpuSt_75 ctMemPreCpuSt_76 ctMemPreOut_75
    ctMemPreTap_75 1#1 0#1 ctMemDcMemEq_13 ctMemDcMemNeq_13
    ctMemExtMemEq_13 ctMemExtMemNeq_13
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_13
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32 0x3f2#10 0x60003000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_75) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_13 0#1
      (VexCoreOut.unpack ctMemPreOut_75) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_13
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32 0x3f2#10 0x60003000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_75) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_13 0#1
      (VexCoreOut.unpack ctMemPreOut_75) hBus

private theorem ctMemPre_cycle_76 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 76 ctMemPreTap_76 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 76 ctMemPreTap_76 0#1 0#1 := by
  have hBus : checkBusWr 0x60001fc8#32 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_76) = true := by kernel_rfl
  refine ctPre_mk_both 76 ctMemPreCpuSt_76 ctMemPreCpuSt_77 ctMemPreOut_76
    ctMemPreTap_76 0#1 0#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_13 ctMemExtMemNeq_13
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_76) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_13 0#1 0x60001fc8#32 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_76) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_76) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_13 0#1 0x60001fc8#32 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_76) hBus

private theorem ctMemPre_cycle_77 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 77 ctMemPreTap_77 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 77 ctMemPreTap_77 0#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_77) = true := by kernel_rfl
  refine ctPre_mk_both 77 ctMemPreCpuSt_77 ctMemPreCpuSt_78 ctMemPreOut_77
    ctMemPreTap_77 0#1 0#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_77) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 1#1
      (VexCoreOut.unpack ctMemPreOut_77) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0281228302512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_77) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 1#1
      (VexCoreOut.unpack ctMemPreOut_77) hBus

private theorem ctMemPre_cycle_78 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 78 ctMemPreTap_78 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 78 ctMemPreTap_78 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_78) = true := by kernel_rfl
  refine ctPre_mk_both 78 ctMemPreCpuSt_78 ctMemPreCpuSt_79 ctMemPreOut_78
    ctMemPreTap_78 0#1 1#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_78) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_78) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_78) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_78) hBus

private theorem ctMemPre_cycle_79 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 79 ctMemPreTap_79 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 79 ctMemPreTap_79 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_79) = true := by kernel_rfl
  refine ctPre_mk_both 79 ctMemPreCpuSt_79 ctMemPreCpuSt_80 ctMemPreOut_79
    ctMemPreTap_79 1#1 0#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_79) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_79) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_79) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_79) hBus

private theorem ctMemPre_cycle_80 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 80 ctMemPreTap_80 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 80 ctMemPreTap_80 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_80) = true := by kernel_rfl
  refine ctPre_mk_both 80 ctMemPreCpuSt_80 ctMemPreCpuSt_81 ctMemPreOut_80
    ctMemPreTap_80 1#1 0#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_80) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_80) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_80) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_80) hBus

private theorem ctMemPre_cycle_81 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 81 ctMemPreTap_81 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 81 ctMemPreTap_81 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_81) = true := by kernel_rfl
  refine ctPre_mk_both 81 ctMemPreCpuSt_81 ctMemPreCpuSt_82 ctMemPreOut_81
    ctMemPreTap_81 0#1 1#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003000#32
      0x0073633300839393#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_81) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_81) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003000#32
      0x0073633300839393#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemPreOut_81) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_81) hBus

private theorem ctMemPre_cycle_82 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 82 ctMemPreTap_82 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 82 ctMemPreTap_82 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_82) = true := by kernel_rfl
  refine ctPre_mk_both 82 ctMemPreCpuSt_82 ctMemPreCpuSt_83 ctMemPreOut_82
    ctMemPreTap_82 0#1 1#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0073633300839393#64 0x180001#22 0x180005#22 0x60003000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0073633300839393#64 0x180001#22 0x180005#22 0x60003000#32
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_82) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_82) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0073633300839393#64 0x180001#22 0x180005#22 0x60003000#32
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_82) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_82) hBus

private theorem ctMemPre_cycle_83 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 83 ctMemPreTap_83 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 83 ctMemPreTap_83 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_83) = true := by kernel_rfl
  refine ctPre_mk_both 83 ctMemPreCpuSt_83 ctMemPreCpuSt_84 ctMemPreOut_83
    ctMemPreTap_83 1#1 0#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_83) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_83) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_83) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_83) hBus

private theorem ctMemPre_cycle_84 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 84 ctMemPreTap_84 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 84 ctMemPreTap_84 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_84) = true := by kernel_rfl
  refine ctPre_mk_both 84 ctMemPreCpuSt_84 ctMemPreCpuSt_85 ctMemPreOut_84
    ctMemPreTap_84 1#1 0#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_84) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_84) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_84) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_84) hBus

private theorem ctMemPre_cycle_85 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 85 ctMemPreTap_85 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 85 ctMemPreTap_85 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_85) = true := by kernel_rfl
  refine ctPre_mk_both 85 ctMemPreCpuSt_85 ctMemPreCpuSt_86 ctMemPreOut_85
    ctMemPreTap_85 0#1 1#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_85) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_85) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_85) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_85) hBus

private theorem ctMemPre_cycle_86 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 86 ctMemPreTap_86 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 86 ctMemPreTap_86 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_86) = true := by kernel_rfl
  refine ctPre_mk_both 86 ctMemPreCpuSt_86 ctMemPreCpuSt_87 ctMemPreOut_86
    ctMemPreTap_86 1#1 0#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_86) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_86) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_86) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_86) hBus

private theorem ctMemPre_cycle_87 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 87 ctMemPreTap_87 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 87 ctMemPreTap_87 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_87) = true := by kernel_rfl
  refine ctPre_mk_both 87 ctMemPreCpuSt_87 ctMemPreCpuSt_88 ctMemPreOut_87
    ctMemPreTap_87 0#1 1#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_87) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_87) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_87) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_87) hBus

private theorem ctMemPre_cycle_88 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 88 ctMemPreTap_88 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 88 ctMemPreTap_88 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_88) = true := by kernel_rfl
  refine ctPre_mk_both 88 ctMemPreCpuSt_88 ctMemPreCpuSt_89 ctMemPreOut_88
    ctMemPreTap_88 0#1 1#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_88) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_88) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_88) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_88) hBus

private theorem ctMemPre_cycle_89 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 89 ctMemPreTap_89 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 89 ctMemPreTap_89 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_89) = true := by kernel_rfl
  refine ctPre_mk_both 89 ctMemPreCpuSt_89 ctMemPreCpuSt_90 ctMemPreOut_89
    ctMemPreTap_89 1#1 0#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_89) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_89) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_89) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_89) hBus

private theorem ctMemPre_cycle_90 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 90 ctMemPreTap_90 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 90 ctMemPreTap_90 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_90) = true := by kernel_rfl
  refine ctPre_mk_both 90 ctMemPreCpuSt_90 ctMemPreCpuSt_91 ctMemPreOut_90
    ctMemPreTap_90 1#1 0#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_90) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_90) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_90) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_90) hBus

private theorem ctMemPre_cycle_91 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 91 ctMemPreTap_91 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 91 ctMemPreTap_91 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_91) = true := by kernel_rfl
  refine ctPre_mk_both 91 ctMemPreCpuSt_91 ctMemPreCpuSt_92 ctMemPreOut_91
    ctMemPreTap_91 0#1 1#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_91) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_91) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_91) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_91) hBus

private theorem ctMemPre_cycle_92 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 92 ctMemPreTap_92 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 92 ctMemPreTap_92 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_92) = true := by kernel_rfl
  refine ctPre_mk_both 92 ctMemPreCpuSt_92 ctMemPreCpuSt_93 ctMemPreOut_92
    ctMemPreTap_92 1#1 0#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_92) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_92) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_92) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_92) hBus

private theorem ctMemPre_cycle_93 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 93 ctMemPreTap_93 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 93 ctMemPreTap_93 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_93) = true := by kernel_rfl
  refine ctPre_mk_both 93 ctMemPreCpuSt_93 ctMemPreCpuSt_94 ctMemPreOut_93
    ctMemPreTap_93 0#1 1#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_93) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_93) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_93) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_93) hBus

private theorem ctMemPre_cycle_94 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 94 ctMemPreTap_94 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 94 ctMemPreTap_94 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_94) = true := by kernel_rfl
  refine ctPre_mk_both 94 ctMemPreCpuSt_94 ctMemPreCpuSt_95 ctMemPreOut_94
    ctMemPreTap_94 0#1 1#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_94) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_94) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_94) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_94) hBus

private theorem ctMemPre_cycle_95 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 95 ctMemPreTap_95 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 95 ctMemPreTap_95 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_95) = true := by kernel_rfl
  refine ctPre_mk_both 95 ctMemPreCpuSt_95 ctMemPreCpuSt_96 ctMemPreOut_95
    ctMemPreTap_95 1#1 0#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_95) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_95) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_95) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_95) hBus

private theorem ctMemPre_cycle_96 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 96 ctMemPreTap_96 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 96 ctMemPreTap_96 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_96) = true := by kernel_rfl
  refine ctPre_mk_both 96 ctMemPreCpuSt_96 ctMemPreCpuSt_97 ctMemPreOut_96
    ctMemPreTap_96 1#1 0#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_96) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_96) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_96) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_96) hBus

private theorem ctMemPre_cycle_97 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 97 ctMemPreTap_97 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 97 ctMemPreTap_97 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_97) = true := by kernel_rfl
  refine ctPre_mk_both 97 ctMemPreCpuSt_97 ctMemPreCpuSt_98 ctMemPreOut_97
    ctMemPreTap_97 0#1 1#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0101228302512623#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_97) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_97) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0101228302512623#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_97) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_97) hBus

private theorem ctMemPre_cycle_98 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 98 ctMemPreTap_98 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 98 ctMemPreTap_98 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_98) = true := by kernel_rfl
  refine ctPre_mk_both 98 ctMemPreCpuSt_98 ctMemPreCpuSt_99 ctMemPreOut_98
    ctMemPreTap_98 1#1 0#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0101228302512623#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0101228302512623#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0101228302512623#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_98) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_98) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0101228302512623#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0101228302512623#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_98) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_98) hBus

private theorem ctMemPre_cycle_99 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 99 ctMemPreTap_99 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 99 ctMemPreTap_99 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_99) = true := by kernel_rfl
  refine ctPre_mk_both 99 ctMemPreCpuSt_99 ctMemPreCpuSt_100 ctMemPreOut_99
    ctMemPreTap_99 0#1 1#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0101228302512623#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0101228302512623#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0101228302512623#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_99) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_99) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0101228302512623#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0101228302512623#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_99) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_99) hBus

private theorem ctMemPre_cycle_100 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 100 ctMemPreTap_100 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 100 ctMemPreTap_100 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_100) = true := by kernel_rfl
  refine ctPre_mk_both 100 ctMemPreCpuSt_100 ctMemPreCpuSt_101 ctMemPreOut_100
    ctMemPreTap_100 0#1 1#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0101228302512623#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x0101228302512623#64 0x180001#22 0x18000d#22 0x12345678#32
      0x006282b302012303#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_100) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_100) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0101228302512623#64 0x180001#22 0x18000d#22 0x12345678#32
      0x006282b302012303#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_100) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_100) hBus

private theorem ctMemPre_cycle_101 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 101 ctMemPreTap_101 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 101 ctMemPreTap_101 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_101) = true := by kernel_rfl
  refine ctPre_mk_both 101 ctMemPreCpuSt_101 ctMemPreCpuSt_102 ctMemPreOut_101
    ctMemPreTap_101 0#1 1#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x006282b302012303#64 0x180001#22 0x18000d#22 0x12345678#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x006282b302012303#64 0x180001#22 0x18000d#22 0x12345678#32
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_101) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_101) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x006282b302012303#64 0x180001#22 0x18000d#22 0x12345678#32
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_101) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_101) hBus

private theorem ctMemPre_cycle_102 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 102 ctMemPreTap_102 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 102 ctMemPreTap_102 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_102) = true := by kernel_rfl
  refine ctPre_mk_both 102 ctMemPreCpuSt_102 ctMemPreCpuSt_103 ctMemPreOut_102
    ctMemPreTap_102 0#1 1#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_14
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0301228302512823#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_102) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_102) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_14
      0x006282b302012303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0301228302512823#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_102) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_102) hBus

private theorem ctMemPre_cycle_103 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 103 ctMemPreTap_103 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 103 ctMemPreTap_103 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_103) = true := by kernel_rfl
  refine ctPre_mk_both 103 ctMemPreCpuSt_103 ctMemPreCpuSt_104 ctMemPreOut_103
    ctMemPreTap_103 1#1 0#1 ctMemDcMemEq_14 ctMemDcMemNeq_14
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0301228302512823#64 0x180001#22 0x180005#22 0x60003020#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_14
      0x0301228302512823#64 0x180001#22 0x180005#22 0x60003020#32 0x3f3#10 0x12345678#32
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_103) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_103) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_14
      0x0301228302512823#64 0x180001#22 0x180005#22 0x60003020#32 0x3f3#10 0x12345678#32
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_103) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_14 0#1
      (VexCoreOut.unpack ctMemPreOut_103) hBus

private theorem ctMemPre_cycle_104 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 104 ctMemPreTap_104 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 104 ctMemPreTap_104 1#1 0#1 := by
  have hBus : checkBusWr 0x60001fcc#32 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_104) = true := by kernel_rfl
  refine ctPre_mk_both 104 ctMemPreCpuSt_104 ctMemPreCpuSt_105 ctMemPreOut_104
    ctMemPreTap_104 1#1 0#1 ctMemDcMemEq_15 ctMemDcMemNeq_15
    ctMemExtMemEq_14 ctMemExtMemNeq_14
    0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_15
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_104) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_14 0#1 0x60001fcc#32 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_104) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_15
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_104) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_14 0#1 0x60001fcc#32 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_104) hBus

private theorem ctMemPre_cycle_105 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 105 ctMemPreTap_105 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 105 ctMemPreTap_105 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_105) = true := by kernel_rfl
  refine ctPre_mk_both 105 ctMemPreCpuSt_105 ctMemPreCpuSt_106 ctMemPreOut_105
    ctMemPreTap_105 0#1 1#1 ctMemDcMemEq_15 ctMemDcMemNeq_15
    ctMemExtMemEq_15 ctMemExtMemNeq_15
    0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_15
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_105) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_15 1#1
      (VexCoreOut.unpack ctMemPreOut_105) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_15
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_105) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_15 1#1
      (VexCoreOut.unpack ctMemPreOut_105) hBus

private theorem ctMemPre_cycle_106 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 106 ctMemPreTap_106 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 106 ctMemPreTap_106 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_106) = true := by kernel_rfl
  refine ctPre_mk_both 106 ctMemPreCpuSt_106 ctMemPreCpuSt_107 ctMemPreOut_106
    ctMemPreTap_106 0#1 1#1 ctMemDcMemEq_15 ctMemDcMemNeq_15
    ctMemExtMemEq_15 ctMemExtMemNeq_15
    0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_15
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_106) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_15 0#1
      (VexCoreOut.unpack ctMemPreOut_106) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_15
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_106) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_15 0#1
      (VexCoreOut.unpack ctMemPreOut_106) hBus

private theorem ctMemPre_cycle_107 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 107 ctMemPreTap_107 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 107 ctMemPreTap_107 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_107) = true := by kernel_rfl
  refine ctPre_mk_both 107 ctMemPreCpuSt_107 ctMemPreCpuSt_108 ctMemPreOut_107
    ctMemPreTap_107 0#1 1#1 ctMemDcMemEq_15 ctMemDcMemNeq_15
    ctMemExtMemEq_15 ctMemExtMemNeq_15
    0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_15
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_107) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_15 0#1
      (VexCoreOut.unpack ctMemPreOut_107) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_15
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_107) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_15 0#1
      (VexCoreOut.unpack ctMemPreOut_107) hBus

private theorem ctMemPre_cycle_108 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 108 ctMemPreTap_108 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 108 ctMemPreTap_108 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_108) = true := by kernel_rfl
  refine ctPre_mk_both 108 ctMemPreCpuSt_108 ctMemPreCpuSt_109 ctMemPreOut_108
    ctMemPreTap_108 1#1 0#1 ctMemDcMemEq_15 ctMemDcMemNeq_15
    ctMemExtMemEq_15 ctMemExtMemNeq_15
    0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_15
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_108) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_15 0#1
      (VexCoreOut.unpack ctMemPreOut_108) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_15
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_108) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_15 0#1
      (VexCoreOut.unpack ctMemPreOut_108) hBus

private theorem ctMemPre_cycle_109 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 109 ctMemPreTap_109 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 109 ctMemPreTap_109 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_109) = true := by kernel_rfl
  refine ctPre_mk_both 109 ctMemPreCpuSt_109 ctMemPreCpuSt_110 ctMemPreOut_109
    ctMemPreTap_109 1#1 0#1 ctMemDcMemEq_15 ctMemDcMemNeq_15
    ctMemExtMemEq_15 ctMemExtMemNeq_15
    0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_15
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32 0x3f4#10 0x60003020#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_109) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_15 0#1
      (VexCoreOut.unpack ctMemPreOut_109) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_15
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32 0x3f4#10 0x60003020#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_109) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_15 0#1
      (VexCoreOut.unpack ctMemPreOut_109) hBus

private theorem ctMemPre_cycle_110 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 110 ctMemPreTap_110 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 110 ctMemPreTap_110 0#1 0#1 := by
  have hBus : checkBusWr 0x60001fd0#32 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_110) = true := by kernel_rfl
  refine ctPre_mk_both 110 ctMemPreCpuSt_110 ctMemPreCpuSt_111 ctMemPreOut_110
    ctMemPreTap_110 0#1 0#1 ctMemDcMemEq_16 ctMemDcMemNeq_16
    ctMemExtMemEq_15 ctMemExtMemNeq_15
    0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_16
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_110) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_15 0#1 0x60001fd0#32 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_110) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_16
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_110) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_15 0#1 0x60001fd0#32 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_110) hBus

private theorem ctMemPre_cycle_111 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 111 ctMemPreTap_111 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 111 ctMemPreTap_111 0#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_111) = true := by kernel_rfl
  refine ctPre_mk_both 111 ctMemPreCpuSt_111 ctMemPreCpuSt_112 ctMemPreOut_111
    ctMemPreTap_111 0#1 0#1 ctMemDcMemEq_16 ctMemDcMemNeq_16
    ctMemExtMemEq_16 ctMemExtMemNeq_16
    0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_16
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_111) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_16 1#1
      (VexCoreOut.unpack ctMemPreOut_111) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_16
      0x0301228302512823#64 0x180001#22 0x180005#22 0x00000000#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_111) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_16 1#1
      (VexCoreOut.unpack ctMemPreOut_111) hBus

private theorem ctMemPre_cycle_112 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 112 ctMemPreTap_112 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 112 ctMemPreTap_112 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_112) = true := by kernel_rfl
  refine ctPre_mk_both 112 ctMemPreCpuSt_112 ctMemPreCpuSt_113 ctMemPreOut_112
    ctMemPreTap_112 0#1 1#1 ctMemDcMemEq_16 ctMemDcMemNeq_16
    ctMemExtMemEq_16 ctMemExtMemNeq_16
    0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_16
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_112) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_16 0#1
      (VexCoreOut.unpack ctMemPreOut_112) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_16
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_112) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_16 0#1
      (VexCoreOut.unpack ctMemPreOut_112) hBus

private theorem ctMemPre_cycle_113 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 113 ctMemPreTap_113 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 113 ctMemPreTap_113 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_113) = true := by kernel_rfl
  refine ctPre_mk_both 113 ctMemPreCpuSt_113 ctMemPreCpuSt_114 ctMemPreOut_113
    ctMemPreTap_113 1#1 0#1 ctMemDcMemEq_16 ctMemDcMemNeq_16
    ctMemExtMemEq_16 ctMemExtMemNeq_16
    0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_16
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_113) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_16 0#1
      (VexCoreOut.unpack ctMemPreOut_113) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_16
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_113) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_16 0#1
      (VexCoreOut.unpack ctMemPreOut_113) hBus

private theorem ctMemPre_cycle_114 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 114 ctMemPreTap_114 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 114 ctMemPreTap_114 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_114) = true := by kernel_rfl
  refine ctPre_mk_both 114 ctMemPreCpuSt_114 ctMemPreCpuSt_115 ctMemPreOut_114
    ctMemPreTap_114 1#1 0#1 ctMemDcMemEq_16 ctMemDcMemNeq_16
    ctMemExtMemEq_16 ctMemExtMemNeq_16
    0x0341228302512a23#64 0x180001#22 0x180005#22 0x60003020#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_16
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x60003020#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_114) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_16 0#1
      (VexCoreOut.unpack ctMemPreOut_114) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_16
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x60003020#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_114) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_16 0#1
      (VexCoreOut.unpack ctMemPreOut_114) hBus

private theorem ctMemPre_cycle_115 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 115 ctMemPreTap_115 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 115 ctMemPreTap_115 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_115) = true := by kernel_rfl
  refine ctPre_mk_both 115 ctMemPreCpuSt_115 ctMemPreCpuSt_116 ctMemPreOut_115
    ctMemPreTap_115 0#1 1#1 ctMemDcMemEq_16 ctMemDcMemNeq_16
    ctMemExtMemEq_16 ctMemExtMemNeq_16
    0x0341228302512a23#64 0x180001#22 0x180005#22 0x60003020#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_16
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x60003020#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_115) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_16 0#1
      (VexCoreOut.unpack ctMemPreOut_115) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_16
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x60003020#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_115) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_16 0#1
      (VexCoreOut.unpack ctMemPreOut_115) hBus

private theorem ctMemPre_cycle_116 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 116 ctMemPreTap_116 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 116 ctMemPreTap_116 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_116) = true := by kernel_rfl
  refine ctPre_mk_both 116 ctMemPreCpuSt_116 ctMemPreCpuSt_117 ctMemPreOut_116
    ctMemPreTap_116 0#1 1#1 ctMemDcMemEq_16 ctMemDcMemNeq_16
    ctMemExtMemEq_16 ctMemExtMemNeq_16
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003020#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_16
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003020#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_116) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_16 0#1
      (VexCoreOut.unpack ctMemPreOut_116) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_16
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003020#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_116) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_16 0#1
      (VexCoreOut.unpack ctMemPreOut_116) hBus

private theorem ctMemPre_cycle_117 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 117 ctMemPreTap_117 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 117 ctMemPreTap_117 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_117) = true := by kernel_rfl
  refine ctPre_mk_both 117 ctMemPreCpuSt_117 ctMemPreCpuSt_118 ctMemPreOut_117
    ctMemPreTap_117 1#1 0#1 ctMemDcMemEq_16 ctMemDcMemNeq_16
    ctMemExtMemEq_16 ctMemExtMemNeq_16
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_16
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_117) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_16 0#1
      (VexCoreOut.unpack ctMemPreOut_117) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_16
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_117) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_16 0#1
      (VexCoreOut.unpack ctMemPreOut_117) hBus

private theorem ctMemPre_cycle_118 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 118 ctMemPreTap_118 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 118 ctMemPreTap_118 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_118) = true := by kernel_rfl
  refine ctPre_mk_both 118 ctMemPreCpuSt_118 ctMemPreCpuSt_119 ctMemPreOut_118
    ctMemPreTap_118 1#1 0#1 ctMemDcMemEq_16 ctMemDcMemNeq_16
    ctMemExtMemEq_16 ctMemExtMemNeq_16
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_16
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32 0x3f5#10 0x60003020#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_118) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_16 0#1
      (VexCoreOut.unpack ctMemPreOut_118) hBus
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_16
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32 0x3f5#10 0x60003020#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_118) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_16 0#1
      (VexCoreOut.unpack ctMemPreOut_118) hBus

private theorem ctMemPre_cycle_119 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 119 ctMemPreTap_119 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 119 ctMemPreTap_119 0#1 0#1 := by
  have hBus : checkBusWr 0x60001fd4#32 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_119) = true := by kernel_rfl
  refine ctPre_mk_both 119 ctMemPreCpuSt_119 ctMemPreCpuSt_120 ctMemPreOut_119
    ctMemPreTap_119 0#1 0#1 ctMemDcMemEq_17 ctMemDcMemNeq_17
    ctMemExtMemEq_16 ctMemExtMemNeq_16
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_119) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_16 0#1 0x60001fd4#32 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_119) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_119) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_16 0#1 0x60001fd4#32 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_119) hBus

private theorem ctMemPre_cycle_120 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 120 ctMemPreTap_120 0#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 120 ctMemPreTap_120 0#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_120) = true := by kernel_rfl
  refine ctPre_mk_both 120 ctMemPreCpuSt_120 ctMemPreCpuSt_121 ctMemPreOut_120
    ctMemPreTap_120 0#1 0#1 ctMemDcMemEq_17 ctMemDcMemNeq_17
    ctMemExtMemEq_17 ctMemExtMemNeq_17
    0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32 1#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_120) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 1#1
      (VexCoreOut.unpack ctMemPreOut_120) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0341228302512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_120) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 1#1
      (VexCoreOut.unpack ctMemPreOut_120) hBus

private theorem ctMemPre_cycle_121 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 121 ctMemPreTap_121 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 121 ctMemPreTap_121 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_121) = true := by kernel_rfl
  refine ctPre_mk_both 121 ctMemPreCpuSt_121 ctMemPreCpuSt_122 ctMemPreOut_121
    ctMemPreTap_121 0#1 1#1 ctMemDcMemEq_17 ctMemDcMemNeq_17
    ctMemExtMemEq_17 ctMemExtMemNeq_17
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_121) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemPreOut_121) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemPreOut_121) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemPreOut_121) hBus

private theorem ctMemPre_cycle_122 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 122 ctMemPreTap_122 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 122 ctMemPreTap_122 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_122) = true := by kernel_rfl
  refine ctPre_mk_both 122 ctMemPreCpuSt_122 ctMemPreCpuSt_123 ctMemPreOut_122
    ctMemPreTap_122 1#1 0#1 ctMemDcMemEq_17 ctMemDcMemNeq_17
    ctMemExtMemEq_17 ctMemExtMemNeq_17
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_122) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemPreOut_122) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_122) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemPreOut_122) hBus

private theorem ctMemPre_cycle_123 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 123 ctMemPreTap_123 1#1 0#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 123 ctMemPreTap_123 1#1 0#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_123) = true := by kernel_rfl
  refine ctPre_mk_both 123 ctMemPreCpuSt_123 ctMemPreCpuSt_124 ctMemPreOut_123
    ctMemPreTap_123 1#1 0#1 ctMemDcMemEq_17 ctMemDcMemNeq_17
    ctMemExtMemEq_17 ctMemExtMemNeq_17
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003020#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003020#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_123) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemPreOut_123) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003020#32
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_123) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemPreOut_123) hBus

private theorem ctMemPre_cycle_124 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 124 ctMemPreTap_124 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 124 ctMemPreTap_124 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_124) = true := by kernel_rfl
  refine ctPre_mk_both 124 ctMemPreCpuSt_124 ctMemPreCpuSt_125 ctMemPreOut_124
    ctMemPreTap_124 0#1 1#1 ctMemDcMemEq_17 ctMemDcMemNeq_17
    ctMemExtMemEq_17 ctMemExtMemNeq_17
    0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003020#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003020#32
      0x0073633300839393#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_124) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemPreOut_124) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0012c3830002c303#64 0x180001#22 0x180005#22 0x60003020#32
      0x0073633300839393#64 0x180001#22 0x180005#22 0x60003020#32
      (VexCoreOut.unpack ctMemPreOut_124) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemPreOut_124) hBus

private theorem ctMemPre_cycle_125 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 125 ctMemPreTap_125 0#1 1#1 ∧
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 125 ctMemPreTap_125 0#1 1#1 := by
  have hBus : checkBusNoWr (VexCoreOut.unpack ctMemPreOut_125) = true := by kernel_rfl
  refine ctPre_mk_both 125 ctMemPreCpuSt_125 ctMemPreCpuSt_126 ctMemPreOut_125
    ctMemPreTap_125 0#1 1#1 ctMemDcMemEq_17 ctMemDcMemNeq_17
    ctMemExtMemEq_17 ctMemExtMemNeq_17
    0x0073633300839393#64 0x180001#22 0x180005#22 0x60003020#32 0#1
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (ctAbsPc_ne_of_check (by kernel_rfl)) ?_ ?_ ?_ ?_
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0073633300839393#64 0x180001#22 0x180005#22 0x60003020#32
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemPreOut_125) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemPreOut_125) hBus
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0073633300839393#64 0x180001#22 0x180005#22 0x60003020#32
      0x0073633300839393#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemPreOut_125) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemPreOut_125) hBus

theorem ctMemPre1_all (t : Nat) (hlo : 63 ≤ t) (hhi : t < 126) :
    CtCycleStep ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq addMulRa t ∧
    CtCycleStep ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq addMulRa t := by
  have hEq : t = 63 + (t - 63) := by omega
  have hLt : t - 63 < 63 := by omega
  rw [hEq]
  generalize t - 63 = k at hLt ⊢
  match k, hLt with
  | 0, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_63.1⟩, ⟨_, _, _, ctMemPre_cycle_63.2⟩⟩
  | 1, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_64.1⟩, ⟨_, _, _, ctMemPre_cycle_64.2⟩⟩
  | 2, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_65.1⟩, ⟨_, _, _, ctMemPre_cycle_65.2⟩⟩
  | 3, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_66.1⟩, ⟨_, _, _, ctMemPre_cycle_66.2⟩⟩
  | 4, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_67.1⟩, ⟨_, _, _, ctMemPre_cycle_67.2⟩⟩
  | 5, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_68.1⟩, ⟨_, _, _, ctMemPre_cycle_68.2⟩⟩
  | 6, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_69.1⟩, ⟨_, _, _, ctMemPre_cycle_69.2⟩⟩
  | 7, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_70.1⟩, ⟨_, _, _, ctMemPre_cycle_70.2⟩⟩
  | 8, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_71.1⟩, ⟨_, _, _, ctMemPre_cycle_71.2⟩⟩
  | 9, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_72.1⟩, ⟨_, _, _, ctMemPre_cycle_72.2⟩⟩
  | 10, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_73.1⟩, ⟨_, _, _, ctMemPre_cycle_73.2⟩⟩
  | 11, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_74.1⟩, ⟨_, _, _, ctMemPre_cycle_74.2⟩⟩
  | 12, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_75.1⟩, ⟨_, _, _, ctMemPre_cycle_75.2⟩⟩
  | 13, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_76.1⟩, ⟨_, _, _, ctMemPre_cycle_76.2⟩⟩
  | 14, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_77.1⟩, ⟨_, _, _, ctMemPre_cycle_77.2⟩⟩
  | 15, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_78.1⟩, ⟨_, _, _, ctMemPre_cycle_78.2⟩⟩
  | 16, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_79.1⟩, ⟨_, _, _, ctMemPre_cycle_79.2⟩⟩
  | 17, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_80.1⟩, ⟨_, _, _, ctMemPre_cycle_80.2⟩⟩
  | 18, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_81.1⟩, ⟨_, _, _, ctMemPre_cycle_81.2⟩⟩
  | 19, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_82.1⟩, ⟨_, _, _, ctMemPre_cycle_82.2⟩⟩
  | 20, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_83.1⟩, ⟨_, _, _, ctMemPre_cycle_83.2⟩⟩
  | 21, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_84.1⟩, ⟨_, _, _, ctMemPre_cycle_84.2⟩⟩
  | 22, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_85.1⟩, ⟨_, _, _, ctMemPre_cycle_85.2⟩⟩
  | 23, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_86.1⟩, ⟨_, _, _, ctMemPre_cycle_86.2⟩⟩
  | 24, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_87.1⟩, ⟨_, _, _, ctMemPre_cycle_87.2⟩⟩
  | 25, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_88.1⟩, ⟨_, _, _, ctMemPre_cycle_88.2⟩⟩
  | 26, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_89.1⟩, ⟨_, _, _, ctMemPre_cycle_89.2⟩⟩
  | 27, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_90.1⟩, ⟨_, _, _, ctMemPre_cycle_90.2⟩⟩
  | 28, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_91.1⟩, ⟨_, _, _, ctMemPre_cycle_91.2⟩⟩
  | 29, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_92.1⟩, ⟨_, _, _, ctMemPre_cycle_92.2⟩⟩
  | 30, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_93.1⟩, ⟨_, _, _, ctMemPre_cycle_93.2⟩⟩
  | 31, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_94.1⟩, ⟨_, _, _, ctMemPre_cycle_94.2⟩⟩
  | 32, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_95.1⟩, ⟨_, _, _, ctMemPre_cycle_95.2⟩⟩
  | 33, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_96.1⟩, ⟨_, _, _, ctMemPre_cycle_96.2⟩⟩
  | 34, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_97.1⟩, ⟨_, _, _, ctMemPre_cycle_97.2⟩⟩
  | 35, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_98.1⟩, ⟨_, _, _, ctMemPre_cycle_98.2⟩⟩
  | 36, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_99.1⟩, ⟨_, _, _, ctMemPre_cycle_99.2⟩⟩
  | 37, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_100.1⟩, ⟨_, _, _, ctMemPre_cycle_100.2⟩⟩
  | 38, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_101.1⟩, ⟨_, _, _, ctMemPre_cycle_101.2⟩⟩
  | 39, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_102.1⟩, ⟨_, _, _, ctMemPre_cycle_102.2⟩⟩
  | 40, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_103.1⟩, ⟨_, _, _, ctMemPre_cycle_103.2⟩⟩
  | 41, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_104.1⟩, ⟨_, _, _, ctMemPre_cycle_104.2⟩⟩
  | 42, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_105.1⟩, ⟨_, _, _, ctMemPre_cycle_105.2⟩⟩
  | 43, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_106.1⟩, ⟨_, _, _, ctMemPre_cycle_106.2⟩⟩
  | 44, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_107.1⟩, ⟨_, _, _, ctMemPre_cycle_107.2⟩⟩
  | 45, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_108.1⟩, ⟨_, _, _, ctMemPre_cycle_108.2⟩⟩
  | 46, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_109.1⟩, ⟨_, _, _, ctMemPre_cycle_109.2⟩⟩
  | 47, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_110.1⟩, ⟨_, _, _, ctMemPre_cycle_110.2⟩⟩
  | 48, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_111.1⟩, ⟨_, _, _, ctMemPre_cycle_111.2⟩⟩
  | 49, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_112.1⟩, ⟨_, _, _, ctMemPre_cycle_112.2⟩⟩
  | 50, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_113.1⟩, ⟨_, _, _, ctMemPre_cycle_113.2⟩⟩
  | 51, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_114.1⟩, ⟨_, _, _, ctMemPre_cycle_114.2⟩⟩
  | 52, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_115.1⟩, ⟨_, _, _, ctMemPre_cycle_115.2⟩⟩
  | 53, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_116.1⟩, ⟨_, _, _, ctMemPre_cycle_116.2⟩⟩
  | 54, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_117.1⟩, ⟨_, _, _, ctMemPre_cycle_117.2⟩⟩
  | 55, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_118.1⟩, ⟨_, _, _, ctMemPre_cycle_118.2⟩⟩
  | 56, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_119.1⟩, ⟨_, _, _, ctMemPre_cycle_119.2⟩⟩
  | 57, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_120.1⟩, ⟨_, _, _, ctMemPre_cycle_120.2⟩⟩
  | 58, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_121.1⟩, ⟨_, _, _, ctMemPre_cycle_121.2⟩⟩
  | 59, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_122.1⟩, ⟨_, _, _, ctMemPre_cycle_122.2⟩⟩
  | 60, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_123.1⟩, ⟨_, _, _, ctMemPre_cycle_123.2⟩⟩
  | 61, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_124.1⟩, ⟨_, _, _, ctMemPre_cycle_124.2⟩⟩
  | 62, _ => exact ⟨⟨_, _, _, ctMemPre_cycle_125.1⟩, ⟨_, _, _, ctMemPre_cycle_125.2⟩⟩
  | _ + 63, h => omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
