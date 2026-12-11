/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessCommon
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import Lean

/-!
# Kernel-Checked 41-Cycle Trace Shard for `addMul32(6, 7, 0)` (Run A)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessAddMulA`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core

local elab "kernel_rfl" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (α, lhs, _) := ty.consumeMData.eq? | throwError "kernel_rfl: expected Eq, got {ty}"
  let u ← Lean.Meta.getLevel α
  g.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [u]) α lhs)

public section

private theorem addMulA_cycle_0 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 0 addMulTap_0 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_0
      0x0000000000000000#64 0x000000#22 0x000000#22 0x00000000#32
      0x00112a23fe010113#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_0) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_0 0#1
      (VexCoreOut.unpack addMulOut_0) (by kernel_rfl)

private theorem addMulA_cycle_1 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 1 addMulTap_1 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_0
      0x00112a23fe010113#64 0x180001#22 0x000000#22 0x00000000#32
      0x00112a23fe010113#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_1) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_0 0#1
      (VexCoreOut.unpack addMulOut_1) (by kernel_rfl)

private theorem addMulA_cycle_2 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 2 addMulTap_2 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_0
      0x00112a23fe010113#64 0x180001#22 0x000000#22 0x00000000#32
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_2) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_0 0#1
      (VexCoreOut.unpack addMulOut_2) (by kernel_rfl)

private theorem addMulA_cycle_3 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 3 addMulTap_3 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_0
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_3) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_0 0#1
      (VexCoreOut.unpack addMulOut_3) (by kernel_rfl)

private theorem addMulA_cycle_4 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 4 addMulTap_4 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_0
      0x00b1222300a12023#64 0x180001#22 0x000000#22 0x00000000#32
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_4) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_0 0#1
      (VexCoreOut.unpack addMulOut_4) (by kernel_rfl)

private theorem addMulA_cycle_5 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 5 addMulTap_5 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_0
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_5) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_0 0#1
      (VexCoreOut.unpack addMulOut_5) (by kernel_rfl)

private theorem addMulA_cycle_6 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 6 addMulTap_6 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 addMulRams0 addMulDcMem0_0
      0x0001228300c12423#64 0x180001#22 0x180005#22 0x00000000#32 0x3fd#10 0x60001000#32
      0x026282b300412303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_6) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_0 0#1
      (VexCoreOut.unpack addMulOut_6) (by kernel_rfl)

private theorem addMulA_cycle_7 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 7 addMulTap_7 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 addMulRams0 addMulDcMem0_1
      0x026282b300412303#64 0x180001#22 0x180005#22 0x00000000#32 0x3f8#10 0x00000006#32
      0x026282b300412303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_7) (by kernel_rfl)
  · exact traceBusEnv_step_wr addMulCodeMem addMulExtMem_0 0#1 0x60001ff4#32 0x60001000#32
      (VexCoreOut.unpack addMulOut_7) (by kernel_rfl)

private theorem addMulA_cycle_8 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 8 addMulTap_8 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 addMulRams0 addMulDcMem0_2
      0x026282b300412303#64 0x180001#22 0x180005#22 0x00000000#32 0x3f9#10 0x00000007#32
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000006#32
      (VexCoreOut.unpack addMulOut_8) (by kernel_rfl)
  · exact traceBusEnv_step_wr addMulCodeMem addMulExtMem_1 1#1 0x60001fe0#32 0x00000006#32
      (VexCoreOut.unpack addMulOut_8) (by kernel_rfl)

private theorem addMulA_cycle_9 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 9 addMulTap_9 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 addMulRams0 addMulDcMem0_3
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000006#32 0x3fa#10 0x00000000#32
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000007#32
      (VexCoreOut.unpack addMulOut_9) (by kernel_rfl)
  · exact traceBusEnv_step_wr addMulCodeMem addMulExtMem_2 1#1 0x60001fe4#32 0x00000007#32
      (VexCoreOut.unpack addMulOut_9) (by kernel_rfl)

private theorem addMulA_cycle_10 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 10 addMulTap_10 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_4
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000007#32
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000007#32
      (VexCoreOut.unpack addMulOut_10) (by kernel_rfl)
  · exact traceBusEnv_step_wr addMulCodeMem addMulExtMem_3 1#1 0x60001fe8#32 0x00000000#32
      (VexCoreOut.unpack addMulOut_10) (by kernel_rfl)

private theorem addMulA_cycle_11 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 11 addMulTap_11 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_4
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000007#32
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000007#32
      (VexCoreOut.unpack addMulOut_11) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_4 1#1
      (VexCoreOut.unpack addMulOut_11) (by kernel_rfl)

private theorem addMulA_cycle_12 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 12 addMulTap_12 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_4
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000007#32
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000007#32
      (VexCoreOut.unpack addMulOut_12) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_4 0#1
      (VexCoreOut.unpack addMulOut_12) (by kernel_rfl)

private theorem addMulA_cycle_13 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 13 addMulTap_13 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_4
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000007#32
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000007#32
      (VexCoreOut.unpack addMulOut_13) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_4 0#1
      (VexCoreOut.unpack addMulOut_13) (by kernel_rfl)

private theorem addMulA_cycle_14 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 14 addMulTap_14 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_4
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000007#32
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000007#32
      (VexCoreOut.unpack addMulOut_14) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_4 0#1
      (VexCoreOut.unpack addMulOut_14) (by kernel_rfl)

private theorem addMulA_cycle_15 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 15 addMulTap_15 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_4
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000007#32
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_15) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_4 0#1
      (VexCoreOut.unpack addMulOut_15) (by kernel_rfl)

private theorem addMulA_cycle_16 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 16 addMulTap_16 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_4
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_16) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_4 0#1
      (VexCoreOut.unpack addMulOut_16) (by kernel_rfl)

private theorem addMulA_cycle_17 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 17 addMulTap_17 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 addMulRams0 addMulDcMem0_4
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000000#32 0x3fb#10 0x0000002a#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_17) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_4 0#1
      (VexCoreOut.unpack addMulOut_17) (by kernel_rfl)

private theorem addMulA_cycle_18 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 18 addMulTap_18 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_5
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000000#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_18) (by kernel_rfl)
  · exact traceBusEnv_step_wr addMulCodeMem addMulExtMem_4 0#1 0x60001fec#32 0x0000002a#32
      (VexCoreOut.unpack addMulOut_18) (by kernel_rfl)

private theorem addMulA_cycle_19 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 19 addMulTap_19 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_5
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000000#32
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_19) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_5 1#1
      (VexCoreOut.unpack addMulOut_19) (by kernel_rfl)

private theorem addMulA_cycle_20 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 20 addMulTap_20 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_5
      0x00c1228300512623#64 0x180001#22 0x180005#22 0x00000000#32
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_20) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_5 0#1
      (VexCoreOut.unpack addMulOut_20) (by kernel_rfl)

private theorem addMulA_cycle_21 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 21 addMulTap_21 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_5
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000000#32
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_21) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_5 0#1
      (VexCoreOut.unpack addMulOut_21) (by kernel_rfl)

private theorem addMulA_cycle_22 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 22 addMulTap_22 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_5
      0x006282b300812303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x0000002a#32
      (VexCoreOut.unpack addMulOut_22) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_5 0#1
      (VexCoreOut.unpack addMulOut_22) (by kernel_rfl)

private theorem addMulA_cycle_23 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 23 addMulTap_23 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_5
      0x0101250300512823#64 0x180001#22 0x180005#22 0x0000002a#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_23) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_5 0#1
      (VexCoreOut.unpack addMulOut_23) (by kernel_rfl)

private theorem addMulA_cycle_24 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 24 addMulTap_24 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_5
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000000#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_24) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_5 0#1
      (VexCoreOut.unpack addMulOut_24) (by kernel_rfl)

private theorem addMulA_cycle_25 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 25 addMulTap_25 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_5
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000000#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_25) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_5 0#1
      (VexCoreOut.unpack addMulOut_25) (by kernel_rfl)

private theorem addMulA_cycle_26 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 26 addMulTap_26 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_5
      0x0101250300512823#64 0x180001#22 0x180005#22 0x00000000#32
      0x0201011301412083#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_26) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_5 0#1
      (VexCoreOut.unpack addMulOut_26) (by kernel_rfl)

private theorem addMulA_cycle_27 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 27 addMulTap_27 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_5
      0x0201011301412083#64 0x180001#22 0x180005#22 0x00000000#32
      0x0201011301412083#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_27) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_5 0#1
      (VexCoreOut.unpack addMulOut_27) (by kernel_rfl)

private theorem addMulA_cycle_28 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 28 addMulTap_28 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_5
      0x0201011301412083#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000000000008067#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack addMulOut_28) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_5 0#1
      (VexCoreOut.unpack addMulOut_28) (by kernel_rfl)

private theorem addMulA_cycle_29 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 29 addMulTap_29 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 addMulRams0 addMulDcMem0_5
      0x0000000000008067#64 0x180001#22 0x180005#22 0x00000000#32 0x3fc#10 0x0000002a#32
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulOut_29) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_5 0#1
      (VexCoreOut.unpack addMulOut_29) (by kernel_rfl)

private theorem addMulA_cycle_30 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 30 addMulTap_30 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_6
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulOut_30) (by kernel_rfl)
  · exact traceBusEnv_step_wr addMulCodeMem addMulExtMem_5 0#1 0x60001ff0#32 0x0000002a#32
      (VexCoreOut.unpack addMulOut_30) (by kernel_rfl)

private theorem addMulA_cycle_31 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 31 addMulTap_31 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_6
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x0101250300512823#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulOut_31) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_6 1#1
      (VexCoreOut.unpack addMulOut_31) (by kernel_rfl)

private theorem addMulA_cycle_32 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 32 addMulTap_32 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_6
      0x0101250300512823#64 0x180001#22 0x180005#22 0x60001000#32
      0x0201011301412083#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulOut_32) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_6 0#1
      (VexCoreOut.unpack addMulOut_32) (by kernel_rfl)

private theorem addMulA_cycle_33 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 33 addMulTap_33 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_6
      0x0201011301412083#64 0x180001#22 0x180005#22 0x60001000#32
      0x0201011301412083#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulOut_33) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_6 0#1
      (VexCoreOut.unpack addMulOut_33) (by kernel_rfl)

private theorem addMulA_cycle_34 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 34 addMulTap_34 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_6
      0x0201011301412083#64 0x180001#22 0x180005#22 0x60001000#32
      0x0000000000008067#64 0x180001#22 0x180005#22 0x0000002a#32
      (VexCoreOut.unpack addMulOut_34) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_6 0#1
      (VexCoreOut.unpack addMulOut_34) (by kernel_rfl)

private theorem addMulA_cycle_35 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 35 addMulTap_35 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_6
      0x0000000000008067#64 0x180001#22 0x180005#22 0x0000002a#32
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulOut_35) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_6 0#1
      (VexCoreOut.unpack addMulOut_35) (by kernel_rfl)

private theorem addMulA_cycle_36 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 36 addMulTap_36 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_6
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulOut_36) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_6 0#1
      (VexCoreOut.unpack addMulOut_36) (by kernel_rfl)

private theorem addMulA_cycle_37 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 37 addMulTap_37 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_6
      0x0000000000008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x0000000000000000#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulOut_37) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_6 0#1
      (VexCoreOut.unpack addMulOut_37) (by kernel_rfl)

private theorem addMulA_cycle_38 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 38 addMulTap_38 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_6
      0x0000000000000000#64 0x180001#22 0x180005#22 0x60001000#32
      0x0000000000000000#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulOut_38) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_6 0#1
      (VexCoreOut.unpack addMulOut_38) (by kernel_rfl)

private theorem addMulA_cycle_39 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 39 addMulTap_39 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_6
      0x0000000000000000#64 0x180001#22 0x180005#22 0x60001000#32
      0x00112a23fe010113#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulOut_39) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_6 0#1
      (VexCoreOut.unpack addMulOut_39) (by kernel_rfl)

private theorem addMulA_cycle_40 :
    CtCycleStepOk addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa 40 addMulTap_40 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr addMulRams0 addMulDcMem0_6
      0x00112a23fe010113#64 0x180001#22 0x180005#22 0x60001000#32
      0x00112a23fe010113#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack addMulOut_40) (by kernel_rfl)
  · exact traceBusEnv_step_noWr addMulCodeMem addMulExtMem_6 0#1
      (VexCoreOut.unpack addMulOut_40) (by kernel_rfl)

theorem addMulA_cycle_all (t : Nat) (ht : t < addMulCycles) :
    CtCycleStep addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace
      addMulRa t := by
  match t, ht with
  | 0, _ => exact ⟨_, _, _, addMulA_cycle_0⟩
  | 1, _ => exact ⟨_, _, _, addMulA_cycle_1⟩
  | 2, _ => exact ⟨_, _, _, addMulA_cycle_2⟩
  | 3, _ => exact ⟨_, _, _, addMulA_cycle_3⟩
  | 4, _ => exact ⟨_, _, _, addMulA_cycle_4⟩
  | 5, _ => exact ⟨_, _, _, addMulA_cycle_5⟩
  | 6, _ => exact ⟨_, _, _, addMulA_cycle_6⟩
  | 7, _ => exact ⟨_, _, _, addMulA_cycle_7⟩
  | 8, _ => exact ⟨_, _, _, addMulA_cycle_8⟩
  | 9, _ => exact ⟨_, _, _, addMulA_cycle_9⟩
  | 10, _ => exact ⟨_, _, _, addMulA_cycle_10⟩
  | 11, _ => exact ⟨_, _, _, addMulA_cycle_11⟩
  | 12, _ => exact ⟨_, _, _, addMulA_cycle_12⟩
  | 13, _ => exact ⟨_, _, _, addMulA_cycle_13⟩
  | 14, _ => exact ⟨_, _, _, addMulA_cycle_14⟩
  | 15, _ => exact ⟨_, _, _, addMulA_cycle_15⟩
  | 16, _ => exact ⟨_, _, _, addMulA_cycle_16⟩
  | 17, _ => exact ⟨_, _, _, addMulA_cycle_17⟩
  | 18, _ => exact ⟨_, _, _, addMulA_cycle_18⟩
  | 19, _ => exact ⟨_, _, _, addMulA_cycle_19⟩
  | 20, _ => exact ⟨_, _, _, addMulA_cycle_20⟩
  | 21, _ => exact ⟨_, _, _, addMulA_cycle_21⟩
  | 22, _ => exact ⟨_, _, _, addMulA_cycle_22⟩
  | 23, _ => exact ⟨_, _, _, addMulA_cycle_23⟩
  | 24, _ => exact ⟨_, _, _, addMulA_cycle_24⟩
  | 25, _ => exact ⟨_, _, _, addMulA_cycle_25⟩
  | 26, _ => exact ⟨_, _, _, addMulA_cycle_26⟩
  | 27, _ => exact ⟨_, _, _, addMulA_cycle_27⟩
  | 28, _ => exact ⟨_, _, _, addMulA_cycle_28⟩
  | 29, _ => exact ⟨_, _, _, addMulA_cycle_29⟩
  | 30, _ => exact ⟨_, _, _, addMulA_cycle_30⟩
  | 31, _ => exact ⟨_, _, _, addMulA_cycle_31⟩
  | 32, _ => exact ⟨_, _, _, addMulA_cycle_32⟩
  | 33, _ => exact ⟨_, _, _, addMulA_cycle_33⟩
  | 34, _ => exact ⟨_, _, _, addMulA_cycle_34⟩
  | 35, _ => exact ⟨_, _, _, addMulA_cycle_35⟩
  | 36, _ => exact ⟨_, _, _, addMulA_cycle_36⟩
  | 37, _ => exact ⟨_, _, _, addMulA_cycle_37⟩
  | 38, _ => exact ⟨_, _, _, addMulA_cycle_38⟩
  | 39, _ => exact ⟨_, _, _, addMulA_cycle_39⟩
  | 40, _ => exact ⟨_, _, _, addMulA_cycle_40⟩
  | _ + 41, h => dsimp only [addMulCycles] at h; omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
