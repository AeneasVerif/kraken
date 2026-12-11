/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceEq
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import Lean

/-!
# Kernel-Checked Cycles `126..183` for `ctMemEqual32(1)` (Eq)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemEq0`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge

local elab "kernel_rfl" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (α, lhs, _) := ty.consumeMData.eq? | throwError "kernel_rfl: expected Eq, got {ty}"
  let u ← Lean.Meta.getLevel α
  g.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [u]) α lhs)

public section

private theorem ctMemEq_cycle_126 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 126 ctMemEqTap_126 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_126) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_126) (by kernel_rfl)

private theorem ctMemEq_cycle_127 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 127 ctMemEqTap_127 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_127) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_127) (by kernel_rfl)

private theorem ctMemEq_cycle_128 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 128 ctMemEqTap_128 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0073633300839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_128) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_128) (by kernel_rfl)

private theorem ctMemEq_cycle_129 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 129 ctMemEqTap_129 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_129) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_129) (by kernel_rfl)

private theorem ctMemEq_cycle_130 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 130 ctMemEqTap_130 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_130) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_130) (by kernel_rfl)

private theorem ctMemEq_cycle_131 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 131 ctMemEqTap_131 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x010393930022c383#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_131) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_131) (by kernel_rfl)

private theorem ctMemEq_cycle_132 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 132 ctMemEqTap_132 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_132) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_132) (by kernel_rfl)

private theorem ctMemEq_cycle_133 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 133 ctMemEqTap_133 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_133) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_133) (by kernel_rfl)

private theorem ctMemEq_cycle_134 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 134 ctMemEqTap_134 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_134) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_134) (by kernel_rfl)

private theorem ctMemEq_cycle_135 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 135 ctMemEqTap_135 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_135) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_135) (by kernel_rfl)

private theorem ctMemEq_cycle_136 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 136 ctMemEqTap_136 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0x12345678#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_136) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_136) (by kernel_rfl)

private theorem ctMemEq_cycle_137 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 137 ctMemEqTap_137 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_137) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_137) (by kernel_rfl)

private theorem ctMemEq_cycle_138 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 138 ctMemEqTap_138 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_138) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_138) (by kernel_rfl)

private theorem ctMemEq_cycle_139 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 139 ctMemEqTap_139 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_139) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_139) (by kernel_rfl)

private theorem ctMemEq_cycle_140 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 140 ctMemEqTap_140 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x007362b301839393#64 0x180001#22 0x18000d#22 0x12345678#32
      0x02c1228302512c23#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_140) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_140) (by kernel_rfl)

private theorem ctMemEq_cycle_141 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 141 ctMemEqTap_141 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x02c1228302512c23#64 0x180001#22 0x18000d#22 0x12345678#32
      0x02c1228302512c23#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_141) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_141) (by kernel_rfl)

private theorem ctMemEq_cycle_142 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 142 ctMemEqTap_142 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x02c1228302512c23#64 0x180001#22 0x18000d#22 0x12345678#32
      0x02c1228302512c23#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_142) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_142) (by kernel_rfl)

private theorem ctMemEq_cycle_143 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 143 ctMemEqTap_143 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x02c1228302512c23#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0062c2b303812303#64 0x180001#22 0x18000d#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_143) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_143) (by kernel_rfl)

private theorem ctMemEq_cycle_144 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 144 ctMemEqTap_144 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0062c2b303812303#64 0x180001#22 0x18000d#22 0x12345678#32
      0x0062c2b303812303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_144) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_144) (by kernel_rfl)

private theorem ctMemEq_cycle_145 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 145 ctMemEqTap_145 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_17
      0x0062c2b303812303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_145) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_145) (by kernel_rfl)

private theorem ctMemEq_cycle_146 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 146 ctMemEqTap_146 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_17
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x12345678#32 0x3f6#10 0x12345678#32
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_146) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_17 0#1
      (VexCoreOut.unpack ctMemEqOut_146) (by kernel_rfl)

private theorem ctMemEq_cycle_147 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 147 ctMemEqTap_147 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_18
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_147) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_17 0#1 0x60001fd8#32 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_147) (by kernel_rfl)

private theorem ctMemEq_cycle_148 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 148 ctMemEqTap_148 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_18
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0062c2b303812303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_148) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_18 1#1
      (VexCoreOut.unpack ctMemEqOut_148) (by kernel_rfl)

private theorem ctMemEq_cycle_149 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 149 ctMemEqTap_149 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_18
      0x0062c2b303812303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0062c2b303812303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_149) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_18 0#1
      (VexCoreOut.unpack ctMemEqOut_149) (by kernel_rfl)

private theorem ctMemEq_cycle_150 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 150 ctMemEqTap_150 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_18
      0x0062c2b303812303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_150) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_18 0#1
      (VexCoreOut.unpack ctMemEqOut_150) (by kernel_rfl)

private theorem ctMemEq_cycle_151 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 151 ctMemEqTap_151 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_18
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_151) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_18 0#1
      (VexCoreOut.unpack ctMemEqOut_151) (by kernel_rfl)

private theorem ctMemEq_cycle_152 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 152 ctMemEqTap_152 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_18
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x12345678#32
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_152) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_18 0#1
      (VexCoreOut.unpack ctMemEqOut_152) (by kernel_rfl)

private theorem ctMemEq_cycle_153 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 153 ctMemEqTap_153 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_18
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x12345678#32
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_153) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_18 0#1
      (VexCoreOut.unpack ctMemEqOut_153) (by kernel_rfl)

private theorem ctMemEq_cycle_154 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 154 ctMemEqTap_154 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_18
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x12345678#32
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0x12345678#32
      (VexCoreOut.unpack ctMemEqOut_154) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_18 0#1
      (VexCoreOut.unpack ctMemEqOut_154) (by kernel_rfl)

private theorem ctMemEq_cycle_155 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 155 ctMemEqTap_155 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_18
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0x12345678#32
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_155) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_18 0#1
      (VexCoreOut.unpack ctMemEqOut_155) (by kernel_rfl)

private theorem ctMemEq_cycle_156 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 156 ctMemEqTap_156 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_18
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_156) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_18 0#1
      (VexCoreOut.unpack ctMemEqOut_156) (by kernel_rfl)

private theorem ctMemEq_cycle_157 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 157 ctMemEqTap_157 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_18
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32 0x3f7#10 0x00000000#32
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_157) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_18 0#1
      (VexCoreOut.unpack ctMemEqOut_157) (by kernel_rfl)

private theorem ctMemEq_cycle_158 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 158 ctMemEqTap_158 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_19
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_158) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_18 0#1 0x60001fdc#32 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_158) (by kernel_rfl)

private theorem ctMemEq_cycle_159 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 159 ctMemEqTap_159 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_19
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_159) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_19 1#1
      (VexCoreOut.unpack ctMemEqOut_159) (by kernel_rfl)

private theorem ctMemEq_cycle_160 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 160 ctMemEqTap_160 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_19
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_160) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_19 0#1
      (VexCoreOut.unpack ctMemEqOut_160) (by kernel_rfl)

private theorem ctMemEq_cycle_161 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 161 ctMemEqTap_161 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_19
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_161) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_19 0#1
      (VexCoreOut.unpack ctMemEqOut_161) (by kernel_rfl)

private theorem ctMemEq_cycle_162 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 162 ctMemEqTap_162 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_19
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_162) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_19 0#1
      (VexCoreOut.unpack ctMemEqOut_162) (by kernel_rfl)

private theorem ctMemEq_cycle_163 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 163 ctMemEqTap_163 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_19
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_163) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_19 0#1
      (VexCoreOut.unpack ctMemEqOut_163) (by kernel_rfl)

private theorem ctMemEq_cycle_164 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 164 ctMemEqTap_164 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_19
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_164) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_19 0#1
      (VexCoreOut.unpack ctMemEqOut_164) (by kernel_rfl)

private theorem ctMemEq_cycle_165 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 165 ctMemEqTap_165 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_19
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x006282b300100313#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_165) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_19 0#1
      (VexCoreOut.unpack ctMemEqOut_165) (by kernel_rfl)

private theorem ctMemEq_cycle_166 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 166 ctMemEqTap_166 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_19
      0x006282b300100313#64 0x180001#22 0x180005#22 0x00000000#32
      0x006282b300100313#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_166) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_19 0#1
      (VexCoreOut.unpack ctMemEqOut_166) (by kernel_rfl)

private theorem ctMemEq_cycle_167 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 167 ctMemEqTap_167 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_19
      0x006282b300100313#64 0x180001#22 0x180005#22 0x00000000#32
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_167) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_19 0#1
      (VexCoreOut.unpack ctMemEqOut_167) (by kernel_rfl)

private theorem ctMemEq_cycle_168 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 168 ctMemEqTap_168 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_19
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32 0x3f8#10 0x00000000#32
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_168) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_19 0#1
      (VexCoreOut.unpack ctMemEqOut_168) (by kernel_rfl)

private theorem ctMemEq_cycle_169 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 169 ctMemEqTap_169 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_20
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_169) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_19 0#1 0x60001fe0#32 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_169) (by kernel_rfl)

private theorem ctMemEq_cycle_170 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 170 ctMemEqTap_170 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_20
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_170) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_20 1#1
      (VexCoreOut.unpack ctMemEqOut_170) (by kernel_rfl)

private theorem ctMemEq_cycle_171 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 171 ctMemEqTap_171 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_20
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_171) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_20 0#1
      (VexCoreOut.unpack ctMemEqOut_171) (by kernel_rfl)

private theorem ctMemEq_cycle_172 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 172 ctMemEqTap_172 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_20
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_172) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_20 0#1
      (VexCoreOut.unpack ctMemEqOut_172) (by kernel_rfl)

private theorem ctMemEq_cycle_173 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 173 ctMemEqTap_173 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_20
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32 0x3f9#10 0x00000001#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_173) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_20 0#1
      (VexCoreOut.unpack ctMemEqOut_173) (by kernel_rfl)

private theorem ctMemEq_cycle_174 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 174 ctMemEqTap_174 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_21
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_174) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_20 0#1 0x60001fe4#32 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_174) (by kernel_rfl)

private theorem ctMemEq_cycle_175 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 175 ctMemEqTap_175 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_21
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_175) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_21 1#1
      (VexCoreOut.unpack ctMemEqOut_175) (by kernel_rfl)

private theorem ctMemEq_cycle_176 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 176 ctMemEqTap_176 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_21
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_176) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_21 0#1
      (VexCoreOut.unpack ctMemEqOut_176) (by kernel_rfl)

private theorem ctMemEq_cycle_177 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 177 ctMemEqTap_177 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_21
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_177) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_21 0#1
      (VexCoreOut.unpack ctMemEqOut_177) (by kernel_rfl)

private theorem ctMemEq_cycle_178 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 178 ctMemEqTap_178 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_21
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000001#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_178) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_21 0#1
      (VexCoreOut.unpack ctMemEqOut_178) (by kernel_rfl)

private theorem ctMemEq_cycle_179 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 179 ctMemEqTap_179 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_21
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000001#32
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_179) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_21 0#1
      (VexCoreOut.unpack ctMemEqOut_179) (by kernel_rfl)

private theorem ctMemEq_cycle_180 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 180 ctMemEqTap_180 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_21
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000001#32
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_180) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_21 0#1
      (VexCoreOut.unpack ctMemEqOut_180) (by kernel_rfl)

private theorem ctMemEq_cycle_181 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 181 ctMemEqTap_181 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_21
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_181) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_21 0#1
      (VexCoreOut.unpack ctMemEqOut_181) (by kernel_rfl)

private theorem ctMemEq_cycle_182 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 182 ctMemEqTap_182 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_21
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32 0x3fa#10 0x00000001#32
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_182) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_21 0#1
      (VexCoreOut.unpack ctMemEqOut_182) (by kernel_rfl)

private theorem ctMemEq_cycle_183 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 183 ctMemEqTap_183 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_22
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_183) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_21 0#1 0x60001fe8#32 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_183) (by kernel_rfl)

theorem ctMemEq0_all (t : Nat) (hlo : 126 ≤ t) (hhi : t < 184) :
    CtCycleStep ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa t := by
  have hEq : t = 126 + (t - 126) := by omega
  have hLt : t - 126 < 58 := by omega
  rw [hEq]
  generalize t - 126 = k at hLt ⊢
  match k, hLt with
  | 0, _ => exact ⟨_, _, _, ctMemEq_cycle_126⟩
  | 1, _ => exact ⟨_, _, _, ctMemEq_cycle_127⟩
  | 2, _ => exact ⟨_, _, _, ctMemEq_cycle_128⟩
  | 3, _ => exact ⟨_, _, _, ctMemEq_cycle_129⟩
  | 4, _ => exact ⟨_, _, _, ctMemEq_cycle_130⟩
  | 5, _ => exact ⟨_, _, _, ctMemEq_cycle_131⟩
  | 6, _ => exact ⟨_, _, _, ctMemEq_cycle_132⟩
  | 7, _ => exact ⟨_, _, _, ctMemEq_cycle_133⟩
  | 8, _ => exact ⟨_, _, _, ctMemEq_cycle_134⟩
  | 9, _ => exact ⟨_, _, _, ctMemEq_cycle_135⟩
  | 10, _ => exact ⟨_, _, _, ctMemEq_cycle_136⟩
  | 11, _ => exact ⟨_, _, _, ctMemEq_cycle_137⟩
  | 12, _ => exact ⟨_, _, _, ctMemEq_cycle_138⟩
  | 13, _ => exact ⟨_, _, _, ctMemEq_cycle_139⟩
  | 14, _ => exact ⟨_, _, _, ctMemEq_cycle_140⟩
  | 15, _ => exact ⟨_, _, _, ctMemEq_cycle_141⟩
  | 16, _ => exact ⟨_, _, _, ctMemEq_cycle_142⟩
  | 17, _ => exact ⟨_, _, _, ctMemEq_cycle_143⟩
  | 18, _ => exact ⟨_, _, _, ctMemEq_cycle_144⟩
  | 19, _ => exact ⟨_, _, _, ctMemEq_cycle_145⟩
  | 20, _ => exact ⟨_, _, _, ctMemEq_cycle_146⟩
  | 21, _ => exact ⟨_, _, _, ctMemEq_cycle_147⟩
  | 22, _ => exact ⟨_, _, _, ctMemEq_cycle_148⟩
  | 23, _ => exact ⟨_, _, _, ctMemEq_cycle_149⟩
  | 24, _ => exact ⟨_, _, _, ctMemEq_cycle_150⟩
  | 25, _ => exact ⟨_, _, _, ctMemEq_cycle_151⟩
  | 26, _ => exact ⟨_, _, _, ctMemEq_cycle_152⟩
  | 27, _ => exact ⟨_, _, _, ctMemEq_cycle_153⟩
  | 28, _ => exact ⟨_, _, _, ctMemEq_cycle_154⟩
  | 29, _ => exact ⟨_, _, _, ctMemEq_cycle_155⟩
  | 30, _ => exact ⟨_, _, _, ctMemEq_cycle_156⟩
  | 31, _ => exact ⟨_, _, _, ctMemEq_cycle_157⟩
  | 32, _ => exact ⟨_, _, _, ctMemEq_cycle_158⟩
  | 33, _ => exact ⟨_, _, _, ctMemEq_cycle_159⟩
  | 34, _ => exact ⟨_, _, _, ctMemEq_cycle_160⟩
  | 35, _ => exact ⟨_, _, _, ctMemEq_cycle_161⟩
  | 36, _ => exact ⟨_, _, _, ctMemEq_cycle_162⟩
  | 37, _ => exact ⟨_, _, _, ctMemEq_cycle_163⟩
  | 38, _ => exact ⟨_, _, _, ctMemEq_cycle_164⟩
  | 39, _ => exact ⟨_, _, _, ctMemEq_cycle_165⟩
  | 40, _ => exact ⟨_, _, _, ctMemEq_cycle_166⟩
  | 41, _ => exact ⟨_, _, _, ctMemEq_cycle_167⟩
  | 42, _ => exact ⟨_, _, _, ctMemEq_cycle_168⟩
  | 43, _ => exact ⟨_, _, _, ctMemEq_cycle_169⟩
  | 44, _ => exact ⟨_, _, _, ctMemEq_cycle_170⟩
  | 45, _ => exact ⟨_, _, _, ctMemEq_cycle_171⟩
  | 46, _ => exact ⟨_, _, _, ctMemEq_cycle_172⟩
  | 47, _ => exact ⟨_, _, _, ctMemEq_cycle_173⟩
  | 48, _ => exact ⟨_, _, _, ctMemEq_cycle_174⟩
  | 49, _ => exact ⟨_, _, _, ctMemEq_cycle_175⟩
  | 50, _ => exact ⟨_, _, _, ctMemEq_cycle_176⟩
  | 51, _ => exact ⟨_, _, _, ctMemEq_cycle_177⟩
  | 52, _ => exact ⟨_, _, _, ctMemEq_cycle_178⟩
  | 53, _ => exact ⟨_, _, _, ctMemEq_cycle_179⟩
  | 54, _ => exact ⟨_, _, _, ctMemEq_cycle_180⟩
  | 55, _ => exact ⟨_, _, _, ctMemEq_cycle_181⟩
  | 56, _ => exact ⟨_, _, _, ctMemEq_cycle_182⟩
  | 57, _ => exact ⟨_, _, _, ctMemEq_cycle_183⟩
  | _ + 58, h => omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
