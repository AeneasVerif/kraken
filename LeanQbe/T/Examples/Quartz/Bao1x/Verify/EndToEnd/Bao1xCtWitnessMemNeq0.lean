/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceNeq
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import Lean

/-!
# Kernel-Checked Cycles `126..183` for `ctMemEqual32(1)` (Neq)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemNeq0`)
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

private theorem ctMemNeq_cycle_126 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 126 ctMemNeqTap_126 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0073633300839393#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x0073633300839393#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_126) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_126) (by kernel_rfl)

private theorem ctMemNeq_cycle_127 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 127 ctMemNeqTap_127 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0073633300839393#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x0073633300839393#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_127) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_127) (by kernel_rfl)

private theorem ctMemNeq_cycle_128 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 128 ctMemNeqTap_128 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0073633300839393#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x010393930022c383#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_128) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_128) (by kernel_rfl)

private theorem ctMemNeq_cycle_129 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 129 ctMemNeqTap_129 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x010393930022c383#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x010393930022c383#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_129) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_129) (by kernel_rfl)

private theorem ctMemNeq_cycle_130 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 130 ctMemNeqTap_130 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x010393930022c383#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x010393930022c383#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_130) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_130) (by kernel_rfl)

private theorem ctMemNeq_cycle_131 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 131 ctMemNeqTap_131 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x010393930022c383#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_131) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_131) (by kernel_rfl)

private theorem ctMemNeq_cycle_132 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 132 ctMemNeqTap_132 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_132) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_132) (by kernel_rfl)

private theorem ctMemNeq_cycle_133 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 133 ctMemNeqTap_133 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_133) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_133) (by kernel_rfl)

private theorem ctMemNeq_cycle_134 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 134 ctMemNeqTap_134 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_134) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_134) (by kernel_rfl)

private theorem ctMemNeq_cycle_135 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 135 ctMemNeqTap_135 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_135) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_135) (by kernel_rfl)

private theorem ctMemNeq_cycle_136 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 136 ctMemNeqTap_136 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0032c38300736333#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_136) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_136) (by kernel_rfl)

private theorem ctMemNeq_cycle_137 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 137 ctMemNeqTap_137 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x007362b301839393#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_137) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_137) (by kernel_rfl)

private theorem ctMemNeq_cycle_138 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 138 ctMemNeqTap_138 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x007362b301839393#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_138) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_138) (by kernel_rfl)

private theorem ctMemNeq_cycle_139 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 139 ctMemNeqTap_139 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x007362b301839393#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x007362b301839393#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_139) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_139) (by kernel_rfl)

private theorem ctMemNeq_cycle_140 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 140 ctMemNeqTap_140 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x007362b301839393#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x02c1228302512c23#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_140) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_140) (by kernel_rfl)

private theorem ctMemNeq_cycle_141 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 141 ctMemNeqTap_141 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x02c1228302512c23#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x02c1228302512c23#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_141) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_141) (by kernel_rfl)

private theorem ctMemNeq_cycle_142 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 142 ctMemNeqTap_142 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x02c1228302512c23#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x02c1228302512c23#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_142) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_142) (by kernel_rfl)

private theorem ctMemNeq_cycle_143 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 143 ctMemNeqTap_143 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x02c1228302512c23#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x0062c2b303812303#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_143) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_143) (by kernel_rfl)

private theorem ctMemNeq_cycle_144 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 144 ctMemNeqTap_144 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0062c2b303812303#64 0x180001#22 0x18000d#22 0xdeadbeef#32
      0x0062c2b303812303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_144) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_144) (by kernel_rfl)

private theorem ctMemNeq_cycle_145 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 145 ctMemNeqTap_145 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0062c2b303812303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x12345678#32
      (VexCoreOut.unpack ctMemNeqOut_145) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_145) (by kernel_rfl)

private theorem ctMemNeq_cycle_146 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 146 ctMemNeqTap_146 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_17
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x12345678#32 0x3f6#10 0xdeadbeef#32
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_146) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_17 0#1
      (VexCoreOut.unpack ctMemNeqOut_146) (by kernel_rfl)

private theorem ctMemNeq_cycle_147 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 147 ctMemNeqTap_147 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_18
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_147) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_17 0#1 0x60001fd8#32 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_147) (by kernel_rfl)

private theorem ctMemNeq_cycle_148 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 148 ctMemNeqTap_148 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_18
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0062c2b303812303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_148) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_18 1#1
      (VexCoreOut.unpack ctMemNeqOut_148) (by kernel_rfl)

private theorem ctMemNeq_cycle_149 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 149 ctMemNeqTap_149 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_18
      0x0062c2b303812303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0062c2b303812303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_149) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_18 0#1
      (VexCoreOut.unpack ctMemNeqOut_149) (by kernel_rfl)

private theorem ctMemNeq_cycle_150 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 150 ctMemNeqTap_150 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_18
      0x0062c2b303812303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_150) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_18 0#1
      (VexCoreOut.unpack ctMemNeqOut_150) (by kernel_rfl)

private theorem ctMemNeq_cycle_151 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 151 ctMemNeqTap_151 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_18
      0x0181228302512e23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0181228302512e23#64 0x180001#22 0x180005#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_151) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_18 0#1
      (VexCoreOut.unpack ctMemNeqOut_151) (by kernel_rfl)

private theorem ctMemNeq_cycle_152 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 152 ctMemNeqTap_152 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_18
      0x0181228302512e23#64 0x180001#22 0x180005#22 0xdeadbeef#32
      0x0181228302512e23#64 0x180001#22 0x180005#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_152) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_18 0#1
      (VexCoreOut.unpack ctMemNeqOut_152) (by kernel_rfl)

private theorem ctMemNeq_cycle_153 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 153 ctMemNeqTap_153 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_18
      0x0181228302512e23#64 0x180001#22 0x180005#22 0xdeadbeef#32
      0x0181228302512e23#64 0x180001#22 0x180005#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_153) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_18 0#1
      (VexCoreOut.unpack ctMemNeqOut_153) (by kernel_rfl)

private theorem ctMemNeq_cycle_154 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 154 ctMemNeqTap_154 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_18
      0x0181228302512e23#64 0x180001#22 0x180005#22 0xdeadbeef#32
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0xdeadbeef#32
      (VexCoreOut.unpack ctMemNeqOut_154) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_18 0#1
      (VexCoreOut.unpack ctMemNeqOut_154) (by kernel_rfl)

private theorem ctMemNeq_cycle_155 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 155 ctMemNeqTap_155 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_18
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0xdeadbeef#32
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_155) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_18 0#1
      (VexCoreOut.unpack ctMemNeqOut_155) (by kernel_rfl)

private theorem ctMemNeq_cycle_156 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 156 ctMemNeqTap_156 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_18
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_156) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_18 0#1
      (VexCoreOut.unpack ctMemNeqOut_156) (by kernel_rfl)

private theorem ctMemNeq_cycle_157 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 157 ctMemNeqTap_157 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_18
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32 0x3f7#10 0xcc99e897#32
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_157) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_18 0#1
      (VexCoreOut.unpack ctMemNeqOut_157) (by kernel_rfl)

private theorem ctMemNeq_cycle_158 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 158 ctMemNeqTap_158 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_19
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_158) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_18 0#1 0x60001fdc#32 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_158) (by kernel_rfl)

private theorem ctMemNeq_cycle_159 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 159 ctMemNeqTap_159 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_19
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_159) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_19 1#1
      (VexCoreOut.unpack ctMemNeqOut_159) (by kernel_rfl)

private theorem ctMemNeq_cycle_160 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 160 ctMemNeqTap_160 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_19
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_160) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_19 0#1
      (VexCoreOut.unpack ctMemNeqOut_160) (by kernel_rfl)

private theorem ctMemNeq_cycle_161 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 161 ctMemNeqTap_161 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_19
      0x0062e2b303c12303#64 0x180001#22 0x180005#22 0x00000000#32
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_161) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_19 0#1
      (VexCoreOut.unpack ctMemNeqOut_161) (by kernel_rfl)

private theorem ctMemNeq_cycle_162 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 162 ctMemNeqTap_162 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_19
      0x0141228304512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x0141228304512023#64 0x180001#22 0x180005#22 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_162) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_19 0#1
      (VexCoreOut.unpack ctMemNeqOut_162) (by kernel_rfl)

private theorem ctMemNeq_cycle_163 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 163 ctMemNeqTap_163 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_19
      0x0141228304512023#64 0x180001#22 0x180005#22 0xcc99e897#32
      0x0141228304512023#64 0x180001#22 0x180005#22 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_163) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_19 0#1
      (VexCoreOut.unpack ctMemNeqOut_163) (by kernel_rfl)

private theorem ctMemNeq_cycle_164 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 164 ctMemNeqTap_164 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_19
      0x0141228304512023#64 0x180001#22 0x180005#22 0xcc99e897#32
      0x0141228304512023#64 0x180001#22 0x180005#22 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_164) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_19 0#1
      (VexCoreOut.unpack ctMemNeqOut_164) (by kernel_rfl)

private theorem ctMemNeq_cycle_165 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 165 ctMemNeqTap_165 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_19
      0x0141228304512023#64 0x180001#22 0x180005#22 0xcc99e897#32
      0x006282b300100313#64 0x180001#22 0x180005#22 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_165) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_19 0#1
      (VexCoreOut.unpack ctMemNeqOut_165) (by kernel_rfl)

private theorem ctMemNeq_cycle_166 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 166 ctMemNeqTap_166 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_19
      0x006282b300100313#64 0x180001#22 0x180005#22 0xcc99e897#32
      0x006282b300100313#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_166) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_19 0#1
      (VexCoreOut.unpack ctMemNeqOut_166) (by kernel_rfl)

private theorem ctMemNeq_cycle_167 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 167 ctMemNeqTap_167 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_19
      0x006282b300100313#64 0x180001#22 0x180005#22 0x00000000#32
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_167) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_19 0#1
      (VexCoreOut.unpack ctMemNeqOut_167) (by kernel_rfl)

private theorem ctMemNeq_cycle_168 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 168 ctMemNeqTap_168 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_19
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32 0x3f8#10 0xcc99e897#32
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_168) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_19 0#1
      (VexCoreOut.unpack ctMemNeqOut_168) (by kernel_rfl)

private theorem ctMemNeq_cycle_169 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 169 ctMemNeqTap_169 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_20
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_169) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_19 0#1 0x60001fe0#32 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_169) (by kernel_rfl)

private theorem ctMemNeq_cycle_170 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 170 ctMemNeqTap_170 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_20
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_170) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_20 1#1
      (VexCoreOut.unpack ctMemNeqOut_170) (by kernel_rfl)

private theorem ctMemNeq_cycle_171 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 171 ctMemNeqTap_171 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_20
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_171) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_20 0#1
      (VexCoreOut.unpack ctMemNeqOut_171) (by kernel_rfl)

private theorem ctMemNeq_cycle_172 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 172 ctMemNeqTap_172 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_20
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_172) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_20 0#1
      (VexCoreOut.unpack ctMemNeqOut_172) (by kernel_rfl)

private theorem ctMemNeq_cycle_173 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 173 ctMemNeqTap_173 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_20
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32 0x3f9#10 0x00000001#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_173) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_20 0#1
      (VexCoreOut.unpack ctMemNeqOut_173) (by kernel_rfl)

private theorem ctMemNeq_cycle_174 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 174 ctMemNeqTap_174 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_21
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_174) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_20 0#1 0x60001fe4#32 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_174) (by kernel_rfl)

private theorem ctMemNeq_cycle_175 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 175 ctMemNeqTap_175 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_21
      0x0441228304512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_175) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_21 1#1
      (VexCoreOut.unpack ctMemNeqOut_175) (by kernel_rfl)

private theorem ctMemNeq_cycle_176 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 176 ctMemNeqTap_176 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_21
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_176) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_21 0#1
      (VexCoreOut.unpack ctMemNeqOut_176) (by kernel_rfl)

private theorem ctMemNeq_cycle_177 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 177 ctMemNeqTap_177 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_21
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000000#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_177) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_21 0#1
      (VexCoreOut.unpack ctMemNeqOut_177) (by kernel_rfl)

private theorem ctMemNeq_cycle_178 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 178 ctMemNeqTap_178 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_21
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000001#32
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_178) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_21 0#1
      (VexCoreOut.unpack ctMemNeqOut_178) (by kernel_rfl)

private theorem ctMemNeq_cycle_179 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 179 ctMemNeqTap_179 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_21
      0x0401228304512423#64 0x180001#22 0x180005#22 0x00000001#32
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_179) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_21 0#1
      (VexCoreOut.unpack ctMemNeqOut_179) (by kernel_rfl)

private theorem ctMemNeq_cycle_180 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 180 ctMemNeqTap_180 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_21
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000001#32
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_180) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_21 0#1
      (VexCoreOut.unpack ctMemNeqOut_180) (by kernel_rfl)

private theorem ctMemNeq_cycle_181 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 181 ctMemNeqTap_181 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_21
      0x0481228304512623#64 0x180001#22 0x180005#22 0x00000000#32
      0x0481228304512623#64 0x180001#22 0x180005#22 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_181) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_21 0#1
      (VexCoreOut.unpack ctMemNeqOut_181) (by kernel_rfl)

private theorem ctMemNeq_cycle_182 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 182 ctMemNeqTap_182 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_21
      0x0481228304512623#64 0x180001#22 0x180005#22 0xcc99e897#32 0x3fa#10 0x00000001#32
      0x0481228304512623#64 0x180001#22 0x180005#22 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_182) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_21 0#1
      (VexCoreOut.unpack ctMemNeqOut_182) (by kernel_rfl)

private theorem ctMemNeq_cycle_183 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 183 ctMemNeqTap_183 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_22
      0x0481228304512623#64 0x180001#22 0x180005#22 0xcc99e897#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_183) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_21 0#1 0x60001fe8#32 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_183) (by kernel_rfl)

theorem ctMemNeq0_all (t : Nat) (hlo : 126 ≤ t) (hhi : t < 184) :
    CtCycleStep ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa t := by
  have hEq : t = 126 + (t - 126) := by omega
  have hLt : t - 126 < 58 := by omega
  rw [hEq]
  generalize t - 126 = k at hLt ⊢
  match k, hLt with
  | 0, _ => exact ⟨_, _, _, ctMemNeq_cycle_126⟩
  | 1, _ => exact ⟨_, _, _, ctMemNeq_cycle_127⟩
  | 2, _ => exact ⟨_, _, _, ctMemNeq_cycle_128⟩
  | 3, _ => exact ⟨_, _, _, ctMemNeq_cycle_129⟩
  | 4, _ => exact ⟨_, _, _, ctMemNeq_cycle_130⟩
  | 5, _ => exact ⟨_, _, _, ctMemNeq_cycle_131⟩
  | 6, _ => exact ⟨_, _, _, ctMemNeq_cycle_132⟩
  | 7, _ => exact ⟨_, _, _, ctMemNeq_cycle_133⟩
  | 8, _ => exact ⟨_, _, _, ctMemNeq_cycle_134⟩
  | 9, _ => exact ⟨_, _, _, ctMemNeq_cycle_135⟩
  | 10, _ => exact ⟨_, _, _, ctMemNeq_cycle_136⟩
  | 11, _ => exact ⟨_, _, _, ctMemNeq_cycle_137⟩
  | 12, _ => exact ⟨_, _, _, ctMemNeq_cycle_138⟩
  | 13, _ => exact ⟨_, _, _, ctMemNeq_cycle_139⟩
  | 14, _ => exact ⟨_, _, _, ctMemNeq_cycle_140⟩
  | 15, _ => exact ⟨_, _, _, ctMemNeq_cycle_141⟩
  | 16, _ => exact ⟨_, _, _, ctMemNeq_cycle_142⟩
  | 17, _ => exact ⟨_, _, _, ctMemNeq_cycle_143⟩
  | 18, _ => exact ⟨_, _, _, ctMemNeq_cycle_144⟩
  | 19, _ => exact ⟨_, _, _, ctMemNeq_cycle_145⟩
  | 20, _ => exact ⟨_, _, _, ctMemNeq_cycle_146⟩
  | 21, _ => exact ⟨_, _, _, ctMemNeq_cycle_147⟩
  | 22, _ => exact ⟨_, _, _, ctMemNeq_cycle_148⟩
  | 23, _ => exact ⟨_, _, _, ctMemNeq_cycle_149⟩
  | 24, _ => exact ⟨_, _, _, ctMemNeq_cycle_150⟩
  | 25, _ => exact ⟨_, _, _, ctMemNeq_cycle_151⟩
  | 26, _ => exact ⟨_, _, _, ctMemNeq_cycle_152⟩
  | 27, _ => exact ⟨_, _, _, ctMemNeq_cycle_153⟩
  | 28, _ => exact ⟨_, _, _, ctMemNeq_cycle_154⟩
  | 29, _ => exact ⟨_, _, _, ctMemNeq_cycle_155⟩
  | 30, _ => exact ⟨_, _, _, ctMemNeq_cycle_156⟩
  | 31, _ => exact ⟨_, _, _, ctMemNeq_cycle_157⟩
  | 32, _ => exact ⟨_, _, _, ctMemNeq_cycle_158⟩
  | 33, _ => exact ⟨_, _, _, ctMemNeq_cycle_159⟩
  | 34, _ => exact ⟨_, _, _, ctMemNeq_cycle_160⟩
  | 35, _ => exact ⟨_, _, _, ctMemNeq_cycle_161⟩
  | 36, _ => exact ⟨_, _, _, ctMemNeq_cycle_162⟩
  | 37, _ => exact ⟨_, _, _, ctMemNeq_cycle_163⟩
  | 38, _ => exact ⟨_, _, _, ctMemNeq_cycle_164⟩
  | 39, _ => exact ⟨_, _, _, ctMemNeq_cycle_165⟩
  | 40, _ => exact ⟨_, _, _, ctMemNeq_cycle_166⟩
  | 41, _ => exact ⟨_, _, _, ctMemNeq_cycle_167⟩
  | 42, _ => exact ⟨_, _, _, ctMemNeq_cycle_168⟩
  | 43, _ => exact ⟨_, _, _, ctMemNeq_cycle_169⟩
  | 44, _ => exact ⟨_, _, _, ctMemNeq_cycle_170⟩
  | 45, _ => exact ⟨_, _, _, ctMemNeq_cycle_171⟩
  | 46, _ => exact ⟨_, _, _, ctMemNeq_cycle_172⟩
  | 47, _ => exact ⟨_, _, _, ctMemNeq_cycle_173⟩
  | 48, _ => exact ⟨_, _, _, ctMemNeq_cycle_174⟩
  | 49, _ => exact ⟨_, _, _, ctMemNeq_cycle_175⟩
  | 50, _ => exact ⟨_, _, _, ctMemNeq_cycle_176⟩
  | 51, _ => exact ⟨_, _, _, ctMemNeq_cycle_177⟩
  | 52, _ => exact ⟨_, _, _, ctMemNeq_cycle_178⟩
  | 53, _ => exact ⟨_, _, _, ctMemNeq_cycle_179⟩
  | 54, _ => exact ⟨_, _, _, ctMemNeq_cycle_180⟩
  | 55, _ => exact ⟨_, _, _, ctMemNeq_cycle_181⟩
  | 56, _ => exact ⟨_, _, _, ctMemNeq_cycle_182⟩
  | 57, _ => exact ⟨_, _, _, ctMemNeq_cycle_183⟩
  | _ + 58, h => omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
