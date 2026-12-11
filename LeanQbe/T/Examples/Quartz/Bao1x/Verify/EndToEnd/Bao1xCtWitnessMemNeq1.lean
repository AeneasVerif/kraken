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
# Kernel-Checked Cycles `184..241` for `ctMemEqual32(1)` (Neq)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemNeq1`)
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

private theorem ctMemNeq_cycle_184 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 184 ctMemNeqTap_184 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_22
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0xcc99e897#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_184) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_22 1#1
      (VexCoreOut.unpack ctMemNeqOut_184) (by kernel_rfl)

private theorem ctMemNeq_cycle_185 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 185 ctMemNeqTap_185 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_22
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_185) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_22 0#1
      (VexCoreOut.unpack ctMemNeqOut_185) (by kernel_rfl)

private theorem ctMemNeq_cycle_186 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 186 ctMemNeqTap_186 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_22
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000001#32 0x3fb#10 0xcc99e897#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_186) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_22 0#1
      (VexCoreOut.unpack ctMemNeqOut_186) (by kernel_rfl)

private theorem ctMemNeq_cycle_187 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 187 ctMemNeqTap_187 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_23
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000001#32
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_187) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_22 0#1 0x60001fec#32 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_187) (by kernel_rfl)

private theorem ctMemNeq_cycle_188 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 188 ctMemNeqTap_188 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_23
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0x00000001#32
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_188) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_23 1#1
      (VexCoreOut.unpack ctMemNeqOut_188) (by kernel_rfl)

private theorem ctMemNeq_cycle_189 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 189 ctMemNeqTap_189 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_23
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_189) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_23 0#1
      (VexCoreOut.unpack ctMemNeqOut_189) (by kernel_rfl)

private theorem ctMemNeq_cycle_190 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 190 ctMemNeqTap_190 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_23
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0xcc99e897#32 0x3ed#10 0x00000001#32
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_190) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_23 0#1
      (VexCoreOut.unpack ctMemNeqOut_190) (by kernel_rfl)

private theorem ctMemNeq_cycle_191 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 191 ctMemNeqTap_191 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_24
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0xcc99e897#32
      0x0000000000000000#64 0x180001#22 0x180005#22 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_191) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_23 0#1 0x60001fb4#32 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_191) (by kernel_rfl)

private theorem ctMemNeq_cycle_192 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 192 ctMemNeqTap_192 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_24
      0x0000000000000000#64 0x180001#22 0x180005#22 0xcc99e897#32
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_192) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_24 1#1
      (VexCoreOut.unpack ctMemNeqOut_192) (by kernel_rfl)

private theorem ctMemNeq_cycle_193 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 193 ctMemNeqTap_193 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_24
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_193) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_24 0#1
      (VexCoreOut.unpack ctMemNeqOut_193) (by kernel_rfl)

private theorem ctMemNeq_cycle_194 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 194 ctMemNeqTap_194 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_24
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32 0x3ee#10 0xcc99e897#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_194) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_24 0#1
      (VexCoreOut.unpack ctMemNeqOut_194) (by kernel_rfl)

private theorem ctMemNeq_cycle_195 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 195 ctMemNeqTap_195 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_25
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000000#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_195) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_24 0#1 0x60001fb8#32 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_195) (by kernel_rfl)

private theorem ctMemNeq_cycle_196 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 196 ctMemNeqTap_196 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_25
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_196) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_25 1#1
      (VexCoreOut.unpack ctMemNeqOut_196) (by kernel_rfl)

private theorem ctMemNeq_cycle_197 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 197 ctMemNeqTap_197 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_25
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_197) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_25 0#1
      (VexCoreOut.unpack ctMemNeqOut_197) (by kernel_rfl)

private theorem ctMemNeq_cycle_198 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 198 ctMemNeqTap_198 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_25
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_198) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_25 0#1
      (VexCoreOut.unpack ctMemNeqOut_198) (by kernel_rfl)

private theorem ctMemNeq_cycle_199 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 199 ctMemNeqTap_199 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_25
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_199) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_25 0#1
      (VexCoreOut.unpack ctMemNeqOut_199) (by kernel_rfl)

private theorem ctMemNeq_cycle_200 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 200 ctMemNeqTap_200 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_25
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_200) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_25 0#1
      (VexCoreOut.unpack ctMemNeqOut_200) (by kernel_rfl)

private theorem ctMemNeq_cycle_201 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 201 ctMemNeqTap_201 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_25
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_201) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_25 0#1
      (VexCoreOut.unpack ctMemNeqOut_201) (by kernel_rfl)

private theorem ctMemNeq_cycle_202 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 202 ctMemNeqTap_202 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_25
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32 0x3ef#10 0x00000000#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_202) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_25 0#1
      (VexCoreOut.unpack ctMemNeqOut_202) (by kernel_rfl)

private theorem ctMemNeq_cycle_203 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 203 ctMemNeqTap_203 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_26
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_203) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_25 0#1 0x60001fbc#32 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_203) (by kernel_rfl)

private theorem ctMemNeq_cycle_204 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 204 ctMemNeqTap_204 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_26
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_204) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_26 1#1
      (VexCoreOut.unpack ctMemNeqOut_204) (by kernel_rfl)

private theorem ctMemNeq_cycle_205 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 205 ctMemNeqTap_205 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_26
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemNeqOut_205) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_26 0#1
      (VexCoreOut.unpack ctMemNeqOut_205) (by kernel_rfl)

private theorem ctMemNeq_cycle_206 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 206 ctMemNeqTap_206 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_26
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_206) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_26 0#1
      (VexCoreOut.unpack ctMemNeqOut_206) (by kernel_rfl)

private theorem ctMemNeq_cycle_207 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 207 ctMemNeqTap_207 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_26
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_207) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_26 0#1
      (VexCoreOut.unpack ctMemNeqOut_207) (by kernel_rfl)

private theorem ctMemNeq_cycle_208 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 208 ctMemNeqTap_208 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_26
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_208) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_26 0#1
      (VexCoreOut.unpack ctMemNeqOut_208) (by kernel_rfl)

private theorem ctMemNeq_cycle_209 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 209 ctMemNeqTap_209 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_26
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_209) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_26 0#1
      (VexCoreOut.unpack ctMemNeqOut_209) (by kernel_rfl)

private theorem ctMemNeq_cycle_210 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 210 ctMemNeqTap_210 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_26
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_210) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_26 0#1
      (VexCoreOut.unpack ctMemNeqOut_210) (by kernel_rfl)

private theorem ctMemNeq_cycle_211 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 211 ctMemNeqTap_211 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_26
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0xcc99e897#32
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_211) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_26 0#1
      (VexCoreOut.unpack ctMemNeqOut_211) (by kernel_rfl)

private theorem ctMemNeq_cycle_212 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 212 ctMemNeqTap_212 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_26
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0xcc99e897#32
      0x0201228302512023#64 0x180001#22 0x180005#22 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_212) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_26 0#1
      (VexCoreOut.unpack ctMemNeqOut_212) (by kernel_rfl)

private theorem ctMemNeq_cycle_213 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 213 ctMemNeqTap_213 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_26
      0x0201228302512023#64 0x180001#22 0x180005#22 0xcc99e897#32
      0x0201228302512023#64 0x180001#22 0x180005#22 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_213) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_26 0#1
      (VexCoreOut.unpack ctMemNeqOut_213) (by kernel_rfl)

private theorem ctMemNeq_cycle_214 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 214 ctMemNeqTap_214 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_26
      0x0201228302512023#64 0x180001#22 0x180005#22 0xcc99e897#32
      0x0000039300100313#64 0x180001#22 0x180005#22 0xcc99e897#32
      (VexCoreOut.unpack ctMemNeqOut_214) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_26 0#1
      (VexCoreOut.unpack ctMemNeqOut_214) (by kernel_rfl)

private theorem ctMemNeq_cycle_215 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 215 ctMemNeqTap_215 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_26
      0x0000039300100313#64 0x180001#22 0x180005#22 0xcc99e897#32
      0x0000039300100313#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_215) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_26 0#1
      (VexCoreOut.unpack ctMemNeqOut_215) (by kernel_rfl)

private theorem ctMemNeq_cycle_216 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 216 ctMemNeqTap_216 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_26
      0x0000039300100313#64 0x180001#22 0x180005#22 0x00000000#32
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_216) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_26 0#1
      (VexCoreOut.unpack ctMemNeqOut_216) (by kernel_rfl)

private theorem ctMemNeq_cycle_217 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 217 ctMemNeqTap_217 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_26
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000000#32 0x3f0#10 0x00000000#32
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_217) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_26 0#1
      (VexCoreOut.unpack ctMemNeqOut_217) (by kernel_rfl)

private theorem ctMemNeq_cycle_218 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 218 ctMemNeqTap_218 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_27
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000000#32
      0x0201228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_218) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_26 0#1 0x60001fc0#32 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_218) (by kernel_rfl)

private theorem ctMemNeq_cycle_219 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 219 ctMemNeqTap_219 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_27
      0x0201228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000039300100313#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_219) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_27 1#1
      (VexCoreOut.unpack ctMemNeqOut_219) (by kernel_rfl)

private theorem ctMemNeq_cycle_220 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 220 ctMemNeqTap_220 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_27
      0x0000039300100313#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000039300100313#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_220) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_27 0#1
      (VexCoreOut.unpack ctMemNeqOut_220) (by kernel_rfl)

private theorem ctMemNeq_cycle_221 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 221 ctMemNeqTap_221 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_27
      0x0000039300100313#64 0x180001#22 0x180005#22 0x00000000#32
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_221) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_27 0#1
      (VexCoreOut.unpack ctMemNeqOut_221) (by kernel_rfl)

private theorem ctMemNeq_cycle_222 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 222 ctMemNeqTap_222 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_27
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000000#32
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_222) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_27 0#1
      (VexCoreOut.unpack ctMemNeqOut_222) (by kernel_rfl)

private theorem ctMemNeq_cycle_223 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 223 ctMemNeqTap_223 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_27
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000000#32
      0x0063c2b300537333#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_223) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_27 0#1
      (VexCoreOut.unpack ctMemNeqOut_223) (by kernel_rfl)

private theorem ctMemNeq_cycle_224 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 224 ctMemNeqTap_224 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_27
      0x0063c2b300537333#64 0x180001#22 0x180005#22 0x00000000#32
      0x0063c2b300537333#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_224) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_27 0#1
      (VexCoreOut.unpack ctMemNeqOut_224) (by kernel_rfl)

private theorem ctMemNeq_cycle_225 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 225 ctMemNeqTap_225 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_27
      0x0063c2b300537333#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241250302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_225) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_27 0#1
      (VexCoreOut.unpack ctMemNeqOut_225) (by kernel_rfl)

private theorem ctMemNeq_cycle_226 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 226 ctMemNeqTap_226 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_27
      0x0241250302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0241250302512223#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_226) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_27 0#1
      (VexCoreOut.unpack ctMemNeqOut_226) (by kernel_rfl)

private theorem ctMemNeq_cycle_227 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 227 ctMemNeqTap_227 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_27
      0x0241250302512223#64 0x180001#22 0x180005#22 0x00000000#32
      0x0601011305012083#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_227) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_27 0#1
      (VexCoreOut.unpack ctMemNeqOut_227) (by kernel_rfl)

private theorem ctMemNeq_cycle_228 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 228 ctMemNeqTap_228 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_27
      0x0601011305012083#64 0x180001#22 0x180005#22 0x00000000#32
      0x0601011305012083#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemNeqOut_228) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_27 0#1
      (VexCoreOut.unpack ctMemNeqOut_228) (by kernel_rfl)

private theorem ctMemNeq_cycle_229 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 229 ctMemNeqTap_229 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_27
      0x0601011305012083#64 0x180001#22 0x180005#22 0x60003000#32
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemNeqOut_229) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_27 0#1
      (VexCoreOut.unpack ctMemNeqOut_229) (by kernel_rfl)

private theorem ctMemNeq_cycle_230 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 230 ctMemNeqTap_230 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsNeq0 ctMemDcMemNeq_27
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60003000#32 0x3f1#10 0x00000000#32
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemNeqOut_230) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_27 0#1
      (VexCoreOut.unpack ctMemNeqOut_230) (by kernel_rfl)

private theorem ctMemNeq_cycle_231 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 231 ctMemNeqTap_231 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_28
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemNeqOut_231) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemNeq_27 0#1 0x60001fc4#32 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_231) (by kernel_rfl)

private theorem ctMemNeq_cycle_232 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 232 ctMemNeqTap_232 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_28
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x0241250302512223#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemNeqOut_232) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_28 1#1
      (VexCoreOut.unpack ctMemNeqOut_232) (by kernel_rfl)

private theorem ctMemNeq_cycle_233 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 233 ctMemNeqTap_233 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_28
      0x0241250302512223#64 0x180001#22 0x180005#22 0x60001000#32
      0x0601011305012083#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemNeqOut_233) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_28 0#1
      (VexCoreOut.unpack ctMemNeqOut_233) (by kernel_rfl)

private theorem ctMemNeq_cycle_234 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 234 ctMemNeqTap_234 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_28
      0x0601011305012083#64 0x180001#22 0x180005#22 0x60001000#32
      0x0601011305012083#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemNeqOut_234) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_28 0#1
      (VexCoreOut.unpack ctMemNeqOut_234) (by kernel_rfl)

private theorem ctMemNeq_cycle_235 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 235 ctMemNeqTap_235 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_28
      0x0601011305012083#64 0x180001#22 0x180005#22 0x60001000#32
      0x0141228300008067#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_235) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_28 0#1
      (VexCoreOut.unpack ctMemNeqOut_235) (by kernel_rfl)

private theorem ctMemNeq_cycle_236 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 236 ctMemNeqTap_236 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_28
      0x0141228300008067#64 0x180001#22 0x180005#22 0x00000000#32
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemNeqOut_236) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_28 0#1
      (VexCoreOut.unpack ctMemNeqOut_236) (by kernel_rfl)

private theorem ctMemNeq_cycle_237 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 237 ctMemNeqTap_237 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_28
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemNeqOut_237) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_28 0#1
      (VexCoreOut.unpack ctMemNeqOut_237) (by kernel_rfl)

private theorem ctMemNeq_cycle_238 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 238 ctMemNeqTap_238 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_28
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x006292b300200313#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemNeqOut_238) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_28 0#1
      (VexCoreOut.unpack ctMemNeqOut_238) (by kernel_rfl)

private theorem ctMemNeq_cycle_239 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 239 ctMemNeqTap_239 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_28
      0x006292b300200313#64 0x180001#22 0x180005#22 0x60001000#32
      0x006292b300200313#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemNeqOut_239) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_28 0#1
      (VexCoreOut.unpack ctMemNeqOut_239) (by kernel_rfl)

private theorem ctMemNeq_cycle_240 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 240 ctMemNeqTap_240 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_28
      0x006292b300200313#64 0x180001#22 0x180005#22 0x60001000#32
      0x04112823fa010113#64 0x180001#22 0x18000d#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_240) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_28 0#1
      (VexCoreOut.unpack ctMemNeqOut_240) (by kernel_rfl)

private theorem ctMemNeq_cycle_241 :
    CtCycleStepOk ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa 241 ctMemNeqTap_241 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsNeq0 ctMemDcMemNeq_28
      0x04112823fa010113#64 0x180001#22 0x18000d#22 0x00000000#32
      0x04112823fa010113#64 0x180001#22 0x18000d#22 0x00000000#32
      (VexCoreOut.unpack ctMemNeqOut_241) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemNeq_28 0#1
      (VexCoreOut.unpack ctMemNeqOut_241) (by kernel_rfl)

theorem ctMemNeq1_all (t : Nat) (hlo : 184 ≤ t) (hhi : t < 242) :
    CtCycleStep ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa t := by
  have hEq : t = 184 + (t - 184) := by omega
  have hLt : t - 184 < 58 := by omega
  rw [hEq]
  generalize t - 184 = k at hLt ⊢
  match k, hLt with
  | 0, _ => exact ⟨_, _, _, ctMemNeq_cycle_184⟩
  | 1, _ => exact ⟨_, _, _, ctMemNeq_cycle_185⟩
  | 2, _ => exact ⟨_, _, _, ctMemNeq_cycle_186⟩
  | 3, _ => exact ⟨_, _, _, ctMemNeq_cycle_187⟩
  | 4, _ => exact ⟨_, _, _, ctMemNeq_cycle_188⟩
  | 5, _ => exact ⟨_, _, _, ctMemNeq_cycle_189⟩
  | 6, _ => exact ⟨_, _, _, ctMemNeq_cycle_190⟩
  | 7, _ => exact ⟨_, _, _, ctMemNeq_cycle_191⟩
  | 8, _ => exact ⟨_, _, _, ctMemNeq_cycle_192⟩
  | 9, _ => exact ⟨_, _, _, ctMemNeq_cycle_193⟩
  | 10, _ => exact ⟨_, _, _, ctMemNeq_cycle_194⟩
  | 11, _ => exact ⟨_, _, _, ctMemNeq_cycle_195⟩
  | 12, _ => exact ⟨_, _, _, ctMemNeq_cycle_196⟩
  | 13, _ => exact ⟨_, _, _, ctMemNeq_cycle_197⟩
  | 14, _ => exact ⟨_, _, _, ctMemNeq_cycle_198⟩
  | 15, _ => exact ⟨_, _, _, ctMemNeq_cycle_199⟩
  | 16, _ => exact ⟨_, _, _, ctMemNeq_cycle_200⟩
  | 17, _ => exact ⟨_, _, _, ctMemNeq_cycle_201⟩
  | 18, _ => exact ⟨_, _, _, ctMemNeq_cycle_202⟩
  | 19, _ => exact ⟨_, _, _, ctMemNeq_cycle_203⟩
  | 20, _ => exact ⟨_, _, _, ctMemNeq_cycle_204⟩
  | 21, _ => exact ⟨_, _, _, ctMemNeq_cycle_205⟩
  | 22, _ => exact ⟨_, _, _, ctMemNeq_cycle_206⟩
  | 23, _ => exact ⟨_, _, _, ctMemNeq_cycle_207⟩
  | 24, _ => exact ⟨_, _, _, ctMemNeq_cycle_208⟩
  | 25, _ => exact ⟨_, _, _, ctMemNeq_cycle_209⟩
  | 26, _ => exact ⟨_, _, _, ctMemNeq_cycle_210⟩
  | 27, _ => exact ⟨_, _, _, ctMemNeq_cycle_211⟩
  | 28, _ => exact ⟨_, _, _, ctMemNeq_cycle_212⟩
  | 29, _ => exact ⟨_, _, _, ctMemNeq_cycle_213⟩
  | 30, _ => exact ⟨_, _, _, ctMemNeq_cycle_214⟩
  | 31, _ => exact ⟨_, _, _, ctMemNeq_cycle_215⟩
  | 32, _ => exact ⟨_, _, _, ctMemNeq_cycle_216⟩
  | 33, _ => exact ⟨_, _, _, ctMemNeq_cycle_217⟩
  | 34, _ => exact ⟨_, _, _, ctMemNeq_cycle_218⟩
  | 35, _ => exact ⟨_, _, _, ctMemNeq_cycle_219⟩
  | 36, _ => exact ⟨_, _, _, ctMemNeq_cycle_220⟩
  | 37, _ => exact ⟨_, _, _, ctMemNeq_cycle_221⟩
  | 38, _ => exact ⟨_, _, _, ctMemNeq_cycle_222⟩
  | 39, _ => exact ⟨_, _, _, ctMemNeq_cycle_223⟩
  | 40, _ => exact ⟨_, _, _, ctMemNeq_cycle_224⟩
  | 41, _ => exact ⟨_, _, _, ctMemNeq_cycle_225⟩
  | 42, _ => exact ⟨_, _, _, ctMemNeq_cycle_226⟩
  | 43, _ => exact ⟨_, _, _, ctMemNeq_cycle_227⟩
  | 44, _ => exact ⟨_, _, _, ctMemNeq_cycle_228⟩
  | 45, _ => exact ⟨_, _, _, ctMemNeq_cycle_229⟩
  | 46, _ => exact ⟨_, _, _, ctMemNeq_cycle_230⟩
  | 47, _ => exact ⟨_, _, _, ctMemNeq_cycle_231⟩
  | 48, _ => exact ⟨_, _, _, ctMemNeq_cycle_232⟩
  | 49, _ => exact ⟨_, _, _, ctMemNeq_cycle_233⟩
  | 50, _ => exact ⟨_, _, _, ctMemNeq_cycle_234⟩
  | 51, _ => exact ⟨_, _, _, ctMemNeq_cycle_235⟩
  | 52, _ => exact ⟨_, _, _, ctMemNeq_cycle_236⟩
  | 53, _ => exact ⟨_, _, _, ctMemNeq_cycle_237⟩
  | 54, _ => exact ⟨_, _, _, ctMemNeq_cycle_238⟩
  | 55, _ => exact ⟨_, _, _, ctMemNeq_cycle_239⟩
  | 56, _ => exact ⟨_, _, _, ctMemNeq_cycle_240⟩
  | 57, _ => exact ⟨_, _, _, ctMemNeq_cycle_241⟩
  | _ + 58, h => omega

theorem ctMemNeq_final_regs :
    absPc (ctMemCpuTraceNeq ctMemCycles) = addMulRa ∧
    absReg (ctMemCpuTraceNeq ctMemCycles) regA0 = 0#32 ∧
    absReg (ctMemCpuTraceNeq ctMemCycles) regSp = addMulSp0 ∧
    absReg (ctMemCpuTraceNeq ctMemCycles) regZero = 0#32 ∧
    ∀ r ∈ calleeSavedRegs, absReg (ctMemCpuTraceNeq ctMemCycles) r = 0#32 := by
  refine ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, ?_⟩
  intro r hr
  simp only [calleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    kernel_rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
