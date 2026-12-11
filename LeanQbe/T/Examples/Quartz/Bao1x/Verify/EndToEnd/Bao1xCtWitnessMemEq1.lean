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
# Kernel-Checked Cycles `184..241` for `ctMemEqual32(1)` (Eq)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemEq1`)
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

private theorem ctMemEq_cycle_184 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 184 ctMemEqTap_184 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_22
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_184) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_22 1#1
      (VexCoreOut.unpack ctMemEqOut_184) (by kernel_rfl)

private theorem ctMemEq_cycle_185 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 185 ctMemEqTap_185 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_22
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000000#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_185) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_22 0#1
      (VexCoreOut.unpack ctMemEqOut_185) (by kernel_rfl)

private theorem ctMemEq_cycle_186 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 186 ctMemEqTap_186 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_22
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000001#32 0x3fb#10 0x00000000#32
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_186) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_22 0#1
      (VexCoreOut.unpack ctMemEqOut_186) (by kernel_rfl)

private theorem ctMemEq_cycle_187 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 187 ctMemEqTap_187 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_23
      0x04c1228300512a23#64 0x180001#22 0x180005#22 0x00000001#32
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_187) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_22 0#1 0x60001fec#32 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_187) (by kernel_rfl)

private theorem ctMemEq_cycle_188 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 188 ctMemEqTap_188 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_23
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0x00000001#32
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_188) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_23 1#1
      (VexCoreOut.unpack ctMemEqOut_188) (by kernel_rfl)

private theorem ctMemEq_cycle_189 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 189 ctMemEqTap_189 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_23
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_189) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_23 0#1
      (VexCoreOut.unpack ctMemEqOut_189) (by kernel_rfl)

private theorem ctMemEq_cycle_190 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 190 ctMemEqTap_190 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_23
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0x00000000#32 0x3ed#10 0x00000001#32
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_190) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_23 0#1
      (VexCoreOut.unpack ctMemEqOut_190) (by kernel_rfl)

private theorem ctMemEq_cycle_191 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 191 ctMemEqTap_191 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_24
      0xeb5ff06f00512c23#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000000000000000#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_191) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_23 0#1 0x60001fb4#32 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_191) (by kernel_rfl)

private theorem ctMemEq_cycle_192 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 192 ctMemEqTap_192 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_24
      0x0000000000000000#64 0x180001#22 0x180005#22 0x00000000#32
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_192) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_24 1#1
      (VexCoreOut.unpack ctMemEqOut_192) (by kernel_rfl)

private theorem ctMemEq_cycle_193 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 193 ctMemEqTap_193 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_24
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_193) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_24 0#1
      (VexCoreOut.unpack ctMemEqOut_193) (by kernel_rfl)

private theorem ctMemEq_cycle_194 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 194 ctMemEqTap_194 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_24
      0x0081230301412283#64 0x180001#22 0x180005#22 0x00000000#32 0x3ee#10 0x00000000#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_194) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_24 0#1
      (VexCoreOut.unpack ctMemEqOut_194) (by kernel_rfl)

private theorem ctMemEq_cycle_195 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 195 ctMemEqTap_195 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_25
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000000#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_195) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_24 0#1 0x60001fb8#32 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_195) (by kernel_rfl)

private theorem ctMemEq_cycle_196 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 196 ctMemEqTap_196 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_25
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_196) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_25 1#1
      (VexCoreOut.unpack ctMemEqOut_196) (by kernel_rfl)

private theorem ctMemEq_cycle_197 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 197 ctMemEqTap_197 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_25
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_197) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_25 0#1
      (VexCoreOut.unpack ctMemEqOut_197) (by kernel_rfl)

private theorem ctMemEq_cycle_198 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 198 ctMemEqTap_198 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_25
      0x00512e230062b2b3#64 0x180001#22 0x180005#22 0x00000001#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_198) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_25 0#1
      (VexCoreOut.unpack ctMemEqOut_198) (by kernel_rfl)

private theorem ctMemEq_cycle_199 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 199 ctMemEqTap_199 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_25
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_199) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_25 0#1
      (VexCoreOut.unpack ctMemEqOut_199) (by kernel_rfl)

private theorem ctMemEq_cycle_200 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 200 ctMemEqTap_200 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_25
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_200) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_25 0#1
      (VexCoreOut.unpack ctMemEqOut_200) (by kernel_rfl)

private theorem ctMemEq_cycle_201 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 201 ctMemEqTap_201 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_25
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_201) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_25 0#1
      (VexCoreOut.unpack ctMemEqOut_201) (by kernel_rfl)

private theorem ctMemEq_cycle_202 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 202 ctMemEqTap_202 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_25
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32 0x3ef#10 0x00000000#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_202) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_25 0#1
      (VexCoreOut.unpack ctMemEqOut_202) (by kernel_rfl)

private theorem ctMemEq_cycle_203 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 203 ctMemEqTap_203 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_26
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_203) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_25 0#1 0x60001fbc#32 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_203) (by kernel_rfl)

private theorem ctMemEq_cycle_204 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 204 ctMemEqTap_204 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_26
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_204) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_26 1#1
      (VexCoreOut.unpack ctMemEqOut_204) (by kernel_rfl)

private theorem ctMemEq_cycle_205 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 205 ctMemEqTap_205 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_26
      0x0402946301c12283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_205) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_26 0#1
      (VexCoreOut.unpack ctMemEqOut_205) (by kernel_rfl)

private theorem ctMemEq_cycle_206 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 206 ctMemEqTap_206 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_26
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000001#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_206) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_26 0#1
      (VexCoreOut.unpack ctMemEqOut_206) (by kernel_rfl)

private theorem ctMemEq_cycle_207 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 207 ctMemEqTap_207 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_26
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_207) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_26 0#1
      (VexCoreOut.unpack ctMemEqOut_207) (by kernel_rfl)

private theorem ctMemEq_cycle_208 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 208 ctMemEqTap_208 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_26
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_208) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_26 0#1
      (VexCoreOut.unpack ctMemEqOut_208) (by kernel_rfl)

private theorem ctMemEq_cycle_209 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 209 ctMemEqTap_209 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_26
      0x0000031301812283#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_209) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_26 0#1
      (VexCoreOut.unpack ctMemEqOut_209) (by kernel_rfl)

private theorem ctMemEq_cycle_210 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 210 ctMemEqTap_210 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_26
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_210) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_26 0#1
      (VexCoreOut.unpack ctMemEqOut_210) (by kernel_rfl)

private theorem ctMemEq_cycle_211 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 211 ctMemEqTap_211 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_26
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0x00000000#32
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_211) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_26 0#1
      (VexCoreOut.unpack ctMemEqOut_211) (by kernel_rfl)

private theorem ctMemEq_cycle_212 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 212 ctMemEqTap_212 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_26
      0x0012b293406282b3#64 0x180001#22 0x180005#22 0x00000000#32
      0x0201228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_212) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_26 0#1
      (VexCoreOut.unpack ctMemEqOut_212) (by kernel_rfl)

private theorem ctMemEq_cycle_213 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 213 ctMemEqTap_213 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_26
      0x0201228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x0201228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_213) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_26 0#1
      (VexCoreOut.unpack ctMemEqOut_213) (by kernel_rfl)

private theorem ctMemEq_cycle_214 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 214 ctMemEqTap_214 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_26
      0x0201228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000039300100313#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_214) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_26 0#1
      (VexCoreOut.unpack ctMemEqOut_214) (by kernel_rfl)

private theorem ctMemEq_cycle_215 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 215 ctMemEqTap_215 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_26
      0x0000039300100313#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000039300100313#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_215) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_26 0#1
      (VexCoreOut.unpack ctMemEqOut_215) (by kernel_rfl)

private theorem ctMemEq_cycle_216 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 216 ctMemEqTap_216 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_26
      0x0000039300100313#64 0x180001#22 0x180005#22 0x00000000#32
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_216) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_26 0#1
      (VexCoreOut.unpack ctMemEqOut_216) (by kernel_rfl)

private theorem ctMemEq_cycle_217 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 217 ctMemEqTap_217 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_26
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000000#32 0x3f0#10 0x00000001#32
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_217) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_26 0#1
      (VexCoreOut.unpack ctMemEqOut_217) (by kernel_rfl)

private theorem ctMemEq_cycle_218 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 218 ctMemEqTap_218 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_27
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000000#32
      0x0201228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_218) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_26 0#1 0x60001fc0#32 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_218) (by kernel_rfl)

private theorem ctMemEq_cycle_219 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 219 ctMemEqTap_219 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_27
      0x0201228302512023#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000039300100313#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_219) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_27 1#1
      (VexCoreOut.unpack ctMemEqOut_219) (by kernel_rfl)

private theorem ctMemEq_cycle_220 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 220 ctMemEqTap_220 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_27
      0x0000039300100313#64 0x180001#22 0x180005#22 0x00000000#32
      0x0000039300100313#64 0x180001#22 0x180005#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_220) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_27 0#1
      (VexCoreOut.unpack ctMemEqOut_220) (by kernel_rfl)

private theorem ctMemEq_cycle_221 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 221 ctMemEqTap_221 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_27
      0x0000039300100313#64 0x180001#22 0x180005#22 0x00000000#32
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_221) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_27 0#1
      (VexCoreOut.unpack ctMemEqOut_221) (by kernel_rfl)

private theorem ctMemEq_cycle_222 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 222 ctMemEqTap_222 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_27
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000001#32
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_222) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_27 0#1
      (VexCoreOut.unpack ctMemEqOut_222) (by kernel_rfl)

private theorem ctMemEq_cycle_223 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 223 ctMemEqTap_223 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_27
      0x00734333405002b3#64 0x180001#22 0x180005#22 0x00000001#32
      0x0063c2b300537333#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_223) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_27 0#1
      (VexCoreOut.unpack ctMemEqOut_223) (by kernel_rfl)

private theorem ctMemEq_cycle_224 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 224 ctMemEqTap_224 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_27
      0x0063c2b300537333#64 0x180001#22 0x180005#22 0x00000001#32
      0x0063c2b300537333#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_224) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_27 0#1
      (VexCoreOut.unpack ctMemEqOut_224) (by kernel_rfl)

private theorem ctMemEq_cycle_225 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 225 ctMemEqTap_225 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_27
      0x0063c2b300537333#64 0x180001#22 0x180005#22 0x00000001#32
      0x0241250302512223#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_225) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_27 0#1
      (VexCoreOut.unpack ctMemEqOut_225) (by kernel_rfl)

private theorem ctMemEq_cycle_226 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 226 ctMemEqTap_226 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_27
      0x0241250302512223#64 0x180001#22 0x180005#22 0x00000001#32
      0x0241250302512223#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_226) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_27 0#1
      (VexCoreOut.unpack ctMemEqOut_226) (by kernel_rfl)

private theorem ctMemEq_cycle_227 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 227 ctMemEqTap_227 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_27
      0x0241250302512223#64 0x180001#22 0x180005#22 0x00000001#32
      0x0601011305012083#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_227) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_27 0#1
      (VexCoreOut.unpack ctMemEqOut_227) (by kernel_rfl)

private theorem ctMemEq_cycle_228 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 228 ctMemEqTap_228 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_27
      0x0601011305012083#64 0x180001#22 0x180005#22 0x00000001#32
      0x0601011305012083#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemEqOut_228) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_27 0#1
      (VexCoreOut.unpack ctMemEqOut_228) (by kernel_rfl)

private theorem ctMemEq_cycle_229 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 229 ctMemEqTap_229 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_27
      0x0601011305012083#64 0x180001#22 0x180005#22 0x60003000#32
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60003000#32
      (VexCoreOut.unpack ctMemEqOut_229) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_27 0#1
      (VexCoreOut.unpack ctMemEqOut_229) (by kernel_rfl)

private theorem ctMemEq_cycle_230 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 230 ctMemEqTap_230 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_dcWr0 ctMemRamsEq0 ctMemDcMemEq_27
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60003000#32 0x3f1#10 0x00000001#32
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemEqOut_230) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_27 0#1
      (VexCoreOut.unpack ctMemEqOut_230) (by kernel_rfl)

private theorem ctMemEq_cycle_231 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 231 ctMemEqTap_231 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_28
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemEqOut_231) (by kernel_rfl)
  · exact traceBusEnv_step_wr ctMemCodeMem ctMemExtMemEq_27 0#1 0x60001fc4#32 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_231) (by kernel_rfl)

private theorem ctMemEq_cycle_232 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 232 ctMemEqTap_232 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_28
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x0241250302512223#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemEqOut_232) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_28 1#1
      (VexCoreOut.unpack ctMemEqOut_232) (by kernel_rfl)

private theorem ctMemEq_cycle_233 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 233 ctMemEqTap_233 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_28
      0x0241250302512223#64 0x180001#22 0x180005#22 0x60001000#32
      0x0601011305012083#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemEqOut_233) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_28 0#1
      (VexCoreOut.unpack ctMemEqOut_233) (by kernel_rfl)

private theorem ctMemEq_cycle_234 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 234 ctMemEqTap_234 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_28
      0x0601011305012083#64 0x180001#22 0x180005#22 0x60001000#32
      0x0601011305012083#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemEqOut_234) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_28 0#1
      (VexCoreOut.unpack ctMemEqOut_234) (by kernel_rfl)

private theorem ctMemEq_cycle_235 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 235 ctMemEqTap_235 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_28
      0x0601011305012083#64 0x180001#22 0x180005#22 0x60001000#32
      0x0141228300008067#64 0x180001#22 0x180005#22 0x00000001#32
      (VexCoreOut.unpack ctMemEqOut_235) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_28 0#1
      (VexCoreOut.unpack ctMemEqOut_235) (by kernel_rfl)

private theorem ctMemEq_cycle_236 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 236 ctMemEqTap_236 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_28
      0x0141228300008067#64 0x180001#22 0x180005#22 0x00000001#32
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemEqOut_236) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_28 0#1
      (VexCoreOut.unpack ctMemEqOut_236) (by kernel_rfl)

private theorem ctMemEq_cycle_237 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 237 ctMemEqTap_237 1#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_28
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemEqOut_237) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_28 0#1
      (VexCoreOut.unpack ctMemEqOut_237) (by kernel_rfl)

private theorem ctMemEq_cycle_238 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 238 ctMemEqTap_238 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_28
      0x0141228300008067#64 0x180001#22 0x180005#22 0x60001000#32
      0x006292b300200313#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemEqOut_238) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_28 0#1
      (VexCoreOut.unpack ctMemEqOut_238) (by kernel_rfl)

private theorem ctMemEq_cycle_239 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 239 ctMemEqTap_239 0#1 1#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_28
      0x006292b300200313#64 0x180001#22 0x180005#22 0x60001000#32
      0x006292b300200313#64 0x180001#22 0x180005#22 0x60001000#32
      (VexCoreOut.unpack ctMemEqOut_239) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_28 0#1
      (VexCoreOut.unpack ctMemEqOut_239) (by kernel_rfl)

private theorem ctMemEq_cycle_240 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 240 ctMemEqTap_240 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_28
      0x006292b300200313#64 0x180001#22 0x180005#22 0x60001000#32
      0x04112823fa010113#64 0x180001#22 0x18000d#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_240) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_28 0#1
      (VexCoreOut.unpack ctMemEqOut_240) (by kernel_rfl)

private theorem ctMemEq_cycle_241 :
    CtCycleStepOk ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa 241 ctMemEqTap_241 0#1 0#1 := by
  refine ⟨by kernel_rfl, by kernel_rfl, ?_, ?_, ctAbsPc_ne_of_check (by kernel_rfl)⟩
  · exact traceRams_step_noWr ctMemRamsEq0 ctMemDcMemEq_28
      0x04112823fa010113#64 0x180001#22 0x18000d#22 0x00000000#32
      0x04112823fa010113#64 0x180001#22 0x18000d#22 0x00000000#32
      (VexCoreOut.unpack ctMemEqOut_241) (by kernel_rfl)
  · exact traceBusEnv_step_noWr ctMemCodeMem ctMemExtMemEq_28 0#1
      (VexCoreOut.unpack ctMemEqOut_241) (by kernel_rfl)

theorem ctMemEq1_all (t : Nat) (hlo : 184 ≤ t) (hhi : t < 242) :
    CtCycleStep ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa t := by
  have hEq : t = 184 + (t - 184) := by omega
  have hLt : t - 184 < 58 := by omega
  rw [hEq]
  generalize t - 184 = k at hLt ⊢
  match k, hLt with
  | 0, _ => exact ⟨_, _, _, ctMemEq_cycle_184⟩
  | 1, _ => exact ⟨_, _, _, ctMemEq_cycle_185⟩
  | 2, _ => exact ⟨_, _, _, ctMemEq_cycle_186⟩
  | 3, _ => exact ⟨_, _, _, ctMemEq_cycle_187⟩
  | 4, _ => exact ⟨_, _, _, ctMemEq_cycle_188⟩
  | 5, _ => exact ⟨_, _, _, ctMemEq_cycle_189⟩
  | 6, _ => exact ⟨_, _, _, ctMemEq_cycle_190⟩
  | 7, _ => exact ⟨_, _, _, ctMemEq_cycle_191⟩
  | 8, _ => exact ⟨_, _, _, ctMemEq_cycle_192⟩
  | 9, _ => exact ⟨_, _, _, ctMemEq_cycle_193⟩
  | 10, _ => exact ⟨_, _, _, ctMemEq_cycle_194⟩
  | 11, _ => exact ⟨_, _, _, ctMemEq_cycle_195⟩
  | 12, _ => exact ⟨_, _, _, ctMemEq_cycle_196⟩
  | 13, _ => exact ⟨_, _, _, ctMemEq_cycle_197⟩
  | 14, _ => exact ⟨_, _, _, ctMemEq_cycle_198⟩
  | 15, _ => exact ⟨_, _, _, ctMemEq_cycle_199⟩
  | 16, _ => exact ⟨_, _, _, ctMemEq_cycle_200⟩
  | 17, _ => exact ⟨_, _, _, ctMemEq_cycle_201⟩
  | 18, _ => exact ⟨_, _, _, ctMemEq_cycle_202⟩
  | 19, _ => exact ⟨_, _, _, ctMemEq_cycle_203⟩
  | 20, _ => exact ⟨_, _, _, ctMemEq_cycle_204⟩
  | 21, _ => exact ⟨_, _, _, ctMemEq_cycle_205⟩
  | 22, _ => exact ⟨_, _, _, ctMemEq_cycle_206⟩
  | 23, _ => exact ⟨_, _, _, ctMemEq_cycle_207⟩
  | 24, _ => exact ⟨_, _, _, ctMemEq_cycle_208⟩
  | 25, _ => exact ⟨_, _, _, ctMemEq_cycle_209⟩
  | 26, _ => exact ⟨_, _, _, ctMemEq_cycle_210⟩
  | 27, _ => exact ⟨_, _, _, ctMemEq_cycle_211⟩
  | 28, _ => exact ⟨_, _, _, ctMemEq_cycle_212⟩
  | 29, _ => exact ⟨_, _, _, ctMemEq_cycle_213⟩
  | 30, _ => exact ⟨_, _, _, ctMemEq_cycle_214⟩
  | 31, _ => exact ⟨_, _, _, ctMemEq_cycle_215⟩
  | 32, _ => exact ⟨_, _, _, ctMemEq_cycle_216⟩
  | 33, _ => exact ⟨_, _, _, ctMemEq_cycle_217⟩
  | 34, _ => exact ⟨_, _, _, ctMemEq_cycle_218⟩
  | 35, _ => exact ⟨_, _, _, ctMemEq_cycle_219⟩
  | 36, _ => exact ⟨_, _, _, ctMemEq_cycle_220⟩
  | 37, _ => exact ⟨_, _, _, ctMemEq_cycle_221⟩
  | 38, _ => exact ⟨_, _, _, ctMemEq_cycle_222⟩
  | 39, _ => exact ⟨_, _, _, ctMemEq_cycle_223⟩
  | 40, _ => exact ⟨_, _, _, ctMemEq_cycle_224⟩
  | 41, _ => exact ⟨_, _, _, ctMemEq_cycle_225⟩
  | 42, _ => exact ⟨_, _, _, ctMemEq_cycle_226⟩
  | 43, _ => exact ⟨_, _, _, ctMemEq_cycle_227⟩
  | 44, _ => exact ⟨_, _, _, ctMemEq_cycle_228⟩
  | 45, _ => exact ⟨_, _, _, ctMemEq_cycle_229⟩
  | 46, _ => exact ⟨_, _, _, ctMemEq_cycle_230⟩
  | 47, _ => exact ⟨_, _, _, ctMemEq_cycle_231⟩
  | 48, _ => exact ⟨_, _, _, ctMemEq_cycle_232⟩
  | 49, _ => exact ⟨_, _, _, ctMemEq_cycle_233⟩
  | 50, _ => exact ⟨_, _, _, ctMemEq_cycle_234⟩
  | 51, _ => exact ⟨_, _, _, ctMemEq_cycle_235⟩
  | 52, _ => exact ⟨_, _, _, ctMemEq_cycle_236⟩
  | 53, _ => exact ⟨_, _, _, ctMemEq_cycle_237⟩
  | 54, _ => exact ⟨_, _, _, ctMemEq_cycle_238⟩
  | 55, _ => exact ⟨_, _, _, ctMemEq_cycle_239⟩
  | 56, _ => exact ⟨_, _, _, ctMemEq_cycle_240⟩
  | 57, _ => exact ⟨_, _, _, ctMemEq_cycle_241⟩
  | _ + 58, h => omega

theorem ctMemEq_final_regs :
    absPc (ctMemCpuTraceEq ctMemCycles) = addMulRa ∧
    absReg (ctMemCpuTraceEq ctMemCycles) regA0 = 1#32 ∧
    absReg (ctMemCpuTraceEq ctMemCycles) regSp = addMulSp0 ∧
    absReg (ctMemCpuTraceEq ctMemCycles) regZero = 0#32 ∧
    ∀ r ∈ calleeSavedRegs, absReg (ctMemCpuTraceEq ctMemCycles) r = 0#32 := by
  refine ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, ?_⟩
  intro r hr
  simp only [calleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    kernel_rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
