/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceNeq
meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessCommon

/-!
# Kernel-Checked Cycles `126..183` for `ctMemEqual32(1)` (Neq)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemNeq0`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge

public section

theorem ctMemNeq0_all (t : Nat) (hlo : 126 ≤ t) (hhi : t < 184) :
    CtCycleStep ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa t := by
  ct_step_trace


/-! ## Neq Cycles 184..241 & Final Regs (`ctMemEqual32`) -/

theorem ctMemNeq1_all (t : Nat) (hlo : 184 ≤ t) (hhi : t < 242) :
    CtCycleStep ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa t := by
  ct_step_trace

theorem ctMemNeq_final_regs :
    absPc (ctMemCpuTraceNeq ctMemCycles) = addMulRa ∧
    absReg (ctMemCpuTraceNeq ctMemCycles) regA0 = 0#32 ∧
    absReg (ctMemCpuTraceNeq ctMemCycles) regSp = addMulSp0 ∧
    absReg (ctMemCpuTraceNeq ctMemCycles) regZero = 0#32 ∧
    ∀ r ∈ calleeSavedRegs, absReg (ctMemCpuTraceNeq ctMemCycles) r = 0#32 :=
  ctMemFinalRegs_of_check (ctMemCpuTraceNeq ctMemCycles) addMulRa addMulSp0 0#32
    (by ct_kernel_rfl)
end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
