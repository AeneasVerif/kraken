/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceEq
meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessCommon

/-!
# Kernel-Checked Cycles `126..183` for `ctMemEqual32(1)` (Eq)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemEq0`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge

public section

theorem ctMemEq0_all (t : Nat) (hlo : 126 ≤ t) (hhi : t < 184) :
    CtCycleStep ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa t := by
  ct_step_trace


/-! ## Eq Cycles 184..241 & Final Regs (`ctMemEqual32`) -/

theorem ctMemEq1_all (t : Nat) (hlo : 184 ≤ t) (hhi : t < 242) :
    CtCycleStep ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq
      addMulRa t := by
  ct_step_trace

theorem ctMemEq_final_regs :
    absPc (ctMemCpuTraceEq ctMemCycles) = addMulRa ∧
    absReg (ctMemCpuTraceEq ctMemCycles) regA0 = 1#32 ∧
    absReg (ctMemCpuTraceEq ctMemCycles) regSp = addMulSp0 ∧
    absReg (ctMemCpuTraceEq ctMemCycles) regZero = 0#32 ∧
    ∀ r ∈ calleeSavedRegs, absReg (ctMemCpuTraceEq ctMemCycles) r = 0#32 :=
  ctMemFinalRegs_of_check (ctMemCpuTraceEq ctMemCycles) addMulRa addMulSp0 1#32
    (by ct_kernel_rfl)
end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
