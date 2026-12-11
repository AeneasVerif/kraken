/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceEq
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceNeq
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessCommon

/-!
# Shared-Prefix Kernel-Checked Cycles `0..62` for `ctMemEqual32(1)`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemPre0`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core

public section

theorem ctMemCpuTraceEq_0_eq : ctMemCpuTraceEq 0 = qget(ctMemCore0.cpuAclk) := by
  ct_kernel_rfl

theorem ctMemCpuTraceNeq_0_eq : ctMemCpuTraceNeq 0 = qget(ctMemCore0.cpuAclk) :=
  (by ct_kernel_rfl : ctMemCpuTraceNeq 0 = CpuAclkState.unpack ctMemPreCpuSt_0).trans
    ((by ct_kernel_rfl : ctMemCpuTraceEq 0 = CpuAclkState.unpack ctMemPreCpuSt_0).symm.trans
      ctMemCpuTraceEq_0_eq)

theorem ctMemPre0_all (t : Nat) (hlo : 0 ≤ t) (hhi : t < 63) :
    CtCycleStep ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq addMulRa t ∧
    CtCycleStep ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa t := by
  ct_step_trace

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
