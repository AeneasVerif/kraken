/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceEq
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemTraceNeq
meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessCommon

/-!
# Shared-Prefix Kernel-Checked Cycles `63..125` for `ctMemEqual32(1)`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessMemPre1`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

public section

theorem ctMemPre1_all (t : Nat) (hlo : 63 ≤ t) (hhi : t < 126) :
    CtCycleStep ctMemCpuTraceEq ctMemRamTraceEq ctMemEnvTraceEq ctMemOutTraceEq addMulRa t ∧
    CtCycleStep ctMemCpuTraceNeq ctMemRamTraceNeq ctMemEnvTraceNeq ctMemOutTraceNeq
      addMulRa t := by
  ct_step_trace

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
