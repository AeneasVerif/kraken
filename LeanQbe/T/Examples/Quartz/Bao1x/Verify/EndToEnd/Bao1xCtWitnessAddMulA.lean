/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessCommon

/-!
# Kernel-Checked 41-Cycle Trace Shard for `addMul32(6, 7, 0)` (Run A)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtWitnessAddMulA`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

public section

theorem addMulA_cycle_all (t : Nat) (ht : t < addMulCycles) :
    CtCycleStep addMulCpuTrace addMulRamTrace addMulEnvTrace addMulAOutTrace addMulRa t :=
  addMulA_cycle_all_shared t ht

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
