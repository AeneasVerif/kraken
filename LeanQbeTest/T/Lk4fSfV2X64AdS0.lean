/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV2X64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-! X64 SingleFile V2 `Acc` (`13` fns) + Layer 3b (`Ad`) kernel-check shard `0/4`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2X64AdS0

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk3cFullKernelMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64AdS0"

public section

run_cmd do
  let nAcc := lkSfV2AccX64PlanGroups.foldl (fun m g => max m g.2) 0
  emitDirectShard `LeanQbeTest.T.Lk4fSfV2X64AdPlan "lkSfV2AccX64"
    ``lkSfV2AccX64Ctx ``lkSfV2AdX64Isa 8 (List.range nAcc)
  let nAd := lkSfV2AdX64PlanGroups.foldl (fun m g => max m g.2) 0
  let adIdxs := (List.range nAd).filter (fun i => lkSfV2AdX64ShardOfIdx i == 0)
  emitDirectShard `LeanQbeTest.T.Lk4fSfV2X64AdPlan "lkSfV2AdX64"
    ``lkSfV2AdX64Ctx ``lkSfV2AdX64Isa 8 adIdxs

end

end LeanQbeTest.T.Lk4fSfV2X64AdS0
