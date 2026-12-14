/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelX64RtPlan

/-! X64 Layer 1 (`Rt`) + Layer 1b (`Acc`) kernel-check shard `0/4`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS0

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan
open LeanQbeTest.T.Lk3cFullKernelMeta

public section

run_cmd do
  let nRt := lkFkRtX64PlanGroups.foldl (fun m g => max m g.2) 0
  let rtIdxs := (List.range nRt).filter (fun i => i % 4 == 0)
  emitDirectShard `LeanQbeTest.T.Lk3cFullKernelX64RtPlan "lkFkRtX64"
    ``lkFkRtX64Ctx ``lkFkRtX64Isa 8 rtIdxs
  let nAcc := lkFkAccX64PlanGroups.foldl (fun m g => max m g.2) 0
  emitDirectShard `LeanQbeTest.T.Lk3cFullKernelX64RtPlan "lkFkAccX64"
    ``lkFkAccX64Ctx ``lkFkRtX64Isa 8 (List.range nAcc)

end

end LeanQbeTest.T.Lk3cFullKernelX64RtS0
