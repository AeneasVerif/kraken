/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

/-! Arm64 Layer 1 (`Rt`) + Layer 1b (`Acc`) kernel-check shard `0/4`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS0

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
open LeanQbeTest.T.Lk3cFullKernelMeta

public section

run_cmd do
  let nRt := lkFkRtArm64PlanGroups.foldl (fun m g => max m g.2) 0
  let rtIdxs := (List.range nRt).filter (fun i => i % 4 == 0)
  emitDirectShard `LeanQbeTest.T.Lk3cFullKernelArm64RtPlan "lkFkRtArm64"
    ``lkFkRtArm64Ctx ``lkFkRtArm64Isa 0 rtIdxs
  let nAcc := lkFkAccArm64PlanGroups.foldl (fun m g => max m g.2) 0
  emitDirectShard `LeanQbeTest.T.Lk3cFullKernelArm64RtPlan "lkFkAccArm64"
    ``lkFkAccArm64Ctx ``lkFkRtArm64Isa 0 (List.range nAcc)

end

end LeanQbeTest.T.Lk3cFullKernelArm64RtS0
