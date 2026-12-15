/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan

/-! Arm64 Layer 3a (`Ind`) + Layer 3b (`Ad`) kernel-check shard `1/4`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64AdS1

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
open LeanQbeTest.T.Lk3cFullKernelMeta

public section

run_cmd do
  let nInd := lkFkIndArm64PlanGroups.foldl (fun m g => max m g.2) 0
  let indIdxs := (List.range nInd).filter (fun i => lkFkIndArm64ShardOfIdx i == 1)
  emitDirectShard `LeanQbeTest.T.Lk3cFullKernelArm64AdPlan "lkFkIndArm64"
    ``lkFkIndArm64Ctx ``lkFkAdArm64Isa 0 indIdxs
  let nAd := lkFkAdArm64PlanGroups.foldl (fun m g => max m g.2) 0
  let adIdxs := (List.range nAd).filter (fun i => lkFkAdArm64ShardOfIdx i == 1)
  emitDirectShard `LeanQbeTest.T.Lk3cFullKernelArm64AdPlan "lkFkAdArm64"
    ``lkFkAdArm64Ctx ``lkFkAdArm64Isa 0 adIdxs

end

end LeanQbeTest.T.Lk3cFullKernelArm64AdS1
