/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileArm64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSingleFileArm64AdPlan

/-! Arm64 SingleFile Layer 3a (`Ind`) + Layer 3b (`Ad`) + `SyncPlain` shard `2/4`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64AdS2

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileArm64AdPlan
open LeanQbeTest.T.Lk4fSingleFileSccElab
open LeanQbeTest.T.Lk3cFullKernelMeta

public section

run_cmd do
  let nInd := lkSfIndArm64PlanGroups.foldl (fun m g => max m g.2) 0
  let indIdxs := (List.range nInd).filter (fun i => lkSfIndArm64ShardOfIdx i == 2)
  emitDirectShard `LeanQbeTest.T.Lk4fSingleFileArm64AdPlan "lkSfIndArm64"
    ``lkSfIndArm64Ctx ``lkSfAdArm64Isa 0 indIdxs
  let nAd := lkSfAdArm64PlanGroups.foldl (fun m g => max m g.2) 0
  let adIdxs := (List.range nAd).filter (fun i => lkSfAdArm64ShardOfIdx i == 2)
  emitDirectShard `LeanQbeTest.T.Lk4fSingleFileArm64AdPlan "lkSfAdArm64"
    ``lkSfAdArm64Ctx ``lkSfAdArm64Isa 0 adIdxs
  emitDirectSubShard `LeanQbeTest.T.Lk4fSingleFileArm64AdPlan "lkSfIndArm64" "lkSfSyncArm64Plain"
    ``lkSfSyncArm64PlainCtx ``lkSfAdArm64Isa 0 lkSfSyncArm64PlainSrcIdxs

end

end LeanQbeTest.T.Lk4fSingleFileArm64AdS2
