/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelX64AdPlan

/-! X64 Layer 3a (`Ind`) + Layer 3b (`Ad`) kernel-check shard `2/4`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelX64AdS2

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64AdPlan
open LeanQbeTest.T.Lk3cFullKernelMeta

public section

run_cmd do
  let nInd := lkFkIndX64PlanGroups.foldl (fun m g => max m g.2) 0
  let indIdxs := (List.range nInd).filter (fun i => lkFkIndX64ShardOfIdx i == 2)
  emitDirectShard `LeanQbeTest.T.Lk3cFullKernelX64AdPlan "lkFkIndX64"
    ``lkFkIndX64Ctx ``lkFkAdX64Isa 8 indIdxs
  let nAd := lkFkAdX64PlanGroups.foldl (fun m g => max m g.2) 0
  let adIdxs := (List.range nAd).filter (fun i => lkFkAdX64ShardOfIdx i == 2)
  emitDirectShard `LeanQbeTest.T.Lk3cFullKernelX64AdPlan "lkFkAdX64"
    ``lkFkAdX64Ctx ``lkFkAdX64Isa 8 adIdxs

end

end LeanQbeTest.T.Lk3cFullKernelX64AdS2
