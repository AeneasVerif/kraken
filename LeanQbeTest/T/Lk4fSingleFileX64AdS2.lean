/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileX64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSingleFileX64AdPlan

/-! X64 SingleFile Layer 3a (`Ind`) + Layer 3b (`Ad`) + `SyncPlain` kernel-check shard `2/4`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileX64AdS2

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileX64AdPlan
open LeanQbeTest.T.Lk4fSingleFileSccElab
open LeanQbeTest.T.Lk3cFullKernelMeta

public section

run_cmd do
  let nInd := lkSfIndX64PlanGroups.foldl (fun m g => max m g.2) 0
  let indIdxs := (List.range nInd).filter (fun i => lkSfIndX64ShardOfIdx i == 2)
  emitDirectShard `LeanQbeTest.T.Lk4fSingleFileX64AdPlan "lkSfIndX64"
    ``lkSfIndX64Ctx ``lkSfAdX64Isa 8 indIdxs
  let nAd := lkSfAdX64PlanGroups.foldl (fun m g => max m g.2) 0
  let adIdxs := (List.range nAd).filter (fun i => lkSfAdX64ShardOfIdx i == 2)
  emitDirectShard `LeanQbeTest.T.Lk4fSingleFileX64AdPlan "lkSfAdX64"
    ``lkSfAdX64Ctx ``lkSfAdX64Isa 8 adIdxs
  emitDirectSubShard `LeanQbeTest.T.Lk4fSingleFileX64AdPlan "lkSfIndX64" "lkSfSyncX64Plain"
    ``lkSfSyncX64PlainCtx ``lkSfAdX64Isa 8 lkSfSyncX64PlainSrcIdxs

end

end LeanQbeTest.T.Lk4fSingleFileX64AdS2
