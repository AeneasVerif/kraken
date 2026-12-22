/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV2X64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-! X64 SingleFile V2 Layer 3b (`Ad`) + `CbCore` (`17` fns) kernel-check shard `3/4`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2X64AdS3

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSingleFileSccElab
open LeanQbeTest.T.Lk3cFullKernelMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64AdS3"

public section

run_cmd do
  let nAd := lkSfV2AdX64PlanGroups.foldl (fun m g => max m g.2) 0
  let adIdxs := (List.range nAd).filter (fun i => lkSfV2AdX64ShardOfIdx i == 3)
  emitDirectShard `LeanQbeTest.T.Lk4fSfV2X64AdPlan "lkSfV2AdX64"
    ``lkSfV2AdX64Ctx ``lkSfV2AdX64Isa 8 adIdxs
  emitDirectSubShard `LeanQbeTest.T.Lk4fSfV2X64AdPlan "lkSfV2AdX64" "lkSfV2CbCoreX64"
    ``lkSfV2CbCoreX64Ctx ``lkSfV2AdX64Isa 8 lkSfV2CbCoreX64SrcIdxs

end

end LeanQbeTest.T.Lk4fSfV2X64AdS3
