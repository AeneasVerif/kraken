/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSingleFileArm64RtPlan

/-! Arm64 SingleFile Layer 1 (`Rt`) + Layer 1b (`Acc` & `AccPlain`) kernel-check shard `0/4`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64RtS0

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileArm64RtPlan
open LeanQbeTest.T.Lk4fSingleFileSccElab
open LeanQbeTest.T.Lk3cFullKernelMeta

public section

run_cmd do
  let nRt := lkSfRtArm64PlanGroups.foldl (fun m g => max m g.2) 0
  let rtIdxs := (List.range nRt).filter (fun i => i % 4 == 0)
  emitDirectShard `LeanQbeTest.T.Lk4fSingleFileArm64RtPlan "lkSfRtArm64"
    ``lkSfRtArm64Ctx ``lkSfRtArm64Isa 0 rtIdxs
  let nAcc := lkSfAccArm64PlanGroups.foldl (fun m g => max m g.2) 0
  emitDirectShard `LeanQbeTest.T.Lk4fSingleFileArm64RtPlan "lkSfAccArm64"
    ``lkSfAccArm64Ctx ``lkSfRtArm64Isa 0 (List.range nAcc)
  emitDirectSubShard `LeanQbeTest.T.Lk4fSingleFileArm64RtPlan "lkSfAccArm64" "lkSfAccArm64Plain"
    ``lkSfAccArm64PlainCtx ``lkSfRtArm64Isa 0 lkSfAccArm64PlainSrcIdxs

end

end LeanQbeTest.T.Lk4fSingleFileArm64RtS0
