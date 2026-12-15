/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan

/-! X64 SingleFile Layer 1 (`Rt`) + Layer 1b (`Acc` & `AccPlain`) kernel-check shard `0/4`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileX64RtS0

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileSccElab
open LeanQbeTest.T.Lk3cFullKernelMeta

public section

run_cmd do
  let nRt := lkSfRtX64PlanGroups.foldl (fun m g => max m g.2) 0
  let rtIdxs := (List.range nRt).filter (fun i => i % 4 == 0)
  emitDirectShard `LeanQbeTest.T.Lk4fSingleFileX64RtPlan "lkSfRtX64"
    ``lkSfRtX64Ctx ``lkSfRtX64Isa 8 rtIdxs
  let nAcc := lkSfAccX64PlanGroups.foldl (fun m g => max m g.2) 0
  emitDirectShard `LeanQbeTest.T.Lk4fSingleFileX64RtPlan "lkSfAccX64"
    ``lkSfAccX64Ctx ``lkSfRtX64Isa 8 (List.range nAcc)
  emitDirectSubShard `LeanQbeTest.T.Lk4fSingleFileX64RtPlan "lkSfAccX64" "lkSfAccX64Plain"
    ``lkSfAccX64PlainCtx ``lkSfRtX64Isa 8 lkSfAccX64PlainSrcIdxs

end

end LeanQbeTest.T.Lk4fSingleFileX64RtS0
