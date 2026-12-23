/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV4X64IndPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSfV4X64IndPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-! X64 SingleFile Stage-4 inductive kernel-check shard `0/5` (indices `0..12`). -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV4X64IndS0

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSfV4X64IndPlan
open LeanQbeTest.T.Lk3cFullKernelMeta

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV4X64IndS0"

public section

run_cmd do
  emitDirectShard `LeanQbeTest.T.Lk4fSfV4X64IndPlan "lkSfV4IndX64"
    ``lkSfRtX64Ctx ``lkSfRtX64Isa 8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

end

end LeanQbeTest.T.Lk4fSfV4X64IndS0
