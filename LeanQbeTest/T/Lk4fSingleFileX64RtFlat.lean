/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile Layer 1 (`Rt`) Reification Bridge (`Lk4fSingleFileX64RtFlat`)

Isolated kernel check (`<= 16 GB` RSS, `<= std3`) proving
`lkSfRtX64AllFlat = lkSfRtLiveMod.fns.map reifyFn` separately from `RtCert`'s
`checkCompileGenResult` so every module stays strictly `< 18 GB` peak RSS.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileX64RtFlat

open LeanQbe.T LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileX64RtFlat"

public section

theorem lkSfRtX64AllFlat_eq : lkSfRtX64AllFlat = lkSfRtLiveMod.fns.map reifyFn := by
  t_kernel_rfl

end

end LeanQbeTest.T.Lk4fSingleFileX64RtFlat
