/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileArm64RtPlan
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 SingleFile Layer 1 (`Rt`) Reification Bridge (`Lk4fSingleFileArm64RtFlat`)

Isolated kernel check (`<= 16 GB` RSS, `<= std3`) proving
`lkSfRtArm64AllFlat = lkSfRtLiveSwarMod.fns.map reifyFn` separately from `RtCert`'s
`checkCompileGenResult` so every module stays strictly `< 18 GB` peak RSS.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64RtFlat

open LeanQbe.T LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileArm64RtPlan

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk4fSingleFileArm64RtFlat"

public section

theorem lkSfRtArm64AllFlat_eq : lkSfRtArm64AllFlat = lkSfRtLiveSwarMod.fns.map reifyFn := by
  t_kernel_rfl

end

end LeanQbeTest.T.Lk4fSingleFileArm64RtFlat
