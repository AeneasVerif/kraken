/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 Layer 1 (`Rt`) Reification Bridge (`Lk3cFullKernelArm64RtFlat`)

Isolated kernel check (`<= 16 GB` RSS, `<= std3`) proving
`lkFkRtArm64AllFlat = lkFkRtLiveSwarMod.fns.map reifyFn` separately from `RtCert`'s
`checkCompileGenResult` so every module stays strictly `< 18 GB` peak RSS.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtFlat

open LeanQbe.T LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3cFullKernelArm64RtFlat"

public section

theorem lkFkRtArm64AllFlat_eq : lkFkRtArm64AllFlat = lkFkRtLiveSwarMod.fns.map reifyFn := by
  t_kernel_rfl

end

end LeanQbeTest.T.Lk3cFullKernelArm64RtFlat
