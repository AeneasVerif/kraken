/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbe.T.InlinePlanSeg
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 Layer 1 (`Rt`) Verified Plan-Inlining Bridge (`Lk3cFullKernelArm64RtFlat`)

Isolated kernel check (`<= 16 GB` RSS, `<= std3`) proving
`lkFkRtArm64MatMod_fns_inl_eq : lkFkRtArm64MatMod.fns = lkFkRtArm64InlMod.fns` via per-function
`inlineFnsPlan_cons_eq` steps separately from `RtCert`'s `checkCompileGenResult`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtFlat

open LeanQbe.T LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3cFullKernelArm64RtFlat"

public section

run_cmd do
  emitDirectInlineFlat `LeanQbeTest.T.Lk3cFullKernelArm64RtPlan "lkFkRtArm64"
    ``lkFkRtArm64InlPlan ``lkFkRtLiveSwarMod ``lkFkRtLiveSwar_fns_wf lkFkRtLiveSwar_fns

end

end LeanQbeTest.T.Lk3cFullKernelArm64RtFlat
