/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbe.T.InlinePlanSeg
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Layer 1 (`Rt`) Verified Plan-Inlining Bridge (`Lk3cFullKernelX64RtFlat`)

Isolated kernel check (`<= 16 GB` RSS, `<= std3`) proving
`lkFkRtX64MatMod_fns_inl_eq : lkFkRtX64MatMod.fns = lkFkRtX64InlMod.fns` via per-function
`inlineFnsPlan_cons_eq` steps separately from `RtCert`'s `checkCompileGenResult`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelX64RtFlat

open LeanQbe.T LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk3cFullKernelX64RtFlat"

public section

run_cmd do
  emitDirectInlineFlat `LeanQbeTest.T.Lk3cFullKernelX64RtPlan "lkFkRtX64"
    ``lkFkRtX64InlPlan ``lkFkRtLiveMod ``lkFkRtLive_fns_wf lkFkRtLive_fns

end

end LeanQbeTest.T.Lk3cFullKernelX64RtFlat
