/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbeTest.T.Lk3cFullKernelSccElab
meta import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-! Arm64 Layer 2 (`Tc`) isolated `pc5a` pre-pass for `fi = 42` (`lean__tc_whnf_core_cached`). -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64TcS8a

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbeTest.T.Lk3cFullKernelSccElab

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3cFullKernelArm64TcS8a"

public section

run_cmd
  emitSccPc5aPrepass "lkFkTcArm64" armLegalTarget lkFkTcEngineSccMod.fns 42

end

end LeanQbeTest.T.Lk3cFullKernelArm64TcS8a
