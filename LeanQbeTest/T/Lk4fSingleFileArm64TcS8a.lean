/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileArm64TcPlan
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbeTest.T.Lk3cFullKernelSccElab
meta import LeanQbeTest.T.Lk4fSingleFileArm64TcPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
Arm64 SingleFile Layer 2 (`Tc`) isolated `pc5a` pre-pass for `fi = 43`
(`lean__tc_whnf_core_cached`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64TcS8a

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbeTest.T.Lk3cFullKernelSccElab

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk4fSingleFileArm64TcS8a"

public section

run_cmd
  emitSccPc5aPrepass "lkSfTcArm64" armLegalTarget lkSfTcEngineSccMod.fns 43

end

end LeanQbeTest.T.Lk4fSingleFileArm64TcS8a
