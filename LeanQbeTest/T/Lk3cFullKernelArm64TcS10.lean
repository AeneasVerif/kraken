/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
import LeanQbeTest.T.Lk3aTypeCheckerStagedElab
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbeTest.T.Lk3cFullKernelSccElab
meta import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan

/-! Arm64 Layer 2 (`Tc`) staged SCC shard `10/12`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64TcS10

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
open LeanQbeTest.T.Lk3cFullKernelSccElab

public section

run_cmd do
  emitSccShardStaged `LeanQbeTest.T.Lk3cFullKernelArm64TcPlan "lkFkTcArm64"
    ``lkFkTcArm64Isa ``armLegalTarget lkFkTcArm64Isa armLegalTarget 0
    lkFkTcEngineSccMod.fns 10

end

end LeanQbeTest.T.Lk3cFullKernelArm64TcS10
