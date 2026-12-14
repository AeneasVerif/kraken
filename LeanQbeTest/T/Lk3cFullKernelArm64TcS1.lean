/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan

/-! Arm64 Layer 2 (`Tc`) programmatic SCC shard `1/4`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64TcS1

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
open LeanQbeTest.T.Lk3cFullKernelMeta

public section

run_cmd do
  emitSccShard `LeanQbeTest.T.Lk3cFullKernelArm64TcPlan "lkFkTcArm64"
    ``armIsa ``armLegalTarget 0 lkFkTcArm64PlanFnMeta 1 4

end

end LeanQbeTest.T.Lk3cFullKernelArm64TcS1
