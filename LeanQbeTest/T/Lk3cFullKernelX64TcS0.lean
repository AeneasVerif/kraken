/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelX64TcPlan

/-! X64 Layer 2 (`Tc`) programmatic SCC shard `0/4`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelX64TcS0

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbeTest.T.Lk3cFullKernelX64TcPlan
open LeanQbeTest.T.Lk3cFullKernelMeta

public section

run_cmd do
  emitSccShard `LeanQbeTest.T.Lk3cFullKernelX64TcPlan "lkFkTcX64"
    ``x64Isa ``x64LegalTarget 8 lkFkTcX64PlanFnMeta 0 4

end

end LeanQbeTest.T.Lk3cFullKernelX64TcS0
