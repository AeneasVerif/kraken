/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileX64TcPlan
import LeanQbeTest.T.Lk3aTypeCheckerStagedElab
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSingleFileX64TcPlan

/-! X64 SingleFile Layer 2 (`Tc`) staged SCC shard `11/12`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileX64TcS11

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbeTest.T.Lk4fSingleFileX64TcPlan
open LeanQbeTest.T.Lk4fSingleFileSccElab

public section

run_cmd do
  emitSfSccShardStaged `LeanQbeTest.T.Lk4fSingleFileX64TcPlan "lkSfTcX64"
    ``lkSfTcX64Isa ``x64LegalTarget lkSfTcX64Isa x64LegalTarget 8
    lkSfTcEngineSccMod.fns 11

end

end LeanQbeTest.T.Lk4fSingleFileX64TcS11
