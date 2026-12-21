/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV2X64TcPlan
import LeanQbeTest.T.Lk3aTypeCheckerStagedElab
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSfV2X64TcPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-! X64 SingleFile V2 8 MiB Layer 2 (`Tc`) staged SCC shard `11/12`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2X64TcS11

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbeTest.T.Lk4fSfV2X64TcPlan
open LeanQbeTest.T.Lk4fSingleFileSccElab

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64TcS11"

public section

run_cmd do
  emitSfSccShardStaged `LeanQbeTest.T.Lk4fSfV2X64TcPlan "lkSfV2TcX64"
    ``lkSfV2TcX64Isa ``x64LegalTarget lkSfV2TcX64Isa x64LegalTarget 8
    lkSfTcEngineSccMod.fns 11

end

end LeanQbeTest.T.Lk4fSfV2X64TcS11
