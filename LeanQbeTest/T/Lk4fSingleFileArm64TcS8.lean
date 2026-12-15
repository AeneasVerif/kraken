/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileArm64TcPlan
import LeanQbeTest.T.Lk4fSingleFileArm64TcS8a
import LeanQbeTest.T.Lk3aTypeCheckerStagedElab
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSingleFileArm64TcPlan

/-! Arm64 SingleFile Layer 2 (`Tc`) staged SCC shard `8/12`. -/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64TcS8

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbeTest.T.Lk4fSingleFileArm64TcPlan
open LeanQbeTest.T.Lk4fSingleFileSccElab

public section

run_cmd do
  emitSfSccShardStaged `LeanQbeTest.T.Lk4fSingleFileArm64TcPlan "lkSfTcArm64"
    ``lkSfTcArm64Isa ``armLegalTarget lkSfTcArm64Isa armLegalTarget 0
    lkSfTcEngineSccMod.fns 8
    (prePc5a? := some (43, `LeanQbeTest.T.Lk4fSingleFileArm64TcS8a))

end

end LeanQbeTest.T.Lk4fSingleFileArm64TcS8
