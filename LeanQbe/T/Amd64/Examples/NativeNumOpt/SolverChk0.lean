/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.SolverMeta
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.SolverEnc0
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.SolverLit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.SolverMeta
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.SolverEnc0
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.SolverLit

/-! # Pass-3 Kernel Validation Shard 0/3 for `bwenVerifiedSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOpt

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_check_shard sChk0 := ds0 with sEnc0 on bwenVerifiedSolverImg using bwenVerifiedSolverMeta at 0
x64_check_shard sChk1 := ds1 with sEnc1 on bwenVerifiedSolverImg using bwenVerifiedSolverMeta at 1

end LeanQbe.T.Amd64.Examples.NativeNumOpt
