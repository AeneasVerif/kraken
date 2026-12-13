/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Enc
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Lit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Enc
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Lit

/-! # Pass-3 Kernel Validation Shards for `bwenCheckerImg` & `bwenVerifiedSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Convex

open LeanQbe.T.Amd64.AsmV2.ImageCheck
x64_check_shard cChk0 := ds0 with cEnc0 on bwenCheckerImg using bwenCheckerMeta at 0
x64_check_shard cChk1 := ds1 with cEnc1 on bwenCheckerImg using bwenCheckerMeta at 1
x64_check_shard cChk2 := ds2 with cEnc2 on bwenCheckerImg using bwenCheckerMeta at 2

x64_check_shard sChk0 :=
  ds0 with sEnc0 on bwenVerifiedSolverImg using bwenVerifiedSolverMeta at 0
x64_check_shard sChk1 :=
  ds1 with sEnc1 on bwenVerifiedSolverImg using bwenVerifiedSolverMeta at 1
x64_check_shard sChk2 :=
  ds2 with sEnc2 on bwenVerifiedSolverImg using bwenVerifiedSolverMeta at 2
x64_check_shard sChk3 :=
  ds3 with sEnc3 on bwenVerifiedSolverImg using bwenVerifiedSolverMeta at 3
x64_check_shard sChk4 :=
  ds4 with sEnc4 on bwenVerifiedSolverImg using bwenVerifiedSolverMeta at 4

end LeanQbe.T.Examples.NumOpt.Amd64.Convex
