/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.L0.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.L0.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.L0.Enc
public import LeanQbe.T.Examples.NumOpt.Amd64.L0.Lit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0.Enc
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0.Lit

/-! # Pass-3 Kernel Validation Shards `0..4` for `bwenL0VerifiedSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0

open LeanQbe.T.Amd64.AsmV2.ImageCheck
x64_check_shard l0Chk0 :=
  Convex.ds0 with l0Enc0 on bwenL0VerifiedSolverImg using bwenL0VerifiedSolverMeta at 0
x64_check_shard l0Chk1 :=
  Convex.ds1 with l0Enc1 on bwenL0VerifiedSolverImg using bwenL0VerifiedSolverMeta at 1
x64_check_shard l0Chk2 :=
  Convex.ds2 with l0Enc2 on bwenL0VerifiedSolverImg using bwenL0VerifiedSolverMeta at 2
x64_check_shard l0Chk3 :=
  dsL0_0 with l0Enc3 on bwenL0VerifiedSolverImg using bwenL0VerifiedSolverMeta at 3
x64_check_shard l0Chk4 :=
  dsL0_1 with l0Enc4 on bwenL0VerifiedSolverImg using bwenL0VerifiedSolverMeta at 4

end LeanQbe.T.Examples.NumOpt.Amd64.L0
