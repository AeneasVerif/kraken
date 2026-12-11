/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Cert
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Meta
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Enc1
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Lit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Meta
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Enc1
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Lit

/-! # Pass-3 Kernel Validation Shard 2/3 for `bwenL0VerifiedSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_check_shard l0Chk3 :=
  dsL0_0 with l0Enc3 on bwenL0VerifiedSolverImg using bwenL0VerifiedSolverMeta at 3
x64_check_shard l0Chk4 :=
  dsL0_1 with l0Enc4 on bwenL0VerifiedSolverImg using bwenL0VerifiedSolverMeta at 4

end LeanQbe.T.Amd64.Examples.NativeNumOptL0
