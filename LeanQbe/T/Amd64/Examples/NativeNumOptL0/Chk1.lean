/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Meta
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Enc0
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Lit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Meta
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Enc0
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Lit

/-! # Pass-3 Kernel Validation Shard 1/3 for `bwenL0VerifiedSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_check_shard l0Chk2 :=
  NativeNumOpt.ds2 with l0Enc2 on bwenL0VerifiedSolverImg using bwenL0VerifiedSolverMeta at 2

end LeanQbe.T.Amd64.Examples.NativeNumOptL0
