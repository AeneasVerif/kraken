/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Cert
import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Meta

/-! # Pass-2 Encode Shard 1/2 for `bwenL0VerifiedSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard l0Enc3 := dsL0_0 from bwenL0VerifiedSolverMeta at 3
x64_encode_shard l0Enc4 := dsL0_1 from bwenL0VerifiedSolverMeta at 4

end LeanQbe.T.Amd64.Examples.NativeNumOptL0
