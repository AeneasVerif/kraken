/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Meta

/-! # Pass-2 Encode Shard 0/2 for `bwenL0VerifiedSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard l0Enc0 := NativeNumOpt.ds0 from bwenL0VerifiedSolverMeta at 0
x64_encode_shard l0Enc1 := NativeNumOpt.ds1 from bwenL0VerifiedSolverMeta at 1
x64_encode_shard l0Enc2 := NativeNumOpt.ds2 from bwenL0VerifiedSolverMeta at 2

end LeanQbe.T.Amd64.Examples.NativeNumOptL0
