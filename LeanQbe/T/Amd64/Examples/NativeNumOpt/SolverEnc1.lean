/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
import LeanQbe.T.Amd64.Examples.NativeNumOpt.SolverMeta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Cert
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.SolverMeta

/-! # Pass-2 Encode Shard 1/2 for `bwenVerifiedSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOpt

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard sEnc3 := ds3 from bwenVerifiedSolverMeta at 3
x64_encode_shard sEnc4 := ds4 from bwenVerifiedSolverMeta at 4

end LeanQbe.T.Amd64.Examples.NativeNumOpt
