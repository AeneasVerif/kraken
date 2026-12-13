/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
import LeanQbe.T.Examples.NumOpt.Amd64.L0.Cert
import LeanQbe.T.Examples.NumOpt.Amd64.L0.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0.Meta

/-! # Pass-2 Encode Shards `0..4` for `bwenL0VerifiedSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0

open LeanQbe.T.Amd64.AsmV2.ImageCheck
x64_encode_shard l0Enc0 := Convex.ds0 from bwenL0VerifiedSolverMeta at 0
x64_encode_shard l0Enc1 := Convex.ds1 from bwenL0VerifiedSolverMeta at 1
x64_encode_shard l0Enc2 := Convex.ds2 from bwenL0VerifiedSolverMeta at 2
x64_encode_shard l0Enc3 := dsL0_0 from bwenL0VerifiedSolverMeta at 3
x64_encode_shard l0Enc4 := dsL0_1 from bwenL0VerifiedSolverMeta at 4

end LeanQbe.T.Examples.NumOpt.Amd64.L0
