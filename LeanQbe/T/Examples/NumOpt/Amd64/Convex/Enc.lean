/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Meta

/-! # Pass-2 Encode Shards for `bwenCheckerImg` (`0..2`) & `bwenVerifiedSolverImg` (`0..4`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Convex

open LeanQbe.T.Amd64.AsmV2.ImageCheck
x64_encode_shard cEnc0 := ds0 from bwenCheckerMeta at 0
x64_encode_shard cEnc1 := ds1 from bwenCheckerMeta at 1
x64_encode_shard cEnc2 := ds2 from bwenCheckerMeta at 2

x64_encode_shard sEnc0 := ds0 from bwenVerifiedSolverMeta at 0
x64_encode_shard sEnc1 := ds1 from bwenVerifiedSolverMeta at 1
x64_encode_shard sEnc2 := ds2 from bwenVerifiedSolverMeta at 2
x64_encode_shard sEnc3 := ds3 from bwenVerifiedSolverMeta at 3
x64_encode_shard sEnc4 := ds4 from bwenVerifiedSolverMeta at 4

end LeanQbe.T.Examples.NumOpt.Amd64.Convex
