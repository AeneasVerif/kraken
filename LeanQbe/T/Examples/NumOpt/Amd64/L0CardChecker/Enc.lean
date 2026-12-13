/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Cert
import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Meta

/-! # Pass-2 Encode Shards `0..2` for `bwenL0CardCheckerImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard l0c1Enc0 := dsL0c1_0 from bwenL0CardCheckerMeta at 0
x64_encode_shard l0c1Enc1 := dsL0c1_1 from bwenL0CardCheckerMeta at 1
x64_encode_shard l0c1Enc2 := dsL0c1_2 from bwenL0CardCheckerMeta at 2

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
