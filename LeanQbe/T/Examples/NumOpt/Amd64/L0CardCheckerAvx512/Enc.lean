/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Cert
import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Meta

/-! # Pass-2 Encode Shards `0..2` for `bwenL0CardCheckerAvx512Img` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard l0c1V8Enc0 := dsL0c1V8_0 from bwenL0CardCheckerAvx512Meta at 0
x64_encode_shard l0c1V8Enc1 := dsL0c1V8_1 from bwenL0CardCheckerAvx512Meta at 1
x64_encode_shard l0c1V8Enc2 := dsL0c1V8_2 from bwenL0CardCheckerAvx512Meta at 2

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
