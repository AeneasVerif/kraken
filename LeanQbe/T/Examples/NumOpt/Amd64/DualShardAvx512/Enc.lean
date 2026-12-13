/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Cert
import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Meta

/-! # Pass-2 Encode Shards for `bwenDualShardAvx512Img` (`0..3`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc0 := ds0 from bwenDualShardAvx512Meta at 0
x64_encode_shard enc1 := ds1 from bwenDualShardAvx512Meta at 1
x64_encode_shard enc2 := ds2 from bwenDualShardAvx512Meta at 2
x64_encode_shard enc3 := ds3 from bwenDualShardAvx512Meta at 3

end LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512
