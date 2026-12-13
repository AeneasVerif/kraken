/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Meta
import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Enc
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Enc

/-! # Pass-2 `Nat`-Literal Image Assembly for `bwenDualShardAvx512Img` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_lit bwenDualShardAvx512Img := bwenDualShardAvx512Meta
  with [enc0.rawNat, enc1.rawNat, enc2.rawNat, enc3.rawNat]
  exports ["bwen_dual_shard_v8_worker_bytes", "bwen_dual_shard_v8_reduce_bytes",
           "bwen_dual_shard_v8_check_single_bytes"]

end LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512
