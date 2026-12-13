/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Sk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Sk

/-! # Global Image Metadata & Label Tables for `bwenDualShardImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShard

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_meta bwenDualShardMeta := [sk0, sk1, sk2, sk3]
  exports ["bwen_dual_shard_worker_bytes", "bwen_dual_shard_reduce_bytes",
           "bwen_dual_shard_check_single_bytes"] (sortSlices := 4)

end LeanQbe.T.Examples.NumOpt.Amd64.DualShard
