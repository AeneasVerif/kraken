/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Enc
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Lit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Enc
meta import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Lit

/-! # Pass-3 Kernel Validation Shards for `bwenDualShardImg` (`0..3`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShard

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_check_shard chk0 := ds0 with enc0 on bwenDualShardImg using bwenDualShardMeta at 0
x64_check_shard chk1 := ds1 with enc1 on bwenDualShardImg using bwenDualShardMeta at 1
x64_check_shard chk2 := ds2 with enc2 on bwenDualShardImg using bwenDualShardMeta at 2
x64_check_shard chk3 := ds3 with enc3 on bwenDualShardImg using bwenDualShardMeta at 3

end LeanQbe.T.Examples.NumOpt.Amd64.DualShard
