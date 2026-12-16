/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit

/-!
# Pass-3 Kernel Validation Shard 0/4 (`wk0..wk13`) for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_walk_shard wk0 := NativeCec.ds0 on cecFdImg using cecFdMeta at 0

arm64_walk_shard wk1 := NativeCec.ds1 on cecFdImg using cecFdMeta at 1

arm64_walk_shard wk2 := NativeCec.ds2 on cecFdImg using cecFdMeta at 2

arm64_walk_shard wk3 := NativeCec.ds3 on cecFdImg using cecFdMeta at 3

arm64_walk_shard wk4 := NativeCec.ds4 on cecFdImg using cecFdMeta at 4

arm64_walk_shard wk5 := NativeCec.ds5 on cecFdImg using cecFdMeta at 5

arm64_walk_shard wk6 := NativeCec.ds6 on cecFdImg using cecFdMeta at 6

arm64_walk_shard wk7 := NativeCec.ds7 on cecFdImg using cecFdMeta at 7

arm64_walk_shard wk8 := NativeCec.ds8 on cecFdImg using cecFdMeta at 8

arm64_walk_shard wk9 := NativeCec.ds9 on cecFdImg using cecFdMeta at 9

arm64_walk_shard wk10 := NativeCec.ds10 on cecFdImg using cecFdMeta at 10

arm64_walk_shard wk11 := NativeCec.ds11 on cecFdImg using cecFdMeta at 11

arm64_walk_shard wk12 := NativeCec.ds12 on cecFdImg using cecFdMeta at 12

arm64_walk_shard wk13 := NativeCec.ds13 on cecFdImg using cecFdMeta at 13

end LeanQbe.T.Arm64.Examples.NativeCecFd
