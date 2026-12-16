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
# Pass-3 Kernel Validation Shard 1/4 (`wk14..wk27`) for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_walk_shard wk14 := NativeCec.ds14 on cecFdImg using cecFdMeta at 14

arm64_walk_shard wk15 := NativeCec.ds15 on cecFdImg using cecFdMeta at 15

arm64_walk_shard wk16 := NativeCec.ds16 on cecFdImg using cecFdMeta at 16

arm64_walk_shard wk17 := NativeCec.ds17 on cecFdImg using cecFdMeta at 17

arm64_walk_shard wk18 := NativeCec.ds18 on cecFdImg using cecFdMeta at 18

arm64_walk_shard wk19 := NativeCec.ds19 on cecFdImg using cecFdMeta at 19

arm64_walk_shard wk20 := NativeCec.ds20 on cecFdImg using cecFdMeta at 20

arm64_walk_shard wk21 := NativeCec.ds21 on cecFdImg using cecFdMeta at 21

arm64_walk_shard wk22 := NativeCec.ds22 on cecFdImg using cecFdMeta at 22

arm64_walk_shard wk23 := NativeCec.ds23 on cecFdImg using cecFdMeta at 23

arm64_walk_shard wk24 := NativeCec.ds24 on cecFdImg using cecFdMeta at 24

arm64_walk_shard wk25 := NativeCec.ds25 on cecFdImg using cecFdMeta at 25

arm64_walk_shard wk26 := NativeCec.ds26 on cecFdImg using cecFdMeta at 26

arm64_walk_shard wk27 := NativeCec.ds27 on cecFdImg using cecFdMeta at 27

end LeanQbe.T.Arm64.Examples.NativeCecFd
