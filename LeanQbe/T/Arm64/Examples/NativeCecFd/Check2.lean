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
# Pass-3 Kernel Validation Shard 2/4 (`wk28..wk41`) for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_walk_shard wk28 := NativeCec.ds28 on cecFdImg using cecFdMeta at 28

arm64_walk_shard wk29 := NativeCec.ds29 on cecFdImg using cecFdMeta at 29

arm64_walk_shard wk30 := NativeCec.ds30 on cecFdImg using cecFdMeta at 30

arm64_walk_shard wk31 := NativeCec.ds31 on cecFdImg using cecFdMeta at 31

arm64_walk_shard wk32 := NativeCec.ds32 on cecFdImg using cecFdMeta at 32

arm64_walk_shard wk33 := NativeCec.ds33 on cecFdImg using cecFdMeta at 33

arm64_walk_shard wk34 := NativeCec.ds34 on cecFdImg using cecFdMeta at 34

arm64_walk_shard wk35 := NativeCec.ds35 on cecFdImg using cecFdMeta at 35

arm64_walk_shard wk36 := NativeCec.ds36 on cecFdImg using cecFdMeta at 36

arm64_walk_shard wk37 := NativeCec.ds37 on cecFdImg using cecFdMeta at 37

arm64_walk_shard wk38 := NativeCec.ds38 on cecFdImg using cecFdMeta at 38

arm64_walk_shard wk39 := NativeCec.ds39 on cecFdImg using cecFdMeta at 39

arm64_walk_shard wk40 := NativeCec.ds40 on cecFdImg using cecFdMeta at 40

arm64_walk_shard wk41 := NativeCec.ds41 on cecFdImg using cecFdMeta at 41

end LeanQbe.T.Arm64.Examples.NativeCecFd
