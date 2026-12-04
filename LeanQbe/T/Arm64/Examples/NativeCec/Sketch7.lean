/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks

/-!
# Pass-1 Sketch Shard 7/8 for Arm64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_meta_shard sk44 := ds44
arm64_meta_shard sk45 := ds45
arm64_meta_shard sk46 := ds46
arm64_meta_shard sk47 := ds47
arm64_meta_shard sk48 := ds48
arm64_meta_shard sk49 := ds49

end LeanQbe.T.Arm64.Examples.NativeCec
