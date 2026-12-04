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
# Pass-1 Sketch Shard 4/8 for Arm64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_meta_shard sk26 := ds26
arm64_meta_shard sk27 := ds27
arm64_meta_shard sk28 := ds28
arm64_meta_shard sk29 := ds29
arm64_meta_shard sk30 := ds30
arm64_meta_shard sk31 := ds31

end LeanQbe.T.Arm64.Examples.NativeCec
