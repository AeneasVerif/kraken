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
# Pass-1 Sketch Shard 3/8 for Arm64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_meta_shard sk20 := ds20
arm64_meta_shard sk21 := ds21
arm64_meta_shard sk22 := ds22
arm64_meta_shard sk23 := ds23
arm64_meta_shard sk24 := ds24
arm64_meta_shard sk25 := ds25

end LeanQbe.T.Arm64.Examples.NativeCec
