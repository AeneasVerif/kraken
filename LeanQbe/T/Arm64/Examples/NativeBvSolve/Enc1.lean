/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Examples.NativeBvSolve.Chunks
import LeanQbe.T.Arm64.Examples.NativeBvSolve.Meta
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Meta

/-!
# Pass-2 Encode Shard 1/4 (`enc14..enc27`) for Arm64 `NativeBvSolve`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeBvSolve

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_encode_shard enc14 := ds14 from bvSolveMeta at 14
arm64_encode_shard enc15 := ds15 from bvSolveMeta at 15
arm64_encode_shard enc16 := ds16 from bvSolveMeta at 16
arm64_encode_shard enc17 := ds17 from bvSolveMeta at 17
arm64_encode_shard enc18 := ds18 from bvSolveMeta at 18
arm64_encode_shard enc19 := ds19 from bvSolveMeta at 19
arm64_encode_shard enc20 := ds20 from bvSolveMeta at 20
arm64_encode_shard enc21 := ds21 from bvSolveMeta at 21
arm64_encode_shard enc22 := ds22 from bvSolveMeta at 22
arm64_encode_shard enc23 := ds23 from bvSolveMeta at 23
arm64_encode_shard enc24 := ds24 from bvSolveMeta at 24
arm64_encode_shard enc25 := ds25 from bvSolveMeta at 25
arm64_encode_shard enc26 := ds26 from bvSolveMeta at 26
arm64_encode_shard enc27 := ds27 from bvSolveMeta at 27

end LeanQbe.T.Arm64.Examples.NativeBvSolve
