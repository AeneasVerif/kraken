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
# Pass-2 Encode Shard 3/4 (`enc41..enc53`) for Arm64 `NativeBvSolve`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeBvSolve

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_encode_shard enc41 := ds41 from bvSolveMeta at 41
arm64_encode_shard enc42 := ds42 from bvSolveMeta at 42
arm64_encode_shard enc43 := ds43 from bvSolveMeta at 43
arm64_encode_shard enc44 := ds44 from bvSolveMeta at 44
arm64_encode_shard enc45 := ds45 from bvSolveMeta at 45
arm64_encode_shard enc46 := ds46 from bvSolveMeta at 46
arm64_encode_shard enc47 := ds47 from bvSolveMeta at 47
arm64_encode_shard enc48 := ds48 from bvSolveMeta at 48
arm64_encode_shard enc49 := ds49 from bvSolveMeta at 49
arm64_encode_shard enc50 := ds50 from bvSolveMeta at 50
arm64_encode_shard enc51 := ds51 from bvSolveMeta at 51
arm64_encode_shard enc52 := ds52 from bvSolveMeta at 52
arm64_encode_shard enc53 := ds53 from bvSolveMeta at 53

end LeanQbe.T.Arm64.Examples.NativeBvSolve
