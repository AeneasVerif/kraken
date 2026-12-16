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
# Pass-2 Encode Shard 0/4 (`enc0..enc13`) for Arm64 `NativeBvSolve`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeBvSolve

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_encode_shard enc0 := ds0 from bvSolveMeta at 0
arm64_encode_shard enc1 := ds1 from bvSolveMeta at 1
arm64_encode_shard enc2 := ds2 from bvSolveMeta at 2
arm64_encode_shard enc3 := ds3 from bvSolveMeta at 3
arm64_encode_shard enc4 := ds4 from bvSolveMeta at 4
arm64_encode_shard enc5 := ds5 from bvSolveMeta at 5
arm64_encode_shard enc6 := ds6 from bvSolveMeta at 6
arm64_encode_shard enc7 := ds7 from bvSolveMeta at 7
arm64_encode_shard enc8 := ds8 from bvSolveMeta at 8
arm64_encode_shard enc9 := ds9 from bvSolveMeta at 9
arm64_encode_shard enc10 := ds10 from bvSolveMeta at 10
arm64_encode_shard enc11 := ds11 from bvSolveMeta at 11
arm64_encode_shard enc12 := ds12 from bvSolveMeta at 12
arm64_encode_shard enc13 := ds13 from bvSolveMeta at 13

end LeanQbe.T.Arm64.Examples.NativeBvSolve
