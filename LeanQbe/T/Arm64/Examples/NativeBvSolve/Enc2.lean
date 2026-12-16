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
# Pass-2 Encode Shard 2/4 (`enc28..enc40`) for Arm64 `NativeBvSolve`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeBvSolve

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_encode_shard enc28 := ds28 from bvSolveMeta at 28
arm64_encode_shard enc29 := ds29 from bvSolveMeta at 29
arm64_encode_shard enc30 := ds30 from bvSolveMeta at 30
arm64_encode_shard enc31 := ds31 from bvSolveMeta at 31
arm64_encode_shard enc32 := ds32 from bvSolveMeta at 32
arm64_encode_shard enc33 := ds33 from bvSolveMeta at 33
arm64_encode_shard enc34 := ds34 from bvSolveMeta at 34
arm64_encode_shard enc35 := ds35 from bvSolveMeta at 35
arm64_encode_shard enc36 := ds36 from bvSolveMeta at 36
arm64_encode_shard enc37 := ds37 from bvSolveMeta at 37
arm64_encode_shard enc38 := ds38 from bvSolveMeta at 38
arm64_encode_shard enc39 := ds39 from bvSolveMeta at 39
arm64_encode_shard enc40 := ds40 from bvSolveMeta at 40

end LeanQbe.T.Arm64.Examples.NativeBvSolve
