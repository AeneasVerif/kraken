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
# Pass-1 Sketch Shard 1/8 for Arm64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_meta_shard sk7 := ds7
arm64_meta_shard sk8 := ds8
arm64_meta_shard sk9 := ds9
arm64_meta_shard sk10 := ds10
arm64_meta_shard sk11 := ds11
arm64_meta_shard sk12 := ds12
arm64_meta_shard sk13 := ds13

end LeanQbe.T.Arm64.Examples.NativeCec
