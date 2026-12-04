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
# Pass-1 Sketch Shard 6/8 for Arm64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCec

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_meta_shard sk38 := ds38
arm64_meta_shard sk39 := ds39
arm64_meta_shard sk40 := ds40
arm64_meta_shard sk41 := ds41
arm64_meta_shard sk42 := ds42
arm64_meta_shard sk43 := ds43

end LeanQbe.T.Arm64.Examples.NativeCec
