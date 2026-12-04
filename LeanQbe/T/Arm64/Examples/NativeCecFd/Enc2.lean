/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta

/-!
# Pass-2 Encode Shard 2/16 for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_encode_shard enc8 := NativeCec.ds8 from cecFdMeta at 8
arm64_encode_shard enc9 := NativeCec.ds9 from cecFdMeta at 9
arm64_encode_shard enc10 := NativeCec.ds10 from cecFdMeta at 10
arm64_encode_shard enc11 := NativeCec.ds11 from cecFdMeta at 11

end LeanQbe.T.Arm64.Examples.NativeCecFd
