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
# Pass-2 Encode Shard 3/16 for Arm64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_encode_shard enc12 := NativeCec.ds12 from cecFdMeta at 12
arm64_encode_shard enc13 := NativeCec.ds13 from cecFdMeta at 13
arm64_encode_shard enc14 := NativeCec.ds14 from cecFdMeta at 14
arm64_encode_shard enc15 := NativeCec.ds15 from cecFdMeta at 15

end LeanQbe.T.Arm64.Examples.NativeCecFd
