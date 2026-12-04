/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta

/-!
# Pass-2 Encode Shard 1/16 for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc4 := NativeCec.ds4 from cecFdMeta at 4
x64_encode_shard enc5 := NativeCec.ds5 from cecFdMeta at 5
x64_encode_shard enc6 := NativeCec.ds6 from cecFdMeta at 6
x64_encode_shard enc7 := NativeCec.ds7 from cecFdMeta at 7

end LeanQbe.T.Amd64.Examples.NativeCecFd
