/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
import LeanQbe.T.Amd64.Examples.NativeCecFd.Chunks
import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta

/-!
# Pass-2 Encode Shard 2/3 (`enc38..enc55`) for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc38 := NativeCec.ds38 from cecFdMeta at 38
x64_encode_shard enc39 := NativeCec.ds39 from cecFdMeta at 39
x64_encode_shard enc40 := NativeCec.ds40 from cecFdMeta at 40
x64_encode_shard enc41 := NativeCec.ds41 from cecFdMeta at 41
x64_encode_shard enc42 := NativeCec.ds42 from cecFdMeta at 42
x64_encode_shard enc43 := NativeCec.ds43 from cecFdMeta at 43
x64_encode_shard enc44 := NativeCec.ds44 from cecFdMeta at 44
x64_encode_shard enc45 := NativeCec.ds45 from cecFdMeta at 45
x64_encode_shard enc46 := NativeCec.ds46 from cecFdMeta at 46
x64_encode_shard enc47 := NativeCec.ds47 from cecFdMeta at 47
x64_encode_shard enc48 := NativeCec.ds48 from cecFdMeta at 48
x64_encode_shard enc49 := NativeCec.ds49 from cecFdMeta at 49
x64_encode_shard enc50 := NativeCec.ds50 from cecFdMeta at 50
x64_encode_shard enc51 := NativeCec.ds51 from cecFdMeta at 51
x64_encode_shard enc52 := NativeCec.ds52 from cecFdMeta at 52
x64_encode_shard enc53 := NativeCec.ds53 from cecFdMeta at 53
x64_encode_shard enc54 := ds54 from cecFdMeta at 54
x64_encode_shard enc55 := ds55 from cecFdMeta at 55

end LeanQbe.T.Amd64.Examples.NativeCecFd
