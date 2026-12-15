/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta

/-!
# Pass-2 Encode Shard 0/3 (`enc0..enc18`) for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc0 := NativeCec.ds0 from cecFdMeta at 0
x64_encode_shard enc1 := NativeCec.ds1 from cecFdMeta at 1
x64_encode_shard enc2 := NativeCec.ds2 from cecFdMeta at 2
x64_encode_shard enc3 := NativeCec.ds3 from cecFdMeta at 3
x64_encode_shard enc4 := NativeCec.ds4 from cecFdMeta at 4
x64_encode_shard enc5 := NativeCec.ds5 from cecFdMeta at 5
x64_encode_shard enc6 := NativeCec.ds6 from cecFdMeta at 6
x64_encode_shard enc7 := NativeCec.ds7 from cecFdMeta at 7
x64_encode_shard enc8 := NativeCec.ds8 from cecFdMeta at 8
x64_encode_shard enc9 := NativeCec.ds9 from cecFdMeta at 9
x64_encode_shard enc10 := NativeCec.ds10 from cecFdMeta at 10
x64_encode_shard enc11 := NativeCec.ds11 from cecFdMeta at 11
x64_encode_shard enc12 := NativeCec.ds12 from cecFdMeta at 12
x64_encode_shard enc13 := NativeCec.ds13 from cecFdMeta at 13
x64_encode_shard enc14 := NativeCec.ds14 from cecFdMeta at 14
x64_encode_shard enc15 := NativeCec.ds15 from cecFdMeta at 15
x64_encode_shard enc16 := NativeCec.ds16 from cecFdMeta at 16
x64_encode_shard enc17 := NativeCec.ds17 from cecFdMeta at 17
x64_encode_shard enc18 := NativeCec.ds18 from cecFdMeta at 18

end LeanQbe.T.Amd64.Examples.NativeCecFd
