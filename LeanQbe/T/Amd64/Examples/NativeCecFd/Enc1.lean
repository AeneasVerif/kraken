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
# Pass-2 Encode Shard 1/3 (`enc19..enc37`) for Amd64 `NativeCecFd`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc19 := NativeCec.ds19 from cecFdMeta at 19
x64_encode_shard enc20 := NativeCec.ds20 from cecFdMeta at 20
x64_encode_shard enc21 := NativeCec.ds21 from cecFdMeta at 21
x64_encode_shard enc22 := NativeCec.ds22 from cecFdMeta at 22
x64_encode_shard enc23 := NativeCec.ds23 from cecFdMeta at 23
x64_encode_shard enc24 := NativeCec.ds24 from cecFdMeta at 24
x64_encode_shard enc25 := NativeCec.ds25 from cecFdMeta at 25
x64_encode_shard enc26 := NativeCec.ds26 from cecFdMeta at 26
x64_encode_shard enc27 := NativeCec.ds27 from cecFdMeta at 27
x64_encode_shard enc28 := NativeCec.ds28 from cecFdMeta at 28
x64_encode_shard enc29 := NativeCec.ds29 from cecFdMeta at 29
x64_encode_shard enc30 := NativeCec.ds30 from cecFdMeta at 30
x64_encode_shard enc31 := NativeCec.ds31 from cecFdMeta at 31
x64_encode_shard enc32 := NativeCec.ds32 from cecFdMeta at 32
x64_encode_shard enc33 := NativeCec.ds33 from cecFdMeta at 33
x64_encode_shard enc34 := NativeCec.ds34 from cecFdMeta at 34
x64_encode_shard enc35 := NativeCec.ds35 from cecFdMeta at 35
x64_encode_shard enc36 := NativeCec.ds36 from cecFdMeta at 36
x64_encode_shard enc37 := NativeCec.ds37 from cecFdMeta at 37

end LeanQbe.T.Amd64.Examples.NativeCecFd
