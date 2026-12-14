/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
import LeanQbe.T.Amd64.Examples.NativeCec.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCec.Meta

/-!
# Pass-2 Encode Shard 0/2 (`enc0..enc26`) for Amd64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc0 := ds0 from cecMeta at 0
x64_encode_shard enc1 := ds1 from cecMeta at 1
x64_encode_shard enc2 := ds2 from cecMeta at 2
x64_encode_shard enc3 := ds3 from cecMeta at 3
x64_encode_shard enc4 := ds4 from cecMeta at 4
x64_encode_shard enc5 := ds5 from cecMeta at 5
x64_encode_shard enc6 := ds6 from cecMeta at 6
x64_encode_shard enc7 := ds7 from cecMeta at 7
x64_encode_shard enc8 := ds8 from cecMeta at 8
x64_encode_shard enc9 := ds9 from cecMeta at 9
x64_encode_shard enc10 := ds10 from cecMeta at 10
x64_encode_shard enc11 := ds11 from cecMeta at 11
x64_encode_shard enc12 := ds12 from cecMeta at 12
x64_encode_shard enc13 := ds13 from cecMeta at 13
x64_encode_shard enc14 := ds14 from cecMeta at 14
x64_encode_shard enc15 := ds15 from cecMeta at 15
x64_encode_shard enc16 := ds16 from cecMeta at 16
x64_encode_shard enc17 := ds17 from cecMeta at 17
x64_encode_shard enc18 := ds18 from cecMeta at 18
x64_encode_shard enc19 := ds19 from cecMeta at 19
x64_encode_shard enc20 := ds20 from cecMeta at 20
x64_encode_shard enc21 := ds21 from cecMeta at 21
x64_encode_shard enc22 := ds22 from cecMeta at 22
x64_encode_shard enc23 := ds23 from cecMeta at 23
x64_encode_shard enc24 := ds24 from cecMeta at 24
x64_encode_shard enc25 := ds25 from cecMeta at 25
x64_encode_shard enc26 := ds26 from cecMeta at 26

end LeanQbe.T.Amd64.Examples.NativeCec
