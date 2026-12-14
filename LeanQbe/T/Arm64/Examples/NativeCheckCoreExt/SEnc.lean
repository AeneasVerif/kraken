/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SMeta
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SMeta

/-!
# Pass-2 Encode Shards `0..22` (Arm64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_encode_shard enc0 := ds0 from cceMeta at 0
arm64_encode_shard enc1 := ds1 from cceMeta at 1
arm64_encode_shard enc2 := ds2 from cceMeta at 2
arm64_encode_shard enc3 := ds3 from cceMeta at 3
arm64_encode_shard enc4 := ds4 from cceMeta at 4
arm64_encode_shard enc5 := ds5 from cceMeta at 5
arm64_encode_shard enc6 := ds6 from cceMeta at 6
arm64_encode_shard enc7 := ds7 from cceMeta at 7
arm64_encode_shard enc8 := ds8 from cceMeta at 8
arm64_encode_shard enc9 := ds9 from cceMeta at 9
arm64_encode_shard enc10 := ds10 from cceMeta at 10
arm64_encode_shard enc11 := ds11 from cceMeta at 11
arm64_encode_shard enc12 := ds12 from cceMeta at 12
arm64_encode_shard enc13 := ds13 from cceMeta at 13
arm64_encode_shard enc14 := ds14 from cceMeta at 14
arm64_encode_shard enc15 := ds15 from cceMeta at 15
arm64_encode_shard enc16 := ds16 from cceMeta at 16
arm64_encode_shard enc17 := ds17 from cceMeta at 17
arm64_encode_shard enc18 := ds18 from cceMeta at 18
arm64_encode_shard enc19 := ds19 from cceMeta at 19
arm64_encode_shard enc20 := ds20 from cceMeta at 20
arm64_encode_shard enc21 := ds21 from cceMeta at 21
arm64_encode_shard enc22 := ds22 from cceMeta at 22

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
