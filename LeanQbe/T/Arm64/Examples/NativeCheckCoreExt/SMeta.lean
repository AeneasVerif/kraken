/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert

/-!
# Pass-1 Meta & Global Label Table (Arm64 `NativeCheckCoreExt`, `23` Shards)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_meta_shard sk0 := ds0
arm64_meta_shard sk1 := ds1
arm64_meta_shard sk2 := ds2
arm64_meta_shard sk3 := ds3
arm64_meta_shard sk4 := ds4
arm64_meta_shard sk5 := ds5
arm64_meta_shard sk6 := ds6
arm64_meta_shard sk7 := ds7
arm64_meta_shard sk8 := ds8
arm64_meta_shard sk9 := ds9
arm64_meta_shard sk10 := ds10
arm64_meta_shard sk11 := ds11
arm64_meta_shard sk12 := ds12
arm64_meta_shard sk13 := ds13
arm64_meta_shard sk14 := ds14
arm64_meta_shard sk15 := ds15
arm64_meta_shard sk16 := ds16
arm64_meta_shard sk17 := ds17
arm64_meta_shard sk18 := ds18
arm64_meta_shard sk19 := ds19
arm64_meta_shard sk20 := ds20
arm64_meta_shard sk21 := ds21
arm64_meta_shard sk22 := ds22

arm64_img_meta cceMeta := [sk0, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10,
    sk11, sk12, sk13, sk14, sk15, sk16, sk17, sk18, sk19, sk20, sk21, sk22]
  exports ["cpc_check_sundance_core_bytes", "cpc_check_phase1_core_bytes"] allowDup

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
