/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert

/-!
# Pass-1 Sketches & Global Image Metadata (Amd64 `NativeCheckCoreExt`, `23` Shards)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sketch_shard sk0 := ds0
x64_sketch_shard sk1 := ds1
x64_sketch_shard sk2 := ds2
x64_sketch_shard sk3 := ds3
x64_sketch_shard sk4 := ds4
x64_sketch_shard sk5 := ds5
x64_sketch_shard sk6 := ds6
x64_sketch_shard sk7 := ds7
x64_sketch_shard sk8 := ds8
x64_sketch_shard sk9 := ds9
x64_sketch_shard sk10 := ds10
x64_sketch_shard sk11 := ds11
x64_sketch_shard sk12 := ds12
x64_sketch_shard sk13 := ds13
x64_sketch_shard sk14 := ds14
x64_sketch_shard sk15 := ds15
x64_sketch_shard sk16 := ds16
x64_sketch_shard sk17 := ds17
x64_sketch_shard sk18 := ds18
x64_sketch_shard sk19 := ds19
x64_sketch_shard sk20 := ds20
x64_sketch_shard sk21 := ds21
x64_sketch_shard sk22 := ds22

x64_img_meta cceMeta := [sk0, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11,
    sk12, sk13, sk14, sk15, sk16, sk17, sk18, sk19, sk20, sk21, sk22]
  exports ["cpc_check_sundance_core_bytes", "cpc_check_phase1_core_bytes"] (sortSlices := 23)

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
