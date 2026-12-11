/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk0
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk1
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk2
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk3
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk4
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk5
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk0
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk1
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk2
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk3
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk4
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk5

/-!
# Global Image Metadata & Label Table (Amd64 `NativeCheckCoreExt`, `23` Shards)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_meta cceMeta := [sk0, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11, sk12, sk13,
    sk14, sk15, sk16, sk17, sk18, sk19, sk20, sk21, sk22]
  exports ["cpc_check_sundance_core_bytes", "cpc_check_phase1_core_bytes"] (sortSlices := 23)

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
