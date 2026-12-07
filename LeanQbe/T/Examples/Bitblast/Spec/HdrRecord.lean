/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Examples.Bitblast.Src.Header

/-!
# Shared Bitblast `BVHdr` Record-Bytes View (`Bitblast.Spec.HdrRecord`)

Generated once in a `public section` via `c0_header_record_bytes! [BVHdr] "bitblast_internal.h"`
and re-imported across `Bitblast/Proof/*` modules so `BVHdr`, `BVHdr.At`, field setters,
`@[fc_bytes]` slice/update lemmas, and `of_region` bridges share one canonical definition
across modules.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec

public section

c0_header_record_bytes! [BVHdr] "bitblast_internal.h"

end

end LeanQbe.T.Examples.Bitblast.Spec
