/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Examples.Cec.IndInv.Src.Header

/-!
# Generated `IndInvCtx` Byte Layout (`Cec/IndInv/Spec/HdrRecord.lean`)

Single source of truth generated from `c0_header! "cec_indinv_internal.h"` via
`c0_header_record_bytes!` (`0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.IndInv.Spec

open LeanQbe.T.Frontend.C0

public section

c0_header_record_bytes! [IndInvCtx] "cec_indinv_internal.h"

end

end LeanQbe.T.Examples.Cec.IndInv.Spec
