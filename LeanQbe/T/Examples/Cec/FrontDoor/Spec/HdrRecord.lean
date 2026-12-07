/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header

/-!
# Generated `CecPairDesc` & `FdCtx` Byte Layouts (`Cec/FrontDoor/Spec/HdrRecord.lean`)

Single source of truth generated from `c0_header! "cec_frontdoor_internal.h"` via
`c0_header_record_bytes!` for `Cec.FrontDoor.Proofs` to bridge `CecPairDesc.At` / `FdCtx.At`
with separation-logic footprints (`0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Spec

open LeanQbe.T.Frontend.C0

public section

c0_header_record_bytes! [CecPairDesc, FdCtx] "cec_frontdoor_internal.h"

end

end LeanQbe.T.Examples.Cec.FrontDoor.Spec
