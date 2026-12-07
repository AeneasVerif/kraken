/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Examples.Cec.Src.Header

/-!
# Generated `CecCtx` Byte Layout & `@[fc_bytes]` Lenses (`Cec/Spec/HdrRecord.lean`)

Single source of truth generated from `c0_header! "cec_internal.h"` via
`c0_header_record_bytes!` for M2 `Proofs/` to bridge `CecCtx.At` with `Spec.Core.cecCtxMem`.

Strictly data-pure (`0` `Proofs` imports, `0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec

open LeanQbe.T.Frontend.C0

public section

c0_header_record_bytes! [CecCtx] "cec_internal.h"

end

end LeanQbe.T.Examples.Cec.Spec
