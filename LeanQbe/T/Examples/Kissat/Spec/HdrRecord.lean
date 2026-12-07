/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Frontend.C0.RecordBytesElab

/-!
# Kissat C0 Header Byte-Record Views (`Spec.HdrRecord`)

Shared sibling Wave 0 module generating `KissatDimacs` (32B, `≤ 8` slots) and structural `FullHdr`
(1152B, with embedded `d : KissatDimacs`) from `"kissat_internal.h"` via
`c0_header_record_bytes!`. Never imported by `Proof/Spec/Arena.lean`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec

c0_header_record_bytes! [FullHdr] "kissat_internal.h"

end LeanQbe.T.Examples.Kissat.Spec
