module

public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
import LeanQbe.T.Frontend.C0.RecordBytesElab
import RegexC0.Program

/-!
# `RegexC0.Ctx`: the context struct as a Lean record

`RxCfg` (counters and configuration) and `RxCtx` (`RxCfg` plus the buffer pointers) from
`c/rx.h`, with `RxCtx.At`, field setters and the `@[fc_bytes]` rules FrameCalc uses.
-/

set_option autoImplicit false

namespace RegexC0

public section

c0_header_record_bytes! [RxCfg, RxCtx] "rx.h"

end

end RegexC0
