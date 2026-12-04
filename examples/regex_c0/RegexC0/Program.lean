module

public import RegexC0.Elab

/-!
# `RegexC0.Program`: the C0 membership checker

The header `c/rx.h` (`RxCfg`, `RxCtx`) and the functions of `c/rxm.c0`, elaborated into exposed
`<fn>_body`, `<fn>`, `rxm_fns`, `rxm_module` and `<fn>_wf`.
-/

set_option autoImplicit false

namespace RegexC0

open LeanQbe.T LeanQbe.T.Frontend.C0

@[expose] public section

rx_c0_header_file! "rx.h" "c/rx.h"

rx_c0_file! rxm "c/rxm.c0"

end

end RegexC0
