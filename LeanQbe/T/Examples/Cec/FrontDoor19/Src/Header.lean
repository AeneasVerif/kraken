/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
import LeanQbe.T.Frontend.C0.Elab

/-!
# CEC AIGER 1.9 Front-Door Shared C0 Header (`Cec/FrontDoor19/Src/Header.lean`)

Registers `c0_header! "cec_frontdoor19_internal.h"` with `fd19_bool_u64_u64` while keeping
`Cec/FrontDoor/Src/Header.lean` (`CecPairDesc` = 64 B, `FdCtx` = 200 B) untouched.

Strictly data-pure (`0` proof/spec/lemma dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

c0_header! "cec_frontdoor19_internal.h" "
typedef C0_RET3(bool, u64, u64) fd19_bool_u64_u64;
"

end

end LeanQbe.T.Examples.Cec.FrontDoor19.Src
