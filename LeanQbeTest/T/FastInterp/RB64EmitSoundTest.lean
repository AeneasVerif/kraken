/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.RB64.Statements
import LeanQbe.T.FastInterp.RB64.EmitLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# `RB64-PR2` Emission Soundness Contract & `<= std3` Axiom Audit Tests

Verifies:
1. Exact signature match against all five frozen `RB64-PR2` interfaces in `RB64/Statements.lean`:
   `EmitOpSound`, `EmitLoadSound`, `EmitStoreSound`, `EmitRetSound`, `EmitSoundBundle`.
2. Strictly `<= std3` axiom footprint (`0` sorry, `0` unsafe, `0` native_decide/bv_decide) via
   both `#assert_std3` and `AxiomAudit.checkDeclsStd3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.RB64EmitSoundTest

open LeanQbe.T.FastInterp.RB64

/-! ## 1. Frozen Contract Type-Match Checks -/

example : EmitOpSound := emitOp_sound
example : EmitLoadSound := emitLoad_sound
example : EmitStoreSound := emitStore_sound
example : EmitRetSound := emitRet_sound
example : EmitSoundBundle := emitSoundBundle

/-! ## 2. `<= std3` Axiom Audits -/

#assert_std3 LeanQbe.T.FastInterp.RB64.emitOp_sound
#assert_std3 LeanQbe.T.FastInterp.RB64.emitLoad_sound
#assert_std3 LeanQbe.T.FastInterp.RB64.emitStore_sound
#assert_std3 LeanQbe.T.FastInterp.RB64.emitRet_sound
#assert_std3 LeanQbe.T.FastInterp.RB64.emitSoundBundle

#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``LeanQbe.T.FastInterp.RB64.emitOp_sound,
  ``LeanQbe.T.FastInterp.RB64.emitLoad_sound,
  ``LeanQbe.T.FastInterp.RB64.emitStore_sound,
  ``LeanQbe.T.FastInterp.RB64.emitRet_sound,
  ``LeanQbe.T.FastInterp.RB64.emitSoundBundle
]

end LeanQbeTest.T.FastInterp.RB64EmitSoundTest
