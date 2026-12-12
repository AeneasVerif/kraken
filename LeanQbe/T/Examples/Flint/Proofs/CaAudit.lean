/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Flint.Proofs.CaModule
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Strict `<= std3` Axiom Audit for FLINT / Calcium (`Flint/Proofs/CaAudit.lean`)

Runs `#assert_std3` downstream of the compiled `CaModule` so `Std3Guard` shares a single
`.olean.private` environment (`pool.size = 1`) across all `107` Calcium WP proofs, `caTransLaws`,
`flintCaSegCert_closed`, `flintCalciumModule_allFns_wf`, and `flintCalciumModule_checkAcyclicTrie`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

#assert_std3 flintCaSegCert_closed
#assert_std3 flintCaSegCert
#assert_std3 caTransLaws_of_ref
#assert_std3 caTransLaws
#assert_std3 flintCalciumModule_allFns_wf
#assert_std3 flintCalciumModule_checkAcyclicTrie

end LeanQbe.T.Examples.Flint.Proofs
