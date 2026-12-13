/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Flint.Proofs.CaModule
import LeanQbe.T.Examples.Flint.Proofs.CalciumUnit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Strict `<= std3` Axiom Audit for FLINT / Calcium (`Flint/Proofs/CaAudit.lean`)

Runs `#assert_std3` downstream of `CaModule` and `CalciumUnit` so `Std3Guard` verifies all `110`
Calcium WP proofs, `caTransLaws`, `flintCaSegCert_closed`, and the full `491`-function closed
whole-module theorem `flintCalciumMod_ok` + `flintCalciumUnit` (`0` externs, `0` exits, acyclic).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

#assert_std3 flintCaSegCert_closed
#assert_std3 flintCaSegCert
#assert_std3 caTransLaws_of_ref
#assert_std3 caTransLaws
#assert_std3 flintCalciumModule_allFns_wf
#assert_std3 flintCalciumModule_checkAcyclicTrie
#assert_std3 flintCalciumMod_ok_of
#assert_std3 flintCalciumMod_ok
#assert_std3 flintCalciumUnit
#assert_std3 caCtxState_wf_toRef_valid
#assert_std3 caCtxState_init_invariants
#assert_std3 caStep_preserves_invariants
#assert_std3 flintCalcium_ctx_init_sound
#assert_std3 flintCalcium_ca_check_is_zero_sound
#assert_std3 flintCalcium_ca_check_equal_sound
#assert_std3 flintCalcium_ca_sqrt_sound
#assert_std3 flintCalcium_ca_conj_sound
#assert_std3 flintCalcium_ca_mat_det_sound

end LeanQbe.T.Examples.Flint.Proofs
