/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Flint.Proofs.CaModule
import LeanQbe.T.Examples.Flint.Proofs.CalciumUnit
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsModule
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsUnit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Strict `<= std3` Axiom Audit for FLINT Calcium & `qqbar_roots` (`Flint/Proofs/CaAudit.lean`)

Runs `#assert_std3` downstream of `CaModule`, `CalciumUnit`, `QqbarRootsModule`, and
`QqbarRootsUnit` so `Std3Guard` verifies all `110` Calcium WP proofs, `caTransLaws`,
`flintCaSegCert_closed`, the full `491`-function closed whole-module theorem
`flintCalciumMod_ok` + `flintCalciumUnit` (`0` externs, `0` exits, acyclic), and all `15`
`qqbar_roots_*` WP proofs + `flintQqbarRootsSegCert` / `flintQqbarRootsMod_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

/-! ## Calcium (`CaModule` & `CalciumUnit`) -/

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

/-! ## `qqbar_roots` (`QqbarRootsModule` & `QqbarRootsUnit`) -/

#assert_std3 flintQqbarRootsMod_ok
#assert_std3 flintQqbarRootsUnit
#assert_std3 flintQqbarRootsMod_checkAcyclicTrie
#assert_std3 flintQqbarRootsMod_allFns_wf
#assert_std3 flintQqbarRootsSegCert
#assert_std3 flintQqbarRoots_allFns_wf
#assert_std3 flintQqbarRootsFullSpecs_sigs
#assert_std3 qqbar_cmp_root_order_wp
#assert_std3 qqbar_fmpq_poly_to_sqfree_z_wp
#assert_std3 qqbar_cauchy_bound_pow2_wp
#assert_std3 qqbar_eval_zpoly_sgn_wp
#assert_std3 qqbar_sturm_build_wp
#assert_std3 qqbar_sturm_var_wp
#assert_std3 qqbar_br_mid_wp
#assert_std3 qqbar_pull_endpoint_wp
#assert_std3 qqbar_bisect_refine_real_wp
#assert_std3 qqbar_sturm_push_wp
#assert_std3 qqbar_sturm_isolate_dfs_wp
#assert_std3 qqbar_roots_fmpq_poly_real_cert_wp
#assert_std3 qqbar_aberth_isolate_all_wp
#assert_std3 qqbar_swap_elem_wp
#assert_std3 qqbar_roots_fmpq_poly_wp

end LeanQbe.T.Examples.Flint.Proofs
