/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsModule
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsUnit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Strict `<= std3` Axiom Audit for FLINT `qqbar_roots` (`Flint/Proofs/QqbarRootsAudit.lean`)

Runs `#assert_std3` downstream of the compiled `QqbarRootsModule` so `Std3Guard` shares a single
`.olean.private` environment (`pool.size = 1`) across all `15` `qqbar_roots_*` WP proofs and
`flintQqbarRootsSegCert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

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
