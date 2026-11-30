/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly2RPass2
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.RCombine
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.RSort

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Poly2RSort`

Re-exports `Arisca.Proofs.Poly.RCombine` and `Arisca.Proofs.Poly.RSort`. Retired in Wave 3.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly (
  buildRPass4Expr bv64_zext32 wp_load_arr32_idx0 merge_w_bounds_r merge_lo2w_r tailRWords
  buildR_combine_wp
  buildRMergeExpr buildR_sort_wp buildR_pass1_after bw_pass1_bound bt_pass1_bound
  pass1_bv64_bt_step pass1_bv64_bw_step
)

end LeanQbe.T.Examples.Arisca.Proof

end
