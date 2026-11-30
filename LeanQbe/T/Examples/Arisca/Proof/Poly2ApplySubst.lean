/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly2ApplyVq
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ApplySubst

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Poly2ApplySubst`

Re-exports `ApplyLoopCtx`, `ApplyInnerInv`, `ApplyOuterInv`, and `apply_outer_exit_wp`
from `Arisca.Proofs.Poly.ApplySubst`. Retired in Wave 3.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly
  (wp_load_arr8_u32 polyEval_range_congr apply_bv32_add1_lt apply_pt_plus_len
   apply_bv32_of_pt apply_cmul_zero apply_emit_step_inv apply_emit_step_eval
   apply_van_step_true apply_van_zero_prod ApplyLoopCtx ApplyInnerInv ApplyOuterInv
   apply_inner_row_done apply_inner_skip_step apply_outer_exit_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
