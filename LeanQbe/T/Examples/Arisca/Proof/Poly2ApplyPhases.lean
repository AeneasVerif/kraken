/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly2ApplyBase
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ApplyPhases

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Poly2ApplyPhases`

Re-exports `apply_bx_loop_wp`, `apply_slR_loop_wp`, and budget/Vq predicates from
`Arisca.Proofs.Poly.ApplyPhases`. Retired in Wave 3.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly
  (VqRowOk VqRowPreOk bx_strictInc_snoc bxSymLenSum_set_nb apply_need_lt_u32_mul
   apply_step_budget_le apply_row_budget_le apply_outer_budget_le vqRowPreOk_to_ok
   wp_store_arr8_abs apply_bx_loop_wp apply_slR_loop_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
