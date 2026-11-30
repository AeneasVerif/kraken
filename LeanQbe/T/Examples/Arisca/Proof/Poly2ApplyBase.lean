/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly2Spec
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ApplyBase

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Poly2ApplyBase`

Re-exports `ar_apply` pure algebra, bounds, and focus helpers from
`Arisca.Proofs.Poly.ApplyBase`. Retired in Wave 3.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly
  (bxTermSum bxSymLenSum rSymLenSum bxTermSum_zero bxTermSum_succ bxSymLenSum_zero
   bxSymLenSum_succ rSymLenSum_zero rSymLenSum_succ rSymLenSum_add_nr apply_need_lt_u64
   polyEval_eq_nonBxTermSum_add_bxTermSum bxSymLenSum_add_nb_le_monoTotalWords
   monoValL_filter_and_sym termEval_subst_prod foldl_mul_left_add apply_row_sum_eq
   monoValL_partner_conflict bxSymLenSum_congr bxTermSum_congr nonBxRangeSum_congr
   list_getD_take list_getD_append_left list_getD_append_right symListAt_take_eq
   monoSliceOk_take symListAt_congr_take array32_split_at array32_join_written
   poolTail_split tqMem_apply_focus)

end LeanQbe.T.Examples.Arisca.Proof

end
