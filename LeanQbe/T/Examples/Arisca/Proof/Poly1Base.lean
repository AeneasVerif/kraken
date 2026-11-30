/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly0
public import LeanQbe.T.Examples.Arisca.Spec.Poly
public import LeanQbe.T.Examples.Arisca.Proofs.Lib.Poly
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_gallop

/-! # Legacy Compatibility Shell for `Arisca.Proof.Poly1Base` (retired in Wave 3 `A12`). -/

set_option autoImplicit false
public section
namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Spec.Poly
  (PermN strictIncBelow nonBxRangeSum nonBxTermSum SymsBound
   arSortCombineSpec arGallopSpec arMergeProductsSpec)
namespace PermN
export LeanQbe.T.Examples.Arisca.Spec.Poly.PermN (mem_lt nodup set_swap insert_shift)
end PermN
export LeanQbe.T.Examples.Arisca.Proofs.Poly
  (MergeChunkInv CombineInv wp_load_arr64_idx wp_store_arr64_idx list_take_range_map
   list_perm_middle_move polyEvalIdxOf_split_one polyEvalIdxOf_congr_coeff termEval_zero_coeff
   nonBxRangeSum_zero nonBxRangeSum_succ nonBxRangeSum_add nonBxRangeSum_split_one
   nonBxRangeSum_eq_polyEval_of_none monoTotalWords_le_of_nodup tqMem_focus_ix merge_chunk_perm
   mergeChunkPerm_done combine_cadd_step arCtxMem_lengths arCtxMem_lengths4 qm_pool_ptr_eq
   bv32_succ_toNat permN_range_id nodup_getElem_inj ins_e_val merge_w_loop_bounds
   merge_slice_bounds merge_lo_next_perm combine_idx_unmod combine_emit_ok ar_gallop_wp)
namespace strictIncBelow
export LeanQbe.T.Examples.Arisca.Proofs.Poly.strictIncBelow (any_eq)
end strictIncBelow
namespace MergeChunkInv
export LeanQbe.T.Examples.Arisca.Proofs.Poly.MergeChunkInv (step_p step_q)
end MergeChunkInv
namespace CombineInv
export LeanQbe.T.Examples.Arisca.Proofs.Poly.CombineInv (step_emit hJ0_eval step_skip)
end CombineInv

end LeanQbe.T.Examples.Arisca.Proof
end
