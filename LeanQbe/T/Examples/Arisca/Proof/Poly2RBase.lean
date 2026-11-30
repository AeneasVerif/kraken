/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly2Base
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.RHelpers
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.RPass2Loop

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Poly2RBase`

Re-exports `Arisca.Proofs.Poly.RHelpers` and `Arisca.Proofs.Poly.RPass2Loop`. Retired in Wave 3.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly (
  flipCond flipCount dedupPush expandStep expandTermEval expandSum ruleBt8 ruleBw8 CombineRInv
  buildRPass2Ro SymsBound.congr_prefix SymsBound.mono_range flipCount_nil flipCount_cons
  flipCount_append flipCount_le_length monoValL_append monoValL_dedupPush dedupPush_length_le
  mem_dedupPush expandFold_shift expandFold_len_le expandFold_symsBound expandSum_eq ruleBt8_succ
  ruleBw8_succ monoTotalWords_range_le ruleBt8_le ruleBw8_le rules_flipped_eval rMem_unfold
  buildR_pass2_pack buildRPass2Ro_flipped buildRPass2Ro_rsM buildRPass2Ro_rsL buildRPass2Ro_rsH
  buildRPass2Ro_rsPool bv32_and1_eq_zero_iff bv32_shr1_toNat bv64_shl1_toNat bv64_shr_and1_toNat
  bv64_one_and_mlo bv32_xor1_toNat bv32_xor1_small loadVal_arr8_idx wp_load_arr8_idx
  wp_store_arr64_abs wp_load_arr32_add wp_store_arr32_add wp_store_arr32_add0 pass2_dedup_slice_ok
  pass2_finalize_slice expandFold_par_xor expandFold_pairwise pass2_S_done_inv symListAt_take_succ
  CombineRInv.start CombineRInv.step_drop CombineRInv.step_emit
  buildRPass2EntryExpr buildRPass2P2Exit buildRPass2AfterExpr buildRPass2SExpr buildRPass2SBranches
  buildRPass2JExpr buildRPass2JAfterExpr nat_xor1_mod2 list_getLast?_some_eq neg_polyEvalRange
  expandSum_signed_eq ruleBt8_mono ruleBw8_mono flipCond_true_bv flipCond_false_nz_bv
  flipCond_false_odd_bv buildR_pass2_J_wp
)

end LeanQbe.T.Examples.Arisca.Proof

end
