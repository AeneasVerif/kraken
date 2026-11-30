/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.OpsDivCpopHelpers
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.Basic
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.DivHelpers

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.OpsDivCpop1Helpers`)

Re-exports shared division loop expressions and WP helpers from
`Proofs.OpsDivCpop.{Basic,DivHelpers}`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof.OpsDivCpop

export LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop (evalLit_extend_of_inv aig_len_pos_of_inv
  aigLen_le_of_inv_le sliceVal_extend sliceVal_zero_of_all sliceLitsWf_zero_of_all
  sliceLitsWf_of_agree sliceLitsWf_of_inv_le getD_set_eq getD_set_ne blastFrame_with_lits_len
  wp_load_hdr_oom wp_store_hdr_oom wp_load_hdr_lits_ptr udivRelRetExpr udivZeroLoopExpr
  udivShiftRprimeExpr udivShiftQExpr udivZeroRprimeExpr udivStepIterExpr udivStepLoopExpr
  bv_udiv_rel_ret_wp bv_udiv_alloc_rel_wp bv_udiv_zero_loop_wp bv_udiv_shift_rprime_wp
  bv_udiv_shift_q_wp bv_udiv_zero_rprime_wp bv_udiv_step_loop_wp)

end LeanQbe.T.Examples.Bitblast.Proof.OpsDivCpop
