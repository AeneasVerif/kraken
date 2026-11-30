/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly2Base
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.Sp0Helpers

/-!
# Legacy Compatibility Shell (`Arisca.Proof.Poly2Sp0Base`)

Re-exports FrameCalc SP0 loop helpers from `Arisca.Proofs.Poly.Sp0Helpers`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly
  (qMem_focus_q sp0_outSum_take_succ sp0_outSlice_succ sp0_out_step_odd_gen
   sp0_out_step_even_gen sp0_out_step_odd sp0_out_step_even inTerm sp0_inSum_drop_take_succ
   Sp0LoopState buildSp0_pack_mem sp0_call_addQ_wp sp0_loop2_step_ge sp0_loop2_row_done
   sp0_done_eval_eq sp0_merge_exit_ok sp0StepStraight sp0FindElse sp0KBodyExpr sp0_k_body_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
