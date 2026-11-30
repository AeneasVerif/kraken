/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly2Spec
public import LeanQbe.T.Examples.Arisca.Proof.Poly1
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_add_q
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_load_rule

/-!
# Legacy Compatibility Shell (`Arisca.Proof.Poly2Base`)

Re-exports FrameCalc WP proofs from `Arisca.Proofs.Poly.{ar_add_q,ar_load_rule}`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly
  (tMem_focus_cur rsMem_unfold polyEval_congr_prefix polyEvalRange_congr_prefix
   monoTotalWords_congr_prefix arCtx_lengths ar_add_q_wp polyEval_eq_polyEvalRange_of_prefix
   symListAt_congr_slice ar_load_rule_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
