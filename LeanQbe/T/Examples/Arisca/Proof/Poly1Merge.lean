/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly1Sort
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1MergeHelpers

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Poly1Merge`

Re-exports `MergeProdInv` and merge-products helpers from `Arisca.Proofs.Poly.Poly1MergeHelpers`.
Retired in Wave 3 (`A12`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly
  (strictIncBelow_cur_sub_bp tqMem_merge_focus tailWordSum tailQWordSum tailWordSum_zero
   tailWordSum_nil tailQWordSum_nil tailQWordSum_zero_le merge_bx_all_visited MergeProdInv
   merge_cadd_step merge_push_q_step merge_copy_step merge_skip_bx_step)

end LeanQbe.T.Examples.Arisca.Proof

end
