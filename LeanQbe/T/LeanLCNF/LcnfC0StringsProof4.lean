/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0StringsProof4a
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_nat_to_str

/-!
# Legacy Compatibility Shell for `LcnfC0StringsProof4`

Specializes the `Γ`-parametric `lcnf_nat_to_str_wp` proof from
`Runtime.Proofs.Strings.lcnf_nat_to_str` to closed `rtR2bEnv` via
`Runtime.Spec.Strings.has_* rtR2bEnv_sat{,_extern}`. Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
  (has_r2b_str_alloc_cap has_r2b_alloc_mpz has_r2_alloc_sarray has_r2_dec_obj has_lcnf_free_obj)

/-- WP soundness proof for `lcnf_nat_to_str` specialized to `rtR2bEnv`. -/
theorem lcnf_nat_to_str_wp :
    ∀ xs m Q X, lcnfNatToStrSpec xs m Q X → Func.wp rtR2bEnv lcnf_nat_to_str_body xs m Q X :=
  Runtime.Proofs.Strings.lcnf_nat_to_str_wp rtR2bEnv (has_r2b_str_alloc_cap rtR2bEnv_sat)
    (has_r2b_alloc_mpz rtR2bEnv_sat) (has_r2_alloc_sarray rtR2bEnv_sat_extern)
    (has_r2_dec_obj rtR2bEnv_sat_extern) (has_lcnf_free_obj rtR2bEnv_sat_extern)

end LeanQbe.T.LeanLCNF
