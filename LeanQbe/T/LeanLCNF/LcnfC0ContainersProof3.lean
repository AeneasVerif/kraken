/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0ContainersCow
import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_alloc_array
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_ensure_excl_array
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_array_mk_empty
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_array_get
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_array_set
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_array_push
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_array_pop
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_array_swap

/-!
# LeanLCNF R2 Array Soundness — Specialization Shell (`rtR2Env`)

Thin backward-compatibility wrapper specializing the `Γ`-parametric FrameCalc array proofs
from `LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.*` to `rtR2Env`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
  (has_lcnf_alloc has_lcnf_free_obj has_r2_alloc_array has_r2_ensure_excl_array
   has_r2_inc_obj has_r2_dec_obj)

/-- WP soundness proof for `r2_alloc_array` specialized to `rtR2Env`. -/
theorem r2_alloc_array_wp :
    ∀ xs m Q X, r2AllocArraySpec xs m Q X → Func.wp rtR2Env r2_alloc_array_body xs m Q X :=
  Runtime.Proofs.Containers.r2_alloc_array_wp rtR2Env (has_lcnf_alloc rtR2Env_sat_extern)

/-- WP soundness proof for `r2_ensure_excl_array` specialized to `rtR2Env`. -/
theorem r2_ensure_excl_array_wp :
    ∀ xs m Q X, r2EnsureExclArraySpec xs m Q X →
      Func.wp rtR2Env r2_ensure_excl_array_body xs m Q X :=
  Runtime.Proofs.Containers.r2_ensure_excl_array_wp rtR2Env
    (has_r2_alloc_array rtR2Env_sat) (has_r2_inc_obj rtR2Env_sat)
    (has_lcnf_free_obj rtR2Env_sat_extern)

/-- WP soundness proof for `lcnf_array_mk_empty` specialized to `rtR2Env`. -/
theorem lcnf_array_mk_empty_wp :
    ∀ xs m Q X, lcnfArrayMkEmptySpec xs m Q X →
      Func.wp rtR2Env lcnf_array_mk_empty_body xs m Q X :=
  Runtime.Proofs.Containers.lcnf_array_mk_empty_wp rtR2Env (has_r2_alloc_array rtR2Env_sat)

/-- WP soundness proof for `lcnf_array_get` specialized to `rtR2Env`. -/
theorem lcnf_array_get_wp :
    ∀ xs m Q X, lcnfArrayGetSpec xs m Q X → Func.wp rtR2Env lcnf_array_get_body xs m Q X :=
  Runtime.Proofs.Containers.lcnf_array_get_wp rtR2Env (has_r2_inc_obj rtR2Env_sat)

/-- WP soundness proof for `lcnf_array_set` specialized to `rtR2Env`. -/
theorem lcnf_array_set_wp :
    ∀ xs m Q X, lcnfArraySetSpec xs m Q X → Func.wp rtR2Env lcnf_array_set_body xs m Q X :=
  Runtime.Proofs.Containers.lcnf_array_set_wp rtR2Env
    (has_r2_ensure_excl_array rtR2Env_sat) (has_r2_dec_obj rtR2Env_sat)

/-- WP soundness proof for `lcnf_array_push` specialized to `rtR2Env`. -/
theorem lcnf_array_push_wp :
    ∀ xs m Q X, lcnfArrayPushSpec xs m Q X → Func.wp rtR2Env lcnf_array_push_body xs m Q X :=
  Runtime.Proofs.Containers.lcnf_array_push_wp rtR2Env (has_r2_ensure_excl_array rtR2Env_sat)

/-- WP soundness proof for `lcnf_array_pop` specialized to `rtR2Env`. -/
theorem lcnf_array_pop_wp :
    ∀ xs m Q X, lcnfArrayPopSpec xs m Q X → Func.wp rtR2Env lcnf_array_pop_body xs m Q X :=
  Runtime.Proofs.Containers.lcnf_array_pop_wp rtR2Env
    (has_r2_ensure_excl_array rtR2Env_sat) (has_r2_dec_obj rtR2Env_sat)

/-- WP soundness proof for `lcnf_array_swap` specialized to `rtR2Env`. -/
theorem lcnf_array_swap_wp :
    ∀ xs m Q X, lcnfArraySwapSpec xs m Q X → Func.wp rtR2Env lcnf_array_swap_body xs m Q X :=
  Runtime.Proofs.Containers.lcnf_array_swap_wp rtR2Env (has_r2_ensure_excl_array rtR2Env_sat)

end LeanQbe.T.LeanLCNF
