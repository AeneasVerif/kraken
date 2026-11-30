/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0ContainersCow
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_alloc_sarray
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_ensure_excl_ba
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_empty
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_mk_empty
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_mk
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_get
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_set
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_push
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_ba_cmp_op

/-!
# Legacy Compatibility Shell for `LcnfC0ContainersProof2`

Re-exports `ByteArray` canonical/memory helpers and closed `rtR2Env`-specialization `*_wp`
wrappers for all 9 `ByteArray` runtime helpers and primitives. Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  align8_idemp baAllocBytes_ge baAllocBytes_mod8 ba_sz_mask_toNat mkBaObj_totalBytes
  mkBaObj_mem_of_parts lcnfObjMem_mkBaObj_eq_of_canon lcnfObjMem_sarray_elim)

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers (uint8_ofNat_truncate8)

theorem r2_alloc_sarray_wp :
    ∀ xs m Q X, r2AllocSarraySpec xs m Q X → Func.wp rtR2Env r2_alloc_sarray_body xs m Q X :=
  Runtime.Proofs.Containers.r2_alloc_sarray_wp rtR2Env
    (Runtime.Spec.Containers.has_lcnf_alloc rtR2Env_sat_extern)

theorem r2_ensure_excl_ba_wp :
    ∀ xs m Q X,
      r2EnsureExclBaSpec xs m Q X → Func.wp rtR2Env r2_ensure_excl_ba_body xs m Q X :=
  Runtime.Proofs.Containers.r2_ensure_excl_ba_wp rtR2Env
    (Containers.has_r2_alloc_sarray rtR2Env_sat) (Containers.has_r2_mem_copy_bytes rtR2Env_sat)
    (Containers.has_lcnf_free_obj rtR2Env_sat_extern)

theorem lcnf_ba_empty_wp :
    ∀ xs m Q X, lcnfBaEmptySpec xs m Q X → Func.wp rtR2Env lcnf_ba_empty_body xs m Q X :=
  Runtime.Proofs.Containers.lcnf_ba_empty_wp rtR2Env
    (Runtime.Spec.Containers.has_r2_alloc_sarray rtR2Env_sat)
    (Runtime.Spec.Containers.has_lcnf_mark_persistent rtR2Env_sat_extern)

theorem lcnf_ba_mk_empty_wp :
    ∀ xs m Q X, lcnfBaMkEmptySpec xs m Q X → Func.wp rtR2Env lcnf_ba_mk_empty_body xs m Q X :=
  Runtime.Proofs.Containers.lcnf_ba_mk_empty_wp rtR2Env
    (Runtime.Spec.Containers.has_r2_alloc_sarray rtR2Env_sat)

theorem lcnf_ba_mk_wp :
    ∀ xs m Q X, lcnfBaMkSpec xs m Q X → Func.wp rtR2Env lcnf_ba_mk_body xs m Q X :=
  Runtime.Proofs.Containers.lcnf_ba_mk_wp rtR2Env
    (Runtime.Spec.Containers.has_r2_alloc_sarray rtR2Env_sat)
    (Runtime.Spec.Containers.has_r2_dec_obj rtR2Env_sat)

theorem lcnf_ba_get_wp :
    ∀ xs m Q X, lcnfBaGetSpec xs m Q X → Func.wp rtR2Env lcnf_ba_get_body xs m Q X :=
  Runtime.Proofs.Containers.lcnf_ba_get_wp rtR2Env

theorem lcnf_ba_set_wp :
    ∀ xs m Q X, lcnfBaSetSpec xs m Q X → Func.wp rtR2Env lcnf_ba_set_body xs m Q X :=
  Runtime.Proofs.Containers.lcnf_ba_set_wp rtR2Env
    (Runtime.Spec.Containers.has_r2_ensure_excl_ba rtR2Env_sat)

theorem lcnf_ba_push_wp :
    ∀ xs m Q X, lcnfBaPushSpec xs m Q X → Func.wp rtR2Env lcnf_ba_push_body xs m Q X :=
  Runtime.Proofs.Containers.lcnf_ba_push_wp rtR2Env
    (Runtime.Spec.Containers.has_r2_ensure_excl_ba rtR2Env_sat)

theorem lcnf_ba_cmp_op_wp :
    ∀ xs m Q X, lcnfBaCmpOpSpec xs m Q X → Func.wp rtR2Env lcnf_ba_cmp_op_body xs m Q X :=
  Runtime.Proofs.Containers.lcnf_ba_cmp_op_wp rtR2Env
    (Runtime.Spec.Containers.has_r2_cmp_byte_slices rtR2Env_sat)

end LeanQbe.T.LeanLCNF
