/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0ContainersSpec
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3aHelpers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_inc_obj
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_dec_obj
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_mem_copy_bytes
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.r2_cmp_byte_slices
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.lcnf_oob

/-!
# Legacy Compatibility Shell for `LcnfC0ContainersProof1`

Re-exports `Runtime.Proofs.Lib.Containers` helpers, `@[c0_load]`/`@[c0_store]` lemmas from
`Runtime.Proofs.Containers.L3aHelpers`, `r2_steps`/`r2_call` macros, and closed
`rtR2Env`-specialization `*_wp` wrappers for the 5 core container runtime helpers.
Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.C0Step

scoped macro "r2_steps" : tactic =>
  `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_steps))

scoped macro "r2_call" h:term : tactic =>
  `(tactic| refine LeanQbe.T.wp_call_of_spec _ _ ($h ?_))

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  ptr_add_nat_r2 bv64_and1_zero_of_mod8 r2_bv64_mul8_eq_ofNat bv64_8mul_eq_ofNat
  bv64_setWidth8_ofNat uint8_ofNat_setWidth8 bytes_nil_eq bytes_singleton_eq_cell8
  bytes_append bytes_split2 store_bytes_at_bv region_pop_byte region_pop_store_byte
  byte_to_region rtC0Inv_hdr_focus rtC0Inv_load_s_ba_empty rtC0Inv_store_s_ba_empty
  lcnfObjMem_header_body r2_lcnfObjMem_load_header lcnfObjMem_store_rc
  lcnfObjHeader_add1 lcnfObjHeader_sub1 lcnfObjMem_sarray_eq lcnfObjMem_array_eq
  cell64_sep_ne lcnfHeap_addr_ne lcnfHeap_nodup_addrs nodup_addr_eq_of_mem
  nonPersistRefs_foldl_shift nonPersistRefs_cons nonPersistRefs_append
  nonPersistRefs_focus handlesRcSound_exclusive_no_aliases
  lcnfObjMem_array_incChildren_map incChildrenObjs_length lcnfObjMem_incChildren_step)

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers (
  r2_c0_load_cell64 r2_c0_store_cell64 r2_c0_load_cell64_add8 r2_c0_store_cell64_add8
  r2_c0_load_cell64_add16 r2_c0_store_cell64_add16
  r2_c0_load_array64_mul8 r2_c0_store_array64_mul8
  r2_c0_load_array64_add24_mul8 r2_c0_store_array64_add24_mul8
  r2_c0_load_bytes_bv r2_c0_load_bytes_add24 r2_c0_store_bytes_bv r2_c0_store_bytes_add24)

theorem r2_inc_obj_wp :
    ∀ xs m Q X, r2IncObjSpec xs m Q X → Func.wp rtR2Env r2_inc_obj_body xs m Q X :=
  Runtime.Proofs.Containers.r2_inc_obj_wp rtR2Env

theorem r2_dec_obj_wp :
    ∀ xs m Q X, r2DecObjSpec xs m Q X → Func.wp rtR2Env r2_dec_obj_body xs m Q X :=
  Runtime.Proofs.Containers.r2_dec_obj_wp rtR2Env
    (Runtime.Spec.Containers.has_lcnf_dec_ref_cold rtR2Env_sat_extern)

theorem r2_mem_copy_bytes_wp :
    ∀ xs m Q X,
      r2MemCopyBytesSpec xs m Q X → Func.wp rtR2Env r2_mem_copy_bytes_body xs m Q X :=
  Runtime.Proofs.Containers.r2_mem_copy_bytes_wp rtR2Env

theorem r2_cmp_byte_slices_wp :
    ∀ xs m Q X,
      r2CmpByteSlicesSpec xs m Q X → Func.wp rtR2Env r2_cmp_byte_slices_body xs m Q X :=
  Runtime.Proofs.Containers.r2_cmp_byte_slices_wp rtR2Env

theorem lcnf_oob_wp :
    ∀ xs m Q X, lcnfOobSpec xs m Q X → Func.wp rtR2Env lcnf_oob_body xs m Q X :=
  Runtime.Proofs.Containers.lcnf_oob_wp rtR2Env
    (Runtime.Spec.Containers.has_r2_inc_obj rtR2Env_sat)

end LeanQbe.T.LeanLCNF
