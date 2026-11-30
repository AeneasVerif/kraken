module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.LcnfC0StringsSpec
public import LeanQbe.T.LeanLCNF.LcnfC0ContainersProof1
public import LeanQbe.T.LeanLCNF.LcnfC0ContainersProof2
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.r2b_alloc_mpz
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.r2b_str_alloc_cap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.r2b_utf8_len
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.r2b_utf8_write
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.r2b_utf8_decode_step
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.r2b_utf8_decode_cp
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_str_alloc
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_char_op

/-!
Thin R11 compatibility shell re-exporting legacy helpers and specializing
the `Runtime.Proofs.Strings` leaf WPs to `rtR2bEnv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  ptr_add_nat_r2b
  bv64_add8_add8
  bv64_add8_add8_raw
  bv64_add16_add8
  bv64_add24_add8
  region_pop_bytes
  region_to_array64_sep
  strAllocBytes_ge
  strAllocBytes_mod8
  str_sz_mask_toNat
  mpz_sz_mask_toNat
  lcnfObjMem_string_eq
  mkStrObj_totalBytes
  mkStrObj_header
  mkStrObj_mem_of_parts
  strPayload_length
  str_scalarData_eq_payload_nul
  lcnfObjMem_string_elim
  lcnfObjMem_listCons_eq
  mkListConsObj_header
  mkListConsObj_mem
  r2b_lcnfObjMem_mpz_eq
  mkMpzObj_header
  obj_rc_of_mask_eq1
  obj_rc_ne1_of_mask
  header_and_mask_eq_rc
  str_sz_lt_max_iff
)

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings (
  r2b_c0_load_cell64_add24
  r2b_c0_store_cell64_add24
  r2b_c0_load_array64_add8_mul8
  r2b_c0_store_array64_add8_mul8
  r2b_c0_load_array64_add16_mul8
  r2b_c0_store_array64_add16_mul8
  r2b_c0_load_bytes_add32
  r2b_c0_store_bytes_add32
  r2b_c0_load_bytes_bv_addk
  r2b_c0_load_bytes_head
  r2b_c0_store_bytes_single
  bytes_to_region
)

public theorem r2b_alloc_mpz_wp :
    ∀ xs m Q X, r2bAllocMpzSpec xs m Q X → Func.wp rtR2bEnv r2b_alloc_mpz_body xs m Q X :=
  Runtime.Proofs.Strings.r2b_alloc_mpz_wp rtR2bEnv
    (has_lcnf_alloc rtR2bEnv_sat_extern)

public theorem r2b_str_alloc_cap_wp :
    ∀ xs m Q X, r2bStrAllocCapSpec xs m Q X →
      Func.wp rtR2bEnv r2b_str_alloc_cap_body xs m Q X :=
  Runtime.Proofs.Strings.r2b_str_alloc_cap_wp rtR2bEnv
    (has_lcnf_alloc rtR2bEnv_sat_extern)

public theorem r2b_utf8_len_wp :
    ∀ xs m Q X, r2bUtf8LenSpec xs m Q X → Func.wp rtR2bEnv r2b_utf8_len_body xs m Q X :=
  Runtime.Proofs.Strings.r2b_utf8_len_wp rtR2bEnv

public theorem r2b_utf8_write_wp :
    ∀ xs m Q X, r2bUtf8WriteSpec xs m Q X →
      Func.wp rtR2bEnv r2b_utf8_write_body xs m Q X :=
  Runtime.Proofs.Strings.r2b_utf8_write_wp rtR2bEnv

public theorem r2b_utf8_decode_step_wp :
    ∀ xs m Q X, r2bUtf8DecodeStepSpec xs m Q X →
      Func.wp rtR2bEnv r2b_utf8_decode_step_body xs m Q X :=
  Runtime.Proofs.Strings.r2b_utf8_decode_step_wp rtR2bEnv

public theorem r2b_utf8_decode_cp_wp :
    ∀ xs m Q X, r2bUtf8DecodeCpSpec xs m Q X →
      Func.wp rtR2bEnv r2b_utf8_decode_cp_body xs m Q X :=
  Runtime.Proofs.Strings.r2b_utf8_decode_cp_wp rtR2bEnv

public theorem lcnf_str_alloc_wp :
    ∀ xs m Q X, lcnfStrAllocSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_str_alloc_body xs m Q X :=
  Runtime.Proofs.Strings.lcnf_str_alloc_wp rtR2bEnv
    (has_r2b_str_alloc_cap rtR2bEnv_sat)

public theorem lcnf_char_op_wp :
    ∀ xs m Q X, lcnfCharOpSpec xs m Q X → Func.wp rtR2bEnv lcnf_char_op_body xs m Q X :=
  Runtime.Proofs.Strings.lcnf_char_op_wp rtR2bEnv
    (has_r2b_utf8_len rtR2bEnv_sat)

end LeanQbe.T.LeanLCNF
