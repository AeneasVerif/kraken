/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0FfiProof1
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_sentinel_byte_idx
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_nat_bytes_len
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_nat_bytes_ptr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_nat_of_bytes
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_nat_wrap_ok
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_ba_to_nat_s
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_nat_s_to_ba

/-!
# Legacy Compatibility Shell for `LcnfC0FfiProof2`

Specializes the `7` canonical `Γ`-parametric WP proofs from `Runtime.Proofs.Ffi.*` to closed
`ffiEnv` using `Runtime.Spec.Ffi.has_* ffiEnv_sat{,_extern}`. Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
  (has_lcnf_alloc has_r2_mem_copy_bytes has_lcnf_ffi_sentinel_byte_idx has_lcnf_ffi_nat_of_bytes
    has_lcnf_ffi_mk_ok has_lcnf_ffi_ba_len has_lcnf_ffi_nat_wrap_ok has_lcnf_ffi_nat_bytes_len
    has_lcnf_ffi_nat_bytes_ptr has_lcnf_ffi_ba_wrap_ok)

theorem lcnf_ffi_sentinel_byte_idx_wp :
    ∀ xs m Q X, ffiSentinelByteIdxSpec xs m Q X →
      Func.wp ffiEnv lcnf_ffi_sentinel_byte_idx.body xs m Q X :=
  Runtime.Proofs.Ffi.lcnf_ffi_sentinel_byte_idx_wp ffiEnv

theorem lcnf_ffi_nat_bytes_len_wp :
    ∀ xs m Q X, ffiNatBytesLenSpec xs m Q X →
      Func.wp ffiEnv lcnf_ffi_nat_bytes_len.body xs m Q X :=
  Runtime.Proofs.Ffi.lcnf_ffi_nat_bytes_len_wp ffiEnv
    (has_lcnf_ffi_sentinel_byte_idx ffiEnv_sat)

theorem lcnf_ffi_nat_bytes_ptr_wp :
    ∀ xs m Q X, ffiNatBytesPtrSpec xs m Q X →
      Func.wp ffiEnv lcnf_ffi_nat_bytes_ptr.body xs m Q X :=
  Runtime.Proofs.Ffi.lcnf_ffi_nat_bytes_ptr_wp ffiEnv

theorem lcnf_ffi_nat_of_bytes_wp :
    ∀ xs m Q X, ffiNatOfBytesSpec xs m Q X →
      Func.wp ffiEnv lcnf_ffi_nat_of_bytes.body xs m Q X :=
  Runtime.Proofs.Ffi.lcnf_ffi_nat_of_bytes_wp ffiEnv (has_lcnf_alloc ffiEnv_sat_extern)
    (has_r2_mem_copy_bytes ffiEnv_sat_extern)

theorem lcnf_ffi_nat_wrap_ok_wp :
    ∀ xs m Q X, ffiNatWrapOkSpec xs m Q X →
      Func.wp ffiEnv lcnf_ffi_nat_wrap_ok.body xs m Q X :=
  Runtime.Proofs.Ffi.lcnf_ffi_nat_wrap_ok_wp ffiEnv (has_lcnf_ffi_nat_of_bytes ffiEnv_sat)
    (has_lcnf_ffi_mk_ok ffiEnv_sat)

theorem lcnf_ffi_ba_to_nat_s_wp :
    ∀ xs m Q X, ffiBaToNatSSpec xs m Q X →
      Func.wp ffiEnv lcnf_ffi_ba_to_nat_s.body xs m Q X :=
  Runtime.Proofs.Ffi.lcnf_ffi_ba_to_nat_s_wp ffiEnv (has_lcnf_ffi_ba_len ffiEnv_sat)
    (has_lcnf_ffi_nat_wrap_ok ffiEnv_sat)

theorem lcnf_ffi_nat_s_to_ba_wp :
    ∀ xs m Q X, ffiNatSToBaSpec xs m Q X →
      Func.wp ffiEnv lcnf_ffi_nat_s_to_ba.body xs m Q X :=
  Runtime.Proofs.Ffi.lcnf_ffi_nat_s_to_ba_wp ffiEnv (has_lcnf_ffi_nat_bytes_len ffiEnv_sat)
    (has_lcnf_ffi_nat_bytes_ptr ffiEnv_sat) (has_lcnf_ffi_ba_wrap_ok ffiEnv_sat)

end LeanQbe.T.LeanLCNF
