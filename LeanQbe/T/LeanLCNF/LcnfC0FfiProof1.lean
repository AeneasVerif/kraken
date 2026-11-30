/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0FfiSpec
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_get_end
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_carve_scratch
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_restore_scratch
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_ba_ptr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_ba_len
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_mk_ok
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_ba_of_bytes
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_ba_wrap_ok

/-!
# Legacy Compatibility Shell for `LcnfC0FfiProof1`

Specializes the `8` canonical `Γ`-parametric WP proofs from `Runtime.Proofs.Ffi.*` to closed
`ffiEnv` using `Runtime.Spec.Ffi.has_* ffiEnv_sat{,_extern}`. Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
  (has_lcnf_alloc has_r2_mem_copy_bytes has_lcnf_ffi_ba_of_bytes has_lcnf_ffi_mk_ok)

theorem lcnf_ffi_get_end_wp :
    ∀ xs m Q X, ffiGetEndSpec xs m Q X →
      Func.wp ffiEnv lcnf_ffi_get_end.body xs m Q X :=
  Runtime.Proofs.Ffi.lcnf_ffi_get_end_wp ffiEnv

theorem lcnf_ffi_carve_scratch_wp :
    ∀ xs m Q X, ffiCarveScratchSpec xs m Q X →
      Func.wp ffiEnv lcnf_ffi_carve_scratch.body xs m Q X :=
  Runtime.Proofs.Ffi.lcnf_ffi_carve_scratch_wp ffiEnv

theorem lcnf_ffi_restore_scratch_wp :
    ∀ xs m Q X, ffiRestoreScratchSpec xs m Q X →
      Func.wp ffiEnv lcnf_ffi_restore_scratch.body xs m Q X :=
  Runtime.Proofs.Ffi.lcnf_ffi_restore_scratch_wp ffiEnv

theorem lcnf_ffi_ba_ptr_wp :
    ∀ xs m Q X, ffiBaPtrSpec xs m Q X →
      Func.wp ffiEnv lcnf_ffi_ba_ptr.body xs m Q X :=
  Runtime.Proofs.Ffi.lcnf_ffi_ba_ptr_wp ffiEnv

theorem lcnf_ffi_ba_len_wp :
    ∀ xs m Q X, ffiBaLenSpec xs m Q X →
      Func.wp ffiEnv lcnf_ffi_ba_len.body xs m Q X :=
  Runtime.Proofs.Ffi.lcnf_ffi_ba_len_wp ffiEnv

theorem lcnf_ffi_mk_ok_wp :
    ∀ xs m Q X, ffiMkOkSpec xs m Q X →
      Func.wp ffiEnv lcnf_ffi_mk_ok.body xs m Q X :=
  Runtime.Proofs.Ffi.lcnf_ffi_mk_ok_wp ffiEnv (has_lcnf_alloc ffiEnv_sat_extern)

theorem lcnf_ffi_ba_of_bytes_wp :
    ∀ xs m Q X, ffiBaOfBytesSpec xs m Q X →
      Func.wp ffiEnv lcnf_ffi_ba_of_bytes.body xs m Q X :=
  Runtime.Proofs.Ffi.lcnf_ffi_ba_of_bytes_wp ffiEnv (has_lcnf_alloc ffiEnv_sat_extern)
    (has_r2_mem_copy_bytes ffiEnv_sat_extern)

theorem lcnf_ffi_ba_wrap_ok_wp :
    ∀ xs m Q X, ffiBaWrapOkSpec xs m Q X →
      Func.wp ffiEnv lcnf_ffi_ba_wrap_ok.body xs m Q X :=
  Runtime.Proofs.Ffi.lcnf_ffi_ba_wrap_ok_wp ffiEnv (has_lcnf_ffi_ba_of_bytes ffiEnv_sat)
    (has_lcnf_ffi_mk_ok ffiEnv_sat)

end LeanQbe.T.LeanLCNF
