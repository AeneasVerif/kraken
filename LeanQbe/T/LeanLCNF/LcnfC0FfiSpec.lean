/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.LcnfC0StringsSpec
public import LeanQbe.T.LeanLCNF.LcnfC0BigNumMath
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
public import LeanQbe.T.Logic.C0StepRules
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Cells
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi

/-!
# Legacy Compatibility Shell for `LcnfC0FfiSpec`

Re-exports `Runtime.Spec.Ffi` (all `15` per-function FFI adapter contracts + `Base` predicates)
and `Runtime.Proofs.Lib.Ffi` (top-down `s_end` carve/reclaim framing + byte/limb bridges), and
derives legacy closed `ffiSpecEntries` / `ffiEnv`, `ffiEnv_sat`, and all `11` `ffiEnv_*` lookup
lemmas from canonical `Runtime.Spec.Ffi.has_*` theorems. Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T

export LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi (
  ffiCarveWend ffiCarveWcap ffiCarveOk instDecidableFfiCarveOk ffiCarveWptr
  bv64_and_not7_toNat ffiCarveWend_props ffiCarveWptr_props
  mkFfiResOkObj FfiResOkCanon RtMpzNatCanon RtNatRep mkMpzNatObj
  natSLimbCount natSAllocBytes bytesToLimbs64
  ffiGetEndSpec ffiCarveScratchSpec ffiRestoreScratchSpec ffiBaPtrSpec ffiBaLenSpec
  ffiMkOkSpec ffiBaOfBytesSpec ffiBaWrapOkSpec ffiSentinelByteIdxSpec
  ffiNatBytesLenSpec ffiNatBytesPtrSpec ffiNatOfBytesSpec ffiNatWrapOkSpec
  ffiBaToNatSSpec ffiNatSToBaSpec)

namespace FfiResOkCanon
export LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.FfiResOkCanon (wf)
end FfiResOkCanon

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  ffiCarveWcap_bv_eq rtC0Inv_carve_top_split rtC0Inv_restore_top_merge
  mkFfiResOkObj_canon mkFfiResOkObj_header lcnfObjMem_mkFfiResOkObj
  mkMpzNatObj_header lcnfObjMem_mkMpzNatObj
  intToBytes_nat_eq_natToBytesLE bytesToNatLE_intToBytes8 bytesToNatLE_bytesN8
  array64_eq_bytesN8 bytesToLimbs64_length bytesN8_bytesToLimbs64
  bytes_eq_array64_of_len_mul8 mpzNatCanon_natOfBytesS_bytesN8
  mpzNatCanon_natOfBytesS_split taggedNat_natOfBytesS_cell64_split
  sentinelByteIdx_mpz_spec)

/-- Specification table for `ffiMod` (15 defined FFI adapters + 2 `rtC0CoreMod` externs). -/
@[expose] def ffiSpecEntries : List SpecEntry :=
  [ SpecEntry.ofFn lcnf_ffi_get_end ffiGetEndSpec true
  , SpecEntry.ofFn lcnf_ffi_carve_scratch ffiCarveScratchSpec true
  , SpecEntry.ofFn lcnf_ffi_restore_scratch ffiRestoreScratchSpec true
  , SpecEntry.ofFn lcnf_ffi_ba_ptr ffiBaPtrSpec true
  , SpecEntry.ofFn lcnf_ffi_ba_len ffiBaLenSpec true
  , SpecEntry.ofFn lcnf_ffi_mk_ok ffiMkOkSpec true
  , SpecEntry.ofFn lcnf_ffi_ba_of_bytes ffiBaOfBytesSpec true
  , SpecEntry.ofFn lcnf_ffi_ba_wrap_ok ffiBaWrapOkSpec true
  , SpecEntry.ofFn lcnf_ffi_sentinel_byte_idx ffiSentinelByteIdxSpec true
  , SpecEntry.ofFn lcnf_ffi_nat_bytes_len ffiNatBytesLenSpec true
  , SpecEntry.ofFn lcnf_ffi_nat_bytes_ptr ffiNatBytesPtrSpec true
  , SpecEntry.ofFn lcnf_ffi_nat_of_bytes ffiNatOfBytesSpec true
  , SpecEntry.ofFn lcnf_ffi_nat_wrap_ok ffiNatWrapOkSpec true
  , SpecEntry.ofFn lcnf_ffi_ba_to_nat_s ffiBaToNatSSpec true
  , SpecEntry.ofFn lcnf_ffi_nat_s_to_ba ffiNatSToBaSpec true
  , ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩
  , ⟨"r2_mem_copy_bytes", [i64, i64, i64], [], r2MemCopyBytesSpec, false⟩ ]

/-- Specification environment for verifying `ffiMod`. -/
@[expose] def ffiEnv : Env := Env.ofTable ffiSpecEntries

theorem ffiSpecEntries_nodup : (ffiSpecEntries.map SpecEntry.name).Nodup :=
  Runtime.Spec.Ffi.allSpecs_nodup

/-- Closed `ffiEnv` satisfies the full `17`-row canonical `Runtime.Spec.Ffi.allSpecs`. -/
theorem ffiEnv_sat_all : ffiEnv.Sat Runtime.Spec.Ffi.allSpecs :=
  Env.Sat.ofTable_self ffiSpecEntries_nodup

/-- Closed `ffiEnv` satisfies all `15` canonical `Runtime.Spec.Ffi.specs` rows. -/
theorem ffiEnv_sat : ffiEnv.Sat Runtime.Spec.Ffi.specs :=
  ffiEnv_sat_all.left

/-- Closed `ffiEnv` satisfies the `2` extern rows `Runtime.Spec.Ffi.externSpecs`. -/
theorem ffiEnv_sat_extern : ffiEnv.Sat Runtime.Spec.Ffi.externSpecs :=
  ffiEnv_sat_all.right

theorem ffiEnv_lcnf_alloc {xs m Q X} :
    lcnfAllocRemSpec xs m Q X → ffiEnv "lcnf_alloc" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Ffi.has_lcnf_alloc ffiEnv_sat_extern xs m Q X

theorem ffiEnv_r2_mem_copy_bytes {xs m Q X} :
    r2MemCopyBytesSpec xs m Q X → ffiEnv "r2_mem_copy_bytes" [i64, i64, i64] [] xs m Q X :=
  Runtime.Spec.Ffi.has_r2_mem_copy_bytes ffiEnv_sat_extern xs m Q X

theorem ffiEnv_ba_len {xs m Q X} :
    ffiBaLenSpec xs m Q (fun _ _ _ _ => False) →
    ffiEnv "lcnf_ffi_ba_len" [i64] [i64] xs m Q X :=
  fun h => Runtime.Spec.Ffi.has_lcnf_ffi_ba_len ffiEnv_sat xs m Q X
    (Runtime.Spec.Ffi.ffiBaLenSpec_xfree _ _ _ _ _ h)

theorem ffiEnv_mk_ok {xs m Q X} :
    ffiMkOkSpec xs m Q (fun _ _ _ _ => False) →
    ffiEnv "lcnf_ffi_mk_ok" [i64, i64] [i64] xs m Q X :=
  fun h => Runtime.Spec.Ffi.has_lcnf_ffi_mk_ok ffiEnv_sat xs m Q X
    (Runtime.Spec.Ffi.ffiMkOkSpec_xfree _ _ _ _ _ h)

theorem ffiEnv_ba_of_bytes {xs m Q X} :
    ffiBaOfBytesSpec xs m Q (fun _ _ _ _ => False) →
    ffiEnv "lcnf_ffi_ba_of_bytes" [i64, i64, i64] [i64] xs m Q X :=
  fun h => Runtime.Spec.Ffi.has_lcnf_ffi_ba_of_bytes ffiEnv_sat xs m Q X
    (Runtime.Spec.Ffi.ffiBaOfBytesSpec_xfree _ _ _ _ _ h)

theorem ffiEnv_ba_wrap_ok {xs m Q X} :
    ffiBaWrapOkSpec xs m Q (fun _ _ _ _ => False) →
    ffiEnv "lcnf_ffi_ba_wrap_ok" [i64, i64, i64] [i64] xs m Q X :=
  fun h => Runtime.Spec.Ffi.has_lcnf_ffi_ba_wrap_ok ffiEnv_sat xs m Q X
    (Runtime.Spec.Ffi.ffiBaWrapOkSpec_xfree _ _ _ _ _ h)

theorem ffiEnv_sentinel_byte_idx {xs m Q X} :
    ffiSentinelByteIdxSpec xs m Q (fun _ _ _ _ => False) →
    ffiEnv "lcnf_ffi_sentinel_byte_idx" [i64] [i64] xs m Q X :=
  fun h => Runtime.Spec.Ffi.has_lcnf_ffi_sentinel_byte_idx ffiEnv_sat xs m Q X
    (Runtime.Spec.Ffi.ffiSentinelByteIdxSpec_xfree _ _ _ _ _ h)

theorem ffiEnv_nat_bytes_len {xs m Q X} :
    ffiNatBytesLenSpec xs m Q (fun _ _ _ _ => False) →
    ffiEnv "lcnf_ffi_nat_bytes_len" [i64] [i64] xs m Q X :=
  fun h => Runtime.Spec.Ffi.has_lcnf_ffi_nat_bytes_len ffiEnv_sat xs m Q X
    (Runtime.Spec.Ffi.ffiNatBytesLenSpec_xfree _ _ _ _ _ h)

theorem ffiEnv_nat_bytes_ptr {xs m Q X} :
    ffiNatBytesPtrSpec xs m Q (fun _ _ _ _ => False) →
    ffiEnv "lcnf_ffi_nat_bytes_ptr" [i64, i64] [i64] xs m Q X :=
  fun h => Runtime.Spec.Ffi.has_lcnf_ffi_nat_bytes_ptr ffiEnv_sat xs m Q X
    (Runtime.Spec.Ffi.ffiNatBytesPtrSpec_xfree _ _ _ _ _ h)

theorem ffiEnv_nat_of_bytes {xs m Q X} :
    ffiNatOfBytesSpec xs m Q (fun _ _ _ _ => False) →
    ffiEnv "lcnf_ffi_nat_of_bytes" [i64, i64, i64] [i64] xs m Q X :=
  fun h => Runtime.Spec.Ffi.has_lcnf_ffi_nat_of_bytes ffiEnv_sat xs m Q X
    (Runtime.Spec.Ffi.ffiNatOfBytesSpec_xfree _ _ _ _ _ h)

theorem ffiEnv_nat_wrap_ok {xs m Q X} :
    ffiNatWrapOkSpec xs m Q (fun _ _ _ _ => False) →
    ffiEnv "lcnf_ffi_nat_wrap_ok" [i64, i64, i64] [i64] xs m Q X :=
  fun h => Runtime.Spec.Ffi.has_lcnf_ffi_nat_wrap_ok ffiEnv_sat xs m Q X
    (Runtime.Spec.Ffi.ffiNatWrapOkSpec_xfree _ _ _ _ _ h)

end LeanQbe.T.LeanLCNF

end
