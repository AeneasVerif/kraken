/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_get_end
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_carve_scratch
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_restore_scratch
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_ba_ptr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_ba_len
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_mk_ok
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_ba_of_bytes
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_ba_wrap_ok
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_sentinel_byte_idx
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_nat_bytes_len
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_nat_bytes_ptr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_nat_of_bytes
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_nat_wrap_ok
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_ba_to_nat_s
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_nat_s_to_ba

/-!
# Segment Certificate Hub for `Ffi` (`Runtime.Proofs.Ffi`)

Upward-only hub assembling `specs_sigs` and `SegCert Spec.Ffi.externSpecs ffiMod.fns Spec.Ffi.specs`
from the `15` per-function leaf WP proofs under `Runtime/Proofs/Ffi/<c_fn>.lean` (`0` `public
section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open LeanQbe.T.LeanLCNF

/-- Signature list of `Spec.Ffi.specs` matches `ffiMod.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Ffi.specs.map SpecEntry.sig = ffiMod.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `ffiMod` (`15` functions, `deps = Spec.Ffi.externSpecs`). -/
public theorem cert :
    SegCert Spec.Ffi.externSpecs ffiMod.fns Spec.Ffi.specs := by
  intro Γ hExt hOwn
  have hAlloc := Spec.Ffi.has_lcnf_alloc hExt
  have hCopy := Spec.Ffi.has_r2_mem_copy_bytes hExt
  have hBaLen := Spec.Ffi.has_lcnf_ffi_ba_len hOwn
  have hMkOk := Spec.Ffi.has_lcnf_ffi_mk_ok hOwn
  have hBaOfBytes := Spec.Ffi.has_lcnf_ffi_ba_of_bytes hOwn
  have hBaWrapOk := Spec.Ffi.has_lcnf_ffi_ba_wrap_ok hOwn
  have hSent := Spec.Ffi.has_lcnf_ffi_sentinel_byte_idx hOwn
  have hNatBytesLen := Spec.Ffi.has_lcnf_ffi_nat_bytes_len hOwn
  have hNatBytesPtr := Spec.Ffi.has_lcnf_ffi_nat_bytes_ptr hOwn
  have hNatOfBytes := Spec.Ffi.has_lcnf_ffi_nat_of_bytes hOwn
  have hNatWrapOk := Spec.Ffi.has_lcnf_ffi_nat_wrap_ok hOwn
  simp only [TableImpl, ffiMod, lcnfFfi_fns, Spec.Ffi.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_get_end_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_carve_scratch_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_restore_scratch_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_ba_ptr_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_ba_len_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_mk_ok_wp Γ hAlloc⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_ba_of_bytes_wp Γ hAlloc hCopy⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_ba_wrap_ok_wp Γ hBaOfBytes hMkOk⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_sentinel_byte_idx_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_nat_bytes_len_wp Γ hSent⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_nat_bytes_ptr_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_nat_of_bytes_wp Γ hAlloc hCopy⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_nat_wrap_ok_wp Γ hNatOfBytes hMkOk⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_ba_to_nat_s_wp Γ hBaLen hNatWrapOk⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_nat_s_to_ba_wp Γ hNatBytesLen hNatBytesPtr hBaWrapOk⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
