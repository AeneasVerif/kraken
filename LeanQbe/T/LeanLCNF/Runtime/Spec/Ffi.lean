/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_get_end
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_carve_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_restore_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_ptr
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_mk_ok
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_of_bytes
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_wrap_ok
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_sentinel_byte_idx
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_bytes_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_bytes_ptr
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_of_bytes
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_wrap_ok
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_to_nat_s
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_s_to_ba
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_mem_copy_bytes
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Ffi` (`Runtime.Spec.Ffi`)

Re-exports all `15` per-function `Ffi` contracts and defines `specs` (`noExit = true`,
`XFree`), `specs_nodup`, `specs_xfree`, `mem_*`, name-keyed `has_*` over `Γ.Sat specs`
(via `Env.Sat.has`), plus the `2` extern rows (`externSpecs`, `allSpecs`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

/-- Canonical `15`-row `SpecEntry` table (`noExit = true`). -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"lcnf_ffi_get_end", [i64], [i64], ffiGetEndSpec, true⟩
  , ⟨"lcnf_ffi_carve_scratch", [i64, i64], [i64], ffiCarveScratchSpec, true⟩
  , ⟨"lcnf_ffi_restore_scratch", [i64, i64], [], ffiRestoreScratchSpec, true⟩
  , ⟨"lcnf_ffi_ba_ptr", [i64], [i64], ffiBaPtrSpec, true⟩
  , ⟨"lcnf_ffi_ba_len", [i64], [i64], ffiBaLenSpec, true⟩
  , ⟨"lcnf_ffi_mk_ok", [i64, i64], [i64], ffiMkOkSpec, true⟩
  , ⟨"lcnf_ffi_ba_of_bytes", [i64, i64, i64], [i64], ffiBaOfBytesSpec, true⟩
  , ⟨"lcnf_ffi_ba_wrap_ok", [i64, i64, i64], [i64], ffiBaWrapOkSpec, true⟩
  , ⟨"lcnf_ffi_sentinel_byte_idx", [i64], [i64], ffiSentinelByteIdxSpec, true⟩
  , ⟨"lcnf_ffi_nat_bytes_len", [i64], [i64], ffiNatBytesLenSpec, true⟩
  , ⟨"lcnf_ffi_nat_bytes_ptr", [i64, i64], [i64], ffiNatBytesPtrSpec, true⟩
  , ⟨"lcnf_ffi_nat_of_bytes", [i64, i64, i64], [i64], ffiNatOfBytesSpec, true⟩
  , ⟨"lcnf_ffi_nat_wrap_ok", [i64, i64, i64], [i64], ffiNatWrapOkSpec, true⟩
  , ⟨"lcnf_ffi_ba_to_nat_s", [i64, i64], [i64], ffiBaToNatSSpec, true⟩
  , ⟨"lcnf_ffi_nat_s_to_ba", [i64, i64], [i64], ffiNatSToBaSpec, true⟩ ]

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

public theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  · exact ffiGetEndSpec_xfree
  · exact ffiCarveScratchSpec_xfree
  · exact ffiRestoreScratchSpec_xfree
  · exact ffiBaPtrSpec_xfree
  · exact ffiBaLenSpec_xfree
  · exact ffiMkOkSpec_xfree
  · exact ffiBaOfBytesSpec_xfree
  · exact ffiBaWrapOkSpec_xfree
  · exact ffiSentinelByteIdxSpec_xfree
  · exact ffiNatBytesLenSpec_xfree
  · exact ffiNatBytesPtrSpec_xfree
  · exact ffiNatOfBytesSpec_xfree
  · exact ffiNatWrapOkSpec_xfree
  · exact ffiBaToNatSSpec_xfree
  · exact ffiNatSToBaSpec_xfree

public theorem mem_lcnf_ffi_get_end :
    ⟨"lcnf_ffi_get_end", [i64], [i64], ffiGetEndSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 0) rfl

public theorem has_lcnf_ffi_get_end {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_get_end" ffiGetEndSpec :=
  Env.Sat.has h mem_lcnf_ffi_get_end ffiGetEndSpec_xfree

public theorem mem_lcnf_ffi_carve_scratch :
    ⟨"lcnf_ffi_carve_scratch", [i64, i64], [i64], ffiCarveScratchSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 1) rfl

public theorem has_lcnf_ffi_carve_scratch {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_carve_scratch" ffiCarveScratchSpec :=
  Env.Sat.has h mem_lcnf_ffi_carve_scratch ffiCarveScratchSpec_xfree

public theorem mem_lcnf_ffi_restore_scratch :
    ⟨"lcnf_ffi_restore_scratch", [i64, i64], [], ffiRestoreScratchSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 2) rfl

public theorem has_lcnf_ffi_restore_scratch {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_restore_scratch" ffiRestoreScratchSpec :=
  Env.Sat.has h mem_lcnf_ffi_restore_scratch ffiRestoreScratchSpec_xfree

public theorem mem_lcnf_ffi_ba_ptr :
    ⟨"lcnf_ffi_ba_ptr", [i64], [i64], ffiBaPtrSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 3) rfl

public theorem has_lcnf_ffi_ba_ptr {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_ba_ptr" ffiBaPtrSpec :=
  Env.Sat.has h mem_lcnf_ffi_ba_ptr ffiBaPtrSpec_xfree

public theorem mem_lcnf_ffi_ba_len :
    ⟨"lcnf_ffi_ba_len", [i64], [i64], ffiBaLenSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 4) rfl

public theorem has_lcnf_ffi_ba_len {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_ba_len" ffiBaLenSpec :=
  Env.Sat.has h mem_lcnf_ffi_ba_len ffiBaLenSpec_xfree

public theorem mem_lcnf_ffi_mk_ok :
    ⟨"lcnf_ffi_mk_ok", [i64, i64], [i64], ffiMkOkSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 5) rfl

public theorem has_lcnf_ffi_mk_ok {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_mk_ok" ffiMkOkSpec :=
  Env.Sat.has h mem_lcnf_ffi_mk_ok ffiMkOkSpec_xfree

public theorem mem_lcnf_ffi_ba_of_bytes :
    ⟨"lcnf_ffi_ba_of_bytes", [i64, i64, i64], [i64], ffiBaOfBytesSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 6) rfl

public theorem has_lcnf_ffi_ba_of_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_ba_of_bytes" ffiBaOfBytesSpec :=
  Env.Sat.has h mem_lcnf_ffi_ba_of_bytes ffiBaOfBytesSpec_xfree

public theorem mem_lcnf_ffi_ba_wrap_ok :
    ⟨"lcnf_ffi_ba_wrap_ok", [i64, i64, i64], [i64], ffiBaWrapOkSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 7) rfl

public theorem has_lcnf_ffi_ba_wrap_ok {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_ba_wrap_ok" ffiBaWrapOkSpec :=
  Env.Sat.has h mem_lcnf_ffi_ba_wrap_ok ffiBaWrapOkSpec_xfree

public theorem mem_lcnf_ffi_sentinel_byte_idx :
    ⟨"lcnf_ffi_sentinel_byte_idx", [i64], [i64], ffiSentinelByteIdxSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 8) rfl

public theorem has_lcnf_ffi_sentinel_byte_idx {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_sentinel_byte_idx" ffiSentinelByteIdxSpec :=
  Env.Sat.has h mem_lcnf_ffi_sentinel_byte_idx ffiSentinelByteIdxSpec_xfree

public theorem mem_lcnf_ffi_nat_bytes_len :
    ⟨"lcnf_ffi_nat_bytes_len", [i64], [i64], ffiNatBytesLenSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 9) rfl

public theorem has_lcnf_ffi_nat_bytes_len {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_nat_bytes_len" ffiNatBytesLenSpec :=
  Env.Sat.has h mem_lcnf_ffi_nat_bytes_len ffiNatBytesLenSpec_xfree

public theorem mem_lcnf_ffi_nat_bytes_ptr :
    ⟨"lcnf_ffi_nat_bytes_ptr", [i64, i64], [i64], ffiNatBytesPtrSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 10) rfl

public theorem has_lcnf_ffi_nat_bytes_ptr {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_nat_bytes_ptr" ffiNatBytesPtrSpec :=
  Env.Sat.has h mem_lcnf_ffi_nat_bytes_ptr ffiNatBytesPtrSpec_xfree

public theorem mem_lcnf_ffi_nat_of_bytes :
    ⟨"lcnf_ffi_nat_of_bytes", [i64, i64, i64], [i64], ffiNatOfBytesSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 11) rfl

public theorem has_lcnf_ffi_nat_of_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_nat_of_bytes" ffiNatOfBytesSpec :=
  Env.Sat.has h mem_lcnf_ffi_nat_of_bytes ffiNatOfBytesSpec_xfree

public theorem mem_lcnf_ffi_nat_wrap_ok :
    ⟨"lcnf_ffi_nat_wrap_ok", [i64, i64, i64], [i64], ffiNatWrapOkSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 12) rfl

public theorem has_lcnf_ffi_nat_wrap_ok {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_nat_wrap_ok" ffiNatWrapOkSpec :=
  Env.Sat.has h mem_lcnf_ffi_nat_wrap_ok ffiNatWrapOkSpec_xfree

public theorem mem_lcnf_ffi_ba_to_nat_s :
    ⟨"lcnf_ffi_ba_to_nat_s", [i64, i64], [i64], ffiBaToNatSSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 13) rfl

public theorem has_lcnf_ffi_ba_to_nat_s {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_ba_to_nat_s" ffiBaToNatSSpec :=
  Env.Sat.has h mem_lcnf_ffi_ba_to_nat_s ffiBaToNatSSpec_xfree

public theorem mem_lcnf_ffi_nat_s_to_ba :
    ⟨"lcnf_ffi_nat_s_to_ba", [i64, i64], [i64], ffiNatSToBaSpec, true⟩ ∈ specs :=
  List.mem_of_getElem? (i := 14) rfl

public theorem has_lcnf_ffi_nat_s_to_ba {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ffi_nat_s_to_ba" ffiNatSToBaSpec :=
  Env.Sat.has h mem_lcnf_ffi_nat_s_to_ba ffiNatSToBaSpec_xfree

/-- The `2` extern rows required by `Ffi` (`noExit = false`). -/
@[expose] public def externSpecs : List SpecEntry :=
  [ ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩
  , ⟨"r2_mem_copy_bytes", [i64, i64, i64], [], r2MemCopyBytesSpec, false⟩ ]

public theorem externSpecs_nodup : (externSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

public theorem mem_lcnf_alloc :
    ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 0) rfl

public theorem has_lcnf_alloc {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_alloc" lcnfAllocRemSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_alloc rfl

public theorem mem_r2_mem_copy_bytes :
    ⟨"r2_mem_copy_bytes", [i64, i64, i64], [], r2MemCopyBytesSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 1) rfl

public theorem has_r2_mem_copy_bytes {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_mem_copy_bytes rfl

/-- Complete `17`-row `Ffi` specification table (`specs ++ externSpecs`). -/
@[expose] public def allSpecs : List SpecEntry := specs ++ externSpecs

public theorem allSpecs_nodup : (allSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
