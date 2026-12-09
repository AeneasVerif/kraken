/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_alloc_mpz
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_str_alloc_cap
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_write
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_decode_step
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_decode_cp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_str_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_char_op
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_string_push
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_string_append
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_string_cmp_op
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_string_pos_op
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_string_to_list
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_string_mk
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_ba_data
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_array_mk
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_array_to_list
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_array_replicate
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_nat_to_str
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_free_obj
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_dec_ref_cold
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_mark_persistent
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_inc_obj
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_dec_obj
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_mem_copy_bytes
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_cmp_byte_slices
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_alloc_sarray
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_alloc_array
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Strings` (`Runtime.Spec.Strings`)

Re-exports all `19` per-function R2b `Strings` contracts and defines `specs` (`noExit = false`),
`specs_nodup`, `specs_noExit_false`, `mem_*`, name-keyed `has_*` over `Γ.Sat specs` (via
`Env.Sat.has_of_noExit_false`), plus the `10` R0/R2 extern rows (`externSpecs`, `allSpecs`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

/-- Canonical `19`-row `SpecEntry` table (`noExit = false`). -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"r2b_alloc_mpz", [i64, i64, i64], [i64], r2bAllocMpzSpec, false⟩
  , ⟨"r2b_str_alloc_cap", [i64, i64, i64, i64], [i64], r2bStrAllocCapSpec, false⟩
  , ⟨"r2b_utf8_len", [i64], [i64], r2bUtf8LenSpec, false⟩
  , ⟨"r2b_utf8_write", [i64, i64], [i64], r2bUtf8WriteSpec, false⟩
  , ⟨"r2b_utf8_decode_step", [i64, i64, i64], [i64], r2bUtf8DecodeStepSpec, false⟩
  , ⟨"r2b_utf8_decode_cp", [i64, i64, i64], [i64], r2bUtf8DecodeCpSpec, false⟩
  , ⟨"lcnf_str_alloc", [i64, i64, i64], [i64], lcnfStrAllocSpec, false⟩
  , ⟨"lcnf_char_op", [i64, i64, i64], [i64], lcnfCharOpSpec, false⟩
  , ⟨"lcnf_string_push", [i64, i64, i64], [i64], lcnfStringPushSpec, false⟩
  , ⟨"lcnf_string_append", [i64, i64, i64], [i64], lcnfStringAppendSpec, false⟩
  , ⟨"lcnf_string_cmp_op", [i64, i64, i64, i64], [i64], lcnfStringCmpOpSpec, false⟩
  , ⟨"lcnf_string_pos_op", [i64, i64, i64, i64, i64], [i64], lcnfStringPosOpSpec, false⟩
  , ⟨"lcnf_string_to_list", [i64, i64], [i64], lcnfStringToListSpec, false⟩
  , ⟨"lcnf_string_mk", [i64, i64], [i64], lcnfStringMkSpec, false⟩
  , ⟨"lcnf_ba_data", [i64, i64], [i64], lcnfBaDataSpec, false⟩
  , ⟨"lcnf_array_mk", [i64, i64], [i64], lcnfArrayMkSpec, false⟩
  , ⟨"lcnf_array_to_list", [i64, i64], [i64], lcnfArrayToListSpec, false⟩
  , ⟨"lcnf_array_replicate", [i64, i64, i64], [i64], lcnfArrayReplicateSpec, false⟩
  , ⟨"lcnf_nat_to_str", [i64, i64], [i64], lcnfNatToStrSpec, false⟩ ]

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

public theorem specs_noExit_false : specs.all (fun e => !e.noExit) = true := rfl

public theorem mem_r2b_alloc_mpz :
    ⟨"r2b_alloc_mpz", [i64, i64, i64], [i64], r2bAllocMpzSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 0) rfl

public theorem has_r2b_alloc_mpz {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2b_alloc_mpz" r2bAllocMpzSpec :=
  Env.Sat.has_of_noExit_false h mem_r2b_alloc_mpz rfl

public theorem mem_r2b_str_alloc_cap :
    ⟨"r2b_str_alloc_cap", [i64, i64, i64, i64], [i64], r2bStrAllocCapSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 1) rfl

public theorem has_r2b_str_alloc_cap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec :=
  Env.Sat.has_of_noExit_false h mem_r2b_str_alloc_cap rfl

public theorem mem_r2b_utf8_len :
    ⟨"r2b_utf8_len", [i64], [i64], r2bUtf8LenSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 2) rfl

public theorem has_r2b_utf8_len {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2b_utf8_len" r2bUtf8LenSpec :=
  Env.Sat.has_of_noExit_false h mem_r2b_utf8_len rfl

public theorem mem_r2b_utf8_write :
    ⟨"r2b_utf8_write", [i64, i64], [i64], r2bUtf8WriteSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 3) rfl

public theorem has_r2b_utf8_write {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2b_utf8_write" r2bUtf8WriteSpec :=
  Env.Sat.has_of_noExit_false h mem_r2b_utf8_write rfl

public theorem mem_r2b_utf8_decode_step :
    ⟨"r2b_utf8_decode_step", [i64, i64, i64], [i64], r2bUtf8DecodeStepSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 4) rfl

public theorem has_r2b_utf8_decode_step {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2b_utf8_decode_step" r2bUtf8DecodeStepSpec :=
  Env.Sat.has_of_noExit_false h mem_r2b_utf8_decode_step rfl

public theorem mem_r2b_utf8_decode_cp :
    ⟨"r2b_utf8_decode_cp", [i64, i64, i64], [i64], r2bUtf8DecodeCpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 5) rfl

public theorem has_r2b_utf8_decode_cp {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2b_utf8_decode_cp" r2bUtf8DecodeCpSpec :=
  Env.Sat.has_of_noExit_false h mem_r2b_utf8_decode_cp rfl

public theorem mem_lcnf_str_alloc :
    ⟨"lcnf_str_alloc", [i64, i64, i64], [i64], lcnfStrAllocSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 6) rfl

public theorem has_lcnf_str_alloc {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_str_alloc" lcnfStrAllocSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_str_alloc rfl

public theorem mem_lcnf_char_op :
    ⟨"lcnf_char_op", [i64, i64, i64], [i64], lcnfCharOpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 7) rfl

public theorem has_lcnf_char_op {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_char_op" lcnfCharOpSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_char_op rfl

public theorem mem_lcnf_string_push :
    ⟨"lcnf_string_push", [i64, i64, i64], [i64], lcnfStringPushSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 8) rfl

public theorem has_lcnf_string_push {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_push" lcnfStringPushSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_string_push rfl

public theorem mem_lcnf_string_append :
    ⟨"lcnf_string_append", [i64, i64, i64], [i64], lcnfStringAppendSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 9) rfl

public theorem has_lcnf_string_append {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_append" lcnfStringAppendSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_string_append rfl

public theorem mem_lcnf_string_cmp_op :
    ⟨"lcnf_string_cmp_op", [i64, i64, i64, i64], [i64], lcnfStringCmpOpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 10) rfl

public theorem has_lcnf_string_cmp_op {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_cmp_op" lcnfStringCmpOpSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_string_cmp_op rfl

public theorem mem_lcnf_string_pos_op :
    ⟨"lcnf_string_pos_op", [i64, i64, i64, i64, i64], [i64], lcnfStringPosOpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 11) rfl

public theorem has_lcnf_string_pos_op {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_pos_op" lcnfStringPosOpSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_string_pos_op rfl

public theorem mem_lcnf_string_to_list :
    ⟨"lcnf_string_to_list", [i64, i64], [i64], lcnfStringToListSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 12) rfl

public theorem has_lcnf_string_to_list {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_to_list" lcnfStringToListSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_string_to_list rfl

public theorem mem_lcnf_string_mk :
    ⟨"lcnf_string_mk", [i64, i64], [i64], lcnfStringMkSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 13) rfl

public theorem has_lcnf_string_mk {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_mk" lcnfStringMkSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_string_mk rfl

public theorem mem_lcnf_ba_data :
    ⟨"lcnf_ba_data", [i64, i64], [i64], lcnfBaDataSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 14) rfl

public theorem has_lcnf_ba_data {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_data" lcnfBaDataSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_data rfl

public theorem mem_lcnf_array_mk :
    ⟨"lcnf_array_mk", [i64, i64], [i64], lcnfArrayMkSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 15) rfl

public theorem has_lcnf_array_mk {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_mk" lcnfArrayMkSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_mk rfl

public theorem mem_lcnf_array_to_list :
    ⟨"lcnf_array_to_list", [i64, i64], [i64], lcnfArrayToListSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 16) rfl

public theorem has_lcnf_array_to_list {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_to_list" lcnfArrayToListSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_to_list rfl

public theorem mem_lcnf_array_replicate :
    ⟨"lcnf_array_replicate", [i64, i64, i64], [i64], lcnfArrayReplicateSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 17) rfl

public theorem has_lcnf_array_replicate {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_replicate" lcnfArrayReplicateSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_replicate rfl

public theorem mem_lcnf_nat_to_str :
    ⟨"lcnf_nat_to_str", [i64, i64], [i64], lcnfNatToStrSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 18) rfl

public theorem has_lcnf_nat_to_str {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_to_str" lcnfNatToStrSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_nat_to_str rfl

/-- The `10` extern rows required by `Strings` (`noExit = false`). -/
@[expose] public def externSpecs : List SpecEntry :=
  [ ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩
  , ⟨"lcnf_free_obj", [i64, i64], [], lcnfFreeObjSpec, false⟩
  , ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩
  , ⟨"lcnf_mark_persistent", [i64, i64], [], lcnfMarkPersistentSpec, false⟩
  , ⟨"r2_inc_obj", [i64], [], r2IncObjSpec, false⟩
  , ⟨"r2_dec_obj", [i64, i64], [], r2DecObjSpec, false⟩
  , ⟨"r2_mem_copy_bytes", [i64, i64, i64], [], r2MemCopyBytesSpec, false⟩
  , ⟨"r2_cmp_byte_slices", [i64, i64, i64, i64], [i64], r2CmpByteSlicesSpec, false⟩
  , ⟨"r2_alloc_sarray", [i64, i64, i64], [i64], r2AllocSarraySpec, false⟩
  , ⟨"r2_alloc_array", [i64, i64, i64], [i64], r2AllocArraySpec, false⟩ ]

public theorem externSpecs_nodup : (externSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

public theorem mem_lcnf_alloc :
    ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 0) rfl

public theorem has_lcnf_alloc {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_alloc" lcnfAllocRemSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_alloc rfl

public theorem mem_lcnf_free_obj :
    ⟨"lcnf_free_obj", [i64, i64], [], lcnfFreeObjSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 1) rfl

public theorem has_lcnf_free_obj {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_free_obj" lcnfFreeObjSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_free_obj rfl

public theorem mem_lcnf_dec_ref_cold :
    ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 2) rfl

public theorem has_lcnf_dec_ref_cold {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_dec_ref_cold" lcnfDecRefColdSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_dec_ref_cold rfl

public theorem mem_lcnf_mark_persistent :
    ⟨"lcnf_mark_persistent", [i64, i64], [], lcnfMarkPersistentSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 3) rfl

public theorem has_lcnf_mark_persistent {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_mark_persistent" lcnfMarkPersistentSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_mark_persistent rfl

public theorem mem_r2_inc_obj :
    ⟨"r2_inc_obj", [i64], [], r2IncObjSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 4) rfl

public theorem has_r2_inc_obj {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_inc_obj" r2IncObjSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_inc_obj rfl

public theorem mem_r2_dec_obj :
    ⟨"r2_dec_obj", [i64, i64], [], r2DecObjSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 5) rfl

public theorem has_r2_dec_obj {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_dec_obj" r2DecObjSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_dec_obj rfl

public theorem mem_r2_mem_copy_bytes :
    ⟨"r2_mem_copy_bytes", [i64, i64, i64], [], r2MemCopyBytesSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 6) rfl

public theorem has_r2_mem_copy_bytes {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_mem_copy_bytes rfl

public theorem mem_r2_cmp_byte_slices :
    ⟨"r2_cmp_byte_slices", [i64, i64, i64, i64], [i64], r2CmpByteSlicesSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 7) rfl

public theorem has_r2_cmp_byte_slices {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_cmp_byte_slices" r2CmpByteSlicesSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_cmp_byte_slices rfl

public theorem mem_r2_alloc_sarray :
    ⟨"r2_alloc_sarray", [i64, i64, i64], [i64], r2AllocSarraySpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 8) rfl

public theorem has_r2_alloc_sarray {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_alloc_sarray" r2AllocSarraySpec :=
  Env.Sat.has_of_noExit_false h mem_r2_alloc_sarray rfl

public theorem mem_r2_alloc_array :
    ⟨"r2_alloc_array", [i64, i64, i64], [i64], r2AllocArraySpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 9) rfl

public theorem has_r2_alloc_array {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_alloc_array" r2AllocArraySpec :=
  Env.Sat.has_of_noExit_false h mem_r2_alloc_array rfl

/-- Complete `29`-row `Strings` specification table (`specs ++ externSpecs`). -/
@[expose] public def allSpecs : List SpecEntry := specs ++ externSpecs

public theorem allSpecs_nodup : (allSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
