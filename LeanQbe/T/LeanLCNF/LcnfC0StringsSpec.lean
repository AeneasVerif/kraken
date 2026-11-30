/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0ContainersSpec
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings

/-!
# Legacy Compatibility Shell for `LcnfC0StringsSpec`

Re-exports `Runtime.Spec.Strings` (all `19` per-function R2b contracts + `Base` predicates) and
the representation lemmas from `Runtime.Proofs.Lib.Strings`, and derives legacy closed
`rtR2bSpecEntries` / `rtR2bEnv`, `rtR2bEnv_sat : rtR2bEnv.Sat Runtime.Spec.Strings.specs`, and all
`29` `rtR2bEnv_*` lookup lemmas from the canonical name-keyed `Runtime.Spec.Strings.has_*`
theorems. Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T

export LeanQbe.T.LeanLCNF.Runtime.Spec.Strings (
  strMaxCap mpzMaxLimbsNat listConsTag
  strHeaderWord listConsHeaderWord mpzHeaderWord
  strAllocBytes sarrayAllocBytes mpzAllocBytes boxNat strPayload
  mkStrObj StrCanon strGrowCap mkListConsObj ListConsCanon
  ExclListMem IsListInHeap MpzCanon mpzLimbsVal trimZeroLimbsLen NatInHeap
  isValidCharNat charOfNatVal utf8LenNat utf8EncodeBytes charOpVal
  utf8DecodeStepAt utf8DecodeCpAt utf8DecodeStepAt_pos utf8DecodeFrom utf8CountFrom
  utf8EncodeList strCmpOpVal strPosClamp strPosOpVal
  natDigitsRev natToDecimalBytes incObjList incElemsList addRcObjList
  r2bAllocMpzSpec r2bStrAllocCapSpec r2bUtf8LenSpec r2bUtf8WriteSpec
  r2bUtf8DecodeStepSpec r2bUtf8DecodeCpSpec
  lcnfStrAllocSpec lcnfCharOpSpec lcnfStringPushSpec lcnfStringAppendSpec
  lcnfStringCmpOpSpec lcnfStringPosOpSpec lcnfStringToListSpec lcnfStringMkSpec
  lcnfBaDataSpec lcnfArrayMkSpec lcnfArrayToListSpec lcnfArrayReplicateSpec
  lcnfNatToStrSpec)

namespace StrCanon
export LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.StrCanon (wf)
end StrCanon

namespace ListConsCanon
export LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.ListConsCanon (wf)
end ListConsCanon

namespace MpzCanon
export LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.MpzCanon (wf)
end MpzCanon

namespace ExclListMem
export LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.ExclListMem (nil cons)
end ExclListMem

namespace IsListInHeap
export LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.IsListInHeap (nil cons)
end IsListInHeap

namespace trimZeroLimbsLen
theorem eq_1 (xs : List (BitVec 64)) : trimZeroLimbsLen xs 0 = 0 := rfl
theorem eq_2 (xs : List (BitVec 64)) (k : Nat) :
    trimZeroLimbsLen xs (k + 1) =
      if xs.getD k 0#64 = 0#64 then trimZeroLimbsLen xs k else k + 1 := rfl
end trimZeroLimbsLen

namespace natDigitsRev
theorem eq_def (n : Nat) :
    natDigitsRev n =
      if _h : n = 0 then [] else UInt8.ofNat (48 + n % 10) :: natDigitsRev (n / 10) :=
  LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.natDigitsRev.eq_def n
end natDigitsRev

namespace utf8DecodeFrom
theorem eq_1 (bs : List UInt8) (idx : Nat) :
    utf8DecodeFrom bs idx =
      if h : idx < bs.length then
        let _ := h
        ((utf8DecodeCpAt bs idx <<< 1) ||| 1#64) ::
          utf8DecodeFrom bs (idx + utf8DecodeStepAt bs idx)
      else [] :=
  LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.utf8DecodeFrom.eq_1 bs idx
end utf8DecodeFrom

namespace incElemsList
theorem eq_1 (objs : List LcnfObj) : incElemsList [] objs = objs := rfl
theorem eq_2 (v : BitVec 64) (vs : List (BitVec 64)) (objs : List LcnfObj) :
    incElemsList (v :: vs) objs = incElemsList vs (incObjList v objs) := rfl
end incElemsList

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  mkStrObj_canon mkListConsObj_canon utf8EncodeBytes_length natToDecimalBytes_pos)

/-- Combined specification table for `rtR2bMod` (19 defined functions + 4 R0 + 6 R2 externs). -/
@[expose] def rtR2bSpecEntries : List SpecEntry :=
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
  , ⟨"lcnf_nat_to_str", [i64, i64], [i64], lcnfNatToStrSpec, false⟩
  , ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩
  , ⟨"lcnf_free_obj", [i64, i64], [], lcnfFreeObjSpec, false⟩
  , ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩
  , ⟨"lcnf_mark_persistent", [i64, i64], [], lcnfMarkPersistentSpec, false⟩
  , ⟨"r2_inc_obj", [i64], [], r2IncObjSpec, false⟩
  , ⟨"r2_dec_obj", [i64, i64], [], r2DecObjSpec, false⟩
  , ⟨"r2_mem_copy_bytes", [i64, i64, i64], [], r2MemCopyBytesSpec, false⟩
  , ⟨"r2_cmp_byte_slices", [i64, i64, i64, i64], [i64], r2CmpByteSlicesSpec, false⟩
  , ⟨"r2_alloc_sarray", [i64, i64, i64], [i64], r2AllocSarraySpec, false⟩
  , ⟨"r2_alloc_array", [i64, i64, i64], [i64], r2AllocArraySpec, false⟩ ]

/-- Closed specification environment for `rtR2bMod`. -/
@[expose] def rtR2bEnv : Env := Env.ofTable rtR2bSpecEntries

theorem rtR2bSpecEntries_nodup : (rtR2bSpecEntries.map SpecEntry.name).Nodup :=
  Runtime.Spec.Strings.allSpecs_nodup

/-- Closed `rtR2bEnv` satisfies the full `29`-row canonical `Runtime.Spec.Strings.allSpecs`. -/
theorem rtR2bEnv_sat_all : rtR2bEnv.Sat Runtime.Spec.Strings.allSpecs :=
  Env.Sat.ofTable_self rtR2bSpecEntries_nodup

/-- Closed `rtR2bEnv` satisfies all `19` canonical `Runtime.Spec.Strings.specs` rows. -/
theorem rtR2bEnv_sat : rtR2bEnv.Sat Runtime.Spec.Strings.specs :=
  rtR2bEnv_sat_all.left

/-- Closed `rtR2bEnv` satisfies the `10` extern rows `Runtime.Spec.Strings.externSpecs`. -/
theorem rtR2bEnv_sat_extern : rtR2bEnv.Sat Runtime.Spec.Strings.externSpecs :=
  rtR2bEnv_sat_all.right

section EnvLookups

theorem rtR2bEnv_r2_inc_obj {xs m Q X} :
    r2IncObjSpec xs m Q X → rtR2bEnv "r2_inc_obj" [i64] [] xs m Q X :=
  Runtime.Spec.Strings.has_r2_inc_obj rtR2bEnv_sat_extern xs m Q X

theorem rtR2bEnv_r2_dec_obj {xs m Q X} :
    r2DecObjSpec xs m Q X → rtR2bEnv "r2_dec_obj" [i64, i64] [] xs m Q X :=
  Runtime.Spec.Strings.has_r2_dec_obj rtR2bEnv_sat_extern xs m Q X

theorem rtR2bEnv_r2_mem_copy_bytes {xs m Q X} :
    r2MemCopyBytesSpec xs m Q X → rtR2bEnv "r2_mem_copy_bytes" [i64, i64, i64] [] xs m Q X :=
  Runtime.Spec.Strings.has_r2_mem_copy_bytes rtR2bEnv_sat_extern xs m Q X

theorem rtR2bEnv_r2_cmp_byte_slices {xs m Q X} :
    r2CmpByteSlicesSpec xs m Q X →
      rtR2bEnv "r2_cmp_byte_slices" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_r2_cmp_byte_slices rtR2bEnv_sat_extern xs m Q X

theorem rtR2bEnv_r2_alloc_sarray {xs m Q X} :
    r2AllocSarraySpec xs m Q X → rtR2bEnv "r2_alloc_sarray" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_r2_alloc_sarray rtR2bEnv_sat_extern xs m Q X

theorem rtR2bEnv_r2_alloc_array {xs m Q X} :
    r2AllocArraySpec xs m Q X → rtR2bEnv "r2_alloc_array" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_r2_alloc_array rtR2bEnv_sat_extern xs m Q X

theorem rtR2bEnv_r2b_alloc_mpz {xs m Q X} :
    r2bAllocMpzSpec xs m Q X → rtR2bEnv "r2b_alloc_mpz" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_r2b_alloc_mpz rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_r2b_str_alloc_cap {xs m Q X} :
    r2bStrAllocCapSpec xs m Q X →
      rtR2bEnv "r2b_str_alloc_cap" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_r2b_str_alloc_cap rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_r2b_utf8_len {xs m Q X} :
    r2bUtf8LenSpec xs m Q X → rtR2bEnv "r2b_utf8_len" [i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_r2b_utf8_len rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_r2b_utf8_write {xs m Q X} :
    r2bUtf8WriteSpec xs m Q X → rtR2bEnv "r2b_utf8_write" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_r2b_utf8_write rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_r2b_utf8_decode_step {xs m Q X} :
    r2bUtf8DecodeStepSpec xs m Q X →
      rtR2bEnv "r2b_utf8_decode_step" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_r2b_utf8_decode_step rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_r2b_utf8_decode_cp {xs m Q X} :
    r2bUtf8DecodeCpSpec xs m Q X →
      rtR2bEnv "r2b_utf8_decode_cp" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_r2b_utf8_decode_cp rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_lcnf_str_alloc {xs m Q X} :
    lcnfStrAllocSpec xs m Q X → rtR2bEnv "lcnf_str_alloc" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_str_alloc rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_lcnf_char_op {xs m Q X} :
    lcnfCharOpSpec xs m Q X → rtR2bEnv "lcnf_char_op" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_char_op rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_lcnf_string_push {xs m Q X} :
    lcnfStringPushSpec xs m Q X → rtR2bEnv "lcnf_string_push" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_string_push rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_lcnf_string_append {xs m Q X} :
    lcnfStringAppendSpec xs m Q X →
      rtR2bEnv "lcnf_string_append" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_string_append rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_lcnf_string_cmp_op {xs m Q X} :
    lcnfStringCmpOpSpec xs m Q X →
      rtR2bEnv "lcnf_string_cmp_op" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_string_cmp_op rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_lcnf_string_pos_op {xs m Q X} :
    lcnfStringPosOpSpec xs m Q X →
      rtR2bEnv "lcnf_string_pos_op" [i64, i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_string_pos_op rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_lcnf_string_to_list {xs m Q X} :
    lcnfStringToListSpec xs m Q X → rtR2bEnv "lcnf_string_to_list" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_string_to_list rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_lcnf_string_mk {xs m Q X} :
    lcnfStringMkSpec xs m Q X → rtR2bEnv "lcnf_string_mk" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_string_mk rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_lcnf_ba_data {xs m Q X} :
    lcnfBaDataSpec xs m Q X → rtR2bEnv "lcnf_ba_data" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_ba_data rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_lcnf_array_mk {xs m Q X} :
    lcnfArrayMkSpec xs m Q X → rtR2bEnv "lcnf_array_mk" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_array_mk rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_lcnf_array_to_list {xs m Q X} :
    lcnfArrayToListSpec xs m Q X → rtR2bEnv "lcnf_array_to_list" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_array_to_list rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_lcnf_array_replicate {xs m Q X} :
    lcnfArrayReplicateSpec xs m Q X →
      rtR2bEnv "lcnf_array_replicate" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_array_replicate rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_lcnf_nat_to_str {xs m Q X} :
    lcnfNatToStrSpec xs m Q X → rtR2bEnv "lcnf_nat_to_str" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_nat_to_str rtR2bEnv_sat xs m Q X

theorem rtR2bEnv_lcnf_alloc {xs m Q X} :
    lcnfAllocRemSpec xs m Q X → rtR2bEnv "lcnf_alloc" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_alloc rtR2bEnv_sat_extern xs m Q X

theorem rtR2bEnv_lcnf_free_obj {xs m Q X} :
    lcnfFreeObjSpec xs m Q X → rtR2bEnv "lcnf_free_obj" [i64, i64] [] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_free_obj rtR2bEnv_sat_extern xs m Q X

theorem rtR2bEnv_lcnf_dec_ref_cold {xs m Q X} :
    lcnfDecRefColdSpec xs m Q X → rtR2bEnv "lcnf_dec_ref_cold" [i64, i64] [] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_dec_ref_cold rtR2bEnv_sat_extern xs m Q X

theorem rtR2bEnv_lcnf_mark_persistent {xs m Q X} :
    lcnfMarkPersistentSpec xs m Q X → rtR2bEnv "lcnf_mark_persistent" [i64, i64] [] xs m Q X :=
  Runtime.Spec.Strings.has_lcnf_mark_persistent rtR2bEnv_sat_extern xs m Q X

end EnvLookups

end LeanQbe.T.LeanLCNF

end
