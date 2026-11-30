/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0RtSpec
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtAccessors
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr

/-!
# Legacy Compatibility Shell for `LcnfC0RtProofCommon`

Re-exports `Runtime.Proofs.Lib.RtAccessors` and `Runtime.Proofs.Lib.RtHeap` into
`LeanQbe.T.LeanLCNF` and `LeanQbe.T.LeanLCNF.RtProof`, and re-registers the scoped
`c0_load`/`c0_store` attributes in `LeanQbe.T.LeanLCNF.RtProof`. Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  c0_load_cell64_add8_imm c0_store_cell64_add8_imm
  c0_load_cell64_add16_imm c0_store_cell64_add16_imm
  c0_load_array64_fl c0_store_array64_fl
  c0_load_array64_shl3 c0_store_array64_shl3
  c0_load_array64_mul8 c0_store_array64_mul8)

namespace RtProof

namespace RtC0State
export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon.RtC0State (
  withWorkBuf withColdDecs withColdDecsInc withPersist withPersistInc)
end RtC0State

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon (
  lcnfObjBody SameNonRc objFieldsOff unmarkedCount
  load_cell64_var store_cell64_var load_cell64_add8_imm load_cell64_add8_imm64
  store_cell64_add8_imm store_cell64_add8_imm64 load_cell64_add16_imm load_cell64_add16_imm64
  store_cell64_add16_imm store_cell64_add16_imm64 load_array64_fl load_array64_fl64
  store_array64_fl store_array64_fl64 load_array64_shl3 store_array64_shl3
  load_array64_mul8 store_array64_mul8 load_array64_8mul store_array64_8mul
  load_array64_24_8mul store_array64_24_8mul load_array64_24_8mul64 store_array64_24_8mul64
  load_array64_mul8_l64 store_array64_mul8_l64
  load_rtAt_large_free64 store_rtAt_large_free64 load_rtAt_cur64 store_rtAt_cur64
  load_rtAt_end64 load_rtAt_work64 load_rtAt_work_cap64
  load_rtAt_persistent64 store_rtAt_persistent64 load_rtAt_reused64 store_rtAt_reused64
  load_rtAt_cold_decs64 store_rtAt_cold_decs64
  rtC0Inv_hdr_focus rtC0Inv_work_focus
  load_rtC0Inv_s_work load_rtC0Inv_s_work64 load_rtC0Inv_s_work_cap load_rtC0Inv_s_work_cap64
  load_rtC0Inv_s_st_cold_decs load_rtC0Inv_s_st_cold_decs64
  store_rtC0Inv_s_st_cold_decs store_rtC0Inv_s_st_cold_decs64
  load_rtC0Inv_s_st_persistent load_rtC0Inv_s_st_persistent64
  store_rtC0Inv_s_st_persistent store_rtC0Inv_s_st_persistent64
  rtC0Inv_load_work rtC0Inv_store_work
  ptr_add_nat_p shl3_eq_mul8 bv64_and_mask8 align8_bv_eq align8_div8_eq align8_div8_mul8
  bv_and7_eq_zero_of_mod8 bv_ofNat_div8 bump_cur_nz bump_cur_align bump_curLeEnd bump_rem_eq
  rem_of_not_gt bv64_tag_eq bv64_tag_ne bv64_shr3_toNat bv64_natTag_eq bv64_natTag_ne
  bv64_mul8_comm bv64_8_mul list_getD_set_self list_take_set_append cloMetaWord_nfix
  preservesMeta_trans cell64_conflict lcnfObjMem_eq_header_body lcnfObjBody_withRc
  lcnfObjWf_withRc bv32_ofNat_and_hi_zero obj_hi_lo_zero obj_header_eq_add
  lcnfObjHeader_add1 lcnfObjHeader_sub1 lcnfObjHeader_sub1_wf
  lcnfHeap_addr_lt lcnfHeap_addr_ne lcnfHeapClosed_set_withRc
  objWf_childFields_lt objWf_addr_even objWf_rc_pos objWf_rc_lt objWf_withRc_zero
  objWf_rc_sub1_toInt objRc_sub1_toNat
  lcnfObjMem_load_header lcnfObjMem_load_cloMeta lcnfObjMem_load_arrSize lcnfObjMem_load_child
  lcnfObjMem_store_rc lcnfHeap_load_header lcnfHeap_load_cloMeta lcnfHeap_load_arrSize
  lcnfHeap_load_child lcnfHeap_store_rc
  nodup_getElem_inj lcnfHeap_nodup_addrs nodup_addr_eq_of_mem nodup_addr_idx_eq
  nodup_length_le_of_subset nodup_addr_length_le work_push_lt_cap unmarkedCount_set_zero
  nonPersistRefs_foldl_shift nonPersistRefs_cons nonPersistRefs_append nonPersistRefs_focus
  nonPersistRefs_set_same_nz nonPersistRefs_eq_zero_imp nonPersistRefs_filter_step
  freedObjs_self freedObjs_set_rc map_addr_eraseIdx_mem nonPersistRefs_freedObjs_eraseIdx
  nonPersistReach_root_nz nonPersistReach_mark_complete)

namespace SameNonRc
export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon.SameNonRc (
  refl trans withRc_r childFields_eq)
end SameNonRc

attribute [scoped c0_load]
  load_cell64_var load_cell64_add8_imm load_cell64_add8_imm64 load_cell64_add16_imm
  load_cell64_add16_imm64 load_array64_fl load_array64_fl64 load_array64_shl3
  load_array64_mul8 load_array64_8mul load_array64_24_8mul load_array64_24_8mul64
  load_array64_mul8_l64 load_rtAt_large_free64 load_rtAt_cur64 load_rtAt_end64
  load_rtAt_work64 load_rtAt_work_cap64 load_rtAt_persistent64 load_rtAt_reused64
  load_rtAt_cold_decs64 load_rtC0Inv_s_work load_rtC0Inv_s_work64 load_rtC0Inv_s_work_cap
  load_rtC0Inv_s_work_cap64 load_rtC0Inv_s_st_cold_decs load_rtC0Inv_s_st_cold_decs64
  load_rtC0Inv_s_st_persistent load_rtC0Inv_s_st_persistent64

attribute [scoped c0_store]
  store_cell64_var store_cell64_add8_imm store_cell64_add8_imm64 store_cell64_add16_imm
  store_cell64_add16_imm64 store_array64_fl store_array64_fl64 store_array64_shl3
  store_array64_mul8 store_array64_8mul store_array64_24_8mul store_array64_24_8mul64
  store_array64_mul8_l64 store_rtAt_large_free64 store_rtAt_cur64 store_rtAt_persistent64
  store_rtAt_reused64 store_rtAt_cold_decs64 store_rtC0Inv_s_st_cold_decs
  store_rtC0Inv_s_st_cold_decs64 store_rtC0Inv_s_st_persistent store_rtC0Inv_s_st_persistent64

end RtProof

end LeanQbe.T.LeanLCNF

end
