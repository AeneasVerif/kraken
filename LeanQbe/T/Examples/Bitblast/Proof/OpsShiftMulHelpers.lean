/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.OpsShiftMulSpecs
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsShiftMulHelpers

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.OpsShiftMulHelpers`)

Re-exports `Proofs.Lib.OpsShiftMulHelpers` bitvector and separation lemmas.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

namespace SliceLitsWf
export LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.SliceLitsWf (zero_shr1 one_shr1 getD extend
  of_agree of_prefix set_at)
end SliceLitsWf

export LeanQbe.T.Examples.Bitblast.Proofs.Lib (evalPoolSlice anyOrBool clzAux bvShiftCur
  ofBv_shr1_toNat evalLit_ofBv_zero evalLit_ofBv_one evalPoolSlice_getLsbD
  sliceDenotes_evalPoolSlice evalPoolSlice_eq_of_sliceDenotes evalPoolSlice_extend
  evalPoolSlice_of_agree SliceLitsWf_of_idxFn sliceDenotes_replicate_of_pool
  sliceDenotes_rotl_of_pool sliceDenotes_rotr_of_pool sliceDenotes_ashrc_of_pool
  sliceDenotes_reverse_of_pool sliceOkBool_true_iff sliceOkBool_mono_lits_len anyOrBool_le
  anyOrBool_step_hi anyOrBool_eq_true_iff anyOrBool_mono bvShiftSem_shl bvShiftSem_ushr
  bvShiftSem_ashr bvShiftCur_zero bvShiftCur_step_getLsbD bvShiftCur_eq_sem_of_no_hi
  bvShiftCur_sat_of_hi evalPoolSlice_shifted mulRec_zero_getLsbD mul_eq_mulRec_last
  evalLit_bitSelect clzAux_final ops_lits_only_focus ops_aig_frame_unfocus ops_hdr_unfocus_aig
  ops_hdr_unfocus_lits call_bv_slice_ok call_bv_lits_mark call_bv_lits_release_le
  call_bv_lits_alloc call_bv_mk_and call_bv_aig_or call_bv_aig_ite call_bv_copy_lits
  ops_lits_pure_guard_oom ops_lits_alloc_ok_frame)

end LeanQbe.T.Examples.Bitblast.Proof
