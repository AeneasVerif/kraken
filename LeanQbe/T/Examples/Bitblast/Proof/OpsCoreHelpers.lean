/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.Specs
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsCoreTemplates
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.OpsCoreHelpers`)

Re-exports `Spec.OpsCore.*` contracts and `Proofs.Lib.OpsCoreHelpers` lemmas.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

namespace BVHdrState
export LeanQbe.T.Examples.Bitblast.Spec.BVHdrState (BlastFrame)
end BVHdrState

export LeanQbe.T.Examples.Bitblast.Spec.OpsCore (sliceBoundsOk extractValidOk SliceAigWf
  bitwiseOpFn bitwiseUnitGates bitwiseOpValid bvSliceOkSpec bvBlastExtractSpec bvBlastAppendSpec
  bvBlastNotSpec bvBlastBitwiseSpec bvBlastBinBitwiseSpec bvBlastAndSpec bvBlastOrSpec
  bvBlastXorSpec bvFullAdderCarrySpec bvBlastAddSpec bvBlastEqSpec bvBlastUltSpec
  bvBlastGetLsbDSpec bvSliceOkSpec_xfree bvBlastExtractSpec_xfree bvBlastAppendSpec_xfree
  bvBlastNotSpec_xfree bvBlastBitwiseSpec_xfree bvBlastBinBitwiseSpec_xfree bvBlastAndSpec_xfree
  bvBlastOrSpec_xfree bvBlastXorSpec_xfree bvFullAdderCarrySpec_xfree bvBlastAddSpec_xfree
  bvBlastEqSpec_xfree bvBlastUltSpec_xfree bvBlastGetLsbDSpec_xfree)

export LeanQbe.T.Examples.Bitblast.Proofs.Lib (aigInv_zero_lt_aigLen aigInv_false_lit_bound
  aigInv_true_lit_bound aigInv_aigLen_mono sliceAigWf_mono sliceBoundsOk_sum
  sliceBoundsOk_of_parts evalLit_zero evalLit_one sliceAigWf_evalLit_extend evalLit_extend_of_lt
  litsSlice_congr litsSlice_prefix_eq sliceDenotes_extract_bits sliceDenotes_extract_eval
  sliceDenotes_append_bits sliceDenotes_not_bits sliceDenotes_binop_bits sliceDenotes_getLsbD
  bool_atLeastTwo_eq_adder bitvec_eq_iff_getLsbD evalLit_eq_of_slices sliceBitVec
  sliceDenotes_sliceBitVec ops_load_array32_u32_add_mul4 ops_store_array32_u32_add_mul4
  ops_load_array32_u32_ext_mul4 ops_store_array32_u32_add_add_mul4 ops_sep_cast ops_sep_emp
  ops_sep_assoc_r ops_sep_assoc_l ops_sep_emp3 ops_sep_swap12 ops_sep_swap12_r ops_sep_swap12_l
  ops_setWidth64_add_u32 ops_setWidth64_add3_u32 ops_setWidth64_ext_u32 ops_list_getElem_eq_getD
  ops_sep_swap12_emp3 ops_sep_swap12_emp3_r ops_sep_emp_rot12 ops_sep5_hdr_focus
  ops_sep5_hdr_unfocus ops_sep5_aig_focus ops_sep5_aig_unfocus ops_sep5_lits_focus
  ops_sep5_lits_unfocus ops_sep5_emp_lits ops_sep5_emp_hdr ops_call_aig_bin)

end LeanQbe.T.Examples.Bitblast.Proof
