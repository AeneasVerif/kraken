/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.Specs
public import LeanQbe.T.Examples.Bitblast.Proof.DriverHelpers
public import LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsDivCpopExterns
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.OpsDivCpopHelpers`)

Re-exports `Spec.OpsDivCpop.*` contracts and `Proofs.Lib.OpsDivCpopHelpers` lemmas.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

namespace BVHdrState
export LeanQbe.T.Examples.Bitblast.Spec.BVHdrState (DcBlastFrame)
end BVHdrState

namespace OpsDivCpop
export LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop (SliceLitsWf DisjointSlice sliceVal sliceSum
  bvSliceOkSpec bvBlastEqSpec bvBlastIteIntoSpec bvBlastIteSliceSpec bvBlastSubWithBorrowSpec
  bvBlastUdivUmodSpec bvBlastUdivSpec bvBlastUmodSpec bvBlastAddIntoSpec bvBlastCpopLayerSpec
  bvBlastCpopSpec bvSliceOkSpec_xfree bvBlastEqSpec_xfree bvBlastIteIntoSpec_xfree
  bvBlastIteSliceSpec_xfree bvBlastSubWithBorrowSpec_xfree bvBlastUdivUmodSpec_xfree
  bvBlastUdivSpec_xfree bvBlastUmodSpec_xfree bvBlastAddIntoSpec_xfree
  bvBlastCpopLayerSpec_xfree bvBlastCpopSpec_xfree)

export LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop (opsDivCpopDeps opsDivCpopSpecs
  aigInv_blastFrame bvWorkspaceOk_of_blastFrame disjointSlice_symm disjointSlice_sub
  sliceLitsWf_mono sliceLitsWf_sub sliceLitsWf_zero sliceVal_getLsbD sliceVal_eq_of_agree
  sliceVal_extend_aig sliceDenotes_iff_of_le sliceDenotes_iff_sliceVal bv_ite_bit_spec
  bv_sub_step_carry bv_add_step_carry bv_sub_diff_getLsbD bv_sub_borrow_done bv_add_sum_getLsbD
  divRec_succ_right divRec_wn divRec_rPrime_getLsbD divRec_step_state udiv_eq_of_divRec
  umod_eq_of_divRec sliceSum_zero sliceSum_succ sliceSum_one sliceSum_eq_of_agree
  sliceSum_extend_aig cpop_w0 cpop_w1 sliceSum_cpop_init_aux sliceSum_cpop_step_layer
  cpop_next_len_lt cpop_gates_halving hdr_with_oom_with_oom hdr_with_oom_aigFrame opMem_to_hdr
  opMem_of_hdr opMem_of_hdr_emp opMem_to_aig opMem_of_aig opMem_to_lits opMem_of_lits
  opMem_of_lits_emp)
end OpsDivCpop

end LeanQbe.T.Examples.Bitblast.Proof
