/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.Specs
public import LeanQbe.T.Examples.Bitblast.Proof.Validate0
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.DriverHelpers`)

Re-exports `Proofs.Lib.DriverHelpers` evaluator proof helpers.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

namespace BVWorkspaceOk
export LeanQbe.T.Examples.Bitblast.Spec.BVWorkspaceOk (set_sliceOffs set_litsPool)
end BVWorkspaceOk

export LeanQbe.T.Examples.Bitblast.Proofs.Lib (bvBlastMem_hdr_left bvBlastMem_aig_frame
  bvBlastMem_ab_focus bvBlastMem_so_focus bvBlastMem_lits_focus blastRest blast_lits_focus
  blast_lits_unfocus blastSoRest blast_so_focus blast_so_unfocus blast_aig_focus
  blast_aig_unfocus bv32_lsr1_toNat bv32_shl1_atom_lsr1 evalLit_shl1_atom evalLit_bit01
  bv32_bit_word bv32_and31_eq bv32_lsr5_eq sliceDenotes_iff nodeDenotes_set_bv
  nodeDenotes_set_bool list_getD_set_self blastEvalInv_step bvWorkspaceOk_set_litsLen
  bvWorkspaceOk_set_oom aigInv_set_litsLen aigInv_set_oom aigInv_aigFrame nodes_words_fit
  nodesOff_c0_eq drv_node_word_ok drv_node_word0_ok bvExpr_not_getLsbD bvLogical_lit_eq_eval
  bvLogical_lit_getLsbD_eval bv_decide_eq_ext nat_blt_eq_decide nat_beq_eq_decide
  parsed_node_var parsed_node_const parsed_node_not parsed_node_getlsbd parsed_node_eq
  bvWorkspaceOk_of_aigFrame bv32_xor1_lsr1 evalLit_xor1 list_getD_eq_getElem
  drv_init_post_aigInit)

end LeanQbe.T.Examples.Bitblast.Proof
