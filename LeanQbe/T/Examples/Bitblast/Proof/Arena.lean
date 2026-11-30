/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.Arena`)

Re-exports `Spec.Hdr` definitions and `Proofs.Lib.Arena` memory/framing lemmas.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

export LeanQbe.T.Examples.Bitblast.Spec (BVHdrState toBVHdrState bvHdrMem packAigGate
  AigWordsMatch BVWorkspaceCfg bvBlastMem BVWorkspaceOk bvCoiMem bvDimacsMem)

namespace BVHdrState
export LeanQbe.T.Examples.Bitblast.Spec.BVHdrState (toBVHdr u64s u32s)
end BVHdrState

export LeanQbe.T.Examples.Bitblast.Proofs.Lib (bvHdrState_u64s_len bvHdrState_u32s_len
  region_to_array32 region_to_bytes bvHdrMem_eq_At bvHdrMem_eq_bytes bvHdrMem_to_region
  region_to_bvHdrMem load_hdr_work_base load_hdr_work_end load_hdr_prog_ptr load_hdr_aig_ptr
  load_hdr_ht_ptr load_hdr_atom_base_ptr load_hdr_slice_off_ptr load_hdr_lits_ptr
  load_hdr_marks_ptr load_hdr_dimacs_start load_hdr_n_vars load_hdr_n_nodes load_hdr_n_cwords
  load_hdr_root_node load_hdr_num_atoms load_hdr_aig_len load_hdr_aig_cap load_hdr_ht_mask
  load_hdr_lits_len load_hdr_lits_cap load_hdr_oom load_hdr_dimacs_len store_hdr_work_base
  store_hdr_work_end store_hdr_prog_ptr store_hdr_aig_ptr store_hdr_ht_ptr
  store_hdr_atom_base_ptr store_hdr_slice_off_ptr store_hdr_lits_ptr store_hdr_marks_ptr
  store_hdr_dimacs_start store_hdr_n_vars store_hdr_n_nodes store_hdr_n_cwords
  store_hdr_root_node store_hdr_num_atoms store_hdr_aig_len store_hdr_aig_cap store_hdr_ht_mask
  store_hdr_lits_len store_hdr_lits_cap store_hdr_oom store_hdr_dimacs_len
  load_hdr_work_end_ofNat load_hdr_prog_ptr_ofNat load_hdr_aig_ptr_ofNat load_hdr_ht_ptr_ofNat
  load_hdr_atom_base_ptr_ofNat load_hdr_slice_off_ptr_ofNat load_hdr_lits_ptr_ofNat
  load_hdr_marks_ptr_ofNat load_hdr_dimacs_start_ofNat load_hdr_n_vars_ofNat
  load_hdr_n_nodes_ofNat load_hdr_n_cwords_ofNat load_hdr_root_node_ofNat
  load_hdr_num_atoms_ofNat load_hdr_aig_len_ofNat load_hdr_aig_cap_ofNat load_hdr_ht_mask_ofNat
  load_hdr_lits_len_ofNat load_hdr_lits_cap_ofNat load_hdr_oom_ofNat load_hdr_dimacs_len_ofNat
  store_hdr_work_end_ofNat store_hdr_prog_ptr_ofNat store_hdr_aig_ptr_ofNat
  store_hdr_ht_ptr_ofNat store_hdr_atom_base_ptr_ofNat store_hdr_slice_off_ptr_ofNat
  store_hdr_lits_ptr_ofNat store_hdr_marks_ptr_ofNat store_hdr_dimacs_start_ofNat
  store_hdr_n_vars_ofNat store_hdr_n_nodes_ofNat store_hdr_n_cwords_ofNat
  store_hdr_root_node_ofNat store_hdr_num_atoms_ofNat store_hdr_aig_len_ofNat
  store_hdr_aig_cap_ofNat store_hdr_ht_mask_ofNat store_hdr_lits_len_ofNat
  store_hdr_lits_cap_ofNat store_hdr_oom_ofNat store_hdr_dimacs_len_ofNat bvBlastMem_to_region
  bvBlastMem_to_coiMem bvCoiMem_to_kissatHandoff bvDimacsMem_to_region region_work_split_pad
  region_work_merge_pad packAigGate_lo packAigGate_hi packAigGate_inj store_region_u64_head
  bvHdrRegion_to_region bvHdrDimacs_to_dimacsMem bvCoiMem_to_hdrRegion)

end LeanQbe.T.Examples.Bitblast.Proof
