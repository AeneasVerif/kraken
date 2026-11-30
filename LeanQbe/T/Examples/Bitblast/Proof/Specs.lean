/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.Arena
public import LeanQbe.T.Examples.Bitblast.Proof.Bvp1
public import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
public import LeanQbe.T.Examples.Bitblast.Src.Full
public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
public import LeanQbe.T.Examples.Bitblast.Spec.Validate
public import LeanQbe.T.Examples.Bitblast.Spec.Aig
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin
public import LeanQbe.T.Examples.Bitblast.Spec.Driver
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.AigTemplates
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.DriverTemplates
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.Specs`)

Re-exports canonical `Bitblast.Spec.*` contracts, invariants, and `Proofs.Lib.SpecsLemmas`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

export LeanQbe.T.Examples.Bitblast.Spec (bvMaxGates HdrField Modifies AigInv litsSlice
  NodeDenotes BlastEvalInv bvInitFitsCond bvSolveTrivialUnsatCond)

namespace HdrField
export LeanQbe.T.Examples.Bitblast.Spec.HdrField (work_base work_end prog_ptr aig_ptr ht_ptr
  atom_base_ptr slice_off_ptr lits_ptr marks_ptr dimacs_start n_vars n_nodes n_cwords root_node
  num_atoms aig_len aig_cap ht_mask lits_len lits_cap oom dimacs_len ty)
end HdrField

namespace BVHdrState
export LeanQbe.T.Examples.Bitblast.Spec.BVHdrState (get AigFrame get_with_aig_len
  get_with_lits_len get_with_oom)
end BVHdrState

namespace Modifies
export LeanQbe.T.Examples.Bitblast.Spec.Modifies (refl trans trans_append mono get_eq
  erase_of_eq drop_lits_len work_base work_end prog_ptr aig_ptr ht_ptr atom_base_ptr
  slice_off_ptr lits_ptr marks_ptr dimacs_start n_vars n_nodes n_cwords root_node num_atoms
  aig_len aig_cap ht_mask lits_len lits_cap oom dimacs_len with_aig_len with_lits_len with_oom
  set_aig_len set_lits_len set_oom with_lits_len_oom set_lits_len_oom)
end Modifies

namespace AigInv
export LeanQbe.T.Examples.Bitblast.Spec.AigInv (of_modifies)
end AigInv

namespace BVWorkspaceOk
export LeanQbe.T.Examples.Bitblast.Spec.BVWorkspaceOk (of_modifies of_modifies_aigInv
  of_aigFrame)
end BVWorkspaceOk

namespace NodeDenotes
export LeanQbe.T.Examples.Bitblast.Spec.NodeDenotes (extend_aig extend_lits extend_slice)
end NodeDenotes

export LeanQbe.T.Examples.Bitblast.Spec.Validate (bvReadU32Spec bvCountAtomsSpec
  bvValidateNodeSpec bvValidateSpec)

export LeanQbe.T.Examples.Bitblast.Spec.Aig (bvAigBinSpec bvHashPairSpec bvAigInitSpec
  bvMkAndSpec bvAigNotSpec bvAigOrSpec bvAigXorSpec bvAigBeqSpec bvAigIteSpec bvLitsMarkSpec
  bvLitsReleaseSpec bvLitsAllocSpec)

export LeanQbe.T.Examples.Bitblast.Spec.Tseitin (marksToBool bvCoiMarkSpec bvDecLenSpec
  bvLitBytesSpec bvWriteDecSpec bvWriteLitSpec bvWriteDimacsHdrSpec bvWriteClauseEndSpec
  bvDimacsWriteSpec)

export LeanQbe.T.Examples.Bitblast.Spec.Driver (bvEvalSubSpec kissatSolveBytesUnsatSpec
  bvEvalNodeSpec bvEvalProgramSpec bvInitWorkspaceSpec bvSolveBytesSpec)

export LeanQbe.T.Examples.Bitblast.Proofs.Lib (litsSlice_length litsSlice_getD
  validDimacs_tseitin_of_counts prog_unsat_of_root_false prog_unsat_of_dimacs_unsat)

end LeanQbe.T.Examples.Bitblast.Proof
