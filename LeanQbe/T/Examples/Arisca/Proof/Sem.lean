/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Examples.Arisca.Proofs.Lib.Sem
public import LeanQbe.T.Examples.Arisca.Proof.Arena
public import LeanQbe.T.Examples.Arisca.Proof.Arith

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Sem`

Re-exports `Arisca.Spec.Sem` and `Arisca.Proofs.Lib.Sem`. Retired in Wave 3 (`A12`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Spec (cNone32 arAccept64 arReject64 arArtMagic32 arTTMaxAnd
  arTTStk arRMaxF arWRatio toNatBytes aigLo32 aigHi32 AigArraysRep AigRep aigOfArrays cSig
  ariscaCircuitProp sp0TargetEval BindRep symListAt monoValL termEval polyEvalRange polyEval
  polyEvalIdxOf MonoSliceOk PartnerRep RulesRep CurRRep sigBit MonoSorted SigOk RulesSorted
  arrayPad aigArraysMem netTablesMem gateScratchMem rsMem tMem qMem rMem)

export LeanQbe.T.Examples.Arisca.Proofs.Lib (cSig_even cSig_odd cSig_flip cSig_half_mod
  aigOfArrays_rep sp0TargetEval_zero_iff monoValL_nil monoValL_cons monoValL_eq_decide
  monoValL_eq_of_mem_iff monoValL_false_of_mem mem_symListAt_iff monoSorted_congr monoSorted_iff
  monoSorted_of_le1 monoSorted_two sigOk_not_and_zero sigOk_empty foldl_add_init foldl_add_append
  foldl_add_perm polyEvalRange_zero polyEvalRange_succ polyEvalRange_add polyEval_zero
  polyEval_succ polyEvalIdxOf_nil polyEvalIdxOf_succ polyEvalIdxOf_add polyEvalIdxOf_perm
  polyEvalIdxOf_id arrayPad_eq_array arrayPad_eq_array64 align8_add_mul8 align8_sub_add_mul8
  region_to_array_u8 region_to_array_u32 region_to_array_u64 arrayPad_to_region
  region_merge_pad_u8 region_merge_pad_u32 region_pop_alloc_u8 region_pop_alloc_u32
  region_pop_alloc_u64)

namespace AigRep
export LeanQbe.T.Examples.Arisca.Spec.AigRep (nodeVal_and toArrays)
end AigRep

namespace BindRep
export LeanQbe.T.Examples.Arisca.Spec.BindRep (in_sig out_sig outSum_eq inSum_eq miterOut_bit)
end BindRep

end LeanQbe.T.Examples.Arisca.Proof

end
