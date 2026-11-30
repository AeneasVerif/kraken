/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Driver0
public import LeanQbe.T.Examples.Arisca.Spec.Driver
public import LeanQbe.T.Examples.Arisca.Proof.Poly2Spec
public import LeanQbe.T.Examples.Arisca.Proof.Poly0
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver1Helpers
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_install_rule
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.GateBase

/-!
# Backwards-Compatible Re-Export Shell (`Arisca.Proof.Driver1Base`)

Re-exports `Driver1` specs, shared `Driver1Helpers` / `GateBase` lemmas, and `ar_install_rule_wp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Spec.Driver (arInstallRuleSpec arDoGateSpec arDoConeSpec)

export LeanQbe.T.Examples.Arisca.Proofs.Driver (
  ar_mvanish_univ gsyMOff_getD symListAt_congr_lt monoTotalWords_congr_lt polyEvalRange_congr_lt
  symListAt_copy_slice rulesRep_install_done all_mask_testBit gLmask_row_ok partnerRep_set_pair
  rsMem_unpack rsMem_repack netTablesMem_unpack netTablesMem_repack gateScratchMem_unpack
  gateScratchMem_repack array64_split_16 dense_split8 dense_merge8 monoTotalWords_drop_le
  curRRep_of_rulesRep_drop rs_split_at ar_install_rule_wp gate_cSig_two_mul
  gate_mask6_and_all_testBit gate_bv64_shr_and1_eq gate_coeff128_bit gate_partner_no_both
  gate_polyEval_step gate_monoValL_iff_one gate_ntt_bounds gate_row_of_tOf gate_dlit_step
  gate_dzero_step gate_dmul_step gate_daxpy_step gate_ttsim_step
)

end LeanQbe.T.Examples.Arisca.Proof

end
