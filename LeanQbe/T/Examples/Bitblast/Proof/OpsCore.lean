/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.OpsCoreHelpers
public import LeanQbe.T.Examples.Bitblast.Proof.OpsCore0
public import LeanQbe.T.Examples.Bitblast.Proof.OpsCore1
public import LeanQbe.T.Examples.Bitblast.Proof.OpsCore2
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.OpsCore`)

Re-exports all `OpsCore` canonical certificate tables, `SegCert`, `ModuleOk`, and `Env.Has`
certificates from `Proofs.OpsCore` (`<= 50`L shell).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

export LeanQbe.T.Examples.Bitblast.Proofs.OpsCore (opsCoreAigExternSpecs opsCoreOwnSpecTable
  opsCoreSpecTable opsCoreEnv opsCoreSpecTable_nodup opsCoreSpecTable_noExit
  opsCoreAigExternSpecs_xfree opsCoreOwnSpecTable_xfree opsCoreSpecTable_xfree opsCoreEnv_sat
  opsCoreEnv_sat_own opsCoreEnv_sat_extern opsCoreEnv_noExit opsCoreEnv_has_bv_slice_ok
  opsCoreEnv_has_bv_blast_extract opsCoreEnv_has_bv_blast_append opsCoreEnv_has_bv_blast_not
  opsCoreEnv_has_bv_blast_bin_bitwise opsCoreEnv_has_bv_blast_and opsCoreEnv_has_bv_blast_or
  opsCoreEnv_has_bv_blast_xor opsCoreEnv_has_bv_full_adder_carry opsCoreEnv_has_bv_blast_add
  opsCoreEnv_has_bv_blast_eq opsCoreEnv_has_bv_blast_ult opsCoreEnv_has_bv_blast_get_lsb_d
  opsCoreEnv_has_bv_mk_and opsCoreEnv_has_bv_aig_not opsCoreEnv_has_bv_aig_or
  opsCoreEnv_has_bv_aig_xor opsCoreEnv_has_bv_aig_beq opsCoreEnv_has_bv_lits_alloc
  opsCore_segCert opsCore_tableImpl opsCore_allFns_wf opsCore_moduleOk opsCore_modEnv_moduleOk)

end LeanQbe.T.Examples.Bitblast.Proof
