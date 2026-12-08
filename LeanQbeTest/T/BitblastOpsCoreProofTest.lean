/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_slice_ok
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_extract
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_append
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_not
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_bin_bitwise
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_and
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_or
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_xor
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_full_adder_carry
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_add
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_eq
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_ult
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_get_lsb_d
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Bitblast OpsCore Proof Certificate Tests

Checks canonical `Func.wp`, `Env.Has`, `Spec.XFree`, `SegCert`, `ModuleOk`, and standard
axiom footprint (`<= std3`) for all 13 `Bitblast.Src.OpsCore` C0 functions.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BitblastOpsCoreProofTest

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

example : ModuleOk opsCoreEnv Examples.Bitblast.Src.OpsCore.opsCoreModule := opsCore_moduleOk
example : SegCert opsCoreAigExternSpecs Examples.Bitblast.Src.OpsCore.opsCoreFns
    opsCoreOwnSpecTable := opsCore_segCert
example : opsCoreEnv.Has "bv_slice_ok" bvSliceOkSpec := opsCoreEnv_has_bv_slice_ok
example : opsCoreEnv.Has "bv_blast_extract" bvBlastExtractSpec := opsCoreEnv_has_bv_blast_extract
example : opsCoreEnv.Has "bv_blast_append" bvBlastAppendSpec := opsCoreEnv_has_bv_blast_append
example : opsCoreEnv.Has "bv_blast_not" bvBlastNotSpec := opsCoreEnv_has_bv_blast_not
example : opsCoreEnv.Has "bv_blast_bin_bitwise" bvBlastBinBitwiseSpec :=
  opsCoreEnv_has_bv_blast_bin_bitwise
example : opsCoreEnv.Has "bv_blast_and" bvBlastAndSpec := opsCoreEnv_has_bv_blast_and
example : opsCoreEnv.Has "bv_blast_or" bvBlastOrSpec := opsCoreEnv_has_bv_blast_or
example : opsCoreEnv.Has "bv_blast_xor" bvBlastXorSpec := opsCoreEnv_has_bv_blast_xor
example : opsCoreEnv.Has "bv_full_adder_carry" bvFullAdderCarrySpec :=
  opsCoreEnv_has_bv_full_adder_carry
example : opsCoreEnv.Has "bv_blast_add" bvBlastAddSpec := opsCoreEnv_has_bv_blast_add
example : opsCoreEnv.Has "bv_blast_eq" bvBlastEqSpec := opsCoreEnv_has_bv_blast_eq
example : opsCoreEnv.Has "bv_blast_ult" bvBlastUltSpec := opsCoreEnv_has_bv_blast_ult
example : opsCoreEnv.Has "bv_blast_get_lsb_d" bvBlastGetLsbDSpec :=
  opsCoreEnv_has_bv_blast_get_lsb_d


#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``opsCore_moduleOk, ``opsCore_modEnv_moduleOk, ``opsCore_segCert, ``opsCoreEnv_noExit,
  ``bv_slice_ok_wp, ``bv_blast_extract_wp, ``bv_blast_append_wp, ``bv_blast_not_wp,
  ``bv_blast_bin_bitwise_wp, ``bv_blast_and_wp, ``bv_blast_or_wp, ``bv_blast_xor_wp,
  ``bv_full_adder_carry_wp, ``bv_blast_add_wp, ``bv_blast_eq_wp, ``bv_blast_ult_wp,
  ``bv_blast_get_lsb_d_wp, ``opsCoreEnv_has_bv_slice_ok, ``opsCoreEnv_has_bv_blast_extract,
  ``opsCoreEnv_has_bv_blast_append, ``opsCoreEnv_has_bv_blast_not,
  ``opsCoreEnv_has_bv_blast_bin_bitwise, ``opsCoreEnv_has_bv_blast_and,
  ``opsCoreEnv_has_bv_blast_or, ``opsCoreEnv_has_bv_blast_xor,
  ``opsCoreEnv_has_bv_full_adder_carry, ``opsCoreEnv_has_bv_blast_add,
  ``opsCoreEnv_has_bv_blast_eq, ``opsCoreEnv_has_bv_blast_ult,
  ``opsCoreEnv_has_bv_blast_get_lsb_d]
end LeanQbeTest.T.BitblastOpsCoreProofTest
