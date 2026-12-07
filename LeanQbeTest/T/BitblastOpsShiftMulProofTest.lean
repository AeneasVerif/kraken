/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsShiftMulSpecs
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_copy_lits
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_replicate
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_rotl
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_rotr
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_ashrc
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_reverse
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_shift_var
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_shl
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_ushr
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_ashr
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_mul
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_clz
meta import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
meta import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsShiftMulSpecs
meta import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Smoke Tests & Axiom Audit for `Bitblast.Proof.OpsShiftMul` (`S4p`)

Verifies `opsShiftMulModule` counts (`12` fns, `8` externs, `20` spec rows), concrete `Mem 64`
buffer sizes, and `#print axioms` (`<= std3`, `<= 100c`) across all `12` canonical `Func.wp`
theorems, `Spec.XFree` lemmas, `opsShiftMul_moduleOk`, closed restricted-env corollaries, and
non-vacuity witnesses.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.BitblastOpsShiftMulProofTest

open LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul

#guard opsShiftMulModule.fns.length == 12
#guard opsShiftMulModule.externs.length == 8
#guard opsShiftMulSpecTable.length == 20
#guard nvSmBytes.length == 204
#guard nvSmLp.length == 16





#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``smBvSliceOkSpec_xfree, ``smBvBlastAddSpec_xfree, ``bvCopyLitsSpec_xfree,
  ``bvBlastReplicateSpec_xfree, ``bvBlastRotlSpec_xfree, ``bvBlastRotrSpec_xfree,
  ``bvBlastAshrcSpec_xfree, ``bvBlastReverseSpec_xfree, ``bvBlastShiftVarSpec_xfree,
  ``bvBlastShlSpec_xfree, ``bvBlastUshrSpec_xfree, ``bvBlastAshrSpec_xfree,
  ``bvBlastMulSpec_xfree, ``bvBlastClzSpec_xfree, ``opsShiftMulSpecTable_nodup,
  ``opsShiftMulEnv_sat, ``bv_copy_lits_wp, ``bv_blast_replicate_wp, ``bv_blast_rotl_wp,
  ``bv_blast_rotr_wp, ``bv_blast_ashrc_wp, ``bv_blast_reverse_wp, ``bv_blast_shift_var_wp,
  ``bv_blast_shl_wp, ``bv_blast_ushr_wp, ``bv_blast_ashr_wp, ``bv_blast_mul_wp,
  ``bv_blast_clz_wp, ``opsShiftMul_moduleOk, ``opsShiftMul_restrict_wp, ``bv_blast_mul_closed_wp,
  ``bv_blast_clz_closed_wp, ``nvSmAigInv_ok, ``nvSmMem_ok, ``nv_bv_copy_lits,
  ``nv_bv_blast_replicate, ``nv_bv_blast_rotl, ``nv_bv_blast_rotr, ``nv_bv_blast_ashrc,
  ``nv_bv_blast_reverse, ``nv_bv_blast_shl, ``nv_bv_blast_mul, ``nv_bv_blast_mul_oom,
  ``nv_bv_blast_clz]
end LeanQbeTest.T.BitblastOpsShiftMulProofTest
