/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.OpsShiftMulSpecs
public import LeanQbe.T.Examples.Bitblast.Proof.OpsShiftMul1Helpers
public import LeanQbe.T.Examples.Bitblast.Proof.OpsShiftMul1Stages
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_shift_var
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_shl
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_ushr
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_ashr

/-!
# Legacy Re-Export Shell for `Proof.OpsShiftMul1`

Thin R11 compatibility shell re-exporting the 4 variable-shift `Proofs.OpsShiftMul.*`
soundness theorems into `LeanQbe.T.Examples.Bitblast.Proof`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proof

public section

export LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
  (bv_blast_shift_var_wp bv_blast_shl_wp bv_blast_ushr_wp bv_blast_ashr_wp)

end

end LeanQbe.T.Examples.Bitblast.Proof
