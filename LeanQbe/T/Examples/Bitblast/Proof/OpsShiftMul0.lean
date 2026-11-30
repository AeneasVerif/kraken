/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.OpsShiftMulSpecs
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_copy_lits
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_replicate
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_rotl
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_rotr
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_ashrc
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_reverse

/-!
# Legacy Re-Export Shell for `Proof.OpsShiftMul0`

Thin R11 compatibility shell re-exporting the 6 per-function `Proofs.OpsShiftMul.*`
soundness theorems into `LeanQbe.T.Examples.Bitblast.Proof`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proof

public section

export LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
  (bv_copy_lits_wp bv_blast_replicate_wp bv_blast_rotl_wp
   bv_blast_rotr_wp bv_blast_ashrc_wp bv_blast_reverse_wp)

end

end LeanQbe.T.Examples.Bitblast.Proof
