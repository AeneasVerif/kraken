/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.OpsShiftMulSpecs
public import LeanQbe.T.Examples.Bitblast.Proof.OpsShiftMul2Helpers
public import LeanQbe.T.Examples.Bitblast.Proof.OpsShiftMul2Stages
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_mul
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.bv_blast_clz

/-!
# Legacy Re-Export Shell for `Proof.OpsShiftMul2`

Thin R11 compatibility shell re-exporting `bv_blast_mul_wp` and `bv_blast_clz_wp` from
`Proofs.OpsShiftMul.*` into `LeanQbe.T.Examples.Bitblast.Proof`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proof

public section

export LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul (bv_blast_mul_wp bv_blast_clz_wp)

end

end LeanQbe.T.Examples.Bitblast.Proof
