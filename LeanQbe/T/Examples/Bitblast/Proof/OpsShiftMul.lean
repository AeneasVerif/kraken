/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.OpsShiftMulSpecs
public import LeanQbe.T.Examples.Bitblast.Proof.OpsShiftMul0
public import LeanQbe.T.Examples.Bitblast.Proof.OpsShiftMul1
public import LeanQbe.T.Examples.Bitblast.Proof.OpsShiftMul2
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.OpsShiftMul`)

Re-exports `opsShiftMul_moduleOk`, restricted-environment corollaries, and `Mem 64` non-vacuity
witnesses from `Proofs.OpsShiftMul` (`<= 50`L shell).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proof

public section

export LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
  (opsShiftMulRestrictedEnv nvSmH nvSmAigPtr nvSmHtPtr nvSmLitsPtr nvSmAw nvSmHt nvSmLp
   nvSmHdr nvSmAig nvSmB0 nvSmB1 nvSmB2 nvSmB3 nvSmB4 nvSmBytes nvSmMem opsShiftMulEnv_row_at
   opsShiftMul_tableImpl opsShiftMul_moduleOk opsShiftMul_restrict_wp bv_blast_mul_closed_wp
   bv_blast_clz_closed_wp nvSmAigInv_ok nvSmMem_ok nv_bv_copy_lits nv_bv_blast_replicate
   nv_bv_blast_rotl nv_bv_blast_rotr nv_bv_blast_ashrc nv_bv_blast_reverse nv_bv_blast_shl
   nv_bv_blast_mul nv_bv_blast_mul_oom nv_bv_blast_clz)

end

end LeanQbe.T.Examples.Bitblast.Proof
