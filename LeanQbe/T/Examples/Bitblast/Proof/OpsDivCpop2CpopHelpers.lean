/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.OpsDivCpop2Helpers
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.Basic
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.CpopHelpers

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.OpsDivCpop2CpopHelpers`)

Re-exports shared popcount loop expressions and WP helpers from `Proofs.OpsDivCpop.*`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof.OpsDivCpop

export LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop (cpopInitInnerExpr cpopInitLoopExpr
  cpopCopyOutLoopExpr cpopHalveLoopExpr aigInv_with_lits_len_oom aigInv_of_dcBlastFrame
  bv_cpop_init_loop_wp bv_cpop_copy_out_wp bv_cpop_halve_loop_wp)

end LeanQbe.T.Examples.Bitblast.Proof.OpsDivCpop
