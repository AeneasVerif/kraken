/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.OpsDivCpopHelpers
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.Basic
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.bv_blast_ite_into
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.bv_blast_ite_slice
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.bv_blast_sub_with_borrow

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.OpsDivCpop0`)

Re-exports `bv_blast_ite_into_wp`, `bv_blast_ite_slice_wp`, `bv_blast_sub_with_borrow_wp`, and
pure/step helpers from `Proofs.OpsDivCpop.*`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof.OpsDivCpop

export LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop (lit_toNat_lt_of_shift
  aigLit_xor_one_shift evalLit_zero evalLit_one evalLit_xor_one aigBinOom_wp
  bv_blast_ite_into_wp bv_blast_ite_slice_wp bv_blast_sub_with_borrow_wp)

end LeanQbe.T.Examples.Bitblast.Proof.OpsDivCpop
