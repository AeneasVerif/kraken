/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.Specs
public import LeanQbe.T.Examples.Bitblast.Src.Validate
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
public import LeanQbe.T.Examples.Bitblast.Proofs.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Proofs.Validate.bv_count_atoms

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.Validate0`)

Re-exports `bv_read_u32_wp`, `bv_count_atoms_wp`, and `Proofs.Lib.Validate0` helpers.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

export LeanQbe.T.Examples.Bitblast.Proofs.Validate (bv_read_u32_wp bv_count_atoms_wp)

export LeanQbe.T.Examples.Bitblast.Proofs.Lib (bv_node_word0_ok bv_node_word_ok bv_ite_t
  bv_ite_f bv_child_word0_ok bv_child_word1_ok bv_var_width_idx_ok bv_node_bool_iff bv_bool_q
  bv32_lit_0 bv32_lit_1 bv32_lit_2 bv32_lit_9 bv32_lit_16 bv32_lit_17 bv32_lit_18 bv32_lit_21
  bv32_lit_22 bv32_lit_24 bv32_lit_25 bv32_lit_26 bv32_lit_30 bv32_lit_32 bv32_ult_22
  validNodeAt_ge32 validNodeAt_var validNodeAt_const validNodeAt_extract validNodeAt_binop
  validNodeAt_unop validNodeAt_append validNodeAt_rep validNodeAt_shift validNodeAt_w_ne1
  validNodeAt_cmp validNodeAt_getlsbd validNodeAt_bconst validNodeAt_bnot validNodeAt_gate
  validNodeAt_ite)

end LeanQbe.T.Examples.Bitblast.Proof
