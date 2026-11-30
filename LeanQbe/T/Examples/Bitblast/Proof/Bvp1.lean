/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Lib.Bvp1
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.Bvp1`)

Re-exports `Spec.Lib.Bvp1` definitions and `Proofs.Lib.Bvp1` parsing lemmas.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

export LeanQbe.T.Examples.Bitblast.Spec (u32At cwordsOff nodesOff align8 countAtoms validNodeAt
  ValidBVP1 ParsedBVP1 atomAssignAux atomAssign)

export LeanQbe.T.Examples.Bitblast.Proofs.Lib (u32At_lt isU32_u32At countAtoms_lt
  countAtoms_prev_ne_zero countAtoms_mono_ne_zero countAtoms_pos_of_ne_zero atomAssignAux_eq
  atomAssign_eq bvExpr_var_getLsbD radixTree_get?_insert_same radixTree_get?_insert_ne
  bytesToWordsLE_of_mod4 readConstNatAux_of_cwords readConstNatAux_getLsbD validBVP1_parse)

end LeanQbe.T.Examples.Bitblast.Proof
