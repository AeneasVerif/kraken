/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.Specs
public import LeanQbe.T.Examples.Bitblast.Src.Aig
public import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_hash_pair
public import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_aig_init
public import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_aig_not
public import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_aig_or
public import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_aig_xor
public import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_aig_beq
public import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_aig_ite
public import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_lits_mark
public import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_lits_release
public import LeanQbe.T.Examples.Bitblast.Proofs.Aig.bv_lits_alloc

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.Aig`)

Re-exports all `11` canonical `Aig` WP proofs from `Proofs.Aig.*`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

export LeanQbe.T.Examples.Bitblast.Proofs.Aig (bv_hash_pair_wp bv_aig_init_wp bv_mk_and_wp
  bv_aig_not_wp bv_aig_or_wp bv_aig_xor_wp bv_aig_beq_wp bv_aig_ite_wp bv_lits_mark_wp
  bv_lits_release_wp bv_lits_alloc_wp)

end LeanQbe.T.Examples.Bitblast.Proof
