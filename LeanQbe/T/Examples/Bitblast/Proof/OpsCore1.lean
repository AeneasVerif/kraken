/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.OpsCoreHelpers
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_bin_bitwise
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_and
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_or
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_xor
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_full_adder_carry

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.OpsCore1`)

Re-exports all `5` bitwise & carry `OpsCore` WP proofs from `Proofs.OpsCore.*`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

export LeanQbe.T.Examples.Bitblast.Proofs.OpsCore (bv_blast_bin_bitwise_wp bv_blast_and_wp
  bv_blast_or_wp bv_blast_xor_wp bv_full_adder_carry_wp)

end LeanQbe.T.Examples.Bitblast.Proof
