/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.OpsCoreHelpers
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_add
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_eq
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_ult

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.OpsCore2`)

Re-exports all `3` arithmetic & comparison `OpsCore` WP proofs from `Proofs.OpsCore.*`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

export LeanQbe.T.Examples.Bitblast.Proofs.OpsCore (bv_blast_add_wp bv_blast_eq_wp bv_blast_ult_wp)

end LeanQbe.T.Examples.Bitblast.Proof
