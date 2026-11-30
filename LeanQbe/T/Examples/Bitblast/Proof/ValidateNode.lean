/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.Validate0
public import LeanQbe.T.Examples.Bitblast.Proofs.Validate.bv_validate_node

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.ValidateNode`)

Re-exports `Proofs.Validate.bv_validate_node_wp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

export LeanQbe.T.Examples.Bitblast.Proofs.Validate (bv_validate_node_wp)

end LeanQbe.T.Examples.Bitblast.Proof
