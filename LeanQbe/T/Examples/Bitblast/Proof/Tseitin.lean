/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proof.Tseitin1
public import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_dimacs_write

/-!
# Backwards-Compatible Re-Export Shell (`Bitblast.Proof.Tseitin`)

Re-exports `Proofs.Tseitin.bv_dimacs_write_wp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Proof

export LeanQbe.T.Examples.Bitblast.Proofs.Tseitin (bv_dimacs_write_wp)

end LeanQbe.T.Examples.Bitblast.Proof
