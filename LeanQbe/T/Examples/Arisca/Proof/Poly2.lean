/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly2Spec
public import LeanQbe.T.Examples.Arisca.Proof.Poly2Sp0
public import LeanQbe.T.Examples.Arisca.Proof.Poly2R
public import LeanQbe.T.Examples.Arisca.Proof.Poly2ApplySubst
public import LeanQbe.T.Examples.Arisca.Proof.Poly2ApplyLoop
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_apply

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Poly2`

Re-exports `ar_apply_wp` from `Arisca.Proofs.Poly.ar_apply` alongside `Poly2Spec`,
`Poly2Sp0`, and `Poly2R`. Retired in Wave 3.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly (ar_apply_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
