/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly2Spec
public import LeanQbe.T.Examples.Arisca.Proof.Poly2Sp0
public import LeanQbe.T.Examples.Arisca.Proof.Poly2R
public import LeanQbe.T.Examples.Arisca.Proof.Poly2ApplySubst
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ApplyLoop

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Poly2ApplyLoop`

Re-exports `apply_outer_loop_wp` from `Arisca.Proofs.Poly.ApplyLoop`. Retired in Wave 3.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly (apply_outer_loop_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
