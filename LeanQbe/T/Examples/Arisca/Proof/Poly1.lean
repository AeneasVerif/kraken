/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly1Merge
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_merge_products

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Poly1`

Re-exports `ar_merge_products_wp` from `Arisca.Proofs.Poly.ar_merge_products`.
Retired in Wave 3 (`A12`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly (ar_merge_products_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
