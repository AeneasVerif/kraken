/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Driver1Base
public import LeanQbe.T.Examples.Arisca.Proof.Driver1Gate
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.ConePhases
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_do_cone

/-!
# Backwards-Compatible Re-Export Shell (`Arisca.Proof.Driver1`)

Re-exports `Driver1Base`, `Driver1Gate`, and `ar_do_cone_wp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Driver (ar_do_cone_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
