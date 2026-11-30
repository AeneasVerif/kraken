/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Driver1GateBase
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.GatePhases
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_do_gate

/-!
# Backwards-Compatible Re-Export Shell (`Arisca.Proof.Driver1Gate`)

Re-exports `Driver1GateBase` and `ar_do_gate_wp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Driver (ar_do_gate_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
