/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Examples.CircuitLib.AigBridge

/-!
# Bitblast-to-Arisca Equivalence Bridge (`Arisca.Proofs.BitblastBridge`)

Re-exports the shared `CircuitLib.AigBridge` definitions and theorems connecting
`Bitblast.Ref.Aig` to `Arisca.Aig`, `ariscaCircuitProp`, and `AigArraysRep` (`0` `public section`,
`0` `Arisca.Proof.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.BitblastBridge

open LeanQbe.T.Examples
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec

public section
export _root_.LeanQbe.T.Examples.CircuitLib.AigBridge (
  ariscaAigOfBitblast
  bitblast_to_arisca_evalNode
  bitblast_to_arisca_evalLit
  bitblast_to_arisca_miter_sound
  ariscaAigOfBitblast_arraysRep
)
end

end LeanQbe.T.Examples.Arisca.Proofs.BitblastBridge
