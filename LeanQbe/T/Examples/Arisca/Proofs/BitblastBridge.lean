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

/-- Translate a `Bitblast.Ref.Aig` and its `outs : List UInt32` into an `Arisca.Aig`. -/
public abbrev ariscaAigOfBitblast := CircuitLib.AigBridge.ariscaAigOfBitblast

/-- Node evaluation equivalence between `ariscaAigOfBitblast g outs` and `g` for all `n`. -/
public abbrev bitblast_to_arisca_evalNode := CircuitLib.AigBridge.bitblast_to_arisca_evalNode

/-- Literal evaluation equivalence between `ariscaAigOfBitblast g outs` and `g`. -/
public abbrev bitblast_to_arisca_evalLit := CircuitLib.AigBridge.bitblast_to_arisca_evalLit

/-- Miter soundness bridge: if `lsA` and `lsB` denote `w`-bit bitvectors `specA` and `specB`
that agree for every valuation `σ`, then `ariscaCircuitProp 2#32` holds on
`ariscaAigOfBitblast g (lsA ++ lsB)`. -/
public abbrev bitblast_to_arisca_miter_sound :=
  CircuitLib.AigBridge.bitblast_to_arisca_miter_sound

/-- Packing `Bitblast.Ref.Aig` gates (`lo32 = lhs`, `hi32 = rhs`) into C0's AoS `u64 *aig`
array satisfies `Arisca`'s `AigArraysRep` representation invariant directly. -/
public abbrev ariscaAigOfBitblast_arraysRep := CircuitLib.AigBridge.ariscaAigOfBitblast_arraysRep

end LeanQbe.T.Examples.Arisca.Proofs.BitblastBridge
