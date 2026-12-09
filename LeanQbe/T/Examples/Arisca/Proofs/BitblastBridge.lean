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
@[expose] public def ariscaAigOfBitblast (g : Bitblast.Ref.Aig) (outs : List UInt32) :
    Arisca.Aig :=
  { M := g.A + g.nodes.size
    I := g.A
    outs := outs.map UInt32.toNat
    ands := g.nodes.toList.map (fun p => (p.1.toNat, p.2.toNat)) }

/-- Node evaluation equivalence between `ariscaAigOfBitblast g outs` and `g` for all `n`. -/
public theorem bitblast_to_arisca_evalNode (g : Bitblast.Ref.Aig) (outs : List UInt32)
    (hwf : g.Wf) (ρ : Nat → Bool) (n : Nat) :
    (ariscaAigOfBitblast g outs).nodeVal (fun k => ρ (k + 1)) n = g.evalNode ρ n :=
  CircuitLib.AigBridge.bitblast_to_arisca_evalNode g outs hwf ρ n

/-- Literal evaluation equivalence between `ariscaAigOfBitblast g outs` and `g`. -/
public theorem bitblast_to_arisca_evalLit (g : Bitblast.Ref.Aig) (outs : List UInt32)
    (hwf : g.Wf) (ρ : Nat → Bool) (l : UInt32) :
    (ariscaAigOfBitblast g outs).litVal (fun k => ρ (k + 1)) l.toNat = g.evalLit ρ l :=
  CircuitLib.AigBridge.bitblast_to_arisca_evalLit g outs hwf ρ l

/-- Miter soundness bridge: if `lsA` and `lsB` denote `w`-bit bitvectors `specA` and `specB`
that agree for every valuation `σ`, then `ariscaCircuitProp 2#32` holds on
`ariscaAigOfBitblast g (lsA ++ lsB)`. -/
public theorem bitblast_to_arisca_miter_sound (g : Bitblast.Ref.Aig) (hwf : g.Wf)
    (w : Nat) (hw1 : 1 ≤ w) (hw128 : w ≤ 128)
    (lsA lsB : List UInt32)
    (specA specB : (Nat → Bool) → BitVec w)
    (hA : ∀ σ, Bitblast.Ref.SliceDenotes g σ lsA (specA σ))
    (hB : ∀ σ, Bitblast.Ref.SliceDenotes g σ lsB (specB σ))
    (heq : ∀ σ, specA σ = specB σ) :
    Spec.ariscaCircuitProp 2#32 (ariscaAigOfBitblast g (lsA ++ lsB)) :=
  CircuitLib.AigBridge.bitblast_to_arisca_miter_sound g hwf w hw1 hw128 lsA lsB specA specB hA hB
    heq

/-- Packing `Bitblast.Ref.Aig` gates (`lo32 = lhs`, `hi32 = rhs`) into C0's AoS `u64 *aig`
array satisfies `Arisca`'s `AigArraysRep` representation invariant directly. -/
public theorem ariscaAigOfBitblast_arraysRep (g : Bitblast.Ref.Aig) (outs : List UInt32)
    (aig : List (BitVec 64)) (olit : List (BitVec 32))
    (hlenAig : aig.length = g.A + 1 + g.nodes.size)
    (hlenOlit : olit.length = outs.length)
    (hgates : ∀ j (hj : j < g.nodes.size),
      aig.getD (g.A + 1 + j) 0#64 =
        BitVec.ofNat 64 (g.nodes[j]'hj).1.toNat |||
          (BitVec.ofNat 64 (g.nodes[j]'hj).2.toNat <<< 32))
    (holits : ∀ j (hj : j < outs.length),
      (olit.getD j 0#32).toNat = (outs[j]'hj).toNat) :
    Arisca.Spec.AigArraysRep (ariscaAigOfBitblast g outs) aig olit :=
  CircuitLib.AigBridge.ariscaAigOfBitblast_arraysRep g outs aig olit hlenAig hlenOlit hgates holits

end LeanQbe.T.Examples.Arisca.Proofs.BitblastBridge
