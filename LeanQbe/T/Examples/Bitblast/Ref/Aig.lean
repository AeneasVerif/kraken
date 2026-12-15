module

/-!
# Pure Prefix-Stable Left-Fold AIG Specification (`Bitblast.Ref.Aig`)

Defines the pure functional specification of the C0 append-only AIG (`0` theorems/tactics):
- `Aig` (`A : Nat`, `nodes : Array (UInt32 × UInt32)`), where node `0` is `false`, nodes `1..A` are
  atoms, and node `A + 1 + i` (`i < nodes.size`) is the AND gate `(nodes[i].1, nodes[i].2)`.
- `Aig.Wf`, `Aig.Extends` (`≤`), `Aig.evalNode`, `Aig.evalLit`, `Aig.pushNode`
- `SliceDenotes` for `BitVec w` slices of AIG literals.

Soundness and prefix-monotonicity theorems live in
`LeanQbe.T.Examples.Bitblast.Proofs.Lib.AigRefLemmas`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Ref

/-- Append-only AIG with `A` atom nodes (`1..A`) and `nodes.size` AND gates (`A+1 .. A+nodes.size`).
Node `0` is constant `false`; literal `l` encodes `(node = l >>> 1, neg = (l &&& 1) != 0)`. -/
structure Aig where
  A : Nat
  nodes : Array (UInt32 × UInt32)

namespace Aig

/-- Well-formedness: every gate's operands refer strictly to earlier nodes `< A + 1 + i`. -/
@[expose] def Wf (g : Aig) : Prop :=
  ∀ i (_h : i < g.nodes.size),
    (g.nodes[i].1 >>> 1).toNat < g.A + 1 + i ∧ (g.nodes[i].2 >>> 1).toNat < g.A + 1 + i

/-- Prefix extension relation between two AIGs (`g ≤ g'`). -/
@[expose] def Extends (g g' : Aig) : Prop :=
  g.A = g'.A ∧ g.nodes.size ≤ g'.nodes.size ∧
    ∀ i (h : i < g.nodes.size), g'.nodes[i]? = some (g.nodes[i]'h)

instance : LE Aig := ⟨Extends⟩

/-- Evaluate an AIG literal against an array of already-computed node values. -/
@[expose] def evalLitIn (vals : Array Bool) (l : UInt32) : Bool :=
  (vals.getD (l >>> 1).toNat false) ^^ ((l &&& 1) != 0)

/-- Initial node valuation array of length `A + 1` (`0 ↦ false`, `1..A ↦ ρ n`). -/
@[expose] def initVals (A : Nat) (ρ : Nat → Bool) : Array Bool :=
  Array.ofFn (n := A + 1) fun i => if i.val == 0 then false else ρ i.val

/-- Single fold step evaluating one AND gate and appending its Boolean value. -/
@[expose] def stepVal (vals : Array Bool) (gate : UInt32 × UInt32) : Array Bool :=
  vals.push (evalLitIn vals gate.1 && evalLitIn vals gate.2)

/-- Left-fold evaluation of all nodes `0 .. A + nodes.size`. -/
@[expose] def evalNodes (g : Aig) (ρ : Nat → Bool) : Array Bool :=
  g.nodes.foldl stepVal (initVals g.A ρ)

/-- Evaluate AIG node `n` under atom assignment `ρ : Nat → Bool`. -/
@[expose] def evalNode (g : Aig) (ρ : Nat → Bool) (n : Nat) : Bool :=
  (evalNodes g ρ).getD n false

/-- Evaluate AIG literal `l = 2*node + neg` under atom assignment `ρ`. -/
@[expose] def evalLit (g : Aig) (ρ : Nat → Bool) (l : UInt32) : Bool :=
  g.evalNode ρ (l >>> 1).toNat ^^ ((l &&& 1) != 0)

/-- Push a single AND gate `(lhs, rhs)` onto `g`, returning `(g', outLit)`. -/
@[expose] def pushNode (g : Aig) (lhs rhs : UInt32) : Aig × UInt32 :=
  let idx := g.A + 1 + g.nodes.size
  ({ g with nodes := g.nodes.push (lhs, rhs) }, UInt32.ofNat (2 * idx))

end Aig

/-- Slice correctness predicate: AIG literal list `ls` bitblasts `v : BitVec w` under `ρ`. -/
@[expose] def SliceDenotes (g : Aig) (ρ : Nat → Bool) (ls : List UInt32) {w : Nat}
    (v : BitVec w) : Prop :=
  ls.length = w ∧ ∀ i (_h : i < w), g.evalLit ρ (ls.getD i 0) = v.getLsbD i

end LeanQbe.T.Examples.Bitblast.Ref
