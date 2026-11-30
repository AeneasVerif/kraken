/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Predicates & Frame Alias for `Spec.OpsDivCpop.*` (`Spec.OpsDivCpop.Base`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref

/-- Header frame preserved by bitblast ops that may allocate literals, gates, or set `oom`. -/
abbrev BVHdrState.DcBlastFrame (h1 h2 : BVHdrState) : Prop :=
  Modifies [.aig_len, .lits_len, .oom] h1 h2

namespace OpsDivCpop

/-- All literals in `litsPool[off ..< off + w]` lie within `hdr.lits_len` and `hdr.aig_len`. -/
@[expose] def SliceLitsWf (hdr : BVHdrState) (litsPool : List (BitVec 32)) (off w : Nat) : Prop :=
  off + w ≤ hdr.lits_len.toNat ∧
    ∀ j, j < w → ((litsPool.getD (off + j) 0#32) >>> 1).toNat < hdr.aig_len.toNat

/-- Two half-open intervals `[off1, off1 + w1)` and `[off2, off2 + w2)` are disjoint. -/
@[expose] def DisjointSlice (off1 w1 off2 w2 : Nat) : Prop :=
  off1 + w1 ≤ off2 ∨ off2 + w2 ≤ off1

/-- Bitvector value denoted by `litsPool[off ..< off + w]` in `g` under valuation `ρ`. -/
@[expose] def sliceVal (g : Aig) (ρ : Nat → Bool) (litsPool : List (BitVec 32)) (off w : Nat) :
    BitVec w :=
  BitVec.cast (by simp) (BitVec.ofBoolListLE
    ((List.range w).map fun j => g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (off + j) 0#32))))

/-- Sum modulo `2^w` of `len` contiguous `w`-bit slices starting at `off`. -/
@[expose] def sliceSum (g : Aig) (ρ : Nat → Bool) (litsPool : List (BitVec 32)) (off len w : Nat) :
    BitVec w :=
  (List.range len).foldl (fun acc i => acc + sliceVal g ρ litsPool (off + i * w) w) 0#w

end OpsDivCpop

end LeanQbe.T.Examples.Bitblast.Spec

end
