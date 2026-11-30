/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Base Predicates & Frame Alias for `Spec.OpsCore.*` (`Spec.OpsCore.Base`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec

abbrev BVHdrState.BlastFrame (h1 h2 : BVHdrState) : Prop :=
  Modifies [.aig_len, .lits_len, .oom] h1 h2

namespace OpsCore

/-- Pure validity predicate matching `bv_slice_ok(h, off, w)`. -/
@[expose] def sliceBoundsOk (hdr : BVHdrState) (off w : BitVec 32) : Bool :=
  decide (hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
    (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧
    off.toNat ≤ hdr.lits_len.toNat ∧
    w.toNat ≤ hdr.lits_len.toNat - off.toNat)

/-- Pure validity predicate matching `bv_blast_extract(h, a_off, aw, start, len)` guards. -/
@[expose] def extractValidOk (hdr : BVHdrState) (a_off aw len : BitVec 32) : Bool :=
  sliceBoundsOk hdr a_off aw && decide (0 < len.toNat → hdr.lits_ptr ≠ 0#64)

/-- Every AIG literal in `litsPool[off .. off + w)` references a node below `aigLen`. -/
@[expose] def SliceAigWf (aigLen : Nat) (litsPool : List (BitVec 32)) (off w : Nat) : Prop :=
  ∀ j < w, (litsPool.getD (off + j) 0#32 >>> 1).toNat < aigLen

/-- Opcode semantics for `bv_blast_bin_bitwise`. -/
@[expose] def bitwiseOpFn (op : BitVec 32) : Bool → Bool → Bool :=
  if op = 3#32 then (· && ·) else if op = 4#32 then (· || ·) else (· ^^ ·)

/-- Per-bit AIG gate upper bound for `bv_blast_bin_bitwise`. -/
@[expose] def bitwiseUnitGates (op : BitVec 32) : Nat :=
  if op = 5#32 then 3 else 1

/-- Valid opcode check for `bv_blast_bin_bitwise` (`AND`, `OR`, `XOR`). -/
@[expose] def bitwiseOpValid (op : BitVec 32) : Bool :=
  decide (op = 3#32 ∨ op = 4#32 ∨ op = 5#32)

end OpsCore

end LeanQbe.T.Examples.Bitblast.Spec

end
