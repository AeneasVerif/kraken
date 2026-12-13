/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Base Predicates & Bitwise Spec Template for `Spec.OpsCore` (`Spec.Lib.OpsCoreTemplates`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec

abbrev BVHdrState.BlastFrame (h1 h2 : BVHdrState) : Prop :=
  Modifies [.aig_len, .lits_len, .oom] h1 h2

namespace OpsCore

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref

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

/-- Shared spec shape for `bv_blast_and`, `bv_blast_or`, `bv_blast_xor`. -/
@[expose] def bvBlastBitwiseSpec (opFn : Bool → Bool → Bool) (unitGates : Nat) :
    Spec [i64, i32, i32, i32] [i32] :=
  fun (h, a_off, b_off, w, ⟨⟩) m Q _X =>
    ∃ hdr g aigWords htSlots litsPool R,
      AigInv hdr g aigWords htSlots ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      (hdr.oom = 0#32 → sliceBoundsOk hdr a_off w = true → sliceBoundsOk hdr b_off w = true →
        SliceAigWf hdr.aig_len.toNat litsPool a_off.toNat w.toNat ∧
        SliceAigWf hdr.aig_len.toNat litsPool b_off.toNat w.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Ref.Aig) (aigWords' : List (BitVec 64))
        (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
        hdr.BlastFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + unitGates * w.toNat →
        AigInv hdr' g' aigWords' htSlots' →
        litsPool'.length = litsPool.length →
        (∀ i < hdr.lits_len.toNat, litsPool'.getD i 0#32 = litsPool.getD i 0#32) →
        hdr.lits_len.toNat ≤ hdr'.lits_len.toNat →
        hdr'.lits_len.toNat ≤ hdr.lits_len.toNat + w.toNat →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → sliceBoundsOk hdr a_off w = true → sliceBoundsOk hdr b_off w = true →
          w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat →
          g.A + 1 + g.nodes.size + unitGates * w.toNat ≤ hdr.aig_cap.toNat →
          g.nodes.size + unitGates * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off w = true ∧ sliceBoundsOk hdr b_off w = true ∧
          w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat ∧
          ret = hdr.lits_len ∧ hdr'.lits_len = hdr.lits_len + w ∧
          SliceAigWf hdr'.aig_len.toNat litsPool' ret.toNat w.toNat ∧
          ∀ j < w.toNat, ∀ ρ : Nat → Bool,
            g'.evalLit ρ (UInt32.ofBitVec (litsPool'.getD (ret.toNat + j) 0#32)) =
              opFn (g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (a_off.toNat + j) 0#32)))
                (g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (b_off.toNat + j) 0#32)))) →
        (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆ array (t := i32) hdr'.lits_ptr litsPool' ⋆
          R) m' →
        Q (ret, ⟨⟩) m'

theorem bvBlastBitwiseSpec_xfree {opFn : Bool → Bool → Bool} {u : Nat} :
    (bvBlastBitwiseSpec opFn u).XFree := fun _ _ _ _ _ h => h

end OpsCore
end LeanQbe.T.Examples.Bitblast.Spec
end
