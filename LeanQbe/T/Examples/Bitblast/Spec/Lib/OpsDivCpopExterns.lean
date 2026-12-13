/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Predicates & Localized Extern Specs for `OpsDivCpop` (`Spec.Lib.OpsDivCpopExterns`)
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

/-- Canonical spec for `bv_slice_ok` from `OpsCore`. -/
@[expose] def bvSliceOkSpec : Spec [i64, i32, i32] [Ty.bool] :=
  fun ⟨h, off, w, ⟨⟩⟩ m Q _X =>
    ∃ hdr R, (bvHdrMem h hdr ⋆ R) m ∧
      let ok : Bool :=
        decide (hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
          (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧
          off.toNat ≤ hdr.lits_len.toNat ∧
          w.toNat ≤ hdr.lits_len.toNat - off.toNat)
      Q (ok, ⟨⟩) m

theorem bvSliceOkSpec_xfree : bvSliceOkSpec.XFree := fun _ _ _ _ _ h => h

/-- Canonical spec for `bv_blast_eq` from `OpsCore`. -/
@[expose] def bvBlastEqSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, a_off, b_off, w, ⟨⟩⟩ m Q _X =>
    ∃ hdr g aigWords htSlots litsPool R,
      AigInv hdr g aigWords htSlots ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
      (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
        a_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        b_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        SliceLitsWf hdr litsPool a_off.toNat w.toNat ∧
          SliceLitsWf hdr litsPool b_off.toNat w.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ ret hdr' g' aigWords' htSlots' m',
        hdr.AigFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + 4 * w.toNat →
        AigInv hdr' g' aigWords' htSlots' →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
          (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
          a_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          b_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          g.A + 1 + g.nodes.size + 4 * w.toNat ≤ hdr.aig_cap.toNat →
          g.nodes.size + 4 * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
        (hdr'.oom ≠ 0#32 → ret = 0#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
          (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧
          a_off.toNat + w.toNat ≤ hdr.lits_len.toNat ∧
          b_off.toNat + w.toNat ≤ hdr.lits_len.toNat ∧
          (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
          ∀ ρ, g'.evalLit ρ (UInt32.ofBitVec ret) =
            decide (sliceVal g ρ litsPool a_off.toNat w.toNat =
              sliceVal g ρ litsPool b_off.toNat w.toNat)) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆
          array (t := i32) hdr'.lits_ptr litsPool ⋆ R) m' →
        Q (ret, ⟨⟩) m'

theorem bvBlastEqSpec_xfree : bvBlastEqSpec.XFree := fun _ _ _ _ _ h => h

end OpsDivCpop
end LeanQbe.T.Examples.Bitblast.Spec
end
