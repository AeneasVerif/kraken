/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Core
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.AigTemplates
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsCoreTemplates
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Invariant, Separation & Bitwise Call Helpers for `OpsCore` (`Proofs.Lib.OpsCoreHelpers`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open Std.Tactic.BVDecide

/-! ## Invariant Preservation Lemmas -/

private theorem aigInv_zero_lt_aigLen {hdr : BVHdrState} {g : Ref.Aig}
    {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    (hinv : AigInv hdr g aigWords htSlots) :
    0 < hdr.aig_len.toNat := by
  have := hinv.aig_len_eq
  omega

public theorem aigInv_false_lit_bound {hdr : BVHdrState} {g : Ref.Aig}
    {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    (hinv : AigInv hdr g aigWords htSlots) :
    (0#32 >>> 1).toNat < hdr.aig_len.toNat := by
  have hlt := aigInv_zero_lt_aigLen hinv
  simpa using hlt

public theorem aigInv_true_lit_bound {hdr : BVHdrState} {g : Ref.Aig}
    {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    (hinv : AigInv hdr g aigWords htSlots) :
    (1#32 >>> 1).toNat < hdr.aig_len.toNat := by
  have hlt := aigInv_zero_lt_aigLen hinv
  simpa using hlt

public theorem aigInv_aigLen_mono {hdr1 hdr2 : BVHdrState} {g1 g2 : Ref.Aig}
    {a1 a2 : List (BitVec 64)} {ht1 ht2 : List (BitVec 32)}
    (hinv1 : AigInv hdr1 g1 a1 ht1) (hinv2 : AigInv hdr2 g2 a2 ht2) (hle : g1 ≤ g2) :
    hdr1.aig_len.toNat ≤ hdr2.aig_len.toNat := by
  have hA : g1.A = g2.A := hle.1
  have hsz : g1.nodes.size ≤ g2.nodes.size := hle.2.1
  have := hinv1.aig_len_eq
  have := hinv2.aig_len_eq
  omega

public theorem sliceBoundsOk_sum {hdr : BVHdrState} {off w : BitVec 32}
    (hok : sliceBoundsOk hdr off w = true) :
    hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
    (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧
    off.toNat + w.toNat ≤ hdr.lits_len.toNat := by
  simp only [sliceBoundsOk, decide_eq_true_eq] at hok
  rcases hok with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, by omega⟩

public theorem sliceBoundsOk_of_parts {hdr : BVHdrState} {off w : BitVec 32}
    (hcap : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat)
    (hptr : 0 < w.toNat → hdr.lits_ptr ≠ 0#64)
    (hsum : off.toNat + w.toNat ≤ hdr.lits_len.toNat) :
    sliceBoundsOk hdr off w = true := by
  simp only [sliceBoundsOk, decide_eq_true_eq]
  exact ⟨hcap, hptr, by omega, by omega⟩

public theorem evalLit_zero (g : Ref.Aig) (ρ : Nat → Bool) :
    g.evalLit ρ (UInt32.ofBitVec 0#32) = false :=
  Ref.Aig.evalLit_zero g ρ

public theorem evalLit_one (g : Ref.Aig) (ρ : Nat → Bool) :
    g.evalLit ρ (UInt32.ofBitVec 1#32) = true :=
  Ref.Aig.evalLit_one g ρ

public theorem sliceAigWf_evalLit_extend {g g' : Ref.Aig} {hdr : BVHdrState}
    {aigWords : List (BitVec 64)} {htSlots litsPool : List (BitVec 32)}
    {off w : Nat} (hinv : AigInv hdr g aigWords htSlots) (hle : g ≤ g')
    (hwf : SliceAigWf hdr.aig_len.toNat litsPool off w)
    (ρ : Nat → Bool) {j : Nat} (hj : j < w) :
    g'.evalLit ρ (UInt32.ofBitVec (litsPool.getD (off + j) 0#32)) =
      g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (off + j) 0#32)) := by
  have hlt := hwf j hj
  rw [hinv.aig_len_eq] at hlt
  have hv : (UInt32.ofBitVec (litsPool.getD (off + j) 0#32)).toNat <
      2 * (g.A + 1 + g.nodes.size) := by
    have hs : (litsPool.getD (off + j) 0#32 >>> 1).toNat =
        (UInt32.ofBitVec (litsPool.getD (off + j) 0#32)).toNat / 2 := by
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  exact Ref.Aig.evalLit_extend hle hv

public theorem evalLit_extend_of_lt {g g' : Ref.Aig} {hdr : BVHdrState}
    {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)} {l : BitVec 32}
    (hinv : AigInv hdr g aigWords htSlots) (hle : g ≤ g')
    (hlt : (l >>> 1).toNat < hdr.aig_len.toNat) (ρ : Nat → Bool) :
    g'.evalLit ρ (UInt32.ofBitVec l) = g.evalLit ρ (UInt32.ofBitVec l) := by
  rw [hinv.aig_len_eq] at hlt
  have hv : (UInt32.ofBitVec l).toNat < 2 * (g.A + 1 + g.nodes.size) := by
    have hs : (l >>> 1).toNat = (UInt32.ofBitVec l).toNat / 2 := by
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  exact Ref.Aig.evalLit_extend hle hv

/-! ## Pure `BitVec` & `BVExpr` / `BVPred` Correspondence Lemmas -/

private theorem sliceDenotes_extract_bits {g : Ref.Aig} {ρ : Nat → Bool}
    {xs ys : List (BitVec 32)} {aOff aw start len out : Nat} {v : BitVec aw}
    (hle_x : aOff + aw ≤ xs.length) (hle_y : out + len ≤ ys.length)
    (hden : SliceDenotes g ρ (litsSlice xs aOff aw) v)
    (hbits : ∀ j < len, ys.getD (out + j) 0#32 =
      if start + j < aw then xs.getD (aOff + (start + j)) 0#32 else 0#32) :
    SliceDenotes g ρ (litsSlice ys out len) (BitVec.extractLsb' start len v) := by
  rw [sliceDenotes_iff hle_y]
  rw [sliceDenotes_iff hle_x] at hden
  intro j hj
  rw [hbits j hj, BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and]
  split
  · next hlt => exact hden (start + j) hlt
  · next hge =>
    have hge' : aw ≤ start + j := by omega
    rw [BitVec.getLsbD_of_ge v (start + j) hge']
    exact evalLit_zero g ρ

public theorem sliceDenotes_extract_eval {g : Ref.Aig} {assign : BVExpr.Assignment} {ρ : Nat → Bool}
    {aw : Nat} {e : BVExpr aw} {xs ys : List (BitVec 32)} {aOff start len out : Nat}
    (hle_x : aOff + aw ≤ xs.length) (hle_y : out + len ≤ ys.length)
    (hden : SliceDenotes g ρ (litsSlice xs aOff aw) (e.eval assign))
    (hbits : ∀ j < len, ys.getD (out + j) 0#32 =
      if start + j < aw then xs.getD (aOff + (start + j)) 0#32 else 0#32) :
    SliceDenotes g ρ (litsSlice ys out len) ((BVExpr.extract start len e).eval assign) := by
  simpa [BVExpr.eval_extract] using sliceDenotes_extract_bits hle_x hle_y hden hbits

public theorem sliceDenotes_append_bits {g : Ref.Aig} {ρ : Nat → Bool}
    {xs ys : List (BitVec 32)} {lOff lw rOff rw out : Nat}
    {vL : BitVec lw} {vR : BitVec rw}
    (hle_l : lOff + lw ≤ xs.length) (hle_r : rOff + rw ≤ xs.length)
    (hle_y : out + (lw + rw) ≤ ys.length)
    (hdenL : SliceDenotes g ρ (litsSlice xs lOff lw) vL)
    (hdenR : SliceDenotes g ρ (litsSlice xs rOff rw) vR)
    (hbitsR : ∀ j < rw, ys.getD (out + j) 0#32 = xs.getD (rOff + j) 0#32)
    (hbitsL : ∀ j < lw, ys.getD (out + rw + j) 0#32 = xs.getD (lOff + j) 0#32) :
    SliceDenotes g ρ (litsSlice ys out (lw + rw)) (vL ++ vR) := by
  rw [sliceDenotes_iff hle_y]
  rw [sliceDenotes_iff hle_l] at hdenL
  rw [sliceDenotes_iff hle_r] at hdenR
  intro j hj
  rw [BitVec.getLsbD_append]
  split
  · next hlt => rw [hbitsR j hlt]; exact hdenR j hlt
  · next hge =>
    have hsub : j - rw < lw := by omega
    have hadd : out + rw + (j - rw) = out + j := by omega
    have hL := hbitsL (j - rw) hsub
    rw [hadd] at hL
    rw [hL]
    exact hdenL (j - rw) hsub

public theorem sliceDenotes_not_bits {g : Ref.Aig} {ρ : Nat → Bool}
    {xs ys : List (BitVec 32)} {aOff w out : Nat} {v : BitVec w}
    (hle_x : aOff + w ≤ xs.length) (hle_y : out + w ≤ ys.length)
    (hden : SliceDenotes g ρ (litsSlice xs aOff w) v)
    (hbits : ∀ j < w, ys.getD (out + j) 0#32 = xs.getD (aOff + j) 0#32 ^^^ 1#32) :
    SliceDenotes g ρ (litsSlice ys out w) (~~~v) := by
  rw [sliceDenotes_iff hle_y]
  rw [sliceDenotes_iff hle_x] at hden
  intro j hj
  rw [hbits j hj, evalLit_xor1, hden j hj, BitVec.getLsbD_not, decide_eq_true hj, Bool.true_and]

public theorem sliceDenotes_binop_bits {g g' : Ref.Aig} {ρ : Nat → Bool}
    {xs ys : List (BitVec 32)} {aOff bOff w out : Nat}
    {vA vB vRes : BitVec w} {opFn : Bool → Bool → Bool}
    (hle_a : aOff + w ≤ xs.length) (hle_b : bOff + w ≤ xs.length)
    (hle_y : out + w ≤ ys.length)
    (hdenA : SliceDenotes g ρ (litsSlice xs aOff w) vA)
    (hdenB : SliceDenotes g ρ (litsSlice xs bOff w) vB)
    (hres : ∀ j < w, vRes.getLsbD j = opFn (vA.getLsbD j) (vB.getLsbD j))
    (hbits : ∀ j < w, g'.evalLit ρ (UInt32.ofBitVec (ys.getD (out + j) 0#32)) =
      opFn (g.evalLit ρ (UInt32.ofBitVec (xs.getD (aOff + j) 0#32)))
        (g.evalLit ρ (UInt32.ofBitVec (xs.getD (bOff + j) 0#32)))) :
    SliceDenotes g' ρ (litsSlice ys out w) vRes := by
  rw [sliceDenotes_iff hle_y]
  rw [sliceDenotes_iff hle_a] at hdenA
  rw [sliceDenotes_iff hle_b] at hdenB
  intro j hj
  rw [hbits j hj, hdenA j hj, hdenB j hj, ← hres j hj]

public theorem sliceDenotes_getLsbD {g : Ref.Aig} {ρ : Nat → Bool}
    {xs : List (BitVec 32)} {aOff aw idx : Nat} {v : BitVec aw}
    (hle : aOff + aw ≤ xs.length) (hden : SliceDenotes g ρ (litsSlice xs aOff aw) v) :
    g.evalLit ρ (UInt32.ofBitVec (if idx < aw then xs.getD (aOff + idx) 0#32 else 0#32)) =
      v.getLsbD idx := by
  rw [sliceDenotes_iff hle] at hden
  split
  · next hlt => exact hden idx hlt
  · next hge =>
    have hge' : aw ≤ idx := by omega
    rw [BitVec.getLsbD_of_ge v idx hge']
    exact evalLit_zero g ρ

public theorem bool_atLeastTwo_eq_adder (a b c : Bool) :
    ((a ^^ b) && c || (a && b)) = a.atLeastTwo b c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bitvec_eq_iff_getLsbD {w : Nat} (x y : BitVec w) :
    decide (∀ j < w, x.getLsbD j = y.getLsbD j) = (x == y) := by
  by_cases h : x = y
  · subst h; simp
  · have hne : ¬ (∀ j < w, x.getLsbD j = y.getLsbD j) := fun hall =>
      h (BitVec.eq_of_getLsbD_eq hall)
    simp [h, hne]

public theorem evalLit_eq_of_slices {g g' : Ref.Aig} {ρ : Nat → Bool}
    {xs : List (BitVec 32)} {aOff bOff w : Nat} {vA vB : BitVec w} {ret : BitVec 32}
    (hle_a : aOff + w ≤ xs.length) (hle_b : bOff + w ≤ xs.length)
    (hdenA : SliceDenotes g ρ (litsSlice xs aOff w) vA)
    (hdenB : SliceDenotes g ρ (litsSlice xs bOff w) vB)
    (heq : g'.evalLit ρ (UInt32.ofBitVec ret) =
      decide (∀ j < w,
        g.evalLit ρ (UInt32.ofBitVec (xs.getD (aOff + j) 0#32)) =
          g.evalLit ρ (UInt32.ofBitVec (xs.getD (bOff + j) 0#32)))) :
    g'.evalLit ρ (UInt32.ofBitVec ret) = (vA == vB) := by
  rw [sliceDenotes_iff hle_a] at hdenA
  rw [sliceDenotes_iff hle_b] at hdenB
  rw [heq, ← bitvec_eq_iff_getLsbD vA vB]
  by_cases h : ∀ j < w, vA.getLsbD j = vB.getLsbD j
  · have h' : ∀ j < w,
        g.evalLit ρ (UInt32.ofBitVec (xs.getD (aOff + j) 0#32)) =
          g.evalLit ρ (UInt32.ofBitVec (xs.getD (bOff + j) 0#32)) := fun j hj => by
      rw [hdenA j hj, hdenB j hj]; exact h j hj
    simp only [decide_eq_true h, decide_eq_true h']
  · have h' : ¬ ∀ j < w,
        g.evalLit ρ (UInt32.ofBitVec (xs.getD (aOff + j) 0#32)) =
          g.evalLit ρ (UInt32.ofBitVec (xs.getD (bOff + j) 0#32)) := fun hall =>
      h fun j hj => by rw [← hdenA j hj, ← hdenB j hj]; exact hall j hj
    simp only [decide_eq_false h, decide_eq_false h']

/-! ## Separation Framing & Index Helpers -/

public theorem ops_list_getElem_eq_getD {α : Type} (xs : List α) (d : α) {i j : Nat}
    (hi : i < xs.length) (heq : i = j) : xs[i]'hi = xs.getD j d := by
  subst heq
  exact list_getD_eq_getElem xs d hi

end LeanQbe.T.Examples.Bitblast.Proofs.Lib
