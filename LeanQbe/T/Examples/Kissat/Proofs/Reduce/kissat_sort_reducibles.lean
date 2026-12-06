/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_sort_reducibles
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reducible_sift
public import LeanQbe.T.Examples.Kissat.Src.Reduce
import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_sort_reducibles` (`Proofs.Reduce.kissat_sort_reducibles`)

FrameCalc WP proof covering all `3` sorting branches (insertion sort `n < 32`, 8-pass LSD radix
sort via 5-slice `scratch_buf` split, and heapsort fallback via `kissat_reducible_sift`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reduce

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Src.Reduce

/-! ## Local Invariants & Pure Loop-Step Lemmas -/

private abbrev RadixHeap (hp : BitVec 64) (h : FullHdr) (ar rr : List (BitVec 32))
    (ranks : List (BitVec 64)) (src dst : BitVec 64) (srcArr dstArr : List (BitVec 32))
    (cntP : BitVec 64) (cnt : List (BitVec 64)) (RT : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.red_refs rr ⋆
    array64 h.scratch_buf ranks ⋆ array (t := i32) src srcArr ⋆ array (t := i32) dst dstArr ⋆
    array64 cntP cnt ⋆ RT

private abbrev IdxLt (xs : List (BitVec 32)) (n : Nat) : Prop :=
  ∀ k < n, (xs[k]?.getD 0#32).toNat < n

private abbrev InsOutInv (hp : BitVec 64) (h : FullHdr) (ar rr sb : List (BitVec 32))
    (R : Mem 64 → Prop) (n : Nat) : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (i, rr1) m1 =>
    i.toNat ≤ n ∧ rr1.length = rr.length ∧ RedRefsSubset rr rr1 n ∧
    (SortRedsMem hp h ar rr1 sb ⋆ R) m1

private abbrev InsInInv (hp : BitVec 64) (h : FullHdr) (ar rr sb : List (BitVec 32))
    (R : Mem 64 → Prop) (n ub : Nat) : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (j, rr2) m2 =>
    j.toNat ≤ ub ∧ rr2.length = rr.length ∧
    (∀ k < n, k ≠ j.toNat → ∃ j0 < n, rr2[k]? = rr[j0]?) ∧
    (SortRedsMem hp h ar rr2 sb ⋆ R) m2

private abbrev RadixInitInv (hp : BitVec 64) (h : FullHdr) (ar rr idx1_0 : List (BitVec 32))
    (cnt0 : List (BitVec 64)) (idx0P idx1P cntP : BitVec 64) (RT : Mem 64 → Prop) (n : Nat) :
    (BitVec 64 × List (BitVec 64) × List (BitVec 32)) → Mem 64 → Prop :=
  fun (i, rks, i0) m0 =>
    i.toNat ≤ n ∧ rks.length = n ∧ i0.length = n ∧
    (∀ k < i.toNat, (i0[k]?.getD 0#32).toNat < n) ∧
    RadixHeap hp h ar rr rks idx0P idx1P i0 idx1_0 cntP cnt0 RT m0

private abbrev RadixShiftInv (hp : BitVec 64) (h : FullHdr) (ar rr : List (BitVec 32))
    (rks : List (BitVec 64)) (idx0P idx1P cntP : BitVec 64) (RT : Mem 64 → Prop) (n : Nat) :
    (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
      List (BitVec 32) × List (BitVec 32) × List (BitVec 64)) → Mem 64 → Prop :=
  fun (_, src, dst, shift, srcA, dstA, cnt) m1 =>
    shift.toNat ≤ 64 ∧ shift.toNat % 8 = 0 ∧
    ((src = idx0P ∧ dst = idx1P) ∨ (src = idx1P ∧ dst = idx0P)) ∧
    srcA.length = n ∧ dstA.length = n ∧ cnt.length = 256 ∧ IdxLt srcA n ∧
    RadixHeap hp h ar rr rks src dst srcA dstA cntP cnt RT m1

private abbrev RadixPassInv (hp : BitVec 64) (h : FullHdr) (ar rr : List (BitVec 32))
    (rks : List (BitVec 64)) (idx0P idx1P cntP : BitVec 64) (RT : Mem 64 → Prop) (n : Nat) :
    (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
      List (BitVec 32) × List (BitVec 32) × List (BitVec 64)) → Mem 64 → Prop :=
  fun (_, src', dst', _, srcA', dstA', cnt') mP =>
    ((src' = idx0P ∧ dst' = idx1P) ∨ (src' = idx1P ∧ dst' = idx0P)) ∧
    srcA'.length = n ∧ dstA'.length = n ∧ cnt'.length = 256 ∧ IdxLt srcA' n ∧
    RadixHeap hp h ar rr rks src' dst' srcA' dstA' cntP cnt' RT mP

private abbrev RadixZeroInv (hp : BitVec 64) (h : FullHdr) (ar rr srcA dstA : List (BitVec 32))
    (rks : List (BitVec 64)) (src dst cntP : BitVec 64) (RT : Mem 64 → Prop) :
    (BitVec 64 × List (BitVec 64)) → Mem 64 → Prop :=
  fun (b, cntZ) m2 =>
    b.toNat ≤ 256 ∧ cntZ.length = 256 ∧ (∀ k < b.toNat, cntZ[k]? = some 0#64) ∧
    RadixHeap hp h ar rr rks src dst srcA dstA cntP cntZ RT m2

private abbrev RadixCntInv (hp : BitVec 64) (h : FullHdr) (ar rr srcA dstA : List (BitVec 32))
    (rks : List (BitVec 64)) (src dst cntP : BitVec 64) (RT : Mem 64 → Prop)
    (keyFn : Nat → Nat) (n : Nat) :
    (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 64)) → Mem 64 → Prop :=
  fun (ic, _, _, cntC) m3 =>
    ic.toNat ≤ n ∧ cntC.length = 256 ∧
    (∀ k < 256, (cntC[k]?.getD 0#64).toNat = countPrefix keyFn ic.toNat k) ∧
    RadixHeap hp h ar rr rks src dst srcA dstA cntP cntC RT m3

private abbrev RadixPrefInv (hp : BitVec 64) (h : FullHdr) (ar rr srcA dstA : List (BitVec 32))
    (rks : List (BitVec 64)) (src dst cntP : BitVec 64) (RT : Mem 64 → Prop)
    (keyFn : Nat → Nat) (n : Nat) :
    (BitVec 64 × BitVec 64 × List (BitVec 64)) → Mem 64 → Prop :=
  fun (bp, pos, cntP4) m4 =>
    bp.toNat ≤ 256 ∧ pos.toNat = sumBuckets keyFn n bp.toNat ∧ cntP4.length = 256 ∧
    (∀ k < bp.toNat, (cntP4[k]?.getD 0#64).toNat = sumBuckets keyFn n k) ∧
    (∀ k, bp.toNat ≤ k → k < 256 → (cntP4[k]?.getD 0#64).toNat = countPrefix keyFn n k) ∧
    RadixHeap hp h ar rr rks src dst srcA dstA cntP cntP4 RT m4

private abbrev RadixScatInv (hp : BitVec 64) (h : FullHdr) (ar rr srcA : List (BitVec 32))
    (rks : List (BitVec 64)) (src dst cntP : BitVec 64) (RT : Mem 64 → Prop)
    (keyFn : Nat → Nat) (n : Nat) :
    (BitVec 64 × List (BitVec 32) × List (BitVec 64)) → Mem 64 → Prop :=
  fun (is_, dstS, cntS) m5 =>
    is_.toNat ≤ n ∧ dstS.length = n ∧ cntS.length = 256 ∧
    (∀ b < 256,
      (cntS[b]?.getD 0#64).toNat = sumBuckets keyFn n b + countPrefix keyFn is_.toNat b) ∧
    (∀ b < 256, ∀ p, sumBuckets keyFn n b ≤ p →
      p < sumBuckets keyFn n b + countPrefix keyFn is_.toNat b →
      (dstS[p]?.getD 0#32).toNat < n) ∧
    RadixHeap hp h ar rr rks src dst srcA dstS cntP cntS RT m5

private abbrev RadixCp1Inv (hp : BitVec 64) (h : FullHdr) (ar rr srcA : List (BitVec 32))
    (rks cnt : List (BitVec 64)) (src dst cntP : BitVec 64) (RT : Mem 64 → Prop) (n : Nat) :
    (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (ic1, dst1) m2 =>
    ic1.toNat ≤ n ∧ dst1.length = n ∧
    (∀ k < ic1.toNat, ∃ j < n, dst1[k]? = rr[j]?) ∧
    RadixHeap hp h ar rr rks src dst srcA dst1 cntP cnt RT m2

private abbrev RadixCp2Inv (hp : BitVec 64) (h : FullHdr) (ar rr srcA dst1 : List (BitVec 32))
    (rks cnt : List (BitVec 64)) (src dst cntP : BitVec 64) (RT : Mem 64 → Prop) (n : Nat) :
    (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (ic2, rr1) m3 =>
    ic2.toNat ≤ n ∧ rr1.length = rr.length ∧
    (∀ k < ic2.toNat, ∃ j < n, rr1[k]? = rr[j]?) ∧
    RadixHeap hp h ar rr1 rks src dst srcA dst1 cntP cnt RT m3

private abbrev Heap2Inv (hp : BitVec 64) (h : FullHdr) (ar rr sb : List (BitVec 32))
    (R : Mem 64 → Prop) (n : Nat) : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (ed, rr2) m2 =>
    ed.toNat < n ∧ rr2.length = rr.length ∧ RedRefsSubset rr rr2 n ∧
    (SortRedsMem hp h ar rr2 sb ⋆ R) m2

private theorem idxLt_getElem {xs : List (BitVec 32)} {n k : Nat}
    (hlt : IdxLt xs n) (hk : k < n) (hk_len : k < xs.length) :
    (xs[k]'hk_len).toNat < n := by
  have h := hlt k hk
  rwa [List.getElem?_eq_getElem hk_len, Option.getD_some] at h

private theorem radix_pair_ne {base n : BitVec 64} (hn_pos : 0 < n.toNat)
    (hn_lt : n.toNat < 2 ^ 32) :
    base + (2#64 * n) * 4#64 + n * 4#64 ≠ base + (2#64 * n) * 4#64 := by
  intro heq
  have h0 : n * 4#64 = 0#64 := by bv_omega
  have h1 : (n * 4#64).toNat = 0 := congrArg BitVec.toNat h0
  bv_omega

private theorem radix_init_step_pure {i0 : List (BitVec 32)} {i n : BitVec 64}
    (hi_lt : i.toNat < n.toNat) (hn_lt : n.toNat < 2 ^ 32) (hi0_l : i0.length = n.toNat)
    (hprev : ∀ k < i.toNat, (i0[k]?.getD 0#32).toNat < n.toNat) :
    ∀ k < (i + 1#64).toNat, ((i0.set i.toNat (i.setWidth 32))[k]?.getD 0#32).toNat < n.toNat := by
  intro k hk
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by bv_omega
  rw [hi1] at hk
  by_cases hki : k = i.toNat
  · subst hki; rw [List.getElem?_set_self (by omega), Option.getD_some]; bv_omega
  · rw [List.getElem?_set_ne (Ne.symm hki)]; exact hprev k (by omega)

private theorem radix_zero_step_pure {cntZ : List (BitVec 64)} {b : BitVec 64}
    (hb_lt : b.toNat < 256) (hcz_l : cntZ.length = 256)
    (hprev : ∀ k < b.toNat, cntZ[k]? = some 0#64) :
    ∀ k < (b + 1#64).toNat, (cntZ.set b.toNat 0#64)[k]? = some 0#64 := by
  intro k hk
  have hb1 : (b + 1#64).toNat = b.toNat + 1 := by bv_omega
  rw [hb1] at hk
  by_cases hkb : k = b.toNat
  · subst hkb; exact List.getElem?_set_self (by omega)
  · rw [List.getElem?_set_ne (Ne.symm hkb)]; exact hprev k (by omega)

private theorem radix_cnt_step_pure {keyFn : Nat → Nat} {cntC : List (BitVec 64)}
    {ic n btv : BitVec 64} (hic_lt : ic.toNat < n.toNat) (hn_lt : n.toNat < 2 ^ 32)
    (hbt_lt : btv.toNat < 256) (hbt_c : btv.toNat < cntC.length)
    (hbt_key : btv.toNat = keyFn ic.toNat)
    (hprev : ∀ k < 256, (cntC[k]?.getD 0#64).toNat = countPrefix keyFn ic.toNat k) :
    ∀ k < 256,
      ((cntC.set btv.toNat (cntC[btv.toNat]'hbt_c + 1#64))[k]?.getD 0#64).toNat =
        countPrefix keyFn (ic + 1#64).toNat k := by
  intro k hk
  have hic1 : (ic + 1#64).toNat = ic.toNat + 1 := by bv_omega
  rw [hic1, countPrefix]
  by_cases hkb : k = btv.toNat
  · subst hkb
    rw [List.getElem?_set_self hbt_c, Option.getD_some, hbt_key.symm, ite_eq_left rfl]
    have h := hprev btv.toNat hbt_lt
    rw [List.getElem?_eq_getElem hbt_c, Option.getD_some] at h
    have := countPrefix_le keyFn ic.toNat btv.toNat
    bv_omega
  · rw [List.getElem?_set_ne (Ne.symm hkb)]
    have hne : keyFn ic.toNat ≠ k := by omega
    rw [ite_eq_right hne, Nat.add_zero]; exact hprev k hk

private theorem radix_pref_step_pure {keyFn : Nat → Nat} {cntP : List (BitVec 64)}
    {bp pos : BitVec 64} {n : Nat}
    (hn_lt : n < 2 ^ 32) (hkey_lt : ∀ k < n, keyFn k < 256)
    (hbp_lt : bp.toNat < 256) (hbp_c : bp.toNat < cntP.length)
    (hpos_eq : pos.toNat = sumBuckets keyFn n bp.toNat)
    (hpref : ∀ k < bp.toNat, (cntP[k]?.getD 0#64).toNat = sumBuckets keyFn n k)
    (hrem : ∀ k, bp.toNat ≤ k → k < 256 → (cntP[k]?.getD 0#64).toNat = countPrefix keyFn n k) :
    (pos + cntP[bp.toNat]'hbp_c).toNat = sumBuckets keyFn n (bp + 1#64).toNat ∧
    (∀ k < (bp + 1#64).toNat,
      ((cntP.set bp.toNat pos)[k]?.getD 0#64).toNat = sumBuckets keyFn n k) ∧
    (∀ k, (bp + 1#64).toNat ≤ k → k < 256 →
      ((cntP.set bp.toNat pos)[k]?.getD 0#64).toNat = countPrefix keyFn n k) := by
  have hbp1 : (bp + 1#64).toNat = bp.toNat + 1 := by bv_omega
  have hc_val : (cntP[bp.toNat]'hbp_c).toNat = countPrefix keyFn n bp.toNat := by
    have h := hrem bp.toNat (Nat.le_refl _) hbp_lt
    rwa [List.getElem?_eq_getElem hbp_c, Option.getD_some] at h
  have hsb_le := sumBuckets_add_count_le keyFn n bp.toNat hkey_lt hbp_lt
  refine ⟨?_, ?_, ?_⟩
  · rw [hbp1, sumBuckets]; bv_omega
  · intro k hk; rw [hbp1] at hk
    by_cases hkb : k = bp.toNat
    · subst hkb; rw [List.getElem?_set_self hbp_c, Option.getD_some]; exact hpos_eq
    · rw [List.getElem?_set_ne (Ne.symm hkb)]; exact hpref k (by omega)
  · intro k hk1 hk2; rw [hbp1] at hk1
    rw [List.getElem?_set_ne (by omega)]; exact hrem k (by omega) hk2

private theorem radix_scat_step_pure {keyFn : Nat → Nat} {dstS : List (BitVec 32)}
    {cntS : List (BitVec 64)} {is_ n btv : BitVec 64} {id32 : BitVec 32}
    (his_lt : is_.toNat < n.toNat) (hn_lt : n.toNat < 2 ^ 32)
    (hkey_lt : ∀ k < n.toNat, keyFn k < 256) (hid_lt : id32.toNat < n.toNat)
    (hbt_lt : btv.toNat < 256) (hbt_c : btv.toNat < cntS.length)
    (hbt_key : btv.toNat = keyFn is_.toNat) (hds_l : dstS.length = n.toNat)
    (hcs_eq : ∀ b < 256,
      (cntS[b]?.getD 0#64).toNat =
        sumBuckets keyFn n.toNat b + countPrefix keyFn is_.toNat b)
    (hds_lt : ∀ b < 256, ∀ p,
      sumBuckets keyFn n.toNat b ≤ p →
      p < sumBuckets keyFn n.toNat b + countPrefix keyFn is_.toNat b →
      (dstS[p]?.getD 0#32).toNat < n.toNat) :
    let pos := (cntS[btv.toNat]'hbt_c).toNat
    pos < dstS.length ∧
    (∀ b < 256,
      ((cntS.set btv.toNat (cntS[btv.toNat]'hbt_c + 1#64))[b]?.getD 0#64).toNat =
        sumBuckets keyFn n.toNat b + countPrefix keyFn (is_ + 1#64).toNat b) ∧
    (∀ b < 256, ∀ p,
      sumBuckets keyFn n.toNat b ≤ p →
      p < sumBuckets keyFn n.toNat b + countPrefix keyFn (is_ + 1#64).toNat b →
      ((dstS.set pos id32)[p]?.getD 0#32).toNat < n.toNat) := by
  intro pos
  have hpos_eq :
      pos = sumBuckets keyFn n.toNat btv.toNat + countPrefix keyFn is_.toNat btv.toNat := by
    have h := hcs_eq btv.toNat hbt_lt
    rwa [List.getElem?_eq_getElem hbt_c, Option.getD_some] at h
  have hcp_lt := countPrefix_lt_of_eq keyFn his_lt hbt_key.symm
  have hsb_le := sumBuckets_add_count_le keyFn n.toNat btv.toNat hkey_lt hbt_lt
  have hpos_d : pos < dstS.length := by omega
  have his1 : (is_ + 1#64).toNat = is_.toNat + 1 := by bv_omega
  refine ⟨hpos_d, ?_, ?_⟩
  · intro b hb; rw [his1, countPrefix]
    by_cases hbb : b = btv.toNat
    · subst hbb
      rw [List.getElem?_set_self hbt_c, Option.getD_some, hbt_key.symm, ite_eq_left rfl]
      bv_omega
    · rw [List.getElem?_set_ne (Ne.symm hbb)]
      have hne : keyFn is_.toNat ≠ b := by omega
      rw [ite_eq_right hne, Nat.add_zero]; exact hcs_eq b hb
  · intro b hb p hp1 hp2; rw [his1, countPrefix] at hp2
    by_cases hp_eq : p = pos
    · subst hp_eq; rw [List.getElem?_set_self hpos_d, Option.getD_some]; exact hid_lt
    · rw [List.getElem?_set_ne (Ne.symm hp_eq)]
      by_cases hbb : b = btv.toNat
      · subst hbb; rw [hbt_key.symm, ite_eq_left rfl] at hp2
        exact hds_lt btv.toNat hb p hp1 (by omega)
      · have hne : keyFn is_.toNat ≠ b := by omega
        rw [ite_eq_right hne, Nat.add_zero] at hp2
        exact hds_lt b hb p hp1 hp2

private theorem radix_cp1_step_pure {rr dst1 : List (BitVec 32)} {ic1 n : BitVec 64} {j : Nat}
    (hic1_lt : ic1.toNat < n.toNat) (hn_lt : n.toNat < 2 ^ 32)
    (hic1_d : ic1.toNat < dst1.length) (hj : j < n.toNat) (hj_rr : j < rr.length)
    (hprev : ∀ k < ic1.toNat, ∃ j0 < n.toNat, dst1[k]? = rr[j0]?) :
    ∀ k < (ic1 + 1#64).toNat, ∃ j0 < n.toNat, (dst1.set ic1.toNat (rr[j]'hj_rr))[k]? = rr[j0]? := by
  intro k hk
  have hic1_1 : (ic1 + 1#64).toNat = ic1.toNat + 1 := by bv_omega
  rw [hic1_1] at hk
  by_cases hki : k = ic1.toNat
  · subst hki; exact ⟨j, hj, by rw [List.getElem?_set_self hic1_d, List.getElem?_eq_getElem hj_rr]⟩
  · rw [List.getElem?_set_ne (Ne.symm hki)]; exact hprev k (by omega)

private theorem radix_cp2_step_pure {rr dst1 rr1 : List (BitVec 32)} {ic2 n : BitVec 64}
    (hic2_lt : ic2.toNat < n.toNat) (hn_lt : n.toNat < 2 ^ 32)
    (hic2_d : ic2.toNat < dst1.length) (hic2_r : ic2.toNat < rr1.length)
    (hd1_sub : ∀ k < n.toNat, ∃ j < n.toNat, dst1[k]? = rr[j]?)
    (hprev : ∀ k < ic2.toNat, ∃ j < n.toNat, rr1[k]? = rr[j]?) :
    ∀ k < (ic2 + 1#64).toNat,
      ∃ j < n.toNat, (rr1.set ic2.toNat (dst1[ic2.toNat]'hic2_d))[k]? = rr[j]? := by
  intro k hk
  have hic2_1 : (ic2 + 1#64).toNat = ic2.toNat + 1 := by bv_omega
  rw [hic2_1] at hk
  by_cases hki : k = ic2.toNat
  · subst hki
    obtain ⟨j, hj, heq⟩ := hd1_sub ic2.toNat hic2_lt
    exact ⟨j, hj, by rw [List.getElem?_set_self hic2_r, ← List.getElem?_eq_getElem hic2_d, heq]⟩
  · rw [List.getElem?_set_ne (Ne.symm hki)]; exact hprev k (by omega)

/-! ## Modular Branch Helpers -/

private theorem sort_reds_radix_zero_cnt {Γ : Env}
    {hp n cntP src dst shift : BitVec 64}
    {h : FullHdr} {ar rr srcA dstA : List (BitVec 32)} {rks cnt : List (BitVec 64)}
    {RT : Mem 64 → Prop} {Q : Post []} {X : XPost} {m1 : Mem 64}
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont []}
    (hn_lt : n.toNat < 2 ^ 32) (hrk_l : rks.length = n.toNat) (hsh_lt : shift.toNat < 64)
    (hsrc_l : srcA.length = n.toNat) (hcnt_l : cnt.length = 256) (hsrc_lt : IdxLt srcA n.toNat)
    (hm1 : RadixHeap hp h ar rr rks src dst srcA dstA cntP cnt RT m1)
    (hcont : ∀ b ic lo hi cntC m3, cntC.length = 256 →
      (∀ k < 256,
        (cntC[k]?.getD 0#64).toNat =
          countPrefix (fun k => ((rks[(srcA[k]?.getD 0#32).toNat]?.getD 0#64 >>> shift) &&&
            255#64).toNat) n.toNat k) →
      RadixHeap hp h ar rr rks src dst srcA dstA cntP cntC RT m3 →
      wp Γ Q X (cont b ic lo hi) m3) :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
      Expr.let_ (Op.mk (.cmp .ult i64 Ty.bool rfl) (Arg.var p.fst, Arg.imm 256, ())) fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p_2 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var cntP, Arg.var p_2.fst, ())) fun p_3 =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var p_3.fst)
            (Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
              Expr.jump Js.fst (Arg.var p.fst, ())))
        (Expr.group (sig := [[i64, i64, i64]]) (fun Js => Blocks.cons (fun p_2 =>
          Expr.let_ (Op.mk (.cmp .ult i64 Ty.bool rfl) (Arg.var p_2.fst, Arg.var n, ()))
            fun p_3 =>
          Expr.jnz (Arg.var p_3.fst)
            (Expr.let_ (Op.mk (.mul i64) (Arg.var p_2.fst, Arg.imm 4, ())) fun p =>
              Expr.let_ (Op.mk (.add i64) (Arg.var src, Arg.var p.fst, ())) fun p =>
              Expr.load i32 (Arg.var p.fst) fun ld =>
              Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
              Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p =>
              Expr.let_ (Op.mk (.add i64) (Arg.var h.scratch_buf, Arg.var p.fst, ())) fun p =>
              Expr.load i64 (Arg.var p.fst) fun ld =>
              Expr.let_ (Op.mk (.lshr i64) (Arg.var ld, Arg.var shift, ())) fun p =>
              Expr.let_ (Op.mk (.and i64) (Arg.var p.fst, Arg.imm 255, ())) fun p =>
              Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p_4 =>
              Expr.let_ (Op.mk (.add i64) (Arg.var cntP, Arg.var p_4.fst, ())) fun p_5 =>
              Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p_6 =>
              Expr.let_ (Op.mk (.add i64) (Arg.var cntP, Arg.var p_6.fst, ())) fun p_7 =>
              Expr.load i64 (Arg.var p_7.fst) fun ld =>
              Expr.let_ (Op.mk (.add i64) (Arg.var ld, Arg.imm 1, ())) fun p_8 =>
              Expr.store (t := i64) (Arg.var p_8.fst) (Arg.var p_5.fst)
                (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_9 =>
                  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_10 =>
                    Expr.let_ (Op.mk (.add i64) (Arg.var p_2.fst, Arg.imm 1, ())) fun p_11 =>
                    Expr.jump Js.fst (Arg.var p_11.fst, Arg.var p_9.fst, Arg.var p_10.fst, ()))
                    Blocks.nil)
                    fun Js =>
                    Expr.let_ (Op.mk (.cmp .ugt i64 Ty.bool rfl)
                      (Arg.var p.fst, Arg.var p_2.snd.snd.fst, ())) fun p_10 =>
                    Expr.jnz (Arg.var p_10.fst) (Expr.jump Js.fst (Arg.var p.fst, ()))
                      (Expr.jump Js.fst (Arg.var p_2.snd.snd.fst, ()))) Blocks.nil)
                  fun Js =>
                  Expr.let_ (Op.mk (.cmp .ult i64 Ty.bool rfl)
                    (Arg.var p.fst, Arg.var p_2.snd.fst, ())) fun p_9 =>
                  Expr.jnz (Arg.var p_9.fst) (Expr.jump Js.fst (Arg.var p.fst, ()))
                    (Expr.jump Js.fst (Arg.var p_2.snd.fst, ()))))
            (cont p.fst p_2.fst p_2.snd.fst p_2.snd.snd.fst)) Blocks.nil)
          fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 255, Arg.imm 0, ()))) Blocks.nil)
      fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m1 := by
  let keyFn : Nat → Nat := fun k =>
    ((rks[(srcA[k]?.getD 0#32).toNat]?.getD 0#64 >>> shift) &&& 255#64).toNat
  have hbt_sh : shift.toNat % 64 = shift.toNat := Nat.mod_eq_of_lt hsh_lt
  refine wp_while_state (fun st => (st.1, ())) (fun st => 256 - st.1.toNat)
    (RadixZeroInv hp h ar rr srcA dstA rks src dst cntP RT) ?_ ?_
  · intro _ hLb
    exact hLb ⟨0#64, cnt⟩ m1 ⟨Nat.zero_le _, hcnt_l, (fun _ hk => by cases hk), hm1⟩
  · rintro _ ⟨b, cntZ⟩ m2 ⟨hb_le, hcz_l, hcz_0, hm2⟩ hLb
    clear hm1 hcnt_l
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hb_lt : b.toNat < 256 := by bv_omega
          refine hLb ⟨b + 1#64, cntZ.set b.toNat 0#64⟩ _ (by bv_omega)
            ⟨by bv_omega, by simp [hcz_l], radix_zero_step_pure hb_lt hcz_l hcz_0, ?_⟩
          framecalc
      · ftactic =>
          have hb_eq : b.toNat = 256 := by bv_omega
          refine wp_while_state (fun st => (st.1, st.2.1, st.2.2.1, ()))
            (fun st => n.toNat - st.1.toNat)
            (RadixCntInv hp h ar rr srcA dstA rks src dst cntP RT keyFn n.toNat) ?_ ?_
          · intro _ hLi
            refine hLi ⟨0#64, 255#64, 0#64, cntZ⟩ m2 ⟨Nat.zero_le _, hcz_l, fun k hk => ?_, hm2⟩
            rw [hcz_0 k (by omega), Option.getD_some]; rfl
          · rintro _ ⟨ic, lo, hi, cntC⟩ m3 ⟨hic_le, hcc_l, hcc_eq, hm3⟩ hLi
            clear hm2 hcz_l hcz_0
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hic_lt : ic.toNat < n.toNat := by bv_omega
                  have hic_s : ic.toNat < srcA.length := by omega
                  have hic4 : (ic * 4#64).toNat / 4 = ic.toNat := by bv_omega
                  have hsid_lt := idxLt_getElem hsrc_lt hic_lt hic_s
                  have hsid_r : (srcA[ic.toNat]'hic_s).toNat < rks.length := by omega
                  let btv := (rks[(srcA[ic.toNat]'hic_s).toNat]'hsid_r >>> shift) &&& 255#64
                  have hbt_lt : btv.toNat < 256 := bv64_and_255_lt _
                  have hbt_key : btv.toNat = keyFn ic.toNat := by
                    dsimp only [btv, keyFn]
                    rw [List.getElem?_eq_getElem hic_s, Option.getD_some,
                      List.getElem?_eq_getElem hsid_r, Option.getD_some]
                  have hbt_c : btv.toNat < cntC.length := by omega
                  have hstep := radix_cnt_step_pure hic_lt hn_lt hbt_lt hbt_c hbt_key hcc_eq
                  have hbt_eq :
                      rks[(srcA[ic.toNat]'hic_s).toNat]'hsid_r >>> shift.toNat &&& 255#64 = btv :=
                    rfl
                  have hbt8 : (btv * 8#64).toNat / 8 = btv.toNat := by bv_omega
                  simp only [hic4]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_state_pure (fun x : BitVec 64 => (x, ())) (fun _ => True) ?_ ?_
                      · intro _ lo' _
                        rw [Blocks.get_here]; dsimp only
                        refine wp_join_state_pure (fun x : BitVec 64 => (x, ())) (fun _ => True)
                          ?_ ?_
                        · intro _ hi' _
                          rw [Blocks.get_here]; dsimp only
                          simp only [hbt_sh, hbt_eq, hbt8] at *
                          refine hLi ⟨ic + 1#64, lo', hi',
                            cntC.set btv.toNat (cntC[btv.toNat]'hbt_c + 1#64)⟩ _ (by bv_omega)
                            ⟨by bv_omega, by simp [hcc_l], hstep, ?_⟩
                          framecalc
                        · intro _ hJh
                          exact ⟨fun _ => hJh _ trivial, fun _ => hJh _ trivial⟩
                      · intro _ hJl
                        exact ⟨fun _ => hJl _ trivial, fun _ => hJl _ trivial⟩
              · ftactic =>
                  have hic_eq : ic.toNat = n.toNat := by bv_omega
                  exact hcont b ic lo hi cntC m3 hcc_l
                    (fun k hk => by have h := hcc_eq k hk; rwa [hic_eq] at h) hm3

private theorem sort_reds_radix_pref_scat {Γ : Env}
    {hp n idx0P idx1P cntP src dst shift b ic lo hi : BitVec 64}
    {h : FullHdr} {ar rr srcA dstA : List (BitVec 32)} {rks cntC : List (BitVec 64)}
    {RT : Mem 64 → Prop} {Q : Post []} {X : XPost} {m3 : Mem 64}
    {Jshift : Cont [i64, i64, i64, i64]}
    (hn_lt : n.toNat < 2 ^ 32) (hrk_l : rks.length = n.toNat)
    (hsh_le : shift.toNat ≤ 64) (hsh_mod : shift.toNat % 8 = 0) (hsh_lt : shift.toNat < 64)
    (hsd : (src = idx0P ∧ dst = idx1P) ∨ (src = idx1P ∧ dst = idx0P))
    (hsrc_l : srcA.length = n.toNat) (hdst_l : dstA.length = n.toNat)
    (hsrc_lt : IdxLt srcA n.toNat) (hcc_l : cntC.length = 256)
    (hcc_eq : ∀ k < 256,
      (cntC[k]?.getD 0#64).toNat =
        countPrefix (fun k => ((rks[(srcA[k]?.getD 0#32).toNat]?.getD 0#64 >>> shift) &&&
          255#64).toNat) n.toNat k)
    (hm3 : RadixHeap hp h ar rr rks src dst srcA dstA cntP cntC RT m3)
    (hLs : ∀ st' m'', 64 - st'.2.2.2.1.toNat < 64 - shift.toNat →
      RadixShiftInv hp h ar rr rks idx0P idx1P cntP RT n.toNat st' m'' →
      Jshift (st'.1, st'.2.1, st'.2.2.1, st'.2.2.2.1, ()) m'') :
    wp Γ Q X (Expr.group (sig := [[i64, i64, i64, i64]]) (fun _ => Blocks.cons (fun p =>
      Expr.let_ (Op.mk (.add i64) (Arg.var shift, Arg.imm 8, ())) fun p_1 =>
      Expr.jump Jshift (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
        Arg.var p_1.fst, ())) Blocks.nil)
      fun Js =>
      Expr.let_ (Op.mk (.cmp .ne i64 Ty.bool rfl) (Arg.var lo, Arg.var hi, ())) fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.group (sig := [[i64, i64]]) (fun Js_1 => Blocks.cons (fun p =>
          Expr.let_ (Op.mk (.cmp .ult i64 Ty.bool rfl) (Arg.var p.fst, Arg.imm 256, ()))
            fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p_2 =>
              Expr.let_ (Op.mk (.add i64) (Arg.var cntP, Arg.var p_2.fst, ())) fun p_3 =>
              Expr.load i64 (Arg.var p_3.fst) fun ld =>
              Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p_4 =>
              Expr.let_ (Op.mk (.add i64) (Arg.var cntP, Arg.var p_4.fst, ())) fun p_5 =>
              Expr.store (t := i64) (Arg.var p.snd.fst) (Arg.var p_5.fst)
                (Expr.let_ (Op.mk (.add i64) (Arg.var p.snd.fst, Arg.var ld, ())) fun p_6 =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                  Expr.jump Js_1.fst (Arg.var p.fst, Arg.var p_6.fst, ())))
            (Expr.group (sig := [[i64]]) (fun Js_2 => Blocks.cons (fun p_2 =>
              Expr.let_ (Op.mk (.cmp .ult i64 Ty.bool rfl) (Arg.var p_2.fst, Arg.var n, ()))
                fun p_3 =>
              Expr.jnz (Arg.var p_3.fst)
                (Expr.let_ (Op.mk (.mul i64) (Arg.var p_2.fst, Arg.imm 4, ())) fun p =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var src, Arg.var p.fst, ())) fun p =>
                  Expr.load i32 (Arg.var p.fst) fun ld =>
                  Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
                  Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var h.scratch_buf, Arg.var p.fst, ())) fun p =>
                  Expr.load i64 (Arg.var p.fst) fun ld_1 =>
                  Expr.let_ (Op.mk (.lshr i64) (Arg.var ld_1, Arg.var shift, ())) fun p =>
                  Expr.let_ (Op.mk (.and i64) (Arg.var p.fst, Arg.imm 255, ())) fun p =>
                  Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p_4 =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var cntP, Arg.var p_4.fst, ())) fun p_5 =>
                  Expr.load i64 (Arg.var p_5.fst) fun ld_2 =>
                  Expr.let_ (Op.mk (.mul i64) (Arg.var ld_2, Arg.imm 4, ())) fun p_6 =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var dst, Arg.var p_6.fst, ())) fun p_7 =>
                  Expr.store (t := i32) (Arg.var ld) (Arg.var p_7.fst)
                    (Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p_8 =>
                      Expr.let_ (Op.mk (.add i64) (Arg.var cntP, Arg.var p_8.fst, ())) fun p_9 =>
                      Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p_10 =>
                      Expr.let_ (Op.mk (.add i64) (Arg.var cntP, Arg.var p_10.fst, ())) fun p_11 =>
                      Expr.load i64 (Arg.var p_11.fst) fun ld_3 =>
                      Expr.let_ (Op.mk (.add i64) (Arg.var ld_3, Arg.imm 1, ())) fun p_12 =>
                      Expr.store (t := i64) (Arg.var p_12.fst) (Arg.var p_9.fst)
                        (Expr.let_ (Op.mk (.add i64) (Arg.var p_2.fst, Arg.imm 1, ())) fun p_13 =>
                          Expr.jump Js_2.fst (Arg.var p_13.fst, ()))))
                (Expr.jump Js.fst (Arg.var p_2.fst, Arg.var dst, Arg.var src, Arg.var p.fst, ())))
              Blocks.nil)
              fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil)
          fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ()))
        (Expr.jump Js.fst (Arg.var ic, Arg.var src, Arg.var dst, Arg.var b, ()))) m3 := by
  let keyFn : Nat → Nat := fun k =>
    ((rks[(srcA[k]?.getD 0#32).toNat]?.getD 0#64 >>> shift) &&& 255#64).toNat
  have hkey_lt : ∀ k < n.toNat, keyFn k < 256 := fun _ _ => bv64_and_255_lt _
  have hbt_sh : shift.toNat % 64 = shift.toNat := Nat.mod_eq_of_lt hsh_lt
  refine wp_join_state (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()))
    (RadixPassInv hp h ar rr rks idx0P idx1P cntP RT n.toNat) ?_ ?_
  · rintro _ ⟨i', src', dst', _, srcA', dstA', cnt'⟩ mP ⟨hsd', hsr', hds', hcn', hlt', hmP⟩
    rw [Blocks.get_here]; dsimp only
    have hsh8 : (shift + 8#64).toNat = shift.toNat + 8 := by bv_omega
    exact hLs ⟨i', src', dst', shift + 8#64, srcA', dstA', cnt'⟩ mP (by dsimp only; omega)
      ⟨by omega, by omega, hsd', hsr', hds', hcn', hlt', hmP⟩
  · intro _ hJ
    refine ⟨fun _ => ?_, fun _ => hJ ⟨ic, src, dst, b, srcA, dstA, cntC⟩ m3
      ⟨hsd, hsrc_l, hdst_l, hcc_l, hsrc_lt, hm3⟩⟩
    refine wp_while_state (fun st => (st.1, st.2.1, ())) (fun st => 256 - st.1.toNat)
      (RadixPrefInv hp h ar rr srcA dstA rks src dst cntP RT keyFn n.toNat) ?_ ?_
    · intro _ hLp
      exact hLp ⟨0#64, 0#64, cntC⟩ m3
        ⟨Nat.zero_le _, rfl, hcc_l, (fun _ hk => by cases hk), (fun k _ hk => hcc_eq k hk), hm3⟩
    · rintro _ ⟨bp, pos, cntP4⟩ m4 ⟨hbp_le, hpos_eq, hcp_l, hpref, hrem, hm4⟩ hLp
      clear hm3 hcc_l hcc_eq
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hbp_lt : bp.toNat < 256 := by bv_omega
            have hbp_c : bp.toNat < cntP4.length := by omega
            have hbp8 : (bp * 8#64).toNat / 8 = bp.toNat := by bv_omega
            have hst := radix_pref_step_pure hn_lt hkey_lt hbp_lt hbp_c hpos_eq hpref hrem
            simp only [hbp8] at *
            refine hLp ⟨bp + 1#64, pos + cntP4[bp.toNat]'hbp_c, cntP4.set bp.toNat pos⟩ _
              (by bv_omega) ⟨by bv_omega, hst.1, by simp [hcp_l], hst.2.1, hst.2.2, ?_⟩
            framecalc
        · ftactic =>
            have hbp_eq : bp.toNat = 256 := by bv_omega
            refine wp_while_state (fun st => (st.1, ())) (fun st => n.toNat - st.1.toNat)
              (RadixScatInv hp h ar rr srcA rks src dst cntP RT keyFn n.toNat) ?_ ?_
            · intro _ hLsc
              refine hLsc ⟨0#64, dstA, cntP4⟩ m4
                ⟨Nat.zero_le _, hdst_l, hcp_l, fun b hb => ?_, fun b _ p _ h2 => ?_, hm4⟩
              · rw [show (0#64).toNat = 0 from rfl, countPrefix_zero, Nat.add_zero]
                exact hpref b (by omega)
              · rw [show (0#64).toNat = 0 from rfl, countPrefix_zero] at h2; omega
            · rintro _ ⟨is_, dstS, cntS⟩ m5 ⟨his_le, hds_l, hcs_l, hcs_eq, hds_lt, hm5⟩ hLsc
              clear hm4 hcp_l hpref hrem
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have his_lt : is_.toNat < n.toNat := by bv_omega
                    have his_s : is_.toNat < srcA.length := by omega
                    have his4 : (is_ * 4#64).toNat / 4 = is_.toNat := by bv_omega
                    let id32 := srcA[is_.toNat]'his_s
                    have hid_lt := idxLt_getElem hsrc_lt his_lt his_s
                    have hid_r : id32.toNat < rks.length := by dsimp only [id32]; omega
                    let btv := (rks[id32.toNat]'hid_r >>> shift) &&& 255#64
                    have hbt_lt : btv.toNat < 256 := bv64_and_255_lt _
                    have hbt_key : btv.toNat = keyFn is_.toNat := by
                      dsimp only [btv, id32, keyFn]
                      rw [List.getElem?_eq_getElem his_s, Option.getD_some,
                        List.getElem?_eq_getElem hid_r, Option.getD_some]
                    have hbt_c : btv.toNat < cntS.length := by omega
                    obtain ⟨hpos_d, hcs', hds'⟩ := radix_scat_step_pure his_lt hn_lt hkey_lt hid_lt
                      hbt_lt hbt_c hbt_key hds_l hcs_eq hds_lt
                    have hbt_eq :
                        rks[(srcA[is_.toNat]'his_s).toNat]'hid_r >>> shift.toNat &&& 255#64 = btv :=
                      rfl
                    have hbt8 : (btv * 8#64).toNat / 8 = btv.toNat := by bv_omega
                    let pos := cntS[btv.toNat]'hbt_c
                    have hpos4 : (pos * 4#64).toNat / 4 = pos.toNat := by
                      dsimp only [pos]; bv_omega
                    simp only [his4]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        simp only [hbt_sh, hbt_eq, hbt8] at *
                        have hpos4' : ((cntS[btv.toNat]'hbt_c) * 4#64).toNat / 4 =
                            (cntS[btv.toNat]'hbt_c).toNat := hpos4
                        simp only [hpos4'] at *
                        refine hLsc ⟨is_ + 1#64, dstS.set pos.toNat id32,
                          cntS.set btv.toNat (pos + 1#64)⟩ _ (by bv_omega)
                          ⟨by bv_omega, by simp [hds_l], by simp [hcs_l], hcs', hds', ?_⟩
                        framecalc
                · ftactic =>
                    have his_eq : is_.toNat = n.toNat := by bv_omega
                    refine hJ ⟨is_, dst, src, bp, dstS, srcA, cntS⟩ m5
                      ⟨hsd.elim (fun ⟨h1, h2⟩ => .inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => .inl ⟨h2, h1⟩),
                       hds_l, hsrc_l, hcs_l, ?_, by framecalc⟩
                    intro p hp
                    obtain ⟨b, hb, hp1, hp2⟩ := sumBuckets_cover keyFn n.toNat hkey_lt hp
                    exact hds_lt b hb p hp1 (by rw [his_eq]; exact hp2)

private theorem sort_reds_radix_copy_tail {Γ : Env} {hp n src dst : BitVec 64}
    {h : FullHdr} {ar rr sb srcA dstA tail : List (BitVec 32)}
    {rks cnt : List (BitVec 64)} {R : Mem 64 → Prop} {Q : Post []} {X : XPost} {m1 : Mem 64}
    (hn_rr : n.toNat ≤ rr.length) (hn_lt : n.toNat < 2 ^ 32)
    (hcap : 4 * n.toNat + 512 ≤ sb.length) (hn_pos : 0 < n.toNat)
    (hrk_l : rks.length = n.toNat) (hsrc_l : srcA.length = n.toNat)
    (hdst_l : dstA.length = n.toNat) (hcnt_l : cnt.length = 256)
    (htail : tail.length = sb.length - (4 * n.toNat + 512))
    (hsd : (src = h.scratch_buf + 2 * n * 4 ∧
        dst = h.scratch_buf + 2 * n * 4 + n * 4) ∨
      (src = h.scratch_buf + 2 * n * 4 + n * 4 ∧
        dst = h.scratch_buf + 2 * n * 4))
    (hsrc_lt : IdxLt srcA n.toNat)
    (hm1 : RadixHeap hp h ar rr rks src dst srcA dstA (h.scratch_buf + 2 * n * 8) cnt
      (array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * (4 * n.toNat + 512))) tail ⋆ R) m1)
    (hQ : ∀ rr' sb' m', rr'.length = rr.length → sb'.length = sb.length →
      RedRefsSubset rr rr' n.toNat → (SortRedsMem hp h ar rr' sb' ⋆ R) m' → Q () m') :
    let idx0P := h.scratch_buf + 2 * n * 4
    let idx1P := idx0P + n * 4
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_24 =>
      Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p_25 =>
        Expr.let_ (Op.mk (.cmp .ult i64 Ty.bool rfl) (Arg.var p_25.fst, Arg.var n, ()))
          fun p_26 =>
        Expr.jnz (Arg.var p_26.fst)
          (Expr.let_ (Op.mk (.mul i64) (Arg.var p_25.fst, Arg.imm 4, ())) fun p =>
            Expr.let_ (Op.mk (.add i64) (Arg.var p_24.fst, Arg.var p.fst, ())) fun p =>
            Expr.let_ (Op.mk (.mul i64) (Arg.var p_25.fst, Arg.imm 4, ())) fun p_27 =>
            Expr.let_ (Op.mk (.add i64) (Arg.var src, Arg.var p_27.fst, ())) fun p_28 =>
            Expr.load i32 (Arg.var p_28.fst) fun ld_6 =>
            Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld_6, ())) fun p_29 =>
            Expr.let_ (Op.mk (.mul i64) (Arg.var p_29.fst, Arg.imm 4, ())) fun p_30 =>
            Expr.let_ (Op.mk (.add i64) (Arg.var h.red_refs, Arg.var p_30.fst, ())) fun p_31 =>
            Expr.load i32 (Arg.var p_31.fst) fun ld =>
            Expr.store (t := i32) (Arg.var ld) (Arg.var p.fst)
              (Expr.let_ (Op.mk (.add i64) (Arg.var p_25.fst, Arg.imm 1, ())) fun p =>
                Expr.jump Js.fst (Arg.var p.fst, ())))
          (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p_27 =>
            Expr.let_ (Op.mk (.cmp .ult i64 Ty.bool rfl) (Arg.var p_27.fst, Arg.var n, ()))
              fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_ (Op.mk (.mul i64) (Arg.var p_27.fst, Arg.imm 4, ())) fun p =>
                Expr.let_ (Op.mk (.add i64) (Arg.var h.red_refs, Arg.var p.fst, ())) fun p =>
                Expr.let_ (Op.mk (.mul i64) (Arg.var p_27.fst, Arg.imm 4, ())) fun p_28 =>
                Expr.let_ (Op.mk (.add i64) (Arg.var p_24.fst, Arg.var p_28.fst, ())) fun p_29 =>
                Expr.load i32 (Arg.var p_29.fst) fun ld =>
                Expr.store (t := i32) (Arg.var ld) (Arg.var p.fst)
                  (Expr.let_ (Op.mk (.add i64) (Arg.var p_27.fst, Arg.imm 1, ())) fun p =>
                    Expr.jump Js.fst (Arg.var p.fst, ())))
              (Expr.ret ())) Blocks.nil)
            fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) Blocks.nil)
      fun Js =>
      Expr.let_ (Op.mk (.cmp .eq i64 Ty.bool rfl) (Arg.var src, Arg.var idx0P, ())) fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.var idx1P, ()))
        (Expr.jump Js.fst (Arg.var idx0P, ()))) m1 := by
  intro idx0P idx1P
  let tailP := h.scratch_buf + BitVec.ofNat 64 (4 * (4 * n.toNat + 512))
  let RT : Mem 64 → Prop := array (t := i32) tailP tail ⋆ R
  have hidx_ne : idx1P ≠ idx0P := radix_pair_ne hn_pos hn_lt
  refine wp_join_group (ts := [i64]) (fun (tmprr, ()) mt => m1 = mt ∧ dst = tmprr) ?_ ?_
  · rintro _ ⟨tmprr, ⟨⟩⟩ mt ⟨rfl, rfl⟩
    refine wp_while_state (fun st => (st.1, ())) (fun st => n.toNat - st.1.toNat)
      (RadixCp1Inv hp h ar rr srcA rks cnt src dst (h.scratch_buf + 2 * n * 8) RT n.toNat) ?_ ?_
    · intro _ hLc1
      exact hLc1 ⟨0#64, dstA⟩ m1 ⟨Nat.zero_le _, hdst_l, (fun _ hk => by cases hk), hm1⟩
    · rintro _ ⟨ic1, dst1⟩ m2 ⟨hic1_le, hd1_l, hd1_sub, hm2⟩ hLc1
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hic1_lt : ic1.toNat < n.toNat := by bv_omega
            have hic1_s : ic1.toNat < srcA.length := by omega
            have hic1_4 : (ic1 * 4#64).toNat / 4 = ic1.toNat := by bv_omega
            have hsid_lt := idxLt_getElem hsrc_lt hic1_lt hic1_s
            have hsid_rr : (srcA[ic1.toNat]'hic1_s).toNat < rr.length := by omega
            have hic1_d : ic1.toNat < dst1.length := by omega
            simp only [hic1_4]
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hLc1 ⟨ic1 + 1#64, dst1.set ic1.toNat
                  (rr[(srcA[ic1.toNat]'hic1_s).toNat]'hsid_rr)⟩ _ (by bv_omega)
                  ⟨by bv_omega, by simp [hd1_l],
                   radix_cp1_step_pure hic1_lt hn_lt hic1_d hsid_lt hsid_rr hd1_sub, by framecalc⟩
        · ftactic =>
            have hic1_eq : ic1.toNat = n.toNat := by bv_omega
            refine wp_while_state (fun st => (st.1, ())) (fun st => n.toNat - st.1.toNat)
              (RadixCp2Inv hp h ar rr srcA dst1 rks cnt src dst (h.scratch_buf + 2 * n * 8) RT
                n.toNat) ?_ ?_
            · intro _ hLc2
              exact hLc2 ⟨0#64, rr⟩ m2 ⟨Nat.zero_le _, rfl, (fun _ hk => by cases hk), hm2⟩
            · rintro _ ⟨ic2, rr1⟩ m3 ⟨hic2_le, hr1_l, hr1_sub, hm3⟩ hLc2
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hic2_lt : ic2.toNat < n.toNat := by bv_omega
                    have hic2_d : ic2.toNat < dst1.length := by omega
                    have hic2_r : ic2.toNat < rr1.length := by omega
                    exact hLc2 ⟨ic2 + 1#64, rr1.set ic2.toNat (dst1[ic2.toNat]'hic2_d)⟩ _
                      (by bv_omega) ⟨by bv_omega, by simp [hr1_l],
                       radix_cp2_step_pure hic2_lt hn_lt hic2_d hic2_r
                         (fun k hk => hd1_sub k (by omega)) hr1_sub, by framecalc⟩
                · ftactic =>
                    have hic2_eq : ic2.toNat = n.toNat := by bv_omega
                    have hm_m : ∃ sb' : List (BitVec 32), sb'.length = sb.length ∧
                        (array (t := i32) h.scratch_buf sb' ⋆
                          (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                            array (t := i32) h.red_refs rr1 ⋆ R)) m3 := by
                      rcases hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact scratch_buf_radix_merge hcap hrk_l hsrc_l hd1_l hcnt_l htail
                          (by dsimp only [RT, tailP] at hm3; framecalc)
                      · exact scratch_buf_radix_merge hcap hrk_l hd1_l hsrc_l hcnt_l htail
                          (by dsimp only [RT, tailP] at hm3; framecalc)
                    obtain ⟨sb', hsb'_len, hmb'⟩ := hm_m
                    exact hQ rr1 sb' m3 hr1_l hsb'_len (fun k hk => hr1_sub k (by omega))
                      (by framecalc)
  · intro _ hJt
    sym =>
      fsteps_nogrp
      · ftactic =>
          have heq : src = idx0P := by assumption
          rcases hsd with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact ⟨rfl, rfl⟩
          · exact absurd heq hidx_ne
      · ftactic =>
          have hne : src ≠ idx0P := by assumption
          rcases hsd with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact absurd rfl hne
          · exact ⟨rfl, rfl⟩

private theorem sort_reds_heap_branch {Γ : Env} {hp n : BitVec 64}
    {h : FullHdr} {ar rr sb : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post []} {X : XPost}
    {m : Mem 64}
    (hSift : Γ.Has "kissat_reducible_sift" reducibleSiftSpec)
    (hn_rr : n.toNat ≤ rr.length) (hn_lt : n.toNat < 2 ^ 32) (hn_gt1 : 1 < n.toNat)
    (hrefs : RedRefsBounded ar rr n.toNat)
    (hm : (SortRedsMem hp h ar rr sb ⋆ R) m)
    (hQ : ∀ rr' sb' m', rr'.length = rr.length → sb'.length = sb.length →
      RedRefsSubset rr rr' n.toNat → (SortRedsMem hp h ar rr' sb' ⋆ R) m' → Q () m') :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p_11 =>
      Expr.let_ (Op.mk (.cmp .ugt i64 Ty.bool rfl) (Arg.var p_11.fst, Arg.imm 0, ())) fun p_12 =>
      Expr.jnz (Arg.var p_12.fst)
        (Expr.let_ (Op.mk (.sub i64) (Arg.var p_11.fst, Arg.imm 1, ())) fun p_13 =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_reducible_sift"
            (Arg.var h.arena, Arg.var h.red_refs, Arg.var p_13.fst, Arg.var n, ()) fun _ =>
          Expr.jump Js.fst (Arg.var p_13.fst, ()))
        (Expr.let_ (Op.mk (.sub i64) (Arg.var n, Arg.imm 1, ())) fun p =>
          Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
            Expr.let_ (Op.mk (.cmp .ugt i64 Ty.bool rfl) (Arg.var p.fst, Arg.imm 0, ()))
              fun p_13 =>
            Expr.jnz (Arg.var p_13.fst)
              (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun p_14 =>
                Expr.let_ (Op.mk (.mul i64) (Arg.var p_14.fst, Arg.imm 4, ())) fun p_15 =>
                Expr.let_ (Op.mk (.add i64) (Arg.var h.red_refs, Arg.var p_15.fst, ()))
                  fun p_16 =>
                Expr.load i32 (Arg.var p_16.fst) fun ld_3 =>
                Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun p_17 =>
                Expr.let_ (Op.mk (.mul i64) (Arg.var p_17.fst, Arg.imm 4, ())) fun p_18 =>
                Expr.let_ (Op.mk (.add i64) (Arg.var h.red_refs, Arg.var p_18.fst, ()))
                  fun p_19 =>
                Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p_20 =>
                Expr.let_ (Op.mk (.add i64) (Arg.var h.red_refs, Arg.var p_20.fst, ()))
                  fun p_21 =>
                Expr.load i32 (Arg.var p_21.fst) fun ld_4 =>
                Expr.store (t := i32) (Arg.var ld_4) (Arg.var p_19.fst)
                  (Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p_22 =>
                    Expr.let_ (Op.mk (.add i64) (Arg.var h.red_refs, Arg.var p_22.fst, ()))
                      fun p_23 =>
                    Expr.store (t := i32) (Arg.var ld_3) (Arg.var p_23.fst)
                      (Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_reducible_sift"
                        (Arg.var h.arena, Arg.var h.red_refs, Arg.imm 0, Arg.var p.fst, ())
                        fun _ =>
                        Expr.let_ (Op.mk (.sub i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                          Expr.jump Js.fst (Arg.var p.fst, ()))))
              (Expr.ret ())) Blocks.nil)
            fun Js => Expr.jump Js.fst (Arg.var p.fst, ()))) Blocks.nil)
      fun Js => Expr.jump Js.fst (Arg.var (n >>> (1 : Nat), ()).fst, ())) m := by
  refine wp_while_state (fun st => (st.1, ())) (fun st => st.1.toNat)
    (InsOutInv hp h ar rr sb R n.toNat) ?_ ?_
  · intro _ hL1
    have hst0 : (n >>> (1 : Nat)).toNat ≤ n.toNat := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    exact hL1 ⟨n >>> (1 : Nat), rr⟩ m ⟨hst0, rfl, redRefsSubset_refl rr n.toNat, hm⟩
  · rintro _ ⟨st, rr1⟩ m1 ⟨hst_le, hlen1, hsub1, hm1⟩ hL1
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hst_pos : 0 < st.toNat := by bv_omega
          refine wp_call_of_spec _ _ ?_
          dsimp only [LeanQbe.T.vals, Arg.val]
          apply hSift
          refine ⟨ar, rr1, Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf sb ⋆ R,
            by bv_omega, by omega, by omega, redRefsBounded_of_subset hrefs hsub1, by framecalc, ?_⟩
          intro rr2 m2 hlen2 _ hsub2 hm2
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hL1 ⟨st - 1#64, rr2⟩ m2 (by bv_omega)
                ⟨by bv_omega, hlen2.trans hlen1, redRefsSubset_trans hsub1 hsub2, by framecalc⟩
      · ftactic =>
          refine wp_while_state (fun st => (st.1, ())) (fun st => st.1.toNat)
            (Heap2Inv hp h ar rr sb R n.toNat) ?_ ?_
          · intro _ hL2
            exact hL2 ⟨n - 1#64, rr1⟩ m1 ⟨by bv_omega, hlen1, hsub1, hm1⟩
          · rintro _ ⟨ed, rr2⟩ m2 ⟨hed_lt, hlen2, hsub2, hm2⟩ hL2
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hed_pos : 0 < ed.toNat := by bv_omega
                  have h0_rr : 0 < rr2.length := by omega
                  have hed_rr : ed.toNat < rr2.length := by omega
                  have hsw := list_swap_subset (n := n.toNat) h0_rr hed_rr (by omega) hed_lt
                  let rr_sw := (rr2.set 0 (rr2[ed.toNat]'hed_rr)).set ed.toNat (rr2[0]'h0_rr)
                  have hsub_sw : RedRefsSubset rr rr_sw n.toNat :=
                    redRefsSubset_trans hsub2 hsw.2
                  have hb_sw : RedRefsBounded ar rr_sw ed.toNat := fun k hk =>
                    redRefsBounded_of_subset hrefs hsub_sw k (by omega)
                  refine wp_call_of_spec _ _ ?_
                  dsimp only [LeanQbe.T.vals, Arg.val]
                  apply hSift
                  refine ⟨ar, rr_sw, Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf sb ⋆ R,
                    Nat.zero_le _, by simp [rr_sw, hlen2]; omega, by omega, hb_sw,
                    by framecalc, ?_⟩
                  intro rr3 m3 hlen3 hout3 hsub3 hm3
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine hL2 ⟨ed - 1#64, rr3⟩ m3 (by bv_omega)
                        ⟨by bv_omega, by simp [rr_sw, hlen2] at hlen3; omega, ?_, by framecalc⟩
                      intro k hk
                      by_cases hke : k < ed.toNat
                      · obtain ⟨j, hj, heq⟩ := hsub3 k hke
                        obtain ⟨j0, hj0, heq0⟩ := hsub_sw j (by omega)
                        exact ⟨j0, hj0, heq.trans heq0⟩
                      · obtain ⟨j0, hj0, heq0⟩ := hsub_sw k hk
                        exact ⟨j0, hj0, (hout3 k (by omega)).trans heq0⟩
              · ftactic => exact hQ rr2 sb m2 hlen2 rfl hsub2 hm2

/-! ## Main WP Proof (`kissat_sort_reducibles_wp`) -/

/-- FrameCalc WP soundness proof for `kissat_sort_reducibles` against `sortReduciblesSpec`. -/
public theorem kissat_sort_reducibles_wp (Γ : Env)
    (hSift : Γ.Has "kissat_reducible_sift" reducibleSiftSpec) :
    ∀ xs m Q X, sortReduciblesSpec xs m Q X →
      Func.wp Γ kissat_sort_reducibles_body xs m Q X := by
  rintro ⟨hp, n, ⟨⟩⟩ m Q X ⟨h, ar, rr, sb, R, hok, hm, hQ⟩
  obtain ⟨hn_rr, hn_lt, hsb_len, hsb_lt, hrefs⟩ := hok
  dsimp only [SortRedsMem] at hm
  unfold Func.wp kissat_sort_reducibles_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ rr sb m rfl rfl (redRefsSubset_refl rr n.toNat) hm
    · ftactic =>
        have hn_gt1 : 1 < n.toNat := by bv_omega
        refine wp_while_state (fun st => (st.1, ())) (fun st => n.toNat - st.1.toNat)
          (InsOutInv hp h ar rr sb R n.toNat) ?_ ?_
        · intro _ hL
          exact hL ⟨1#64, rr⟩ m ⟨by change 1 ≤ n.toNat; omega, rfl,
            redRefsSubset_refl rr n.toNat, hm⟩
        · rintro _ ⟨i, rr1⟩ m1 ⟨hi_le, hlen1, hsub1, hm1⟩ hL
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hi_lt : i.toNat < n.toNat := by bv_omega
                have hi_rr : i.toNat < rr1.length := by omega
                have hi4 : (i * 4#64).toNat / 4 = i.toNat := by bv_omega
                have hx_bd := redRefsBounded_getElem (redRefsBounded_of_subset hrefs hsub1)
                  hi_lt hi_rr
                obtain ⟨jx, hjx, hxeq⟩ := hsub1 i.toNat hi_lt
                have hxeq' : rr[jx]? = some (rr1[i.toNat]'hi_rr) := by
                  rw [← hxeq, List.getElem?_eq_getElem hi_rr]
                have hxi_lt := (rr1[i.toNat]'hi_rr).isLt
                simp only [hi4]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_state (fun st => (st.1, ()))
                      (InsInInv hp h ar rr sb R n.toNat i.toNat) ?_ ?_
                    · rintro _ ⟨j, rr2⟩ m2 ⟨hj_le, hlen2, hmem2, hm2⟩
                      rw [Blocks.get_here]; dsimp only
                      have hj_rr : j.toNat < rr2.length := by omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hL ⟨i + 1#64, rr2.set j.toNat (rr1[i.toNat]'hi_rr)⟩ _
                            (by bv_omega) ⟨by bv_omega, by simp [hlen2],
                             ins_finish_step hj_rr hjx hxeq' hmem2, by framecalc⟩
                    · intro _ hJ
                      refine wp_while_state (fun st => (st.1, ())) (fun st => st.1.toNat)
                        (InsInInv hp h ar rr sb R n.toNat i.toNat) ?_ ?_
                      · intro _ hL2
                        exact hL2 ⟨i, rr1⟩ m1
                          ⟨Nat.le_refl _, hlen1, (fun k hk _ => hsub1 k hk), hm1⟩
                      · rintro _ ⟨j, rr2⟩ m2 ⟨hj_le, hlen2, hmem2, hm2⟩ hL2
                        rw [Blocks.get_here]; dsimp only
                        have hj_rr : j.toNat < rr2.length := by omega
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hj_pos : 0 < j.toNat := by bv_omega
                              have hjm1 : (j - 1#64).toNat = j.toNat - 1 := by bv_omega
                              have hjm1_rr : (j - 1#64).toNat < rr2.length := by omega
                              have hjm4 : ((j - 1#64) * 4#64).toNat / 4 = (j - 1#64).toNat := by
                                bv_omega
                              obtain ⟨jy, hjy, hyeq⟩ := hmem2 (j - 1#64).toNat (by omega) (by omega)
                              have hy_bd := hrefs jy hjy
                              rw [← hyeq, List.getElem?_eq_getElem hjm1_rr,
                                Option.getD_some] at hy_bd
                              have hy_lt32 := (rr2[(j - 1#64).toNat]'hjm1_rr).isLt
                              have hyeq' : rr[jy]? = some (rr2[(j - 1#64).toNat]'hjm1_rr) := by
                                rw [← hyeq, List.getElem?_eq_getElem hjm1_rr]
                              simp only [hjm4]
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact hJ ⟨j, rr2⟩ m2 ⟨hj_le, hlen2, hmem2, hm2⟩
                                · ftactic =>
                                    exact hL2 ⟨j - 1#64,
                                      rr2.set j.toNat (rr2[(j - 1#64).toNat]'hjm1_rr)⟩ _
                                      (by bv_omega) ⟨by omega, by simp [hlen2],
                                       fun k hk _ => ins_finish_step hj_rr hjy hyeq' hmem2 k hk,
                                       by framecalc⟩
                          · ftactic => exact hJ ⟨j, rr2⟩ m2 ⟨hj_le, hlen2, hmem2, hm2⟩
            · ftactic => exact hQ rr1 sb m1 hlen1 rfl hsub1 hm1
    · ftactic =>
        have hn_gt1 : 1 < n.toNat := by bv_omega
        have hcap : 4 * n.toNat + 512 ≤ sb.length := by rw [hsb_len]; bv_omega
        let tailP := h.scratch_buf + BitVec.ofNat 64 (4 * (4 * n.toNat + 512))
        have hm_sb : (array (t := i32) h.scratch_buf sb ⋆
            (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.red_refs rr ⋆ R)) m :=
          by framecalc
        obtain ⟨ranks0, idx0_0, idx1_0, cnt0, tail, hrk0, hi0_0, hi1_0, hcnt0, htail, hm_sp⟩ :=
          scratch_buf_radix_split hn_lt hcap hm_sb
        let RT : Mem 64 → Prop := array (t := i32) tailP tail ⋆ R
        have hm_r0 : RadixHeap hp h ar rr ranks0 (h.scratch_buf + 2 * n * 4)
            (h.scratch_buf + 2 * n * 4 + n * 4) idx0_0 idx1_0 (h.scratch_buf + 2 * n * 8)
            cnt0 RT m := by
          dsimp only [RadixHeap, RT, tailP]; framecalc
        sym =>
          fsteps_nogrp
          ftactic =>
            clear hm hm_sb hm_sp
            generalize hidx0_def : h.scratch_buf + 2 * n * 4 = idx0P at hm_r0 ⊢
            generalize hidx1_def : idx0P + n * 4 = idx1P at hm_r0 ⊢
            generalize hcnt_def : h.scratch_buf + 2 * n * 8 = cntP at hm_r0 ⊢
            refine wp_while_state (fun st => (st.1, ())) (fun st => n.toNat - st.1.toNat)
              (RadixInitInv hp h ar rr idx1_0 cnt0 idx0P idx1P cntP RT n.toNat) ?_ ?_
            · intro _ hL0
              exact hL0 ⟨0#64, ranks0, idx0_0⟩ m
                ⟨Nat.zero_le _, hrk0, hi0_0, (fun _ hk => by cases hk), hm_r0⟩
            · rintro _ ⟨i, rks, i0⟩ m0 ⟨hi_le, hrk_l, hi0_l, hi0_lt, hm0⟩ hL0
              clear hm_r0 hrk0 hi0_0
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hi_lt : i.toNat < n.toNat := by bv_omega
                    have hi_rr : i.toNat < rr.length := by omega
                    have hi4 : (i * 4#64).toNat / 4 = i.toNat := by bv_omega
                    have hr_bd := redRefsBounded_getElem hrefs hi_lt hi_rr
                    have hr_lt32 := (rr[i.toNat]'hi_rr).isLt
                    simp only [hi4]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine hL0 ⟨i + 1#64, _, i0.set i.toNat (i.setWidth 32)⟩ _ (by bv_omega)
                          ⟨by bv_omega, ?_, by simp [hi0_l],
                           radix_init_step_pure hi_lt hn_lt hi0_l hi0_lt, by framecalc⟩
                        omega
                · ftactic =>
                    have hi_eq : i.toNat = n.toNat := by bv_omega
                    refine wp_while_state (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()))
                      (fun st => 64 - st.2.2.2.1.toNat)
                      (RadixShiftInv hp h ar rr rks idx0P idx1P cntP RT n.toNat) ?_ ?_
                    · intro _ hLs
                      exact hLs ⟨i, idx0P, idx1P, 0#64, i0, idx1_0, cnt0⟩ m0
                        ⟨Nat.zero_le _, rfl, .inl ⟨rfl, rfl⟩, hi0_l, hi1_0, hcnt0,
                         fun k hk => hi0_lt k (by omega), hm0⟩
                    · rintro _ ⟨_, src, dst, shift, srcA, dstA, cnt⟩ m1
                        ⟨hsh_le, hsh_mod, hsd, hsrc_l, hdst_l, hcnt_l, hsrc_lt, hm1⟩ hLs
                      clear hm0 hi0_lt hi0_l hi1_0 hcnt0
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hsh_lt : shift.toNat < 64 := by bv_omega
                            exact sort_reds_radix_zero_cnt hn_lt hrk_l hsh_lt hsrc_l hcnt_l
                              hsrc_lt hm1 fun b ic lo hi _ _ hcc_l hcc_eq hm3 =>
                                sort_reds_radix_pref_scat (b := b) (ic := ic) (lo := lo) (hi := hi)
                                  hn_lt hrk_l hsh_le hsh_mod hsh_lt hsd hsrc_l hdst_l hsrc_lt
                                  hcc_l hcc_eq hm3 hLs
                        · ftactic =>
                            subst hcnt_def; subst hidx1_def; subst hidx0_def
                            exact sort_reds_radix_copy_tail hn_rr hn_lt hcap (by omega) hrk_l
                              hsrc_l hdst_l hcnt_l htail hsd hsrc_lt hm1 hQ
    · ftactic =>
        exact sort_reds_heap_branch hSift hn_rr hn_lt (by bv_omega) hrefs hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Reduce
