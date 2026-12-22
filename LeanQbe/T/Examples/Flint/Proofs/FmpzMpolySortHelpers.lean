/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

/-!
# FLINT `fmpz_mpoly`: Sort/Combine WP Proof (`21`)

Weakest-precondition proof (`<= std3`, `0` `sorry`, `set_option framecalc.check true`) for:
* `21` `fmpz_mpoly_sort_combine` — iterative bottom-up merge sort + duplicate combine + zero
  strip producing exact `mpolyCanon P` with mark/release scratch reclamation (`ar' = ar`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

/-! ## 0. Zero-Solver Arithmetic, Logic & Bundled-Frame Helpers -/

private theorem sh_sub_add_sub {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    (b - a) + (c - b) = c - a := by
  have h : a + ((b - a) + (c - b)) = a + (c - a) := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le hab, Nat.add_sub_of_le hbc,
      Nat.add_sub_of_le (Nat.le_trans hab hbc)]
  exact Nat.add_left_cancel h

private theorem sh_sub2_lt {n : Nat} (h : 1 < n) : n - 2 < n - 1 :=
  Nat.sub_lt_sub_left h (by decide)

private theorem sh_sub2_lt_self {n : Nat} (h : 1 < n) : n - 2 < n :=
  Nat.lt_trans (sh_sub2_lt h) (Nat.sub_lt (Nat.lt_trans (by decide) h) (by decide))

private theorem sh_sub1_sub1 (n : Nat) : n - 1 - 1 = n - 2 := by
  rw [Nat.sub_sub]

private theorem sh_lt_of_add_eq {a b c : Nat} (h : a + b = c) :
    a ≤ c := h ▸ Nat.le_add_right a b

private theorem sh_mul8_le64_56 {a b : Nat} (h : a ≤ b) (hb : b < 2 ^ 56) : 8 * a ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_of_lt (Nat.lt_of_le_of_lt h hb))) (by decide)

private theorem sh_lt64_of_le_lt56 {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) (hc : c < 2 ^ 56) :
    a < 2 ^ 64 :=
  fk_lt64_56 (Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hc)

private theorem sh_le_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h

private theorem sh_le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a := by
  rw [Nat.add_comm] at h; exact Nat.le_sub_of_add_le h

private theorem sh_add_sub_add_cancel {a b c : Nat} (h : a ≤ b) :
    a + (b - a + c) = b + c := by
  rw [← Nat.add_assoc, Nat.add_sub_of_le h]

private theorem sh_add_mul4_eq {a b c : Nat} (h : a + b = c) :
    4 * a + 4 * b = 4 * c := by
  rw [← Nat.mul_add, h]

private theorem sh_merge_k_le {left mid right i j : Nat}
    (hli : left ≤ i) (him : i ≤ mid) (hmj : mid ≤ j) (hjr : j ≤ right) :
    left + (i - left) + (j - mid) ≤ right := by
  rw [Nat.add_sub_of_le hli]
  have h1 : i + (j - mid) ≤ mid + (j - mid) := Nat.add_le_add_right him _
  rw [Nat.add_sub_of_le hmj] at h1
  exact Nat.le_trans h1 hjr

private theorem sh_merge_k_lt_left {left mid right i j : Nat}
    (hli : left ≤ i) (hi : i < mid) (hmj : mid ≤ j) (hjr : j ≤ right) :
    left + (i - left) + (j - mid) < right := by
  rw [Nat.add_sub_of_le hli]
  have h1 : i + (j - mid) < mid + (j - mid) := Nat.add_lt_add_right hi _
  rw [Nat.add_sub_of_le hmj] at h1
  exact Nat.lt_of_lt_of_le h1 hjr

private theorem sh_merge_k_lt_right {left mid right i j : Nat}
    (hli : left ≤ i) (him : i ≤ mid) (hmj : mid ≤ j) (hj : j < right) :
    left + (i - left) + (j - mid) < right := by
  rw [Nat.add_sub_of_le hli]
  have h1 : i + (j - mid) ≤ mid + (j - mid) := Nat.add_le_add_right him _
  rw [Nat.add_sub_of_le hmj] at h1
  exact Nat.lt_of_le_of_lt h1 hj

private theorem sh_merge_k_succ_left {left mid i j : Nat} (hli : left ≤ i) :
    left + (i - left) + (j - mid) + 1 = left + (i + 1 - left) + (j - mid) := by
  rw [Nat.add_sub_of_le hli, Nat.add_sub_of_le (Nat.le_trans hli (Nat.le_succ i)),
    Nat.add_right_comm]

private theorem sh_merge_k_succ_right {left mid i j : Nat} (hmj : mid ≤ j) :
    left + (i - left) + (j - mid) + 1 = left + (i - left) + (j + 1 - mid) := by
  rw [Nat.add_assoc, ← Nat.sub_add_comm hmj]

private theorem sh_int_merge_left {a b c d e s : Int}
    (h1 : b = c + d) (h2 : a + b + e = s) : (a + c) + d + e = s := by
  rw [Int.add_assoc a c d, ← h1]; exact h2

private theorem sh_int_merge_right {a b c d e s : Int}
    (h1 : e = c + d) (h2 : a + b + e = s) : (a + c) + b + d = s := by
  rw [h1] at h2
  rw [Int.add_right_comm a c b, Int.add_assoc (a + b) c d]; exact h2

private theorem sh_int_cancel_zero {a b c d s : Int}
    (h : (a + b) + (c + d) = s) (hz : b + c = 0) : a + d = s := by
  rw [Int.add_assoc, ← Int.add_assoc b c d, hz, Int.zero_add] at h; exact h

private theorem sh_int_cancel_skip {a d s : Int}
    (h : (a + 0) + (0 + d) = s) : a + d = s := by
  rw [Int.add_zero, Int.zero_add] at h; exact h

private theorem sh_int_upd_hit {a b c d s : Int}
    (h : (a + b) + (c + d) = s) : (a + (b + c)) + d = s := by
  rw [Int.add_assoc a (b + c) d, Int.add_assoc b c d, ← Int.add_assoc a b]; exact h

private theorem sh_int_upd_skip {a d s : Int}
    (h : (a + 0) + (0 + d) = s) : (a + 0) + d = s := by
  rw [Int.zero_add] at h; exact h

private theorem sh_align8_ge (n : Nat) : n ≤ ((n + 7) / 8) * 8 := by
  have hmod : (n + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (n + 7) (by decide))
  have hle : n + 7 ≤ 8 * ((n + 7) / 8) + 7 := by
    have h := Nat.add_le_add_left hmod (8 * ((n + 7) / 8))
    rwa [Nat.div_add_mod] at h
  rw [Nat.mul_comm]; exact Nat.le_of_add_le_add_right hle

private theorem sh_align8_mul4_le64 {m : Nat} (h : 4 * m < 2 ^ 64) :
    ((4 * m + 7) / 8) * 8 ≤ 2 ^ 64 := by
  have hm : m < 2 ^ 62 := Nat.lt_of_mul_lt_mul_left (a := 4) (by exact h)
  have h1 : 4 * (m + 1) ≤ 2 ^ 64 := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hm)
  have h2 : 4 * m + 7 ≤ 2 ^ 64 + 3 := by
    rw [show 4 * m + 7 = 4 * (m + 1) + 3 by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]]
    exact Nat.add_le_add_right h1 3
  exact Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.div_le_div_right h2)) (by decide)

private theorem sh_conserves_alloc_te {A B C D E F : Prop}
    (h1 : D ↔ A) (h2 : E ↔ B ∨ C) (h3 : F ↔ D ∨ E) :
    ((A ∨ B) ∨ C) ↔ F := by
  constructor
  · rintro ((ha | hb) | hc)
    · exact h3.mpr (Or.inl (h1.mpr ha))
    · exact h3.mpr (Or.inr (h2.mpr (Or.inl hb)))
    · exact h3.mpr (Or.inr (h2.mpr (Or.inr hc)))
  · intro hf
    rcases h3.mp hf with hd | he
    · exact Or.inl (Or.inl (h1.mp hd))
    · rcases h2.mp he with hb | hc
      · exact Or.inl (Or.inr hb)
      · exact Or.inr hc

private def SortPackRest (ctx pool arena p cPtr ePtr lenBv : BitVec 64)
    (st : PoolState) (alloc nv : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
  cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) lenBv ⋆
  cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ R

private theorem sort_pack_join_ctx {ctx pool arena p cPtr ePtr lenBv : BitVec 64}
    {st : PoolState} {ar : ArenaState} {len alloc nv : Nat}
    {pCs cTail : List (BitVec 64)} {pEs eTail : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hpCsLen : pCs.length = len) (hpEsLen : pEs.length = len * nv)
    (hm : (FlintArenaAt arena ar ⋆ (array64 cPtr pCs ⋆
      array64 (cPtr + BitVec.ofNat 64 (8 * len)) cTail ⋆
      array (t := i32) ePtr pEs ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (len * nv))) eTail ⋆
      SortPackRest ctx pool arena p cPtr ePtr lenBv st alloc nv R)) m) :
    (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) lenBv ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 cPtr (pCs ++ cTail) ⋆ array (t := i32) ePtr (pEs ++ eTail) ⋆
      (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m := by
  have hC : (array64 cPtr (pCs ++ cTail) ⋆
      (FlintArenaAt arena ar ⋆ array (t := i32) ePtr pEs ⋆
       array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (len * nv))) eTail ⋆
       SortPackRest ctx pool arena p cPtr ePtr lenBv st alloc nv R)) m := by
    rw [array64_append, hpCsLen]; fperm hm
  have hE : (array (t := i32) ePtr (pEs ++ eTail) ⋆
      (FlintArenaAt arena ar ⋆ array64 cPtr (pCs ++ cTail) ⋆
       SortPackRest ctx pool arena p cPtr ePtr lenBv st alloc nv R)) m := by
    rw [array_append, hpEsLen]
    change (array (t := i32) ePtr pEs ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (len * nv))) eTail ⋆ _) m
    fperm hC
  unfold SortPackRest at hE
  have hCtx := mpolyCtxPtrs_pack (fperm% hE :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
      _) m)
  fperm hCtx

public section

/-! ## 1. Pure Merge-Sort & Combine Math Helpers -/

@[expose] def MpolySliceWeakSorted (ts : List MpolyTerm) (lo hi : Nat) : Prop :=
  ∀ u v, lo ≤ u → (huv : u < v) → v < hi → (hv : v < ts.length) →
    mpolyExpCmp (ts[u]'(Nat.lt_trans huv hv)).exp (ts[v]'hv).exp ≠ .lt

@[expose] def MpolyRunsSorted (ts : List MpolyTerm) (w : Nat) : Prop :=
  ∀ b, MpolySliceWeakSorted ts (b * w) (min ((b + 1) * w) ts.length)

theorem mpolyRunsSorted_one (ts : List MpolyTerm) : MpolyRunsSorted ts 1 := by
  intro b u v hu huv hv _
  rw [Nat.mul_one] at hu hv
  have hlt : b + 1 < b + 1 :=
    Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hu huv))
      (Nat.lt_of_lt_of_le hv (Nat.min_le_left _ _))
  exact absurd hlt (Nat.lt_irrefl _)

theorem mpolySliceWeakSorted_empty (ts : List MpolyTerm) (lo : Nat) :
    MpolySliceWeakSorted ts lo lo :=
  fun _ _ hu huv hv _ => absurd (Nat.lt_trans (Nat.lt_of_le_of_lt hu huv) hv) (Nat.lt_irrefl _)

theorem mpolyExpCmp_ge_of_ne_lt {a b : MpolyExp} (h : mpolyExpCmp a b ≠ .lt) :
    mpolyExpCmp a b = .gt ∨ mpolyExpCmp a b = .eq := by
  cases ho : mpolyExpCmp a b with
  | lt => exact absurd ho h
  | eq => exact Or.inr rfl
  | gt => exact Or.inl rfl

theorem mpolyExpCmp_ne_lt_of_ge {a b : MpolyExp}
    (h : mpolyExpCmp a b = .gt ∨ mpolyExpCmp a b = .eq) : mpolyExpCmp a b ≠ .lt := by
  rcases h with h1 | h1 <;> simp [h1]

theorem mpolySliceWeakSorted_set_append {ts : List MpolyTerm} {lo k : Nat} {t : MpolyTerm}
    (hk : k < ts.length) (hlo : lo ≤ k)
    (hws : MpolySliceWeakSorted ts lo k)
    (hlast : lo < k → mpolyExpCmp (ts[k - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk)).exp
      t.exp ≠ .lt) :
    MpolySliceWeakSorted (ts.set k t) lo (k + 1) := by
  let _ := hlo
  intro u v hu huv hv hvlen
  by_cases hvk : v < k
  · have huk : u < k := Nat.lt_trans huv hvk
    rw [List.getElem_set_ne (Nat.ne_of_gt huk), List.getElem_set_ne (Nat.ne_of_gt hvk)]
    exact hws u v hu huv hvk (Nat.lt_trans hvk hk)
  · have hveq : v = k := Nat.le_antisymm (Nat.le_of_lt_succ hv) (Nat.le_of_not_lt hvk)
    have huk : u < k := hveq ▸ huv
    simp only [hveq, List.getElem_set_self]
    rw [List.getElem_set_ne (Nat.ne_of_gt huk)]
    have hlok : lo < k := Nat.lt_of_le_of_lt hu huk
    by_cases huk1 : u = k - 1
    · simp only [huk1]; exact hlast hlok
    · have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le lo) hlok
      exact mpolyExpCmp_ne_lt_of_ge (mpolyExpCmp_ge_trans
        (mpolyExpCmp_ge_of_ne_lt (hws u (k - 1) hu
          (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt huk) huk1)
          (Nat.sub_lt hkpos (by decide)) (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk)))
        (mpolyExpCmp_ge_of_ne_lt (hlast hlok)))

theorem mpolySliceWeakSorted_take_eq {ts1 ts2 : List MpolyTerm} {lo hi : Nat}
    (hhi : hi ≤ ts1.length) (heq : ts1.take hi = ts2.take hi)
    (hws : MpolySliceWeakSorted ts1 lo hi) :
    MpolySliceWeakSorted ts2 lo hi := by
  intro u v hu huv hv hv2
  have huHi : u < hi := Nat.lt_trans huv hv
  have hu1 : u < ts1.length := Nat.lt_of_lt_of_le huHi hhi
  have hv1 : v < ts1.length := Nat.lt_of_lt_of_le hv hhi
  have hu2 : u < ts2.length := Nat.lt_trans huv hv2
  have h1u : ts1[u]'hu1 = ts2[u]'hu2 := by
    have h := congrArg (·[u]?) heq
    rw [List.getElem?_take_of_lt huHi, List.getElem?_take_of_lt huHi,
      List.getElem?_eq_getElem hu1, List.getElem?_eq_getElem hu2] at h
    exact Option.some.inj h
  have h1v : ts1[v]'hv1 = ts2[v]'hv2 := by
    have h := congrArg (·[v]?) heq
    rw [List.getElem?_take_of_lt hv, List.getElem?_take_of_lt hv,
      List.getElem?_eq_getElem hv1, List.getElem?_eq_getElem hv2] at h
    exact Option.some.inj h
  rw [← h1u, ← h1v]; exact hws u v hu huv hv hv1

theorem list_extract_empty {α : Type} (xs : List α) (i : Nat) :
    xs.extract i i = [] := by simp [List.extract]

theorem list_extract_split {α : Type} (xs : List α) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    xs.extract a b ++ xs.extract b c = xs.extract a c := by
  simp only [List.extract]
  have h1 : b - a + (c - b) = c - a := sh_sub_add_sub hab hbc
  have h2 : (xs.drop a).drop (b - a) = xs.drop b := by
    rw [List.drop_drop, Nat.add_sub_of_le hab]
  rw [← h1, List.take_add, h2]

theorem list_extract_succ_left {α : Type} {xs : List α} {a b : Nat}
    (hab : a < b) (hb : b ≤ xs.length) :
    xs.extract a b = (xs[a]'(Nat.lt_of_lt_of_le hab hb)) :: xs.extract (a + 1) b := by
  rw [(list_extract_split xs (Nat.le_succ a) hab).symm]
  have h2 : xs.extract a (a + 1) = [xs[a]'(Nat.lt_of_lt_of_le hab hb)] := by
    simp only [List.extract, Nat.add_sub_cancel_left]
    rw [List.drop_eq_getElem_cons (Nat.lt_of_lt_of_le hab hb)]; rfl
  rw [h2, List.singleton_append]

theorem list_extract_set_append {α : Type} {xs : List α} {lo k : Nat} {v : α}
    (hlo : lo ≤ k) (hk : k < xs.length) :
    (xs.set k v).extract lo (k + 1) = xs.extract lo k ++ [v] := by
  rw [(list_extract_split (xs.set k v) hlo (Nat.le_succ k)).symm]
  have h2 : (xs.set k v).extract lo k = xs.extract lo k := by
    apply List.ext_getElem (by simp [List.extract, List.length_set])
    intro idx hi1 _
    simp only [List.extract, List.getElem_take, List.getElem_drop]
    simp only [List.extract, List.length_take, List.length_drop, List.length_set] at hi1
    have hlt : idx < k - lo := Nat.lt_of_lt_of_le hi1 (Nat.min_le_left _ _)
    have hne : k ≠ lo + idx := Nat.ne_of_gt (by
      have h := Nat.add_lt_add_left hlt lo; rwa [Nat.add_sub_of_le hlo] at h)
    simp [List.getElem_set_ne hne]
  have h3 : (xs.set k v).extract k (k + 1) = [v] := by
    simp only [List.extract, Nat.add_sub_cancel_left]
    rw [List.drop_eq_getElem_cons (by rw [List.length_set]; exact hk)]
    simp [List.getElem_set_self]
  rw [h2, h3]

theorem list_take_set_of_le {α : Type} {xs : List α} {n k : Nat} {v : α}
    (hnk : n ≤ k) : (xs.set k v).take n = xs.take n := by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  simp only [List.getElem_take]
  simp only [List.length_take, List.length_set] at hi1
  have hi : i < n := Nat.lt_of_lt_of_le hi1 (Nat.min_le_left _ _)
  simp [List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hnk))]

theorem mpolyTermsCoeffAt_extract_step {ts : List MpolyTerm} {a b : Nat}
    (hab : a < b) (hb : b ≤ ts.length) (e : MpolyExp) :
    mpolyTermsCoeffAt (ts.extract a b) e =
      (if (ts[a]'(Nat.lt_of_lt_of_le hab hb)).exp = e
       then (ts[a]'(Nat.lt_of_lt_of_le hab hb)).coeff else 0) +
      mpolyTermsCoeffAt (ts.extract (a + 1) b) e := by
  rw [list_extract_succ_left hab hb, mpolyTermsCoeffAt_cons]

theorem mpolyTermsCoeffAt_append_singleton (ts : List MpolyTerm) (t : MpolyTerm)
    (e : MpolyExp) :
    mpolyTermsCoeffAt (ts ++ [t]) e =
      mpolyTermsCoeffAt ts e + (if t.exp = e then t.coeff else 0) := by
  rw [mpolyTermsCoeffAt_append, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_nil, Int.add_zero]

theorem mpolyTermsCoeffAt_take_split (ts : List MpolyTerm) {a b : Nat} (hab : a ≤ b) :
    ts.take b = ts.take a ++ ts.extract a b := by
  have h0 : ∀ k, ts.take k = ts.extract 0 k := fun k => by simp [List.extract]
  rw [h0 b, h0 a]; exact (list_extract_split ts (Nat.zero_le a) hab).symm

theorem list_length_pos_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => exact Nat.zero_lt_succ _

theorem list_dropLast_append_last {α : Type} : ∀ {l : List α} (h : l ≠ []),
    l.dropLast ++
      [l[l.length - 1]'(Nat.sub_lt (list_length_pos_of_ne_nil h) (Nat.zero_lt_one))] = l
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: rest, _ => by
    have hne : b :: rest ≠ [] := by intro h; cases h
    simpa [List.dropLast] using congrArg (a :: ·) (list_dropLast_append_last hne)

theorem list_mem_set_or {α : Type} : ∀ {xs : List α} {k : Nat} {v u : α},
    u ∈ xs.set k v → u ∈ xs ∨ u = v
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, _, h => by
    simp only [List.set_cons_zero, List.mem_cons] at h
    exact h.elim Or.inr (fun h2 => Or.inl (List.mem_cons_of_mem _ h2))
  | a :: rest, k + 1, v, u, h => by
    simp only [List.set_cons_succ, List.mem_cons] at h
    rcases h with rfl | h2
    · exact Or.inl (List.mem_cons_self ..)
    · exact (list_mem_set_or h2).elim (fun h3 => Or.inl (List.mem_cons_of_mem _ h3)) Or.inr

theorem mpolyTermsSorted_getElem_lt : ∀ {ts : List MpolyTerm},
    mpolyTermsSorted ts → ∀ i j, (hij : i < j) → (hj : j < ts.length) →
      mpolyExpCmp (ts[i]'(Nat.lt_trans hij hj)).exp (ts[j]'hj).exp = .gt
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: rest, hs, 0, j + 1, _, hj =>
    mpolyTermsSorted_head_gt hs (rest[j]'(Nat.lt_of_succ_lt_succ hj)) (List.getElem_mem _)
  | _ :: _, hs, i + 1, j + 1, hij, hj =>
    mpolyTermsSorted_getElem_lt (mpolyTermsSorted_tail hs) i j
      (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)

theorem mpolyIsCanonical_append_term {nv : Nat} {ts : List MpolyTerm} {t : MpolyTerm}
    (hcan : mpolyIsCanonical ⟨nv, ts⟩) (htNz : t.coeff ≠ 0) (htLen : t.exp.length = nv)
    (hgt : ∀ hne : ts ≠ [],
      mpolyExpCmp
        (ts[ts.length - 1]'(Nat.sub_lt (list_length_pos_of_ne_nil hne) Nat.zero_lt_one)).exp
        t.exp = .gt) :
    mpolyIsCanonical ⟨nv, ts ++ [t]⟩ := by
  refine ⟨?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hcan.1 u h1
    · simp only [List.mem_singleton] at h2; subst h2; exact ⟨htNz, htLen⟩
  · have hsort : ∀ (l : List MpolyTerm), mpolyTermsSorted l →
        (∀ hne : l ≠ [],
          mpolyExpCmp
            (l[l.length - 1]'(Nat.sub_lt (list_length_pos_of_ne_nil hne) Nat.zero_lt_one)).exp
            t.exp = .gt) →
        mpolyTermsSorted (l ++ [t]) := by
      intro l
      induction l with
      | nil => intro _ _; trivial
      | cons a rest ih =>
        cases rest with
        | nil => intro _ hg; exact ⟨hg (by intro h; cases h), trivial⟩
        | cons b rest' =>
          intro ⟨hab, hrest⟩ hg
          exact ⟨hab, ih hrest (fun _ => by simpa using hg (by intro h; cases h))⟩
    exact hsort ts hcan.2 hgt

theorem mpolyIsCanonical_dropLast {nv : Nat} {ts : List MpolyTerm}
    (hcan : mpolyIsCanonical ⟨nv, ts⟩) :
    mpolyIsCanonical ⟨nv, ts.dropLast⟩ := by
  refine ⟨fun u hu => hcan.1 u (List.dropLast_subset ts hu), ?_⟩
  have hsort : ∀ (l : List MpolyTerm), mpolyTermsSorted l → mpolyTermsSorted l.dropLast := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a rest ih =>
      cases rest with
      | nil => intro _; trivial
      | cons b rest' =>
        cases rest' with
        | nil => intro _; trivial
        | cons c rest'' => intro ⟨hab, hbc⟩; exact ⟨hab, ih hbc⟩
  exact hsort ts hcan.2

theorem mpolyIsCanonical_replaceLast {nv : Nat} {ts : List MpolyTerm}
    {c' : Int} (hne : ts ≠ []) (hcan : mpolyIsCanonical ⟨nv, ts⟩) (hcNz : c' ≠ 0) :
    let last := ts[ts.length - 1]'(Nat.sub_lt (list_length_pos_of_ne_nil hne) Nat.zero_lt_one)
    mpolyIsCanonical ⟨nv, ts.dropLast ++ [⟨c', last.exp⟩]⟩ := by
  intro last
  have hlastMem : last ∈ ts := List.getElem_mem _
  refine mpolyIsCanonical_append_term (mpolyIsCanonical_dropLast hcan) hcNz
    (hcan.1 last hlastMem).2 (fun hdlNe => ?_)
  have hlenPos : 1 < ts.length := by
    have hdlPos := list_length_pos_of_ne_nil hdlNe
    rw [List.length_dropLast] at hdlPos
    exact Nat.lt_of_sub_pos hdlPos
  have hdlElem :
      ts.dropLast[ts.dropLast.length - 1]'(Nat.sub_lt (list_length_pos_of_ne_nil hdlNe)
        Nat.zero_lt_one) = ts[ts.length - 2]'(sh_sub2_lt_self hlenPos) := by
    rw [List.getElem_dropLast]; congr 1; rw [List.length_dropLast, sh_sub1_sub1]
  rw [hdlElem]
  exact mpolyTermsSorted_getElem_lt hcan.2 (ts.length - 2) (ts.length - 1)
    (sh_sub2_lt hlenPos) (Nat.sub_lt (list_length_pos_of_ne_nil hne) Nat.zero_lt_one)

theorem mpolyEncodeExps_set_row {nv : Nat} {ts : List MpolyTerm} {k : Nat} {t : MpolyTerm}
    (hlen : ∀ u ∈ ts, u.exp.length = nv) (hk : k < ts.length) :
    mpolyEncodeExps (ts.set k t) =
      (mpolyEncodeExps ts).take (k * nv) ++ t.exp.map (BitVec.ofNat 32) ++
      (mpolyEncodeExps ts).drop (k * nv + nv) := by
  have hts : ts = ts.take k ++ [ts[k]'hk] ++ ts.drop (k + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hk,
      List.take_append_drop]
  have hset : ts.set k t = ts.take k ++ [t] ++ ts.drop (k + 1) := by
    simp only [List.set_eq_take_append_cons_drop, hk, ↓reduceIte, List.append_assoc,
      List.singleton_append]
  have hprefLen : (mpolyEncodeExps (ts.take k)).length = k * nv := by
    rw [mpolyEncodeExps_length (fun u hu => hlen u (List.mem_of_mem_take hu)),
      List.length_take_of_le (Nat.le_of_lt hk)]
  have hrowLen : (mpolyEncodeExps [ts[k]'hk]).length = nv := by
    simp [mpolyEncodeExps, hlen _ (List.getElem_mem hk)]
  have hencOrig : mpolyEncodeExps ts =
      mpolyEncodeExps (ts.take k) ++ mpolyEncodeExps [ts[k]'hk] ++
      mpolyEncodeExps (ts.drop (k + 1)) := by
    have h0 := congrArg mpolyEncodeExps hts
    rw [mpolyEncodeExps_append, mpolyEncodeExps_append] at h0; exact h0
  have htk : (mpolyEncodeExps ts).take (k * nv) = mpolyEncodeExps (ts.take k) := by
    rw [hencOrig, List.append_assoc, List.take_left' hprefLen]
  have hdr : (mpolyEncodeExps ts).drop (k * nv + nv) = mpolyEncodeExps (ts.drop (k + 1)) := by
    rw [hencOrig, List.drop_left' (by rw [List.length_append, hprefLen, hrowLen])]
  rw [hset, mpolyEncodeExps_append, mpolyEncodeExps_append, htk, hdr]
  simp [mpolyEncodeExps]

theorem ordToBv64_sge_zero_iff (o : Ordering) :
    (0#64 : BitVec 64).sle (ordToBv64 o) = true ↔ o ≠ .lt := by cases o <;> decide

theorem ordToBv64_toInt_nonneg_iff (o : Ordering) :
    0 ≤ (ordToBv64 o).toInt ↔ o ≠ .lt := by cases o <;> decide

theorem ordToBv64_eq_zero_iff (o : Ordering) :
    ordToBv64 o = 0#64 ↔ o = .eq := by cases o <;> decide

@[expose] def mpolyDecodeDummyTerms (nv : Nat) : Nat → List (BitVec 32) → List MpolyTerm
  | 0, _ => []
  | k + 1, es => ⟨0, (es.take nv).map BitVec.toNat⟩ :: mpolyDecodeDummyTerms nv k (es.drop nv)

theorem mpolyDecodeDummyTerms_props (nv : Nat) : ∀ n es,
    es.length = n * nv →
    (mpolyDecodeDummyTerms nv n es).length = n ∧
    (∀ t ∈ mpolyDecodeDummyTerms nv n es, t.exp.length = nv) ∧
    mpolyExpsU32 (mpolyDecodeDummyTerms nv n es) ∧
    mpolyEncodeExps (mpolyDecodeDummyTerms nv n es) = es
  | 0, es, hlen => by
    have hnil : es = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil; exact ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), rfl⟩
  | k + 1, es, hlen => by
    have hnvLe : nv ≤ es.length := by
      rw [hlen, Nat.add_mul, Nat.one_mul]; exact Nat.le_add_left nv (k * nv)
    have hdropLen : (es.drop nv).length = k * nv := by
      rw [List.length_drop, hlen, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
    obtain ⟨ihLen, ihE, ihU, ihEnc⟩ := mpolyDecodeDummyTerms_props nv k (es.drop nv) hdropLen
    refine ⟨by simp [mpolyDecodeDummyTerms, ihLen], fun t ht => ?_, fun t ht => ?_, ?_⟩
    · simp only [mpolyDecodeDummyTerms, List.mem_cons] at ht
      rcases ht with rfl | hr
      · rw [List.length_map, List.length_take_of_le hnvLe]
      · exact ihE t hr
    · simp only [mpolyDecodeDummyTerms, List.mem_cons] at ht
      rcases ht with rfl | hr
      · intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨w, _, rfl⟩; exact BitVec.isLt w
      · exact ihU t hr
    · simp only [mpolyDecodeDummyTerms, mpolyEncodeExps_cons, ihEnc]
      rw [bv32_map_toNat_ofNat, List.take_append_drop]

/-! ## 2. Heap, Framing, Merge-Step & Combine-Step Helpers -/

theorem mpoly_sort_exps_repack {ePtr : BitVec 64} {nv : Nat}
    {ts : List MpolyTerm} {k : Nat} {t : MpolyTerm} {R : Mem 64 → Prop} {m : Mem 64}
    (hlenE : ∀ u ∈ ts, u.exp.length = nv) (htLen : t.exp.length = nv) (hk : k < ts.length)
    (hm : (array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (k * nv))) (t.exp.map (BitVec.ofNat 32)) ⋆
      (array (t := i32) ePtr ((mpolyEncodeExps ts).take (k * nv)) ⋆
       array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (k * nv + nv)))
         ((mpolyEncodeExps ts).drop (k * nv + nv))) ⋆ R) m) :
    (array (t := i32) ePtr (mpolyEncodeExps (ts.set k t)) ⋆ R) m := by
  have hencLen : (mpolyEncodeExps ts).length = ts.length * nv := mpolyEncodeExps_length hlenE
  have hbound : k * nv + nv ≤ (mpolyEncodeExps ts).length := by
    rw [hencLen]; exact fk_row_le hk
  have hrep := array32_slice_repack (a := ePtr) (xs := mpolyEncodeExps ts)
    (ys := t.exp.map (BitVec.ofNat 32)) (off := k * nv) (len := nv) hbound (by simp [htLen])
  have h1 : ((array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (k * nv)))
      (t.exp.map (BitVec.ofNat 32)) ⋆
      (array (t := i32) ePtr ((mpolyEncodeExps ts).take (k * nv)) ⋆
       array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (k * nv + nv)))
         ((mpolyEncodeExps ts).drop (k * nv + nv)))) ⋆ R) m := fperm% hm
  rw [hrep, ← mpolyEncodeExps_set_row hlenE hk] at h1; exact h1

theorem mpoly_sort_focus_expCopy {dstE srcE : BitVec 64} {nv len : Nat} {k idx : BitVec 64}
    {dTs srcTs : List MpolyTerm} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hnvLt : nv < 2 ^ 64) (hnvGt0 : 0 < nv) (hbytesLt : 4 * (len * nv) < 2 ^ 64)
    (hdLen : dTs.length = len) (hsLen : srcTs.length = len)
    (hdE : ∀ u ∈ dTs, u.exp.length = nv) (hsE : ∀ u ∈ srcTs, u.exp.length = nv)
    (hk : k.toNat < len) (hidx : idx.toNat < len)
    (hm : (array (t := i32) dstE (mpolyEncodeExps dTs) ⋆
      array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ R) m)
    (hCont : ∀ m',
      (array (t := i32) dstE
        (mpolyEncodeExps (dTs.set k.toNat (srcTs[idx.toNat]'(hsLen.symm ▸ hidx)))) ⋆
      array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ R) m' → Q () m') :
    mpolyExpCopyDisjSpec
      (dstE + k * BitVec.ofNat 64 nv * (4 : BitVec 64),
       srcE + idx * BitVec.ofNat 64 nv * (4 : BitVec 64),
       BitVec.ofNat 64 nv, ()) m Q X := by
  let _ := hnvGt0
  have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := fk_ofNat64 hnvLt
  have hbK : k.toNat * nv + nv ≤ len * nv := fk_row_le hk
  have hbI : idx.toNat * nv + nv ≤ len * nv := fk_row_le hidx
  have hlenD : (mpolyEncodeExps dTs).length = len * nv := by rw [mpolyEncodeExps_length hdE, hdLen]
  have hlenS : (mpolyEncodeExps srcTs).length = len * nv := by
    rw [mpolyEncodeExps_length hsE, hsLen]
  have hptrK := fk_row_ptr (e := dstE) hnvNat hk hbytesLt
  have hptrI := fk_row_ptr (e := srcE) hnvNat hidx hbytesLt
  have hFocD := array32_slice_focus (a := dstE) (xs := mpolyEncodeExps dTs)
    (off := k.toNat * nv) (len := nv) (hlenD.symm ▸ hbK)
  have hFocS := array32_slice_focus (a := srcE) (xs := mpolyEncodeExps srcTs)
    (off := idx.toNat * nv) (len := nv) (hlenS.symm ▸ hbI)
  have hidxS : idx.toNat < srcTs.length := hsLen.symm ▸ hidx
  have hrowS : ((mpolyEncodeExps srcTs).drop (idx.toNat * nv)).take nv =
      (srcTs[idx.toNat]'hidxS).exp.map (BitVec.ofNat 32) := by
    have h := mpolyEncodeExps_row (eTail := []) hsE idx.toNat hidxS; simpa using h
  have hmF := hm; rw [hFocD, hFocS] at hmF
  rw [hptrK, hptrI]
  refine ⟨((mpolyEncodeExps dTs).drop (k.toNat * nv)).take nv,
    ((mpolyEncodeExps srcTs).drop (idx.toNat * nv)).take nv, _,
    by rw [List.length_take_of_le (by rw [List.length_drop, hlenD]; exact sh_le_sub_of_add_le hbK),
         hnvNat],
    by rw [List.length_take_of_le (by rw [List.length_drop, hlenS]; exact sh_le_sub_of_add_le hbI),
         hnvNat], fperm% hmF, ?_⟩
  intro m' hm'
  have hm1 : ((array (t := i32) (srcE + BitVec.ofNat 64 (4 * (idx.toNat * nv)))
        (((mpolyEncodeExps srcTs).drop (idx.toNat * nv)).take nv) ⋆
      (array (t := i32) srcE ((mpolyEncodeExps srcTs).take (idx.toNat * nv)) ⋆
       array (t := i32) (srcE + BitVec.ofNat 64 (4 * (idx.toNat * nv + nv)))
         ((mpolyEncodeExps srcTs).drop (idx.toNat * nv + nv)))) ⋆
      (array (t := i32) (dstE + BitVec.ofNat 64 (4 * (k.toNat * nv)))
        (((mpolyEncodeExps srcTs).drop (idx.toNat * nv)).take nv) ⋆
       (array (t := i32) dstE ((mpolyEncodeExps dTs).take (k.toNat * nv)) ⋆
        array (t := i32) (dstE + BitVec.ofNat 64 (4 * (k.toNat * nv + nv)))
          ((mpolyEncodeExps dTs).drop (k.toNat * nv + nv))) ⋆ R)) m' := fperm% hm'
  rw [← hFocS, hrowS] at hm1
  have hm2 : (array (t := i32) dstE
        (mpolyEncodeExps (dTs.set k.toNat (srcTs[idx.toNat]'hidxS))) ⋆
      (array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ R)) m' :=
    mpoly_sort_exps_repack (m := m') (ePtr := dstE) (nv := nv) (ts := dTs)
      (k := k.toNat) (t := srcTs[idx.toNat]'hidxS) hdE (hsE _ (List.getElem_mem _))
      (hdLen.symm ▸ hk) (fperm% hm1)
  exact hCont m' (fperm% hm2)

theorem mpoly_sort_encode_nv0 {dTs : List MpolyTerm} {k : Nat} {t : MpolyTerm}
    (hdE : ∀ u ∈ dTs, u.exp.length = 0) (htE : t.exp.length = 0) :
    mpolyEncodeExps (dTs.set k t) = mpolyEncodeExps dTs := by
  have h1 : (mpolyEncodeExps dTs).length = 0 := by rw [mpolyEncodeExps_length hdE, Nat.mul_zero]
  have h2 : (mpolyEncodeExps (dTs.set k t)).length = 0 := by
    rw [mpolyEncodeExps_length (nv := 0), Nat.mul_zero]
    intro u hu; exact (list_mem_set_or hu).elim (hdE u) (fun r => r ▸ htE)
  rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]

theorem mpoly_sort_release_frame {arena : BitVec 64} {ar arF : ArenaState}
    {tc te : BitVec 64} {cs : List (BitVec 64)} {es : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hfitC : 8 * cs.length ≤ 2 ^ 64) (hfitE : 4 * es.length ≤ 2 ^ 64)
    (hCons : ar.clearRetired.Conserves arF (fun _ => False)
      (fun k => inRange tc (8 * cs.length) k ∨ inRange te (4 * es.length) k))
    (hm : (FlintArenaAt arena arF ⋆ array64 tc cs ⋆ array (t := i32) te es ⋆
      MemDom ar.retired ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintArenaAt arena ar ⋆ R) (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hC0 : (array64 tc cs ⋆
      (FlintArenaAt arena arF ⋆ array (t := i32) te es ⋆ MemDom ar.retired ⋆ R)) m := fperm% hm
  have hC : (MemDom (inRange tc (8 * cs.length)) ⋆
      (FlintArenaAt arena arF ⋆ array (t := i32) te es ⋆ MemDom ar.retired ⋆ R)) m := by
    rw [← region_eq_memDom hfitC]; exact sep_mono (fun _ h => array64_to_region hfitC h) hC0
  have hE0 : (array (t := i32) te es ⋆
      (FlintArenaAt arena arF ⋆ MemDom (inRange tc (8 * cs.length)) ⋆ MemDom ar.retired ⋆ R)) m :=
    fperm% hC
  have hE : (MemDom (inRange te (4 * es.length)) ⋆
      (FlintArenaAt arena arF ⋆ MemDom (inRange tc (8 * cs.length)) ⋆ MemDom ar.retired ⋆ R)) m :=
        by
    rw [← region_eq_memDom hfitE]
    exact sep_mono (fun _ h => array_bits_to_region (b := 4) hfitE h) hE0
  have hM := memDom_merge (fperm% hE :
    (MemDom (inRange tc (8 * cs.length)) ⋆ MemDom (inRange te (4 * es.length)) ⋆
     (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ R)) m)
  have hcov : ∀ k, ((inRange tc (8 * cs.length) k ∨ inRange te (4 * es.length) k) ∨ arF.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k := by
    intro k; have hc := hCons k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc; simp only [false_or] at hc;
    exact hc
  exact arena_release_frame (ar0 := ar) (arF := arF) hwfF hExtF.1 hExtF.2.1 hExtF.2.2.1 hcov
    (fperm% hM)

theorem mpoly_sort_combine_pack_fail {ctx pool arena p cPtr ePtr tc te : BitVec 64}
    {st : PoolState} {ar arF : ArenaState} {nv len alloc : Nat}
    {pCs cTail tcCs : List (BitVec 64)} {pEs eTail teEs : List (BitVec 32)}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hnvLt : nv < 2 ^ 64) (hal : len + cTail.length = alloc) (hlt : alloc < 2 ^ 56)
    (het : eTail.length = cTail.length * nv) (hesBytesLt : 4 * (alloc * nv) < 2 ^ 64)
    (hpCsLen : pCs.length = len) (htcCsLen : tcCs.length = len)
    (hpEsLen : pEs.length = len * nv) (hteEsLen : teEs.length = len * nv)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False)
      (fun k => inRange tc (8 * len) k ∨ inRange te (4 * (len * nv)) k))
    (hD : ∀ k, dP k ↔ inRange p 40 k ∨ inRange cPtr (8 * alloc) k ∨
      inRange ePtr (4 * (alloc * nv)) k)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 len) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 cPtr pCs ⋆ array64 (cPtr + BitVec.ofNat 64 (8 * len)) cTail ⋆
      array (t := i32) ePtr pEs ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (len * nv))) eTail ⋆
      array64 tc tcCs ⋆ array (t := i32) te teEs ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlotCapNv p nv alloc) dP ⋆ R)
      (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hlenLe : len ≤ alloc := sh_lt_of_add_eq hal
  have hlenNvLe : len * nv ≤ alloc * nv := Nat.mul_le_mul_right nv hlenLe
  have hmB : (FlintArenaAt arena arF ⋆ array64 tc tcCs ⋆ array (t := i32) te teEs ⋆
      MemDom ar.retired ⋆ (array64 cPtr pCs ⋆
      array64 (cPtr + BitVec.ofNat 64 (8 * len)) cTail ⋆
      array (t := i32) ePtr pEs ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (len * nv))) eTail ⋆
      SortPackRest ctx pool arena p cPtr ePtr (BitVec.ofNat 64 len) st alloc nv R)) m := by
    unfold SortPackRest; fperm hm
  obtain ⟨hstTop, hmRel⟩ := mpoly_sort_release_frame (arena := arena) (tc := tc) (te := te)
    (cs := tcCs) (es := teEs) (m := m) hwfF hExtF
    (by rw [htcCsLen]; exact sh_mul8_le64_56 hlenLe hlt)
    (by rw [hteEsLen]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hlenNvLe)
          hesBytesLt))
    (by rw [htcCsLen, hteEsLen]; exact hConsF) hmB
  have hCtx := sort_pack_join_ctx hpCsLen hpEsLen hmRel
  let mRel := storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)
  have hBuf : (WithDom (FmpzMpolyBufAt p nv len (pCs ++ cTail) (pEs ++ eTail)) dP ⋆
      (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) mRel :=
    fmpzMpolyBufAt_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
      (nv := nv) (n := len) (cs := pCs ++ cTail) (es := pEs ++ eTail) (D := dP)
      (by simp [hpCsLen]) (by simp [hpCsLen, hal, hlt]) hnvLt
      (by rw [List.length_append, hpEsLen, het, List.length_append, hpCsLen, Nat.add_mul])
      (by intro k; rw [hD k]; simp only [List.length_append, hpCsLen, hal, hpEsLen, het,
            ← Nat.add_mul])
      (by simp only [List.length_append, hpCsLen, hal]; exact hCtx)
  have hSl := withDom_mono_pred (P' := FmpzMpolySlotCapNv p nv alloc)
    (fun _ hb => ⟨len, pCs ++ cTail, pEs ++ eTail, by simp [hpCsLen, hal], hb⟩) hBuf
  exact ⟨hstTop, fperm% hSl⟩

theorem mpoly_sort_combine_pack_ok {ctx pool arena p cPtr ePtr tc te : BitVec 64}
    {st : PoolState} {ar arF : ArenaState} {P : FmpzMpoly} {alloc : Nat}
    {out : BitVec 64} {outTs : List MpolyTerm}
    {pCs cTail tcCs : List (BitVec 64)} {pEs eTail teEs : List (BitVec 32)}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hnvLt : P.nvars < 2 ^ 64) (hal : P.terms.length + cTail.length = alloc) (hlt : alloc < 2 ^ 56)
    (het : eTail.length = cTail.length * P.nvars) (hesBytesLt : 4 * (alloc * P.nvars) < 2 ^ 64)
    (houtLe : out.toNat ≤ P.terms.length) (houtLen : outTs.length = out.toNat)
    (hpCsLen : pCs.length = P.terms.length) (htcCsLen : tcCs.length = P.terms.length)
    (hpEsLen : pEs.length = P.terms.length * P.nvars)
    (hteEsLen : teEs.length = P.terms.length * P.nvars)
    (hcanOut : mpolyIsCanonical ⟨P.nvars, outTs⟩) (hu32Out : mpolyExpsU32 outTs)
    (hdenOut : BigIntListDenotes st (pCs.take out.toNat) (outTs.map (·.coeff)))
    (hpEsPref : pEs.take (out.toNat * P.nvars) = mpolyEncodeExps outTs)
    (hcanonEq : ⟨P.nvars, outTs⟩ = mpolyCanon P)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False)
      (fun k => inRange tc (8 * P.terms.length) k ∨ inRange te (4 * (P.terms.length * P.nvars)) k))
    (hD : ∀ k, dP k ↔ inRange p 40 k ∨ inRange cPtr (8 * alloc) k ∨
      inRange ePtr (4 * (alloc * P.nvars)) k)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr pCs ⋆ array64 (cPtr + BitVec.ofNat 64 (8 * P.terms.length)) cTail ⋆
      array (t := i32) ePtr pEs ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars))) eTail ⋆
      array64 tc tcCs ⋆ array (t := i32) te teEs ⋆ R) m) :
    storeOk m i64 (p + 16#64) ∧
    storeOk (storeMem m i64 (p + 16#64) out) i64 (arena + 8#64) ∧
    (MpolyCtxPtrs ctx pool arena st ar ⋆
     WithDom (FmpzMpolyAtCap st p (mpolyCanon P) alloc) dP ⋆ R)
      (storeMem (storeMem m i64 (p + 16#64) out) i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hlenLe : P.terms.length ≤ alloc := sh_lt_of_add_eq hal
  have hlenNvLe : P.terms.length * P.nvars ≤ alloc * P.nvars :=
    Nat.mul_le_mul_right P.nvars hlenLe
  obtain ⟨hstL, hm1⟩ := store_cell64 (m := m) out
    (fperm% hm : (cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆ _) m)
  have hm1B : (FlintArenaAt arena arF ⋆ array64 tc tcCs ⋆ array (t := i32) te teEs ⋆
      MemDom ar.retired ⋆ (array64 cPtr pCs ⋆
      array64 (cPtr + BitVec.ofNat 64 (8 * P.terms.length)) cTail ⋆
      array (t := i32) ePtr pEs ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars))) eTail ⋆
      SortPackRest ctx pool arena p cPtr ePtr out st alloc P.nvars R))
      (storeMem m i64 (p + 16#64) out) := by
    unfold SortPackRest; fperm hm1
  obtain ⟨hstTop, hmRel⟩ := mpoly_sort_release_frame (arena := arena) (tc := tc) (te := te)
    (cs := tcCs) (es := teEs) (m := storeMem m i64 (p + 16#64) out) hwfF hExtF
    (by rw [htcCsLen]; exact sh_mul8_le64_56 hlenLe hlt)
    (by rw [hteEsLen]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hlenNvLe)
          hesBytesLt))
    (by rw [htcCsLen, hteEsLen]; exact hConsF) hm1B
  have hCtx := sort_pack_join_ctx hpCsLen hpEsLen hmRel
  let mRel := storeMem (storeMem m i64 (p + 16#64) out) i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)
  have hcsSp : pCs ++ cTail = pCs.take out.toNat ++ (pCs.drop out.toNat ++ cTail) := by
    rw [← List.append_assoc, List.take_append_drop]
  have hesSp : pEs ++ eTail =
      mpolyEncodeExps outTs ++ (pEs.drop (out.toNat * P.nvars) ++ eTail) := by
    rw [← hpEsPref, ← List.append_assoc, List.take_append_drop]
  have houtBv : out = BitVec.ofNat 64 outTs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [houtLen, fk_ofNat64 (sh_lt64_of_le_lt56 houtLe hlenLe hlt)]
  have hpack : (WithDom (FmpzMpolyAtCap st p (mpolyCanon P) alloc) dP ⋆
      (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) mRel := by
    rw [← hcanonEq]
    refine fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
      (hs := pCs.take out.toNat) (cTail := pCs.drop out.toNat ++ cTail)
      (eTail := pEs.drop (out.toNat * P.nvars) ++ eTail)
      hcanOut hu32Out hnvLt (by rw [List.length_take_of_le (hpCsLen.symm ▸ houtLe), houtLen])
      (by rw [List.length_take_of_le (hpCsLen.symm ▸ houtLe), List.length_append,
            List.length_drop, hpCsLen, ← Nat.add_assoc, Nat.add_sub_of_le houtLe, hal]) hlt
      (by rw [List.length_append, List.length_drop, het, hpEsLen, List.length_append,
            List.length_drop, hpCsLen, Nat.add_mul, Nat.sub_mul])
      hdenOut hD ?_
    rw [← houtBv, ← hcsSp, ← hesSp]; exact hCtx
  exact ⟨hstL, hstTop, fperm% hpack⟩

theorem mpoly_sort_combine_wp_len01 {st : PoolState} {ar : ArenaState}
    {ctx pool arena p cPtr ePtr : BitVec 64} {P : FmpzMpoly} {alloc : Nat}
    {hs cTail : List (BitVec 64)} {eTail : List (BitVec 32)}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hlenE : ∀ t ∈ P.terms, t.exp.length = P.nvars) (hu32 : mpolyExpsU32 P.terms)
    (hnvLt : P.nvars < 2 ^ 64) (hlen : hs.length = P.terms.length)
    (hal : hs.length + cTail.length = alloc) (hlt : alloc < 2 ^ 56)
    (het : eTail.length = cTail.length * P.nvars)
    (hden : BigIntListDenotes st hs (P.terms.map (·.coeff)))
    (hD : ∀ k, dP k ↔ inRange p 40 k ∨ inRange cPtr (8 * alloc) k ∨
      inRange ePtr (4 * (alloc * P.nvars)) k)
    (hflat : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr (hs ++ cTail) ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆
      (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m)
    (h1 : P.terms.length = 1) :
    ∃ (h0 : BitVec 64) (t0 : MpolyTerm),
      hs = [h0] ∧ P.terms = [t0] ∧ BigInt.Denotes st h0 t0.coeff ∧
      loadVal m i64 p = some cPtr ∧
      loadVal m i64 (cPtr + 0#64 * 8#64) = some h0 ∧
      (h0 = 1#64 → storeOk m i64 (p + 16#64) ∧
        (MpolyCtxPtrs ctx pool arena st ar ⋆
         WithDom (FmpzMpolyAtCap st p (mpolyCanon P) alloc) dP ⋆ R)
        (storeMem m i64 (p + 16#64) 0#64)) ∧
      (h0 ≠ 1#64 →
        (MpolyCtxPtrs ctx pool arena st ar ⋆
         WithDom (FmpzMpolyAtCap st p (mpolyCanon P) alloc) dP ⋆ R) m) := by
  cases hts : P.terms with
  | nil => simp [hts] at h1
  | cons t0 rest =>
    cases rest with
    | cons _ _ => simp [hts] at h1
    | nil =>
      cases hhs : hs with
      | nil => simp [hts, hhs] at hlen
      | cons h0 hrest =>
        cases hrest with
        | cons _ _ => simp [hts, hhs] at hlen
        | nil =>
          have hd0 : BigInt.Denotes st h0 t0.coeff := by rw [hts, hhs] at hden; exact hden.1
          have hldC : loadVal m i64 p = some cPtr := loadVal_cell64 (fperm% hflat)
          have hld0 : loadVal m i64 (cPtr + 0#64 * 8#64) = some h0 := by
            rw [hhs] at hflat
            exact array64_load_idx_mp (m := m) (a := cPtr) (xs := [h0] ++ cTail) (i := 0#64)
              (by simp) (fperm% hflat)
          refine ⟨h0, t0, rfl, rfl, hd0, hldC, hld0, fun h0eq => ?_, fun h0ne => ?_⟩
          · have ht0z : t0.coeff = 0 := (BigInt.Denotes.eq_one_iff hd0).mp h0eq
            have hcanEq : mpolyCanon P = ⟨P.nvars, []⟩ := by
              symm; apply mpolyCombine_eq_canon (nv := P.nvars) (raw := P.terms) (out := [])
              · exact ⟨(fun _ h => by cases h), trivial⟩
              · exact hlenE
              · intro e; rw [hts, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_nil, ht0z]
                split <;> rfl
            obtain ⟨hst, hm'⟩ := store_cell64 (m := m) 0#64
              (fperm% hflat :
                (cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆ _) m)
            refine ⟨hst, ?_⟩
            have hpack : (WithDom (FmpzMpolyAtCap st p (mpolyCanon P) alloc) dP ⋆
                (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) (storeMem m i64 (p + 16#64) 0#64) := by
              rw [hcanEq]
              refine fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
                (hs := []) (cTail := hs ++ cTail) (eTail := mpolyEncodeExps P.terms ++ eTail)
                ⟨(fun _ h => by cases h), trivial⟩ (fun _ h => by cases h) hnvLt rfl
                (by simp [hal]) hlt
                (by rw [List.length_append, mpolyEncodeExps_length hlenE, het,
                      List.length_append, hlen, Nat.add_mul])
                trivial hD ?_
              simp only [List.length_nil, List.nil_append, mpolyEncodeExps_nil]
              fperm hm'
            fperm hpack
          · have ht0nz : t0.coeff ≠ 0 := fun h => h0ne ((BigInt.Denotes.eq_one_iff hd0).mpr h)
            have hcanP : mpolyIsCanonical P := by
              refine ⟨fun u hu => ?_, by rw [hts]; trivial⟩
              rw [hts] at hu; simp only [List.mem_singleton] at hu; rw [hu]
              exact ⟨ht0nz, hlenE t0 (by rw [hts]; exact List.mem_cons_self ..)⟩
            have hcanEq : mpolyCanon P = P := mpolyCanon_of_isCanonical hcanP
            rw [hcanEq]
            have hpack : (WithDom (FmpzMpolyAtCap st p P alloc) dP ⋆
                (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m :=
              fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
                (hs := hs) (cTail := cTail) (eTail := eTail)
                hcanP hu32 hnvLt hlen hal hlt het hden hD (fperm% hflat)
            fperm hpack

@[expose] def MpolyMergeInv (st : PoolState) (nv len left mid right : Nat)
    (srcTs : List MpolyTerm) (dstC dstE : BitVec 64)
    (i j k : Nat) (dstTs : List MpolyTerm) (dstCs : List (BitVec 64)) : Mem 64 → Prop :=
  fun m =>
    left ≤ i ∧ i ≤ mid ∧ mid ≤ j ∧ j ≤ right ∧
    k = left + (i - left) + (j - mid) ∧
    dstTs.length = len ∧ dstCs.length = len ∧
    (∀ t ∈ dstTs, t.exp.length = nv) ∧ mpolyExpsU32 dstTs ∧
    BigIntListDenotes st (dstCs.take k) ((dstTs.take k).map (·.coeff)) ∧
    MpolySliceWeakSorted dstTs left k ∧
    (∀ (hl : left < k) (hkLen : k ≤ dstTs.length),
      (i < mid → ∀ (hiLen : i < srcTs.length),
        mpolyExpCmp (dstTs[k - 1]'(Nat.lt_of_lt_of_le
          (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le left) hl) Nat.zero_lt_one) hkLen)).exp
          (srcTs[i]'hiLen).exp ≠ .lt) ∧
      (j < right → ∀ (hjLen : j < srcTs.length),
        mpolyExpCmp (dstTs[k - 1]'(Nat.lt_of_lt_of_le
          (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le left) hl) Nat.zero_lt_one) hkLen)).exp
          (srcTs[j]'hjLen).exp ≠ .lt)) ∧
    (∀ e, mpolyTermsCoeffAt (dstTs.extract left k) e +
          mpolyTermsCoeffAt (srcTs.extract i mid) e +
          mpolyTermsCoeffAt (srcTs.extract j right) e =
          mpolyTermsCoeffAt (srcTs.extract left right) e) ∧
    (array64 dstC dstCs ⋆ array (t := i32) dstE (mpolyEncodeExps dstTs)) m

theorem mpolyMerge_step_left {st : PoolState} {nv len left mid right i j k : Nat}
    {srcTs dstTs : List MpolyTerm} {srcCs dstCs : List (BitVec 64)} {dstC dstE : BitVec 64}
    {m m' : Mem 64}
    (hmid : mid ≤ len) (hright : right ≤ len) (hsrcLen : srcTs.length = len)
    (hsrcCsLen : srcCs.length = len) (hsrcE : ∀ t ∈ srcTs, t.exp.length = nv)
    (hsrcU : mpolyExpsU32 srcTs) (hsrcDen : BigIntListDenotes st srcCs (srcTs.map (·.coeff)))
    (hwsL : MpolySliceWeakSorted srcTs left mid) (hi : i < mid)
    (hgeJ : ∀ hj : j < right,
      mpolyExpCmp (srcTs[i]'(hsrcLen.symm ▸ Nat.lt_of_lt_of_le hi hmid)).exp
        (srcTs[j]'(hsrcLen.symm ▸ Nat.lt_of_lt_of_le hj hright)).exp ≠ .lt)
    (hinv : MpolyMergeInv st nv len left mid right srcTs dstC dstE i j k dstTs dstCs m)
    (hm' : (array64 dstC (dstCs.set k (srcCs[i]'(hsrcCsLen.symm ▸ Nat.lt_of_lt_of_le hi hmid))) ⋆
      array (t := i32) dstE
        (mpolyEncodeExps (dstTs.set k (srcTs[i]'(hsrcLen.symm ▸ Nat.lt_of_lt_of_le hi hmid)))))
      m') :
    MpolyMergeInv st nv len left mid right srcTs dstC dstE (i + 1) j (k + 1)
      (dstTs.set k (srcTs[i]'(hsrcLen.symm ▸ Nat.lt_of_lt_of_le hi hmid)))
      (dstCs.set k (srcCs[i]'(hsrcCsLen.symm ▸ Nat.lt_of_lt_of_le hi hmid))) m' ∧
    (dstTs.set k (srcTs[i]'(hsrcLen.symm ▸ Nat.lt_of_lt_of_le hi hmid))).take left =
      dstTs.take left ∧
    (dstCs.set k (srcCs[i]'(hsrcCsLen.symm ▸ Nat.lt_of_lt_of_le hi hmid))).take left =
      dstCs.take left := by
  rcases hinv with ⟨hli, him, hmj, hjr, hkEq, hdLen, hdCsLen, hdE, hdU, hdDen, hws, hlast, hcoeff,
        _⟩
  have hiLen : i < len := Nat.lt_of_lt_of_le hi hmid
  have hiS : i < srcTs.length := hsrcLen.symm ▸ hiLen
  have hiC : i < srcCs.length := hsrcCsLen.symm ▸ hiLen
  have hlk : left ≤ k := hkEq.symm ▸ Nat.le_trans (Nat.le_add_right left _) (Nat.le_add_right _ _)
  have hkLtR : k < right := hkEq.symm ▸ sh_merge_k_lt_left hli hi hmj hjr
  have hkLtLen : k < len := Nat.lt_of_lt_of_le hkLtR hright
  have hkD : k < dstTs.length := hdLen.symm ▸ hkLtLen
  have hkC : k < dstCs.length := hdCsLen.symm ▸ hkLtLen
  let ti := srcTs[i]'hiS; let ci := srcCs[i]'hiC
  have htiMem : ti ∈ srcTs := List.getElem_mem _
  have hdci : BigInt.Denotes st ci ti.coeff := by
    have h := BigIntListDenotes.getElem hsrcDen i hiC (by rw [List.length_map]; exact hiS)
    simpa [List.getElem_map] using h
  refine ⟨⟨Nat.le_trans hli (Nat.le_succ i), Nat.succ_le_of_lt hi, hmj, hjr,
      hkEq ▸ sh_merge_k_succ_left hli, by simp [hdLen], by simp [hdCsLen], ?_, ?_,
      ?_, ?_, ?_, ?_, hm'⟩, list_take_set_of_le hlk, list_take_set_of_le hlk⟩
  · intro u hu; exact (list_mem_set_or hu).elim (hdE u) (fun r => r ▸ hsrcE ti htiMem)
  · intro u hu; exact (list_mem_set_or hu).elim (hdU u) (fun r => r ▸ hsrcU ti htiMem)
  · rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hkC),
      List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hkD),
      List.map_append, List.map_cons, List.map_nil, List.getElem_set_self, List.getElem_set_self,
      list_take_set_of_le (Nat.le_refl k), list_take_set_of_le (Nat.le_refl k)]
    exact BigIntListDenotes.append hdDen ⟨hdci, trivial⟩
  · exact mpolySliceWeakSorted_set_append hkD hlk hws
      (fun hlk' => (hlast hlk' (Nat.le_of_lt hkD)).1 hi hiS)
  · intro _ _; refine ⟨fun hi1 _ => ?_, fun hj1 _ => ?_⟩
    · simp only [Nat.add_sub_cancel, List.getElem_set_self]
      exact hwsL i (i + 1) hli (Nat.lt_succ_self i) hi1 (hsrcLen.symm ▸ Nat.lt_of_lt_of_le hi1 hmid)
    · simp only [Nat.add_sub_cancel, List.getElem_set_self]; exact hgeJ hj1
  · intro e
    rw [list_extract_set_append hlk hkD, mpolyTermsCoeffAt_append_singleton]
    have h1 := mpolyTermsCoeffAt_extract_step (ts := srcTs) hi (hsrcLen.symm ▸ hmid) e
    exact sh_int_merge_left h1 (hcoeff e)

theorem mpolyMerge_step_right {st : PoolState} {nv len left mid right i j k : Nat}
    {srcTs dstTs : List MpolyTerm} {srcCs dstCs : List (BitVec 64)} {dstC dstE : BitVec 64}
    {m m' : Mem 64}
    (hmid : mid ≤ len) (hright : right ≤ len) (hsrcLen : srcTs.length = len)
    (hsrcCsLen : srcCs.length = len) (hsrcE : ∀ t ∈ srcTs, t.exp.length = nv)
    (hsrcU : mpolyExpsU32 srcTs) (hsrcDen : BigIntListDenotes st srcCs (srcTs.map (·.coeff)))
    (hwsR : MpolySliceWeakSorted srcTs mid right) (hj : j < right)
    (hgeI : ∀ hi : i < mid,
      mpolyExpCmp (srcTs[j]'(hsrcLen.symm ▸ Nat.lt_of_lt_of_le hj hright)).exp
        (srcTs[i]'(hsrcLen.symm ▸ Nat.lt_of_lt_of_le hi hmid)).exp ≠ .lt)
    (hinv : MpolyMergeInv st nv len left mid right srcTs dstC dstE i j k dstTs dstCs m)
    (hm' : (array64 dstC (dstCs.set k (srcCs[j]'(hsrcCsLen.symm ▸ Nat.lt_of_lt_of_le hj hright))) ⋆
      array (t := i32) dstE
        (mpolyEncodeExps (dstTs.set k (srcTs[j]'(hsrcLen.symm ▸ Nat.lt_of_lt_of_le hj hright)))))
      m') :
    MpolyMergeInv st nv len left mid right srcTs dstC dstE i (j + 1) (k + 1)
      (dstTs.set k (srcTs[j]'(hsrcLen.symm ▸ Nat.lt_of_lt_of_le hj hright)))
      (dstCs.set k (srcCs[j]'(hsrcCsLen.symm ▸ Nat.lt_of_lt_of_le hj hright))) m' ∧
    (dstTs.set k (srcTs[j]'(hsrcLen.symm ▸ Nat.lt_of_lt_of_le hj hright))).take left =
      dstTs.take left ∧
    (dstCs.set k (srcCs[j]'(hsrcCsLen.symm ▸ Nat.lt_of_lt_of_le hj hright))).take left =
      dstCs.take left := by
  rcases hinv with ⟨hli, him, hmj, hjr, hkEq, hdLen, hdCsLen, hdE, hdU, hdDen, hws, hlast, hcoeff,
        _⟩
  have hjLen : j < len := Nat.lt_of_lt_of_le hj hright
  have hjS : j < srcTs.length := hsrcLen.symm ▸ hjLen
  have hjC : j < srcCs.length := hsrcCsLen.symm ▸ hjLen
  have hlk : left ≤ k := hkEq.symm ▸ Nat.le_trans (Nat.le_add_right left _) (Nat.le_add_right _ _)
  have hkLtR : k < right := hkEq.symm ▸ sh_merge_k_lt_right hli him hmj hj
  have hkLtLen : k < len := Nat.lt_of_lt_of_le hkLtR hright
  have hkD : k < dstTs.length := hdLen.symm ▸ hkLtLen
  have hkC : k < dstCs.length := hdCsLen.symm ▸ hkLtLen
  let tj := srcTs[j]'hjS; let cj := srcCs[j]'hjC
  have htjMem : tj ∈ srcTs := List.getElem_mem _
  have hdcj : BigInt.Denotes st cj tj.coeff := by
    have h := BigIntListDenotes.getElem hsrcDen j hjC (by rw [List.length_map]; exact hjS)
    simpa [List.getElem_map] using h
  refine ⟨⟨hli, him, Nat.le_trans hmj (Nat.le_succ j), Nat.succ_le_of_lt hj,
      hkEq ▸ sh_merge_k_succ_right hmj, by simp [hdLen], by simp [hdCsLen], ?_, ?_,
      ?_, ?_, ?_, ?_, hm'⟩, list_take_set_of_le hlk, list_take_set_of_le hlk⟩
  · intro u hu; exact (list_mem_set_or hu).elim (hdE u) (fun r => r ▸ hsrcE tj htjMem)
  · intro u hu; exact (list_mem_set_or hu).elim (hdU u) (fun r => r ▸ hsrcU tj htjMem)
  · rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hkC),
      List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hkD),
      List.map_append, List.map_cons, List.map_nil, List.getElem_set_self, List.getElem_set_self,
      list_take_set_of_le (Nat.le_refl k), list_take_set_of_le (Nat.le_refl k)]
    exact BigIntListDenotes.append hdDen ⟨hdcj, trivial⟩
  · exact mpolySliceWeakSorted_set_append hkD hlk hws
      (fun hlk' => (hlast hlk' (Nat.le_of_lt hkD)).2 hj hjS)
  · intro _ _; refine ⟨fun hi1 _ => ?_, fun hj1 _ => ?_⟩
    · simp only [Nat.add_sub_cancel, List.getElem_set_self]; exact hgeI hi1
    · simp only [Nat.add_sub_cancel, List.getElem_set_self]
      exact hwsR j (j + 1) hmj (Nat.lt_succ_self j) hj1
        (hsrcLen.symm ▸ Nat.lt_of_lt_of_le hj1 hright)
  · intro e
    rw [list_extract_set_append hlk hkD, mpolyTermsCoeffAt_append_singleton]
    have h1 := mpolyTermsCoeffAt_extract_step (ts := srcTs) hj (hsrcLen.symm ▸ hright) e
    exact sh_int_merge_right h1 (hcoeff e)

theorem mpoly_combine_exp_repack_inplace {ePtr : BitVec 64} {nv len out idx : Nat}
    {outTs srcTs : List MpolyTerm} {pEs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hoLtI : out < idx) (hidxLt : idx < len) (hpEsLen : pEs.length = len * nv)
    (hsrcE : ∀ t ∈ srcTs, t.exp.length = nv) (hsrcLen : srcTs.length = len)
    (hpEsPref : pEs.take (out * nv) = mpolyEncodeExps outTs)
    (hdE : pEs.drop (idx * nv) = (mpolyEncodeExps srcTs).drop (idx * nv))
    (hm : (array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv)))
        ((pEs.drop (idx * nv)).take nv) ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (idx * nv)))
        ((pEs.drop (idx * nv)).take nv) ⋆
      array (t := i32) ePtr (pEs.take (out * nv)) ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv + nv)))
        ((pEs.drop (out * nv + nv)).take (idx * nv - (out * nv + nv))) ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (idx * nv + nv)))
        (pEs.drop (idx * nv + nv)) ⋆ R) m) :
    ∃ pEs' : List (BitVec 32),
      pEs'.length = len * nv ∧
      pEs'.take ((out + 1) * nv) = mpolyEncodeExps (outTs ++ [srcTs[idx]'(hsrcLen.symm ▸ hidxLt)]) ∧
      pEs'.drop ((idx + 1) * nv) = (mpolyEncodeExps srcTs).drop ((idx + 1) * nv) ∧
      (array (t := i32) ePtr pEs' ⋆ R) m := by
  have hsumO : out * nv + nv = (out + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hsumI : idx * nv + nv = (idx + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hoffLe : out * nv + nv ≤ idx * nv := hsumO.symm ▸ Nat.mul_le_mul_right nv hoLtI
  have hbI : idx * nv + nv ≤ len * nv := fk_row_le hidxLt
  have hbO : out * nv + nv ≤ len * nv := Nat.le_trans hoffLe (sh_le_of_add_le hbI)
  have htakeLeO : out * nv ≤ pEs.length := hpEsLen.symm ▸ sh_le_of_add_le hbO
  let row := (pEs.drop (idx * nv)).take nv
  have hrowLen : row.length = nv :=
    List.length_take_of_le (by rw [List.length_drop, hpEsLen]; exact sh_le_sub_of_add_le hbI)
  have hidxS : idx < srcTs.length := hsrcLen.symm ▸ hidxLt
  have hrowTi : row = (srcTs[idx]'hidxS).exp.map (BitVec.ofNat 32) := by
    dsimp only [row]; rw [hdE]
    have h := mpolyEncodeExps_row (eTail := []) hsrcE idx hidxS; simpa using h
  let pEs' := pEs.take (out * nv) ++ row ++ pEs.drop (out * nv + nv)
  have hpEs'Len : pEs'.length = len * nv := by
    dsimp only [pEs']
    rw [List.length_append, List.length_append, List.length_take_of_le htakeLeO,
      List.length_drop, hpEsLen, hrowLen, Nat.add_sub_of_le hbO]
  have hRep := array32_slice_repack (a := ePtr) (xs := pEs) (ys := row)
    (off := out * nv) (len := nv) (hpEsLen.symm ▸ hbO) hrowLen
  have hSubOff : idx * nv - (out * nv + nv) + nv ≤ (pEs.drop (out * nv + nv)).length := by
    rw [List.length_drop, hpEsLen]
    have h := Nat.sub_le_sub_right hbI (out * nv + nv)
    rwa [Nat.sub_add_comm hoffLe] at h
  have hSub := array32_slice_focus (a := ePtr + BitVec.ofNat 64 (4 * (out * nv + nv)))
    (xs := pEs.drop (out * nv + nv)) (off := idx * nv - (out * nv + nv)) (len := nv) hSubOff
  have hSubSimp :
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv + nv))) (pEs.drop (out * nv + nv)) =
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (idx * nv))) row ⋆
      (array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv + nv)))
        ((pEs.drop (out * nv + nv)).take (idx * nv - (out * nv + nv))) ⋆
       array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (idx * nv + nv)))
        (pEs.drop (idx * nv + nv))) := by
    rw [hSub, List.drop_drop, List.drop_drop]
    have ha1 : out * nv + nv + (idx * nv - (out * nv + nv)) = idx * nv :=
      Nat.add_sub_of_le hoffLe
    have ha1' : out * nv + nv + (idx * nv - (out * nv + nv) + nv) = idx * nv + nv :=
      sh_add_sub_add_cancel hoffLe
    have ha2 : ePtr + BitVec.ofNat 64 (4 * (out * nv + nv)) +
        BitVec.ofNat 64 (4 * (idx * nv - (out * nv + nv))) =
        ePtr + BitVec.ofNat 64 (4 * (idx * nv)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, sh_add_mul4_eq ha1]
    have ha3 : ePtr + BitVec.ofNat 64 (4 * (out * nv + nv)) +
        BitVec.ofNat 64 (4 * (idx * nv - (out * nv + nv) + nv)) =
        ePtr + BitVec.ofNat 64 (4 * (idx * nv + nv)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, sh_add_mul4_eq ha1']
    rw [ha1, ha2, ha3, ha1']
  have hmA : ((array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv))) row ⋆
      (array (t := i32) ePtr (pEs.take (out * nv)) ⋆
       (array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (idx * nv))) row ⋆
        (array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv + nv)))
          ((pEs.drop (out * nv + nv)).take (idx * nv - (out * nv + nv))) ⋆
         array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (idx * nv + nv)))
          (pEs.drop (idx * nv + nv)))))) ⋆ R) m := fperm% hm
  rw [← hSubSimp, hRep] at hmA
  refine ⟨pEs', hpEs'Len, ?_, ?_, hmA⟩
  · dsimp only [pEs']
    rw [← hsumO, List.take_left' (by
      rw [List.length_append, List.length_take_of_le htakeLeO, hrowLen]),
      hpEsPref, hrowTi, mpolyEncodeExps_append]
    simp [mpolyEncodeExps]
  · dsimp only [pEs']
    have hprefEq : (pEs.take (out * nv) ++ row).length = out * nv + nv := by
      rw [List.length_append, List.length_take_of_le htakeLeO, hrowLen]
    have hprefLe : (pEs.take (out * nv) ++ row).length ≤ (idx + 1) * nv := by
      rw [hprefEq, hsumO]; exact Nat.mul_le_mul_right nv (Nat.le_of_lt (Nat.succ_lt_succ hoLtI))
    rw [List.drop_append, List.drop_eq_nil_of_le hprefLe, List.nil_append, List.drop_drop,
      hprefEq, Nat.add_sub_of_le (hprefEq ▸ hprefLe)]
    have h1 := congrArg (List.drop nv) hdE
    simp only [List.drop_drop, hsumI] at h1; exact h1

theorem mpoly_combine_exp_repack_disj {ePtr te : BitVec 64} {nv len out idx : Nat}
    {outTs srcTs : List MpolyTerm} {pEs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hoLeI : out ≤ idx) (hidxLt : idx < len) (hpEsLen : pEs.length = len * nv)
    (hsrcE : ∀ t ∈ srcTs, t.exp.length = nv) (hsrcLen : srcTs.length = len)
    (hpEsPref : pEs.take (out * nv) = mpolyEncodeExps outTs)
    (hm : (array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv)))
        (((mpolyEncodeExps srcTs).drop (idx * nv)).take nv) ⋆
      array (t := i32) ePtr (pEs.take (out * nv)) ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv + nv))) (pEs.drop (out * nv + nv)) ⋆
      array (t := i32) (te + BitVec.ofNat 64 (4 * (idx * nv)))
        (((mpolyEncodeExps srcTs).drop (idx * nv)).take nv) ⋆
      array (t := i32) te ((mpolyEncodeExps srcTs).take (idx * nv)) ⋆
      array (t := i32) (te + BitVec.ofNat 64 (4 * (idx * nv + nv)))
        ((mpolyEncodeExps srcTs).drop (idx * nv + nv)) ⋆ R) m) :
    ∃ pEs' : List (BitVec 32),
      pEs'.length = len * nv ∧
      pEs'.take ((out + 1) * nv) = mpolyEncodeExps (outTs ++ [srcTs[idx]'(hsrcLen.symm ▸ hidxLt)]) ∧
      (array (t := i32) ePtr pEs' ⋆ array (t := i32) te (mpolyEncodeExps srcTs) ⋆ R) m := by
  have hsumO : out * nv + nv = (out + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hsrcEsLen : (mpolyEncodeExps srcTs).length = len * nv := by
    rw [mpolyEncodeExps_length hsrcE, hsrcLen]
  have hbO : out * nv + nv ≤ len * nv := fk_row_le (Nat.lt_of_le_of_lt hoLeI hidxLt)
  have hbI : idx * nv + nv ≤ len * nv := fk_row_le hidxLt
  have htakeLeO : out * nv ≤ pEs.length := hpEsLen.symm ▸ sh_le_of_add_le hbO
  let row := ((mpolyEncodeExps srcTs).drop (idx * nv)).take nv
  have hrowLen : row.length = nv :=
    List.length_take_of_le (by rw [List.length_drop, hsrcEsLen]; exact sh_le_sub_of_add_le hbI)
  have hidxS : idx < srcTs.length := hsrcLen.symm ▸ hidxLt
  have hrowTi : row = (srcTs[idx]'hidxS).exp.map (BitVec.ofNat 32) := by
    have h := mpolyEncodeExps_row (eTail := []) hsrcE idx hidxS; simpa using h
  have hFocS := array32_slice_focus (a := te) (xs := mpolyEncodeExps srcTs)
    (off := idx * nv) (len := nv) (hsrcEsLen.symm ▸ hbI)
  have hRepP := array32_slice_repack (a := ePtr) (xs := pEs) (ys := row)
    (off := out * nv) (len := nv) (hpEsLen.symm ▸ hbO) hrowLen
  have hmA : ((array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv))) row ⋆
      (array (t := i32) ePtr (pEs.take (out * nv)) ⋆
       array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv + nv)))
         (pEs.drop (out * nv + nv)))) ⋆
      ((array (t := i32) (te + BitVec.ofNat 64 (4 * (idx * nv))) row ⋆
        (array (t := i32) te ((mpolyEncodeExps srcTs).take (idx * nv)) ⋆
         array (t := i32) (te + BitVec.ofNat 64 (4 * (idx * nv + nv)))
           ((mpolyEncodeExps srcTs).drop (idx * nv + nv)))) ⋆ R)) m := fperm% hm
  rw [hRepP, ← hFocS] at hmA
  let pEs' := pEs.take (out * nv) ++ row ++ pEs.drop (out * nv + nv)
  refine ⟨pEs', by dsimp only [pEs']; rw [List.length_append, List.length_append,
      List.length_take_of_le htakeLeO, List.length_drop, hpEsLen, hrowLen,
      Nat.add_sub_of_le hbO], ?_, fperm% hmA⟩
  dsimp only [pEs']
  rw [← hsumO, List.take_left' (by
    rw [List.length_append, List.length_take_of_le htakeLeO, hrowLen]),
    hpEsPref, hrowTi, mpolyEncodeExps_append]
  simp [mpolyEncodeExps]

theorem mpoly_combine_cancel_pure {st stl1 : PoolState} {nv len out idx : Nat}
    {outTs srcTs : List MpolyTerm} {pCs : List (BitVec 64)} {pEs : List (BitVec 32)}
    (hExtL1 : st.Extends stl1) (hoPos : 0 < out) (_hoLe : out ≤ idx) (hidxLt : idx < len)
    (houtLen : outTs.length = out) (hpCsLen : pCs.length = len) (hsrcLen : srcTs.length = len)
    (hcanOut : mpolyIsCanonical ⟨nv, outTs⟩) (hu32Out : mpolyExpsU32 outTs)
    (hdenOut : BigIntListDenotes st (pCs.take out) (outTs.map (·.coeff)))
    (hpEsPref : pEs.take (out * nv) = mpolyEncodeExps outTs)
    (hcoeffInv : ∀ e, mpolyTermsCoeffAt outTs e + mpolyTermsCoeffAt (srcTs.drop idx) e =
      mpolyTermsCoeffAt srcTs e)
    (hsrcSorted : MpolySliceWeakSorted srcTs 0 len)
    (hexpEq : (outTs[out - 1]'(houtLen.symm ▸ Nat.sub_lt hoPos Nat.zero_lt_one)).exp =
      (srcTs[idx]'(hsrcLen.symm ▸ hidxLt)).exp)
    (hsum0 : (outTs[out - 1]'(houtLen.symm ▸ Nat.sub_lt hoPos Nat.zero_lt_one)).coeff +
      (srcTs[idx]'(hsrcLen.symm ▸ hidxLt)).coeff = 0) :
    outTs.dropLast.length = out - 1 ∧
    mpolyIsCanonical ⟨nv, outTs.dropLast⟩ ∧
    mpolyExpsU32 outTs.dropLast ∧
    BigIntListDenotes stl1 (pCs.take (out - 1)) (outTs.dropLast.map (·.coeff)) ∧
    pEs.take ((out - 1) * nv) = mpolyEncodeExps outTs.dropLast ∧
    (∀ e, mpolyTermsCoeffAt outTs.dropLast e + mpolyTermsCoeffAt (srcTs.drop (idx + 1)) e =
      mpolyTermsCoeffAt srcTs e) ∧
    (∀ (ho1 : 0 < out - 1) (hi1 : idx + 1 < len),
      mpolyExpCmp
        (outTs.dropLast[out - 1 - 1]'(by
          rw [List.length_dropLast, houtLen]; exact Nat.sub_lt ho1 Nat.zero_lt_one)).exp
        (srcTs[idx + 1]'(hsrcLen.symm ▸ hi1)).exp ≠ .lt) := by
  let _ := hpCsLen
  have houtNe : outTs ≠ [] := List.ne_nil_of_length_pos (houtLen.symm ▸ hoPos)
  have hidxS : idx < srcTs.length := hsrcLen.symm ▸ hidxLt
  have houtM1 : out - 1 < outTs.length := houtLen.symm ▸ Nat.sub_lt hoPos Nat.zero_lt_one
  have houtSplit : outTs = outTs.dropLast ++ [outTs[out - 1]'houtM1] := by
    have h := list_dropLast_append_last houtNe; simpa [houtLen] using h.symm
  have hsrcDrop : srcTs.drop idx = (srcTs[idx]'hidxS) :: srcTs.drop (idx + 1) :=
    List.drop_eq_getElem_cons hidxS
  refine ⟨by rw [List.length_dropLast, houtLen], mpolyIsCanonical_dropLast hcanOut,
    fun u hu => hu32Out u (List.dropLast_subset outTs hu), ?_, ?_, ?_, ?_⟩
  · have h1 := BigIntListDenotes.take (out - 1) (BigIntListDenotes.mono hExtL1 hdenOut)
    rw [List.take_take, Nat.min_eq_left (Nat.sub_le _ _), ← List.map_take,
      show outTs.take (out - 1) = outTs.dropLast by rw [List.dropLast_eq_take, houtLen]] at h1
    exact h1
  · have h1 := congrArg (List.take ((out - 1) * nv)) hpEsPref
    rw [List.take_take, Nat.min_eq_left (Nat.mul_le_mul_right nv (Nat.sub_le _ _))] at h1
    have h2 : (mpolyEncodeExps outTs).take ((out - 1) * nv) = mpolyEncodeExps outTs.dropLast := by
      have h3 := congrArg (fun l => (mpolyEncodeExps l).take ((out - 1) * nv)) houtSplit
      rw [h3, mpolyEncodeExps_append, List.take_left']
      rw [mpolyEncodeExps_length (fun u hu => (hcanOut.1 u (List.dropLast_subset outTs hu)).2),
        List.length_dropLast, houtLen]
    rw [h1, h2]
  · intro e; have hc := hcoeffInv e
    rw [houtSplit, hsrcDrop, mpolyTermsCoeffAt_append_singleton, mpolyTermsCoeffAt_cons,
      hexpEq] at hc
    by_cases he : (srcTs[idx]'hidxS).exp = e
    · simp only [he, ↓reduceIte] at hc; exact sh_int_cancel_zero hc hsum0
    · simp only [he, ↓reduceIte] at hc; exact sh_int_cancel_skip hc
  · intro ho1 hi1
    have hgt1 : 1 < outTs.length := houtLen.symm ▸ Nat.lt_of_sub_pos ho1
    have hlt2 := mpolyTermsSorted_getElem_lt hcanOut.2 (outTs.length - 2) (outTs.length - 1)
      (sh_sub2_lt hgt1) (Nat.sub_lt (houtLen.symm ▸ hoPos) Nat.zero_lt_one)
    have hge2 := hsrcSorted idx (idx + 1) (Nat.zero_le _) (Nat.lt_succ_self _) hi1
      (hsrcLen.symm ▸ hi1)
    have h1 : (outTs.dropLast[out - 1 - 1]'(by
        rw [List.length_dropLast, houtLen]; exact Nat.sub_lt ho1 Nat.zero_lt_one)).exp =
        (outTs[outTs.length - 2]'(sh_sub2_lt_self hgt1)).exp := by
      rw [List.getElem_dropLast]; congr 2; rw [houtLen, sh_sub1_sub1]
    rw [h1]
    have h2 : mpolyExpCmp (outTs[outTs.length - 2]'(sh_sub2_lt_self hgt1)).exp
        (srcTs[idx]'hidxS).exp = .gt := by
      rw [← hexpEq]; simpa [houtLen] using hlt2
    rw [mpolyExpCmp_gt_ge_trans h2 (mpolyExpCmp_ge_of_ne_lt hge2)]; decide

theorem mpoly_combine_update_pure {st stl1 : PoolState} {nv len out idx : Nat}
    {sH : BitVec 64} {outTs srcTs : List MpolyTerm} {pCs : List (BitVec 64)}
    {pEs : List (BitVec 32)}
    (hExtL1 : st.Extends stl1) (hoPos : 0 < out) (_hoLe : out ≤ idx) (hidxLt : idx < len)
    (houtLen : outTs.length = out) (hpCsLen : pCs.length = len) (hsrcLen : srcTs.length = len)
    (hcanOut : mpolyIsCanonical ⟨nv, outTs⟩) (hu32Out : mpolyExpsU32 outTs)
    (hdenOut : BigIntListDenotes st (pCs.take out) (outTs.map (·.coeff)))
    (hpEsPref : pEs.take (out * nv) = mpolyEncodeExps outTs)
    (hcoeffInv : ∀ e, mpolyTermsCoeffAt outTs e + mpolyTermsCoeffAt (srcTs.drop idx) e =
      mpolyTermsCoeffAt srcTs e)
    (hsrcSorted : MpolySliceWeakSorted srcTs 0 len)
    (hexpEq : (outTs[out - 1]'(houtLen.symm ▸ Nat.sub_lt hoPos Nat.zero_lt_one)).exp =
      (srcTs[idx]'(hsrcLen.symm ▸ hidxLt)).exp)
    (hds : BigInt.Denotes stl1 sH
      ((outTs[out - 1]'(houtLen.symm ▸ Nat.sub_lt hoPos Nat.zero_lt_one)).coeff +
        (srcTs[idx]'(hsrcLen.symm ▸ hidxLt)).coeff))
    (hsumNz : (outTs[out - 1]'(houtLen.symm ▸ Nat.sub_lt hoPos Nat.zero_lt_one)).coeff +
      (srcTs[idx]'(hsrcLen.symm ▸ hidxLt)).coeff ≠ 0) :
    let tNew : MpolyTerm :=
      ⟨(outTs[out - 1]'(houtLen.symm ▸ Nat.sub_lt hoPos Nat.zero_lt_one)).coeff +
        (srcTs[idx]'(hsrcLen.symm ▸ hidxLt)).coeff,
       (outTs[out - 1]'(houtLen.symm ▸ Nat.sub_lt hoPos Nat.zero_lt_one)).exp⟩
    let outTs' := outTs.dropLast ++ [tNew]
    outTs'.length = out ∧
    mpolyIsCanonical ⟨nv, outTs'⟩ ∧ mpolyExpsU32 outTs' ∧
    BigIntListDenotes stl1 ((pCs.set (out - 1) sH).take out) (outTs'.map (·.coeff)) ∧
    pEs.take (out * nv) = mpolyEncodeExps outTs' ∧
    (∀ e, mpolyTermsCoeffAt outTs' e + mpolyTermsCoeffAt (srcTs.drop (idx + 1)) e =
      mpolyTermsCoeffAt srcTs e) ∧
    (∀ (hi1 : idx + 1 < len),
      mpolyExpCmp (outTs'[out - 1]'(by simp [outTs', List.length_dropLast, houtLen])).exp
        (srcTs[idx + 1]'(hsrcLen.symm ▸ hi1)).exp ≠ .lt) := by
  let _ := hpCsLen
  have houtNe : outTs ≠ [] := List.ne_nil_of_length_pos (houtLen.symm ▸ hoPos)
  have hidxS : idx < srcTs.length := hsrcLen.symm ▸ hidxLt
  have houtM1 : out - 1 < outTs.length := houtLen.symm ▸ Nat.sub_lt hoPos Nat.zero_lt_one
  have houtSplit : outTs = outTs.dropLast ++ [outTs[out - 1]'houtM1] := by
    have h := list_dropLast_append_last houtNe; simpa [houtLen] using h.symm
  have hsrcDrop : srcTs.drop idx = (srcTs[idx]'hidxS) :: srcTs.drop (idx + 1) :=
    List.drop_eq_getElem_cons hidxS
  let tNew : MpolyTerm :=
    ⟨(outTs[out - 1]'houtM1).coeff + (srcTs[idx]'hidxS).coeff, (outTs[out - 1]'houtM1).exp⟩
  dsimp only
  refine ⟨by rw [List.length_append, List.length_dropLast, List.length_singleton, houtLen,
      Nat.sub_add_cancel hoPos],
    by simpa [houtLen] using mpolyIsCanonical_replaceLast houtNe hcanOut hsumNz, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hu32Out u (List.dropLast_subset outTs h1)
    · simp only [List.mem_singleton] at h2; subst h2
      exact hu32Out (outTs[out - 1]'houtM1) (List.getElem_mem _)
  · have hpref0 := BigIntListDenotes.take (out - 1) (BigIntListDenotes.mono hExtL1 hdenOut)
    rw [List.take_take, Nat.min_eq_left (Nat.sub_le _ _), ← List.map_take,
      show outTs.take (out - 1) = outTs.dropLast by rw [List.dropLast_eq_take, houtLen]] at hpref0
    have htk : (pCs.set (out - 1) sH).take out = pCs.take (out - 1) ++ [sH] := by
      have houtP : out - 1 < (pCs.set (out - 1) sH).length := by
        rw [List.length_set, hpCsLen]
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hoPos Nat.zero_lt_one)
          (Nat.le_of_lt (Nat.lt_of_le_of_lt _hoLe hidxLt))
      have h := List.take_succ_eq_append_getElem (l := pCs.set (out - 1) sH) (i := out - 1) houtP
      rw [Nat.sub_add_cancel hoPos, List.getElem_set_self, list_take_set_of_le (Nat.le_refl _)] at h
      exact h
    rw [htk, show (outTs.dropLast ++ [tNew]).map (·.coeff) =
        outTs.dropLast.map (·.coeff) ++ [tNew.coeff] by simp]
    exact BigIntListDenotes.append hpref0 ⟨hds, trivial⟩
  · have hencEq : mpolyEncodeExps outTs = mpolyEncodeExps (outTs.dropLast ++ [tNew]) := by
      have h1 := congrArg mpolyEncodeExps houtSplit
      rw [h1, mpolyEncodeExps_append, mpolyEncodeExps_append]; rfl
    rw [hpEsPref, hencEq]
  · intro e; have hc := hcoeffInv e
    rw [houtSplit, hsrcDrop, mpolyTermsCoeffAt_append_singleton, mpolyTermsCoeffAt_cons,
      hexpEq] at hc
    rw [mpolyTermsCoeffAt_append_singleton, hexpEq]
    by_cases he : (srcTs[idx]'hidxS).exp = e
    · simp only [he, ↓reduceIte] at hc ⊢; exact sh_int_upd_hit hc
    · simp only [he, ↓reduceIte] at hc ⊢; exact sh_int_upd_skip hc
  · intro hi1
    have hge2 := hsrcSorted idx (idx + 1) (Nat.zero_le _) (Nat.lt_succ_self _) hi1
      (hsrcLen.symm ▸ hi1)
    have h1 : ((outTs.dropLast ++ [tNew])[out - 1]'(by
        simp [List.length_dropLast, houtLen])).exp = (srcTs[idx]'hidxS).exp := by
      rw [List.getElem_append_right (by rw [List.length_dropLast, houtLen]; exact Nat.le_refl _)]
      simp [List.length_dropLast, houtLen, tNew, hexpEq]
    rw [h1]; exact hge2

theorem mpoly_sort_alloc_te_pack {arena tc te : BitVec 64} {ar : ArenaState}
    {len nv : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (_hlen : 2 ≤ len) (_hnvGt0 : 0 < nv) (hteReqLt : 4 * (len * nv) < 2 ^ 64)
    (hExt1 : ar.clearRetired.Extends (ar.clearRetired.bump (8 * len)))
    (htcEq : tc = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hteEq : te = ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * len))
    (hwf2b : ((ar.clearRetired.bump (8 * len)).bump (((4 * (len * nv) + 7) / 8) * 8)).Wf)
    (hExt12b : (ar.clearRetired.bump (8 * len)).Extends
      ((ar.clearRetired.bump (8 * len)).bump (((4 * (len * nv) + 7) / 8) * 8)))
    (hm : (FlintArenaAt arena
        ((ar.clearRetired.bump (8 * len)).bump (((4 * (len * nv) + 7) / 8) * 8)) ⋆
      region te (((4 * (len * nv) + 7) / 8) * 8) ⋆ R) m) :
    ∃ (ar2 : ArenaState) (teWs : List (BitVec 32)),
      ar2.Wf ∧ ar.clearRetired.Extends ar2 ∧ teWs.length = len * nv ∧
      ar.clearRetired.Conserves ar2 (fun _ => False)
        (fun k => inRange tc (8 * len) k ∨ inRange te (4 * (len * nv)) k) ∧
      (FlintArenaAt arena ar2 ⋆ array (t := i32) te teWs ⋆ R) m := by
  let ar1 := ar.clearRetired.bump (8 * len)
  let teReq := 4 * (len * nv)
  let teAl := ((teReq + 7) / 8) * 8
  have hge : teReq ≤ teAl := sh_align8_ge teReq
  have hteAlLe : teAl ≤ 2 ^ 64 := sh_align8_mul4_le64 hteReqLt
  have hpadSum : teReq + (teAl - teReq) = teAl := Nat.add_sub_of_le hge
  have hsp : region te teAl =
      region te teReq ⋆ region (te + BitVec.ofNat 64 teReq) (teAl - teReq) := by
    simpa [hpadSum] using region_split (a := te) (n1 := teReq) (n2 := teAl - teReq)
      (hpadSum.symm ▸ hteAlLe)
  have hmSp := hm; rw [hsp] at hmSp
  have hAbsPad := arena_absorb_region (Nat.le_trans (Nat.sub_le teAl teReq) hteAlLe)
    (fperm% hmSp : (FlintArenaAt arena (ar1.bump teAl) ⋆
      region (te + BitVec.ofNat 64 teReq) (teAl - teReq) ⋆ _) m)
  let ar2 := (ar1.bump teAl).retire (inRange (te + BitVec.ofNat 64 teReq) (teAl - teReq))
  have hwf2 : ar2.Wf := ArenaState.Wf.retire hwf2b
  have hExt12 : ar1.Extends ar2 := ArenaState.Extends.trans hExt12b (ArenaState.Extends.retire _ _)
  obtain ⟨teWs, hteWsLen, hmA⟩ := region_to_array32_sep (n := len * nv) (Nat.le_of_lt hteReqLt)
    (fperm% hAbsPad : (region te (4 * (len * nv)) ⋆ _) m)
  have hCons02 : ar.clearRetired.Conserves ar2 (fun _ => False)
      (fun k => inRange tc (8 * len) k ∨ inRange te (4 * (len * nv)) k) := by
    intro k
    have hdlt1 : ar.clearRetired.Delta ar1 k ↔ inRange tc (8 * len) k := by
      rw [htcEq]; simp [ar1, ArenaState.clearRetired, ArenaState.bump, ArenaState.Delta]
    have hdlt12 : ar1.Delta ar2 k ↔
        inRange te teReq k ∨ inRange (te + BitVec.ofNat 64 teReq) (teAl - teReq) k := by
      have h1 : ar1.Delta ar2 k ↔ inRange te teAl k := by
        rw [hteEq]; simp [ar2, ar1, ArenaState.clearRetired, ArenaState.retire, ArenaState.bump,
          ArenaState.Delta]
      have hadd := inRange_add_iff (a := te) (k := k) (n1 := teReq) (n2 := teAl - teReq)
        (hpadSum.symm ▸ hteAlLe)
      rw [hpadSum] at hadd; exact h1.trans hadd
    have hdlt02 := ArenaState.Delta.trans hExt1 hExt12 hwf2 k
    dsimp only [ar2, ar1, ArenaState.clearRetired, ArenaState.retire, ArenaState.bump, teReq]
      at hdlt1 hdlt12 hdlt02 ⊢
    simp only [false_or] at hdlt1 hdlt12 hdlt02 ⊢
    exact sh_conserves_alloc_te hdlt1 hdlt12 hdlt02
  exact ⟨ar2, teWs, hwf2, ArenaState.Extends.trans hExt1 hExt12, hteWsLen, hCons02, fperm% hmA⟩

@[expose] def MpolySortTail (ctx pool arena p cPtr ePtr : BitVec 64)
    (st : PoolState) (ar arF : ArenaState) (len alloc nv : Nat)
    (cTail : List (BitVec 64)) (eTail : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
  FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
  cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
  cell64 (p + 16#64) (BitVec.ofNat 64 len) ⋆
  cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
  cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
  array64 (cPtr + BitVec.ofNat 64 (8 * len)) cTail ⋆
  array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (len * nv))) eTail ⋆ R


end

end LeanQbe.T.Examples.Flint.Proofs
