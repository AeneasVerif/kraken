/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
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
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Pure Merge-Sort & Combine Math Helpers -/

@[expose] def MpolySliceWeakSorted (ts : List MpolyTerm) (lo hi : Nat) : Prop :=
  ∀ u v, lo ≤ u → (huv : u < v) → v < hi → (hv : v < ts.length) →
    mpolyExpCmp (ts[u]'(by omega)).exp (ts[v]'hv).exp ≠ .lt

@[expose] def MpolyRunsSorted (ts : List MpolyTerm) (w : Nat) : Prop :=
  ∀ b, MpolySliceWeakSorted ts (b * w) (min ((b + 1) * w) ts.length)

theorem mpolyRunsSorted_one (ts : List MpolyTerm) : MpolyRunsSorted ts 1 := by
  intro b u v hu huv hv _; omega

theorem mpolySliceWeakSorted_empty (ts : List MpolyTerm) (lo : Nat) :
    MpolySliceWeakSorted ts lo lo := by
  intro u v hu huv hv _; omega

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
    (hlast : lo < k → mpolyExpCmp (ts[k - 1]'(by omega)).exp t.exp ≠ .lt) :
    MpolySliceWeakSorted (ts.set k t) lo (k + 1) := by
  intro u v hu huv hv hvlen
  by_cases hvk : v < k
  · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    exact hws u v hu huv hvk (by omega)
  · have hveq : v = k := by omega
    simp only [hveq, List.getElem_set_self]
    rw [List.getElem_set_ne (by omega)]
    have hlok : lo < k := by omega
    by_cases huk : u = k - 1
    · simp only [huk]; exact hlast hlok
    · exact mpolyExpCmp_ne_lt_of_ge (mpolyExpCmp_ge_trans
        (mpolyExpCmp_ge_of_ne_lt (hws u (k - 1) hu (by omega) (by omega) (by omega)))
        (mpolyExpCmp_ge_of_ne_lt (hlast hlok)))

theorem mpolySliceWeakSorted_take_eq {ts1 ts2 : List MpolyTerm} {lo hi : Nat}
    (hhi : hi ≤ ts1.length) (heq : ts1.take hi = ts2.take hi)
    (hws : MpolySliceWeakSorted ts1 lo hi) :
    MpolySliceWeakSorted ts2 lo hi := by
  intro u v hu huv hv hv2
  have h1u : ts1[u]'(by omega) = ts2[u]'(by omega) := by
    have h := congrArg (·[u]?) heq
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have h1v : ts1[v]'(by omega) = ts2[v]'hv2 := by
    have h := congrArg (·[v]?) heq
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hv2] at h
    exact Option.some.inj h
  rw [← h1u, ← h1v]; exact hws u v hu huv hv (by omega)

theorem list_extract_empty {α : Type} (xs : List α) (i : Nat) :
    xs.extract i i = [] := by simp [List.extract]

theorem list_extract_split {α : Type} (xs : List α) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    xs.extract a b ++ xs.extract b c = xs.extract a c := by
  simp only [List.extract]
  have h1 : b - a + (c - b) = c - a := by omega
  have h2 : (xs.drop a).drop (b - a) = xs.drop b := by rw [List.drop_drop]; congr 1; omega
  rw [← h1, List.take_add, h2]

theorem list_extract_succ_left {α : Type} {xs : List α} {a b : Nat}
    (hab : a < b) (hb : b ≤ xs.length) :
    xs.extract a b = (xs[a]'(by omega)) :: xs.extract (a + 1) b := by
  rw [(list_extract_split xs (Nat.le_succ a) hab).symm]
  have h2 : xs.extract a (a + 1) = [xs[a]'(by omega)] := by
    simp only [List.extract, Nat.add_sub_cancel_left]
    rw [List.drop_eq_getElem_cons (by omega)]; rfl
  rw [h2, List.singleton_append]

theorem list_extract_set_append {α : Type} {xs : List α} {lo k : Nat} {v : α}
    (hlo : lo ≤ k) (hk : k < xs.length) :
    (xs.set k v).extract lo (k + 1) = xs.extract lo k ++ [v] := by
  rw [(list_extract_split (xs.set k v) hlo (Nat.le_succ k)).symm]
  have h2 : (xs.set k v).extract lo k = xs.extract lo k := by
    apply List.ext_getElem (by simp [List.extract, List.length_set])
    intro idx hi1 _
    simp only [List.extract, List.getElem_take, List.getElem_drop]
    have hne : k ≠ lo + idx := by
      simp only [List.extract, List.length_take, List.length_drop, List.length_set] at hi1
      omega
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
  have hi : i < n := by simp only [List.length_take, List.length_set] at hi1; omega
  have hne : k ≠ i := by omega
  simp [List.getElem_set_ne hne]

theorem mpolyTermsCoeffAt_extract_step {ts : List MpolyTerm} {a b : Nat}
    (hab : a < b) (hb : b ≤ ts.length) (e : MpolyExp) :
    mpolyTermsCoeffAt (ts.extract a b) e =
      (if (ts[a]'(by omega)).exp = e then (ts[a]'(by omega)).coeff else 0) +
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
    l.dropLast ++ [l[l.length - 1]'(Nat.sub_lt (list_length_pos_of_ne_nil h) (by omega))] = l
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
      mpolyExpCmp (ts[i]'(by omega)).exp (ts[j]'hj).exp = .gt
  | [], _, _, _, _, hj => by simp at hj
  | a :: rest, hs, 0, j + 1, _, hj =>
    mpolyTermsSorted_head_gt hs (rest[j]'(by simp at hj; omega)) (List.getElem_mem _)
  | _ :: rest, hs, i + 1, j + 1, hij, hj =>
    mpolyTermsSorted_getElem_lt (mpolyTermsSorted_tail hs) i j (by omega) (by simp at hj; omega)

theorem mpolyIsCanonical_append_term {nv : Nat} {ts : List MpolyTerm} {t : MpolyTerm}
    (hcan : mpolyIsCanonical ⟨nv, ts⟩) (htNz : t.coeff ≠ 0) (htLen : t.exp.length = nv)
    (hgt : ∀ hne : ts ≠ [],
      mpolyExpCmp (ts[ts.length - 1]'(Nat.sub_lt (list_length_pos_of_ne_nil hne) (by omega))).exp
        t.exp = .gt) :
    mpolyIsCanonical ⟨nv, ts ++ [t]⟩ := by
  refine ⟨?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hcan.1 u h1
    · simp only [List.mem_singleton] at h2; subst h2; exact ⟨htNz, htLen⟩
  · have hsort : ∀ (l : List MpolyTerm), mpolyTermsSorted l →
        (∀ hne : l ≠ [],
          mpolyExpCmp (l[l.length - 1]'(Nat.sub_lt (list_length_pos_of_ne_nil hne)
            (by omega))).exp t.exp = .gt) →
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
    let last := ts[ts.length - 1]'(Nat.sub_lt (list_length_pos_of_ne_nil hne) (by omega))
    mpolyIsCanonical ⟨nv, ts.dropLast ++ [⟨c', last.exp⟩]⟩ := by
  intro last
  have hlastMem : last ∈ ts := List.getElem_mem _
  refine mpolyIsCanonical_append_term (mpolyIsCanonical_dropLast hcan) hcNz (hcan.1 last hlastMem).2
    (fun hdlNe => ?_)
  have hlenPos : 1 < ts.length := by
    have hdlPos := list_length_pos_of_ne_nil hdlNe
    rw [List.length_dropLast] at hdlPos; omega
  have hdlElem : ts.dropLast[ts.dropLast.length - 1]'(Nat.sub_lt (list_length_pos_of_ne_nil hdlNe)
      (by omega)) = ts[ts.length - 2]'(by omega) := by
    rw [List.getElem_dropLast]; congr 1; rw [List.length_dropLast]; omega
  rw [hdlElem]
  have hsortTs : mpolyTermsSorted ts := hcan.2
  exact mpolyTermsSorted_getElem_lt hsortTs (ts.length - 2) (ts.length - 1) (by omega) (by omega)

theorem mpolyEncodeExps_set_row {nv : Nat} {ts : List MpolyTerm} {k : Nat} {t : MpolyTerm}
    (hlen : ∀ u ∈ ts, u.exp.length = nv) (hk : k < ts.length) :
    mpolyEncodeExps (ts.set k t) =
      (mpolyEncodeExps ts).take (k * nv) ++ t.exp.map (BitVec.ofNat 32) ++
      (mpolyEncodeExps ts).drop (k * nv + nv) := by
  have hts : ts = ts.take k ++ [ts[k]'hk] ++ ts.drop (k + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hk,
      List.take_append_drop]
  have hset : ts.set k t = ts.take k ++ [t] ++ ts.drop (k + 1) := by
    apply List.ext_getElem
    · simp only [List.length_set, List.length_append, List.length_take_of_le (Nat.le_of_lt hk),
        List.length_singleton, List.length_drop]; omega
    · intro i hi1 _
      by_cases hik : i < k
      · rw [List.getElem_set_ne (by omega)]
        rw [List.getElem_append_left (by simp [List.length_take_of_le (Nat.le_of_lt hk)]; omega)]
        rw [List.getElem_append_left (by simp [List.length_take_of_le (Nat.le_of_lt hk)]; omega)]
        simp
      · by_cases hiek : i = k
        · subst hiek; rw [List.getElem_set_self]
          rw [List.getElem_append_left (by simp [List.length_take_of_le (Nat.le_of_lt hk)])]
          rw [List.getElem_append_right (by simp [List.length_take_of_le (Nat.le_of_lt hk)])]
          simp [List.length_take_of_le (Nat.le_of_lt hk)]
        · rw [List.getElem_set_ne (by omega)]
          rw [List.getElem_append_right
            (by simp [List.length_take_of_le (Nat.le_of_lt hk)]; omega)]
          simp only [List.length_append, List.length_take_of_le (Nat.le_of_lt hk),
            List.length_singleton, List.getElem_drop]
          congr 1; omega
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
    have hnvLe : nv ≤ es.length := by rw [hlen, Nat.add_mul, Nat.one_mul]; omega
    have hdropLen : (es.drop nv).length = k * nv := by
      rw [List.length_drop, hlen, Nat.add_mul, Nat.one_mul]; omega
    obtain ⟨ihLen, ihE, ihU, ihEnc⟩ := mpolyDecodeDummyTerms_props nv k (es.drop nv) hdropLen
    refine ⟨by simp [mpolyDecodeDummyTerms, ihLen], fun t ht => ?_, fun t ht => ?_, ?_⟩
    · simp only [mpolyDecodeDummyTerms, List.mem_cons] at ht
      rcases ht with rfl | hr
      · simp; omega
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
  have hsum : k * nv + nv = (k + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hbound : k * nv + nv ≤ (mpolyEncodeExps ts).length := by
    rw [hencLen, hsum]; exact Nat.mul_le_mul_right nv hk
  have hrep := array32_slice_repack (a := ePtr) (xs := mpolyEncodeExps ts)
    (ys := t.exp.map (BitVec.ofNat 32)) (off := k * nv) (len := nv) hbound (by simp [htLen])
  have h1 : ((array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (k * nv)))
      (t.exp.map (BitVec.ofNat 32)) ⋆
      (array (t := i32) ePtr ((mpolyEncodeExps ts).take (k * nv)) ⋆
       array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (k * nv + nv)))
         ((mpolyEncodeExps ts).drop (k * nv + nv)))) ⋆ R) m := by framecalc using hm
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
      (array (t := i32) dstE (mpolyEncodeExps (dTs.set k.toNat (srcTs[idx.toNat]'(by omega)))) ⋆
      array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ R) m' → Q () m') :
    mpolyExpCopyDisjSpec
      (dstE + k * BitVec.ofNat 64 nv * (4 : BitVec 64),
       srcE + idx * BitVec.ofNat 64 nv * (4 : BitVec 64),
       BitVec.ofNat 64 nv, ()) m Q X := by
  have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hsumK : k.toNat * nv + nv = (k.toNat + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hsumI : idx.toNat * nv + nv = (idx.toNat + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hbK : (k.toNat + 1) * nv ≤ len * nv := Nat.mul_le_mul_right nv hk
  have hbI : (idx.toNat + 1) * nv ≤ len * nv := Nat.mul_le_mul_right nv hidx
  have hlenD : (mpolyEncodeExps dTs).length = len * nv := by rw [mpolyEncodeExps_length hdE, hdLen]
  have hlenS : (mpolyEncodeExps srcTs).length = len * nv := by
    rw [mpolyEncodeExps_length hsE, hsLen]
  have hptrK : dstE + k * BitVec.ofNat 64 nv * (4 : BitVec 64) =
      dstE + BitVec.ofNat 64 (4 * (k.toNat * nv)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.toNat * nv < 2 ^ 64), Nat.mul_comm]
  have hptrI : srcE + idx * BitVec.ofNat 64 nv * (4 : BitVec 64) =
      srcE + BitVec.ofNat 64 (4 * (idx.toNat * nv)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx.toNat * nv < 2 ^ 64), Nat.mul_comm]
  have hFocD := array32_slice_focus (a := dstE) (xs := mpolyEncodeExps dTs)
    (off := k.toNat * nv) (len := nv) (by rw [hlenD]; omega)
  have hFocS := array32_slice_focus (a := srcE) (xs := mpolyEncodeExps srcTs)
    (off := idx.toNat * nv) (len := nv) (by rw [hlenS]; omega)
  have hrowS : ((mpolyEncodeExps srcTs).drop (idx.toNat * nv)).take nv =
      (srcTs[idx.toNat]'(by omega)).exp.map (BitVec.ofNat 32) := by
    have h := mpolyEncodeExps_row (eTail := []) hsE idx.toNat (by omega); simpa using h
  have hmF := hm; rw [hFocD, hFocS] at hmF
  rw [hptrK, hptrI]
  refine ⟨((mpolyEncodeExps dTs).drop (k.toNat * nv)).take nv,
    ((mpolyEncodeExps srcTs).drop (idx.toNat * nv)).take nv, _,
    by rw [List.length_take_of_le (by rw [List.length_drop, hlenD]; omega), hnvNat],
    by rw [List.length_take_of_le (by rw [List.length_drop, hlenS]; omega), hnvNat],
    by framecalc using hmF, ?_⟩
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
          ((mpolyEncodeExps dTs).drop (k.toNat * nv + nv))) ⋆ R)) m' := by framecalc using hm'
  rw [← hFocS, hrowS] at hm1
  have hm2 : (array (t :=
        i32) dstE (mpolyEncodeExps (dTs.set k.toNat (srcTs[idx.toNat]'(by omega)))) ⋆
      (array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ R)) m' :=
    mpoly_sort_exps_repack (m := m') (ePtr := dstE) (nv := nv) (ts := dTs)
      (k := k.toNat) (t := srcTs[idx.toNat]'(by omega)) hdE (hsE _ (List.getElem_mem _))
      (by omega) (by framecalc using hm1)
  exact hCont m' (by framecalc using hm2)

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
      (FlintArenaAt arena arF ⋆ array (t := i32) te es ⋆ MemDom ar.retired ⋆ R)) m := by
    framecalc using hm
  have hC : (MemDom (inRange tc (8 * cs.length)) ⋆
      (FlintArenaAt arena arF ⋆ array (t := i32) te es ⋆ MemDom ar.retired ⋆ R)) m := by
    rw [← region_eq_memDom hfitC]; exact sep_mono (fun _ h => array64_to_region hfitC h) hC0
  have hE0 : (array (t := i32) te es ⋆
      (FlintArenaAt arena arF ⋆ MemDom (inRange tc (8 * cs.length)) ⋆ MemDom ar.retired ⋆ R)) m :=
        by
    framecalc using hC
  have hE : (MemDom (inRange te (4 * es.length)) ⋆
      (FlintArenaAt arena arF ⋆ MemDom (inRange tc (8 * cs.length)) ⋆ MemDom ar.retired ⋆ R)) m :=
        by
    rw [← region_eq_memDom hfitE]
    exact sep_mono (fun _ h => array_bits_to_region (b := 4) hfitE h) hE0
  have hM := memDom_merge (by framecalc using hE :
    (MemDom (inRange tc (8 * cs.length)) ⋆ MemDom (inRange te (4 * es.length)) ⋆
     (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ R)) m)
  have hcov : ∀ k, ((inRange tc (8 * cs.length) k ∨ inRange te (4 * es.length) k) ∨ arF.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k := by
    intro k; have hc := hCons k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc; simp only [false_or] at hc;
    exact hc
  exact arena_release_frame (ar0 := ar) (arF := arF) hwfF hExtF.1 hExtF.2.1 hExtF.2.2.1 hcov
    (by framecalc using hM)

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
  have hlenNvLe : len * nv ≤ alloc * nv := Nat.mul_le_mul_right nv (by omega)
  obtain ⟨hstTop, hmRel⟩ := mpoly_sort_release_frame (arena := arena) (m := m) hwfF hExtF
    (by rw [htcCsLen]; omega) (by rw [hteEsLen]; omega)
    (by rw [htcCsLen, hteEsLen]; exact hConsF) (by framecalc using hm)
  let mRel := storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)
  have hmRel' : (FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool st ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 len) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ array64 cPtr pCs ⋆
      array64 (cPtr + BitVec.ofNat 64 (8 * len)) cTail ⋆ array (t := i32) ePtr pEs ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (len * nv))) eTail ⋆ R) mRel := by
    dsimp only [mRel]; framecalc using hmRel
  have hCJoin : (array64 cPtr (pCs ++ cTail) ⋆
      (FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       BiPool.At pool st ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 len) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
       cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ array (t := i32) ePtr pEs ⋆
       array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (len * nv))) eTail ⋆ R)) mRel := by
    rw [array64_append, hpCsLen]; framecalc using hmRel'
  have hEJoin : (array (t := i32) ePtr (pEs ++ eTail) ⋆
      (FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       BiPool.At pool st ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 len) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
       cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ array64 cPtr (pCs ++ cTail) ⋆ R)) mRel := by
    rw [array_append, hpEsLen]; change (array (t := i32) ePtr pEs ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (len * nv))) eTail ⋆ _) mRel
    framecalc using hCJoin
  have hCtx := mpolyCtxPtrs_pack (by framecalc using hEJoin :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
      _) mRel)
  have hBuf : (WithDom (FmpzMpolyBufAt p nv len (pCs ++ cTail) (pEs ++ eTail)) dP ⋆
      (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) mRel :=
    fmpzMpolyBufAt_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
      (nv := nv) (n := len) (cs := pCs ++ cTail) (es := pEs ++ eTail) (D := dP)
      (by simp [hpCsLen]) (by simp [hpCsLen, hal, hlt]) hnvLt
      (by rw [List.length_append, hpEsLen, het, List.length_append, hpCsLen, Nat.add_mul])
      (by intro k; rw [hD k]; simp only [List.length_append, hpCsLen, hal, hpEsLen, het,
            ← Nat.add_mul])
      (by simp only [List.length_append, hpCsLen, hal]; framecalc using hCtx)
  have hSl := withDom_mono_pred (P' := FmpzMpolySlotCapNv p nv alloc)
    (fun _ hb => ⟨len, pCs ++ cTail, pEs ++ eTail, by simp [hpCsLen, hal], hb⟩) hBuf
  dsimp only [mRel] at hSl
  exact ⟨hstTop, by framecalc using hSl⟩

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
  have hlenNvLe : P.terms.length * P.nvars ≤ alloc * P.nvars :=
    Nat.mul_le_mul_right P.nvars (by omega)
  obtain ⟨hstL, hm1⟩ := store_cell64 (m := m) out
    (by framecalc using hm : (cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆ _) m)
  obtain ⟨hstTop, hmRel⟩ := mpoly_sort_release_frame (arena := arena)
    (m := storeMem m i64 (p + 16#64) out) hwfF hExtF
    (by rw [htcCsLen]; omega) (by rw [hteEsLen]; omega)
    (by rw [htcCsLen, hteEsLen]; exact hConsF) (by framecalc using hm1)
  let mRel := storeMem (storeMem m i64 (p + 16#64) out) i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)
  have hmRel' : (FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool st ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) out ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr pCs ⋆ array64 (cPtr + BitVec.ofNat 64 (8 * P.terms.length)) cTail ⋆
      array (t := i32) ePtr pEs ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars))) eTail ⋆ R) mRel :=
        by
    dsimp only [mRel]; framecalc using hmRel
  have hCJoin : (array64 cPtr (pCs ++ cTail) ⋆
      (FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       BiPool.At pool st ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) out ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
       array (t := i32) ePtr pEs ⋆
       array (t :=
             i32) (ePtr + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars))) eTail ⋆ R)) mRel := by
    rw [array64_append, hpCsLen]; framecalc using hmRel'
  have hEJoin : (array (t := i32) ePtr (pEs ++ eTail) ⋆
      (FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       BiPool.At pool st ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) out ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
       array64 cPtr (pCs ++ cTail) ⋆ R)) mRel := by
    rw [array_append, hpEsLen]; change (array (t := i32) ePtr pEs ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars))) eTail ⋆ _) mRel
    framecalc using hCJoin
  have hCtx := mpolyCtxPtrs_pack (by framecalc using hEJoin :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
      _) mRel)
  have hcsSp : pCs ++ cTail = pCs.take out.toNat ++ (pCs.drop out.toNat ++ cTail) := by
    rw [← List.append_assoc, List.take_append_drop]
  have hesSp : pEs ++ eTail =
      mpolyEncodeExps outTs ++ (pEs.drop (out.toNat * P.nvars) ++ eTail) := by
    rw [← hpEsPref, ← List.append_assoc, List.take_append_drop]
  have houtBv : out = BitVec.ofNat 64 outTs.length := by
    apply BitVec.eq_of_toNat_eq; rw [houtLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpack : (WithDom (FmpzMpolyAtCap st p (mpolyCanon P) alloc) dP ⋆
      (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) mRel := by
    rw [← hcanonEq]
    refine fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
      (hs := pCs.take out.toNat) (cTail := pCs.drop out.toNat ++ cTail)
      (eTail := pEs.drop (out.toNat * P.nvars) ++ eTail)
      hcanOut hu32Out hnvLt (by rw [List.length_take_of_le (by omega), houtLen])
      (by simp [hpCsLen]; omega) hlt
      (by rw [List.length_append, List.length_drop, het, hpEsLen, List.length_append,
            List.length_drop, hpCsLen, Nat.add_mul, Nat.sub_mul])
      hdenOut hD ?_
    rw [← houtBv, ← hcsSp, ← hesSp]; framecalc using hCtx
  dsimp only [mRel] at hpack
  exact ⟨hstL, hstTop, by framecalc using hpack⟩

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
          have hldC : loadVal m i64 p = some cPtr := loadVal_cell64 (by framecalc using hflat)
          have hld0 : loadVal m i64 (cPtr + 0#64 * 8#64) = some h0 := by
            rw [hhs] at hflat
            exact array64_load_idx_mp (m := m) (a := cPtr) (xs := [h0] ++ cTail) (i := 0#64)
              (by simp) (by framecalc using hflat)
          refine ⟨h0, t0, rfl, rfl, hd0, hldC, hld0, fun h0eq => ?_, fun h0ne => ?_⟩
          · have ht0z : t0.coeff = 0 := (BigInt.Denotes.eq_one_iff hd0).mp h0eq
            have hcanEq : mpolyCanon P = ⟨P.nvars, []⟩ := by
              symm; apply mpolyCombine_eq_canon (nv := P.nvars) (raw := P.terms) (out := [])
              · exact ⟨(fun _ h => by cases h), trivial⟩
              · exact hlenE
              · intro e; rw [hts, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_nil, ht0z]
                split <;> rfl
            obtain ⟨hst, hm'⟩ := store_cell64 (m := m) 0#64
              (by framecalc using hflat :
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
              framecalc using hm'
            framecalc using hpack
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
                hcanP hu32 hnvLt hlen hal hlt het hden hD (by framecalc using hflat)
            framecalc using hpack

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
      (∀ (hi : i < mid) (hiLen : i < srcTs.length),
        mpolyExpCmp (dstTs[k - 1]'(by omega)).exp (srcTs[i]'hiLen).exp ≠ .lt) ∧
      (∀ (hj : j < right) (hjLen : j < srcTs.length),
        mpolyExpCmp (dstTs[k - 1]'(by omega)).exp (srcTs[j]'hjLen).exp ≠ .lt)) ∧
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
      mpolyExpCmp (srcTs[i]'(by omega)).exp (srcTs[j]'(by omega)).exp ≠ .lt)
    (hinv : MpolyMergeInv st nv len left mid right srcTs dstC dstE i j k dstTs dstCs m)
    (hm' : (array64 dstC (dstCs.set k (srcCs[i]'(by omega))) ⋆
      array (t := i32) dstE (mpolyEncodeExps (dstTs.set k (srcTs[i]'(by omega))))) m') :
    MpolyMergeInv st nv len left mid right srcTs dstC dstE (i + 1) j (k + 1)
      (dstTs.set k (srcTs[i]'(by omega))) (dstCs.set k (srcCs[i]'(by omega))) m' ∧
    (dstTs.set k (srcTs[i]'(by omega))).take left = dstTs.take left ∧
    (dstCs.set k (srcCs[i]'(by omega))).take left = dstCs.take left := by
  rcases hinv with ⟨hli, him, hmj, hjr, hkEq, hdLen, hdCsLen, hdE, hdU, hdDen, hws, hlast, hcoeff,
        _⟩
  let ti := srcTs[i]'(by omega); let ci := srcCs[i]'(by omega)
  have htiMem : ti ∈ srcTs := List.getElem_mem _
  have hdci : BigInt.Denotes st ci ti.coeff := by
    have h := BigIntListDenotes.getElem hsrcDen i (by omega) (by simp; omega)
    simpa [List.getElem_map] using h
  refine ⟨⟨by omega, by omega, hmj, hjr, by omega, by simp [hdLen], by simp [hdCsLen], ?_, ?_,
      ?_, ?_, ?_, ?_, hm'⟩, list_take_set_of_le (by omega), list_take_set_of_le (by omega)⟩
  · intro u hu; exact (list_mem_set_or hu).elim (hdE u) (fun r => r ▸ hsrcE ti htiMem)
  · intro u hu; exact (list_mem_set_or hu).elim (hdU u) (fun r => r ▸ hsrcU ti htiMem)
  · rw [List.take_succ_eq_append_getElem (by simp [hdCsLen]; omega),
      List.take_succ_eq_append_getElem (by simp [hdLen]; omega),
      List.map_append, List.map_cons, List.map_nil, List.getElem_set_self, List.getElem_set_self,
      list_take_set_of_le (Nat.le_refl k), list_take_set_of_le (Nat.le_refl k)]
    exact BigIntListDenotes.append hdDen ⟨hdci, trivial⟩
  · exact mpolySliceWeakSorted_set_append (by omega) (by omega) hws
      (fun hlk => (hlast hlk (by omega)).1 hi (by omega))
  · intro _ _; refine ⟨fun hi1 _ => ?_, fun hj1 _ => ?_⟩
    · simp only [Nat.add_sub_cancel, List.getElem_set_self]
      exact hwsL i (i + 1) hli (Nat.lt_succ_self i) hi1 (by omega)
    · simp only [Nat.add_sub_cancel, List.getElem_set_self]; exact hgeJ hj1
  · intro e
    rw [list_extract_set_append (by omega) (by omega), mpolyTermsCoeffAt_append_singleton]
    have h1 := mpolyTermsCoeffAt_extract_step (ts := srcTs) hi (by omega) e
    have h2 := hcoeff e; dsimp only [ti] at *; omega

theorem mpolyMerge_step_right {st : PoolState} {nv len left mid right i j k : Nat}
    {srcTs dstTs : List MpolyTerm} {srcCs dstCs : List (BitVec 64)} {dstC dstE : BitVec 64}
    {m m' : Mem 64}
    (hmid : mid ≤ len) (hright : right ≤ len) (hsrcLen : srcTs.length = len)
    (hsrcCsLen : srcCs.length = len) (hsrcE : ∀ t ∈ srcTs, t.exp.length = nv)
    (hsrcU : mpolyExpsU32 srcTs) (hsrcDen : BigIntListDenotes st srcCs (srcTs.map (·.coeff)))
    (hwsR : MpolySliceWeakSorted srcTs mid right) (hj : j < right)
    (hgeI : ∀ hi : i < mid,
      mpolyExpCmp (srcTs[j]'(by omega)).exp (srcTs[i]'(by omega)).exp ≠ .lt)
    (hinv : MpolyMergeInv st nv len left mid right srcTs dstC dstE i j k dstTs dstCs m)
    (hm' : (array64 dstC (dstCs.set k (srcCs[j]'(by omega))) ⋆
      array (t := i32) dstE (mpolyEncodeExps (dstTs.set k (srcTs[j]'(by omega))))) m') :
    MpolyMergeInv st nv len left mid right srcTs dstC dstE i (j + 1) (k + 1)
      (dstTs.set k (srcTs[j]'(by omega))) (dstCs.set k (srcCs[j]'(by omega))) m' ∧
    (dstTs.set k (srcTs[j]'(by omega))).take left = dstTs.take left ∧
    (dstCs.set k (srcCs[j]'(by omega))).take left = dstCs.take left := by
  rcases hinv with ⟨hli, him, hmj, hjr, hkEq, hdLen, hdCsLen, hdE, hdU, hdDen, hws, hlast, hcoeff,
        _⟩
  let tj := srcTs[j]'(by omega); let cj := srcCs[j]'(by omega)
  have htjMem : tj ∈ srcTs := List.getElem_mem _
  have hdcj : BigInt.Denotes st cj tj.coeff := by
    have h := BigIntListDenotes.getElem hsrcDen j (by omega) (by simp; omega)
    simpa [List.getElem_map] using h
  refine ⟨⟨hli, him, by omega, by omega, by omega, by simp [hdLen], by simp [hdCsLen], ?_, ?_,
      ?_, ?_, ?_, ?_, hm'⟩, list_take_set_of_le (by omega), list_take_set_of_le (by omega)⟩
  · intro u hu; exact (list_mem_set_or hu).elim (hdE u) (fun r => r ▸ hsrcE tj htjMem)
  · intro u hu; exact (list_mem_set_or hu).elim (hdU u) (fun r => r ▸ hsrcU tj htjMem)
  · rw [List.take_succ_eq_append_getElem (by simp [hdCsLen]; omega),
      List.take_succ_eq_append_getElem (by simp [hdLen]; omega),
      List.map_append, List.map_cons, List.map_nil, List.getElem_set_self, List.getElem_set_self,
      list_take_set_of_le (Nat.le_refl k), list_take_set_of_le (Nat.le_refl k)]
    exact BigIntListDenotes.append hdDen ⟨hdcj, trivial⟩
  · exact mpolySliceWeakSorted_set_append (by omega) (by omega) hws
      (fun hlk => (hlast hlk (by omega)).2 hj (by omega))
  · intro _ _; refine ⟨fun hi1 _ => ?_, fun hj1 _ => ?_⟩
    · simp only [Nat.add_sub_cancel, List.getElem_set_self]; exact hgeI hi1
    · simp only [Nat.add_sub_cancel, List.getElem_set_self]
      exact hwsR j (j + 1) hmj (Nat.lt_succ_self j) hj1 (by omega)
  · intro e
    rw [list_extract_set_append (by omega) (by omega), mpolyTermsCoeffAt_append_singleton]
    have h1 := mpolyTermsCoeffAt_extract_step (ts := srcTs) hj (by omega) e
    have h2 := hcoeff e; dsimp only [tj] at *; omega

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
      pEs'.take ((out + 1) * nv) = mpolyEncodeExps (outTs ++ [srcTs[idx]'(by omega)]) ∧
      pEs'.drop ((idx + 1) * nv) = (mpolyEncodeExps srcTs).drop ((idx + 1) * nv) ∧
      (array (t := i32) ePtr pEs' ⋆ R) m := by
  have hsumO : out * nv + nv = (out + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hsumI : idx * nv + nv = (idx + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hoffLe : out * nv + nv ≤ idx * nv := by rw [hsumO]; exact Nat.mul_le_mul_right nv hoLtI
  have hbI : (idx + 1) * nv ≤ len * nv := Nat.mul_le_mul_right nv hidxLt
  let row := (pEs.drop (idx * nv)).take nv
  have hrowLen : row.length = nv :=
    List.length_take_of_le (by rw [List.length_drop, hpEsLen]; omega)
  have hrowTi : row = (srcTs[idx]'(by omega)).exp.map (BitVec.ofNat 32) := by
    dsimp only [row]; rw [hdE]
    have h := mpolyEncodeExps_row (eTail := []) hsrcE idx (by omega); simpa using h
  let pEs' := pEs.take (out * nv) ++ row ++ pEs.drop (out * nv + nv)
  have hpEs'Len : pEs'.length = len * nv := by
    dsimp only [pEs']; rw [List.length_append, List.length_append,
      List.length_take_of_le (by omega), List.length_drop, hpEsLen, hrowLen]; omega
  have hRep := array32_slice_repack (a := ePtr) (xs := pEs) (ys := row)
    (off := out * nv) (len := nv) (by rw [hpEsLen]; omega) hrowLen
  have hSub := array32_slice_focus (a := ePtr + BitVec.ofNat 64 (4 * (out * nv + nv)))
    (xs := pEs.drop (out * nv + nv)) (off := idx * nv - (out * nv + nv)) (len := nv)
    (by rw [List.length_drop, hpEsLen]; omega)
  have hSubSimp :
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv + nv))) (pEs.drop (out * nv + nv)) =
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (idx * nv))) row ⋆
      (array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv + nv)))
        ((pEs.drop (out * nv + nv)).take (idx * nv - (out * nv + nv))) ⋆
       array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (idx * nv + nv)))
        (pEs.drop (idx * nv + nv))) := by
    rw [hSub, List.drop_drop, List.drop_drop]
    have ha1 : out * nv + nv + (idx * nv - (out * nv + nv)) = idx * nv := by omega
    have ha2 : ePtr + BitVec.ofNat 64 (4 * (out * nv + nv)) +
        BitVec.ofNat 64 (4 * (idx * nv - (out * nv + nv))) =
        ePtr + BitVec.ofNat 64 (4 * (idx * nv)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have ha3 : ePtr + BitVec.ofNat 64 (4 * (out * nv + nv)) +
        BitVec.ofNat 64 (4 * (idx * nv - (out * nv + nv) + nv)) =
        ePtr + BitVec.ofNat 64 (4 * (idx * nv + nv)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [ha1, ha2, ha3, show out * nv + nv + (idx * nv - (out * nv + nv) + nv) = idx * nv + nv by
      omega]
  have hmA : ((array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv))) row ⋆
      (array (t := i32) ePtr (pEs.take (out * nv)) ⋆
       (array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (idx * nv))) row ⋆
        (array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv + nv)))
          ((pEs.drop (out * nv + nv)).take (idx * nv - (out * nv + nv))) ⋆
         array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (idx * nv + nv)))
          (pEs.drop (idx * nv + nv)))))) ⋆ R) m := by framecalc using hm
  rw [← hSubSimp, hRep] at hmA
  refine ⟨pEs', hpEs'Len, ?_, ?_, hmA⟩
  · dsimp only [pEs']
    rw [← hsumO, List.take_left' (by
      rw [List.length_append, List.length_take_of_le (by omega), hrowLen]),
      hpEsPref, hrowTi, mpolyEncodeExps_append]
    simp [mpolyEncodeExps]
  · dsimp only [pEs']
    have hprefLe : (pEs.take (out * nv) ++ row).length ≤ (idx + 1) * nv := by
      have h1 : (out + 1) * nv ≤ (idx + 1) * nv := Nat.mul_le_mul_right nv (by omega)
      rw [List.length_append, List.length_take_of_le (by omega), hrowLen]; omega
    rw [List.drop_append, List.drop_eq_nil_of_le hprefLe, List.nil_append, List.drop_drop,
      show out * nv + nv + ((idx + 1) * nv - (pEs.take (out * nv) ++ row).length) =
        (idx + 1) * nv by
        rw [List.length_append, List.length_take_of_le (by omega), hrowLen]; omega]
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
      pEs'.take ((out + 1) * nv) = mpolyEncodeExps (outTs ++ [srcTs[idx]'(by omega)]) ∧
      (array (t := i32) ePtr pEs' ⋆ array (t := i32) te (mpolyEncodeExps srcTs) ⋆ R) m := by
  have hsumO : out * nv + nv = (out + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hsumI : idx * nv + nv = (idx + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hsrcEsLen : (mpolyEncodeExps srcTs).length = len * nv := by
    rw [mpolyEncodeExps_length hsrcE, hsrcLen]
  have hbO : (out + 1) * nv ≤ len * nv := Nat.mul_le_mul_right nv (by omega)
  have hbI : (idx + 1) * nv ≤ len * nv := Nat.mul_le_mul_right nv hidxLt
  let row := ((mpolyEncodeExps srcTs).drop (idx * nv)).take nv
  have hrowLen : row.length = nv :=
    List.length_take_of_le (by rw [List.length_drop, hsrcEsLen]; omega)
  have hrowTi : row = (srcTs[idx]'(by omega)).exp.map (BitVec.ofNat 32) := by
    have h := mpolyEncodeExps_row (eTail := []) hsrcE idx (by omega); simpa using h
  have hFocS := array32_slice_focus (a := te) (xs := mpolyEncodeExps srcTs)
    (off := idx * nv) (len := nv) (by rw [hsrcEsLen]; omega)
  have hRepP := array32_slice_repack (a := ePtr) (xs := pEs) (ys := row)
    (off := out * nv) (len := nv) (by rw [hpEsLen]; omega) hrowLen
  have hmA : ((array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv))) row ⋆
      (array (t := i32) ePtr (pEs.take (out * nv)) ⋆
       array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out * nv + nv)))
         (pEs.drop (out * nv + nv)))) ⋆
      ((array (t := i32) (te + BitVec.ofNat 64 (4 * (idx * nv))) row ⋆
        (array (t := i32) te ((mpolyEncodeExps srcTs).take (idx * nv)) ⋆
         array (t := i32) (te + BitVec.ofNat 64 (4 * (idx * nv + nv)))
           ((mpolyEncodeExps srcTs).drop (idx * nv + nv)))) ⋆ R)) m := by framecalc using hm
  rw [hRepP, ← hFocS] at hmA
  let pEs' := pEs.take (out * nv) ++ row ++ pEs.drop (out * nv + nv)
  refine ⟨pEs', by dsimp only [pEs']; rw [List.length_append, List.length_append,
      List.length_take_of_le (by omega), List.length_drop, hpEsLen, hrowLen]; omega, ?_,
    by framecalc using hmA⟩
  dsimp only [pEs']
  rw [← hsumO, List.take_left' (by
    rw [List.length_append, List.length_take_of_le (by omega), hrowLen]),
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
    (hexpEq : (outTs[out - 1]'(by omega)).exp = (srcTs[idx]'(by omega)).exp)
    (hsum0 : (outTs[out - 1]'(by omega)).coeff + (srcTs[idx]'(by omega)).coeff = 0) :
    outTs.dropLast.length = out - 1 ∧
    mpolyIsCanonical ⟨nv, outTs.dropLast⟩ ∧
    mpolyExpsU32 outTs.dropLast ∧
    BigIntListDenotes stl1 (pCs.take (out - 1)) (outTs.dropLast.map (·.coeff)) ∧
    pEs.take ((out - 1) * nv) = mpolyEncodeExps outTs.dropLast ∧
    (∀ e, mpolyTermsCoeffAt outTs.dropLast e + mpolyTermsCoeffAt (srcTs.drop (idx + 1)) e =
      mpolyTermsCoeffAt srcTs e) ∧
    (∀ (ho1 : 0 < out - 1) (hi1 : idx + 1 < len),
      mpolyExpCmp (outTs.dropLast[out - 1 - 1]'(by rw [List.length_dropLast, houtLen]; omega)).exp
        (srcTs[idx + 1]'(by omega)).exp ≠ .lt) := by
  have houtNe : outTs ≠ [] := by intro h; rw [h] at houtLen; simp at houtLen; omega
  have houtSplit : outTs = outTs.dropLast ++ [outTs[out - 1]'(by omega)] := by
    have h := list_dropLast_append_last houtNe; simpa [houtLen] using h.symm
  have hsrcDrop : srcTs.drop idx = (srcTs[idx]'(by omega)) :: srcTs.drop (idx + 1) :=
    List.drop_eq_getElem_cons (by omega)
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
    by_cases he : (srcTs[idx]'(by omega)).exp = e
    · simp only [he, ↓reduceIte] at hc; omega
    · simp only [he, ↓reduceIte] at hc; omega
  · intro ho1 hi1
    have hsortOut : mpolyTermsSorted outTs := hcanOut.2
    have hlt2 := mpolyTermsSorted_getElem_lt hsortOut (outTs.length - 2) (outTs.length - 1)
      (by omega) (by omega)
    have hge2 := hsrcSorted idx (idx + 1) (Nat.zero_le _) (Nat.lt_succ_self _) hi1 (by omega)
    have h1 : (outTs.dropLast[out - 1 - 1]'(by rw [List.length_dropLast, houtLen]; omega)).exp =
        (outTs[outTs.length - 2]'(by omega)).exp := by
      rw [List.getElem_dropLast]; congr 2; omega
    rw [h1]
    have h2 : mpolyExpCmp (outTs[outTs.length - 2]'(by omega)).exp
        (srcTs[idx]'(by omega)).exp = .gt := by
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
    (hexpEq : (outTs[out - 1]'(by omega)).exp = (srcTs[idx]'(by omega)).exp)
    (hds : BigInt.Denotes stl1 sH
      ((outTs[out - 1]'(by omega)).coeff + (srcTs[idx]'(by omega)).coeff))
    (hsumNz : (outTs[out - 1]'(by omega)).coeff + (srcTs[idx]'(by omega)).coeff ≠ 0) :
    let tNew : MpolyTerm :=
      ⟨(outTs[out - 1]'(by omega)).coeff + (srcTs[idx]'(by omega)).coeff,
       (outTs[out - 1]'(by omega)).exp⟩
    let outTs' := outTs.dropLast ++ [tNew]
    outTs'.length = out ∧
    mpolyIsCanonical ⟨nv, outTs'⟩ ∧ mpolyExpsU32 outTs' ∧
    BigIntListDenotes stl1 ((pCs.set (out - 1) sH).take out) (outTs'.map (·.coeff)) ∧
    pEs.take (out * nv) = mpolyEncodeExps outTs' ∧
    (∀ e, mpolyTermsCoeffAt outTs' e + mpolyTermsCoeffAt (srcTs.drop (idx + 1)) e =
      mpolyTermsCoeffAt srcTs e) ∧
    (∀ (hi1 : idx + 1 < len),
      mpolyExpCmp (outTs'[out - 1]'(by simp [outTs', List.length_dropLast, houtLen])).exp
        (srcTs[idx + 1]'(by omega)).exp ≠ .lt) := by
  have houtNe : outTs ≠ [] := by intro h; rw [h] at houtLen; simp at houtLen; omega
  have houtSplit : outTs = outTs.dropLast ++ [outTs[out - 1]'(by omega)] := by
    have h := list_dropLast_append_last houtNe; simpa [houtLen] using h.symm
  have hsrcDrop : srcTs.drop idx = (srcTs[idx]'(by omega)) :: srcTs.drop (idx + 1) :=
    List.drop_eq_getElem_cons (by omega)
  let tNew : MpolyTerm :=
    ⟨(outTs[out - 1]'(by omega)).coeff + (srcTs[idx]'(by omega)).coeff,
     (outTs[out - 1]'(by omega)).exp⟩
  dsimp only
  refine ⟨by simp [List.length_dropLast, houtLen]; omega,
    by simpa [houtLen] using mpolyIsCanonical_replaceLast houtNe hcanOut hsumNz, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hu32Out u (List.dropLast_subset outTs h1)
    · simp only [List.mem_singleton] at h2; subst h2
      exact hu32Out (outTs[out - 1]'(by omega)) (List.getElem_mem _)
  · have hpref0 := BigIntListDenotes.take (out - 1) (BigIntListDenotes.mono hExtL1 hdenOut)
    rw [List.take_take, Nat.min_eq_left (Nat.sub_le _ _), ← List.map_take,
      show outTs.take (out - 1) = outTs.dropLast by rw [List.dropLast_eq_take, houtLen]] at hpref0
    have htk : (pCs.set (out - 1) sH).take out = pCs.take (out - 1) ++ [sH] := by
      have h := List.take_succ_eq_append_getElem (l := pCs.set (out - 1) sH) (i := out - 1)
        (by simp [hpCsLen]; omega)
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
    by_cases he : (srcTs[idx]'(by omega)).exp = e
    · simp only [he, ↓reduceIte] at hc ⊢; omega
    · simp only [he, ↓reduceIte] at hc ⊢; omega
  · intro hi1
    have hge2 := hsrcSorted idx (idx + 1) (Nat.zero_le _) (Nat.lt_succ_self _) hi1 (by omega)
    have h1 : ((outTs.dropLast ++ [tNew])[out - 1]'(by
        simp [List.length_dropLast, houtLen])).exp = (srcTs[idx]'(by omega)).exp := by
      rw [List.getElem_append_right (by rw [List.length_dropLast, houtLen]; omega)]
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
  have hpadSum : teReq + (teAl - teReq) = teAl := by dsimp [teAl]; omega
  have hsp : region te teAl =
      region te teReq ⋆ region (te + BitVec.ofNat 64 teReq) (teAl - teReq) := by
    simpa [hpadSum] using region_split (a := te) (n1 := teReq) (n2 := teAl - teReq)
      (by dsimp [teAl, teReq]; omega)
  have hmSp := hm; rw [hsp] at hmSp
  have hAbsPad := arena_absorb_region (by dsimp [teAl, teReq]; omega : teAl - teReq ≤ 2 ^ 64)
    (by framecalc using hmSp : (FlintArenaAt arena (ar1.bump teAl) ⋆
      region (te + BitVec.ofNat 64 teReq) (teAl - teReq) ⋆ _) m)
  let ar2 := (ar1.bump teAl).retire (inRange (te + BitVec.ofNat 64 teReq) (teAl - teReq))
  have hwf2 : ar2.Wf := ArenaState.Wf.retire hwf2b
  have hExt12 : ar1.Extends ar2 := ArenaState.Extends.trans hExt12b (ArenaState.Extends.retire _ _)
  obtain ⟨teWs, hteWsLen, hmA⟩ := region_to_array32_sep (n := len * nv) (by omega)
    (by framecalc using hAbsPad : (region te (4 * (len * nv)) ⋆ _) m)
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
        (by dsimp [teAl, teReq]; omega)
      rw [hpadSum] at hadd; exact h1.trans hadd
    have hdlt02 := ArenaState.Delta.trans hExt1 hExt12 hwf2 k
    dsimp only [ar2, ar1, ArenaState.clearRetired, ArenaState.retire, ArenaState.bump, teReq]
      at hdlt1 hdlt12 hdlt02 ⊢
    grind
  exact ⟨ar2, teWs, hwf2, ArenaState.Extends.trans hExt1 hExt12, hteWsLen, hCons02,
    by framecalc using hmA⟩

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
