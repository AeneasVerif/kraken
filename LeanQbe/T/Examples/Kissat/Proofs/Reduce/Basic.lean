/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base
public import LeanQbe.T.Logic.FrameCalc.Registry
import LeanQbe.T.Logic.FrameCalc.Std.ArrayView
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Pure & Scratch-Slice Helpers for `Proofs.Reduce` (`Proofs.Reduce.Basic`)

Pure `RedRefsSubset`, swap, insertion-sort, radix-bucket accounting, and 5-way `scratch_buf`
splitting/merging lemmas shared across the R1 FrameCalc proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Reduce

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce

/-- `framecalc` definitional equation for `ReducePurgeMem`. -/
@[framecalc] public theorem reducePurgeMem_eq (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    ReducePurgeMem hp h ext vs =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h reducePurgeArrays vs) :=
  rfl

/-- `framecalc` definitional equation for `ReduceMem`. -/
@[framecalc] public theorem reduceMem_eq (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    ReduceMem hp h ext vs =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h reduceArrays vs ⋆
        swpSchedRegion h) :=
  rfl

/-- Working spatial footprint of `kissat_reduce` (`FullHdr`, `M6HdrExt`, `reduceArrays`)
without `swpSchedRegion`. -/
@[expose] public def RedWorkMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h reduceArrays vs

/-- `framecalc` definitional equation for `RedWorkMem`. -/
@[framecalc] public theorem redWorkMem_eq (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    RedWorkMem hp h ext vs =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h reduceArrays vs) :=
  rfl

/-! ## 1. `RedRefsSubset`, `RedRefsBounded` & Swap / Insertion Helpers -/

public theorem redRefsSubset_refl (rr : List (BitVec 32)) (n : Nat) :
    RedRefsSubset rr rr n :=
  fun k hk => ⟨k, hk, rfl⟩

public theorem redRefsSubset_trans {rr rr1 rr2 : List (BitVec 32)} {n : Nat}
    (h1 : RedRefsSubset rr rr1 n) (h2 : RedRefsSubset rr1 rr2 n) :
    RedRefsSubset rr rr2 n := by
  intro k hk
  obtain ⟨j, hj, heq⟩ := h2 k hk
  obtain ⟨j0, hj0, heq0⟩ := h1 j hj
  exact ⟨j0, hj0, heq.trans heq0⟩

public theorem redRefsBounded_of_subset {ar rr rr' : List (BitVec 32)} {n : Nat}
    (hb : RedRefsBounded ar rr n) (hs : RedRefsSubset rr rr' n) :
    RedRefsBounded ar rr' n := by
  intro k hk
  obtain ⟨j, hj, heq⟩ := hs k hk
  rw [heq]
  exact hb j hj

public theorem redRefsBounded_getElem {ar rr : List (BitVec 32)} {n k : Nat}
    (hb : RedRefsBounded ar rr n) (hk : k < n) (hk_len : k < rr.length) :
    (rr[k]'hk_len).toNat + 2 < ar.length := by
  have h := hb k hk
  rwa [List.getElem?_eq_getElem hk_len, Option.getD_some] at h

public theorem list_swap_subset {α : Type} {xs : List α} {n a b : Nat}
    (ha_len : a < xs.length) (hb_len : b < xs.length) (ha : a < n) (hb : b < n) :
    let xs' := (xs.set a (xs[b]'hb_len)).set b (xs[a]'ha_len)
    (∀ k, n ≤ k → xs'[k]? = xs[k]?) ∧
    (∀ k < n, ∃ j < n, xs'[k]? = xs[j]?) := by
  intro xs'
  constructor
  · intro k hk
    dsimp only [xs']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  · intro k hk
    by_cases hkb : k = b
    · subst hkb
      refine ⟨a, ha, ?_⟩
      dsimp only [xs']
      rw [List.getElem?_set_self (by simp; omega), List.getElem?_eq_getElem ha_len]
    · by_cases hka : k = a
      · subst hka
        refine ⟨b, hb, ?_⟩
        dsimp only [xs']
        rw [List.getElem?_set_ne (Ne.symm hkb), List.getElem?_set_self ha_len,
          List.getElem?_eq_getElem hb_len]
      · refine ⟨k, hk, ?_⟩
        dsimp only [xs']
        rw [List.getElem?_set_ne (Ne.symm hkb), List.getElem?_set_ne (Ne.symm hka)]

public theorem ins_finish_step {α : Type} {orig rr2 : List α} {n j jx : Nat} {x : α}
    (hj_len : j < rr2.length) (hjx : jx < n) (hx : orig[jx]? = some x)
    (hmem2 : ∀ k < n, k ≠ j → ∃ j0 < n, rr2[k]? = orig[j0]?) :
    ∀ k < n, ∃ j0 < n, (rr2.set j x)[k]? = orig[j0]? := by
  intro k hk
  by_cases hkj : k = j
  · subst hkj
    exact ⟨jx, hjx, by rw [List.getElem?_set_self hj_len, hx]⟩
  · rw [List.getElem?_set_ne (Ne.symm hkj)]
    exact hmem2 k hk hkj

public theorem ins_swap_step {α : Type} {orig rr2 : List α} {n j jy : Nat} {y : α}
    (hj_len : j < rr2.length) (hjy : jy < n) (hy : orig[jy]? = some y)
    (hmem2 : ∀ k < n, k ≠ j → ∃ j0 < n, rr2[k]? = orig[j0]?) :
    ∀ k < n, k ≠ j - 1 → ∃ j0 < n, (rr2.set j y)[k]? = orig[j0]? := by
  intro k hk _
  by_cases hkj : k = j
  · subst hkj
    exact ⟨jy, hjy, by rw [List.getElem?_set_self hj_len, hy]⟩
  · rw [List.getElem?_set_ne (Ne.symm hkj)]
    exact hmem2 k hk hkj

/-! ## 2. BitVec Arithmetic Helpers -/

public theorem bv64_shl1_add_toNat {x : BitVec 64} {k : Nat} (hx : 2 * x.toNat + k < 2 ^ 64) :
    ((x <<< (1 : Nat)) + BitVec.ofNat 64 k).toNat = 2 * x.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

public theorem bv64_idx_mul4_div4 {n : Nat} (hn : 4 * n < 2 ^ 64) :
    n * (4 % 2 ^ 64) % 2 ^ 64 / 4 = n := by
  rw [show (4 : Nat) % 2 ^ 64 = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## 3. Pure Radix Bucket-Sort Accounting -/

@[expose] public def countPrefix (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | i + 1, b => countPrefix f i b + if f i = b then 1 else 0

@[expose] public def sumBuckets (f : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => sumBuckets f n b + countPrefix f n b

public theorem countPrefix_zero (f : Nat → Nat) (b : Nat) : countPrefix f 0 b = 0 := rfl

public theorem sumBuckets_zero (f : Nat → Nat) (n : Nat) : sumBuckets f n 0 = 0 := rfl

public theorem countPrefix_le (f : Nat → Nat) (i b : Nat) : countPrefix f i b ≤ i := by
  induction i with
  | zero => exact Nat.le_refl 0
  | succ i ih =>
    simp only [countPrefix]
    split <;> omega

public theorem countPrefix_mono (f : Nat → Nat) {a b : Nat} (hab : a ≤ b) (c : Nat) :
    countPrefix f a c ≤ countPrefix f b c := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hlt : a ≤ b
    · have := ih hlt
      simp only [countPrefix]
      split <;> omega
    · have heq : a = b + 1 := by omega
      rw [heq]
      exact Nat.le_refl _

public theorem countPrefix_lt_of_eq (f : Nat → Nat) {i n b : Nat}
    (hin : i < n) (heq : f i = b) :
    countPrefix f i b < countPrefix f n b := by
  have h1 : countPrefix f i b < countPrefix f (i + 1) b := by
    simp only [countPrefix, heq, ↓reduceIte]
    omega
  exact Nat.lt_of_lt_of_le h1 (countPrefix_mono f (by omega) b)

public theorem sumBuckets_mono (f : Nat → Nat) (n : Nat) {a b : Nat} (hab : a ≤ b) :
    sumBuckets f n a ≤ sumBuckets f n b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]
      exact Nat.le_refl _
    · have := ih (by omega)
      simp only [sumBuckets]
      omega

public theorem sumBuckets_eq_n (f : Nat → Nat) (n : Nat) (hf : ∀ k < n, f k < 256) :
    sumBuckets f n 256 = n := by
  induction n with
  | zero =>
    have hz : ∀ k, sumBuckets f 0 k = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [sumBuckets, countPrefix, ih]
    exact hz 256
  | succ n ih =>
    have ih' := ih (fun k hk => hf k (by omega))
    have hstep : ∀ k, sumBuckets f (n + 1) k =
        sumBuckets f n k + (if f n < k then 1 else 0) := by
      intro k
      induction k with
      | zero => simp [sumBuckets]
      | succ k ihk =>
        simp only [sumBuckets, countPrefix, ihk]
        split <;> split <;> split <;> omega
    have hfn := hf n (Nat.lt_succ_self n)
    rw [hstep 256, ite_eq_left hfn, ih']

public theorem sumBuckets_le_n (f : Nat → Nat) (n b : Nat)
    (hf : ∀ k < n, f k < 256) (hb : b ≤ 256) :
    sumBuckets f n b ≤ n := by
  have h1 := sumBuckets_mono f n hb
  rwa [sumBuckets_eq_n f n hf] at h1

public theorem sumBuckets_add_count_le (f : Nat → Nat) (n b : Nat)
    (hf : ∀ k < n, f k < 256) (hb : b < 256) :
    sumBuckets f n b + countPrefix f n b ≤ n := by
  have h1 : sumBuckets f n (b + 1) ≤ n := sumBuckets_le_n f n (b + 1) hf (by omega)
  simpa [sumBuckets] using h1

public theorem sumBuckets_cover (f : Nat → Nat) (n : Nat) (hf : ∀ k < n, f k < 256)
    {p : Nat} (hp : p < n) :
    ∃ b < 256, sumBuckets f n b ≤ p ∧ p < sumBuckets f n b + countPrefix f n b := by
  have hs : p < sumBuckets f n 256 := by rw [sumBuckets_eq_n f n hf]; exact hp
  have aux : ∀ k, p < sumBuckets f n k →
      ∃ b < k, sumBuckets f n b ≤ p ∧ p < sumBuckets f n b + countPrefix f n b := by
    intro k hk
    induction k with
    | zero => simp [sumBuckets] at hk
    | succ k ih =>
      simp only [sumBuckets] at hk
      by_cases hk2 : p < sumBuckets f n k
      · obtain ⟨b, hbk, hb1, hb2⟩ := ih hk2
        exact ⟨b, by omega, hb1, hb2⟩
      · exact ⟨k, Nat.lt_succ_self k, by omega, hk⟩
  exact aux 256 hs

public theorem bv64_and_255_lt (x : BitVec 64) : (x &&& 255#64).toNat < 256 := by
  rw [BitVec.toNat_and, show (255#64).toNat = 255 from rfl]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-! ## 4. Five-Way `scratch_buf` Split & Merge for Radix Sort -/

private theorem array_i32_split_at (a : BitVec 64) (xs : List (BitVec 32)) (k : Nat)
    (hk : k ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i32) a (xs.take k) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * k)) (xs.drop k)) := by
  have h := array_append (t := i32) a (xs.take k) (xs.drop k)
  rw [List.take_append_drop, List.length_take_of_le hk] at h
  exact h

/-- Split `array (t := i32) base sb` (with `4 * n + 512 ≤ sb.length`) into the `5` disjoint slices
used by radix sort in `kissat_sort_reducibles`: `ranks : u64[n]`, `idx0 : u32[n]`, `idx1 : u32[n]`,
`cnt : u64[256]`, and the untouched `tail : u32[sb.length - (4 * n + 512)]`. -/
public theorem scratch_buf_radix_split {base : BitVec 64} {sb : List (BitVec 32)} {n : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hn_lt : n.toNat < 2 ^ 32) (hcap : 4 * n.toNat + 512 ≤ sb.length)
    (hm : (array (t := i32) base sb ⋆ R) m) :
    let idx0P := base + (2#64 * n) * 4#64
    let idx1P := idx0P + n * 4#64
    let cntP := base + (2#64 * n) * 8#64
    let tailP := base + BitVec.ofNat 64 (4 * (4 * n.toNat + 512))
    ∃ (ranks : List (BitVec 64)) (idx0 idx1 : List (BitVec 32))
      (cnt : List (BitVec 64)) (tail : List (BitVec 32)),
      ranks.length = n.toNat ∧ idx0.length = n.toNat ∧ idx1.length = n.toNat ∧
      cnt.length = 256 ∧ tail.length = sb.length - (4 * n.toNat + 512) ∧
      (array64 base ranks ⋆ array (t := i32) idx0P idx0 ⋆ array (t := i32) idx1P idx1 ⋆
        array64 cntP cnt ⋆ array (t := i32) tailP tail ⋆ R) m := by
  intro idx0P idx1P cntP tailP
  let s0 := sb.take (2 * n.toNat)
  let r1 := sb.drop (2 * n.toNat)
  let s1 := r1.take n.toNat
  let r2 := r1.drop n.toNat
  let s2 := r2.take n.toNat
  let r3 := r2.drop n.toNat
  let s3 := r3.take 512
  let s4 := r3.drop 512
  have hs0_len : s0.length = 2 * n.toNat := List.length_take_of_le (by omega)
  have hr1_len : r1.length = sb.length - 2 * n.toNat := List.length_drop
  have hs1_len : s1.length = n.toNat := List.length_take_of_le (by omega)
  have hr2_len : r2.length = sb.length - 3 * n.toNat := by
    simp only [r2, List.length_drop, hr1_len]; omega
  have hs2_len : s2.length = n.toNat := List.length_take_of_le (by omega)
  have hr3_len : r3.length = sb.length - 4 * n.toNat := by
    simp only [r3, List.length_drop, hr2_len]; omega
  have hs3_len : s3.length = 512 := List.length_take_of_le (by omega)
  have hs4_len : s4.length = sb.length - (4 * n.toNat + 512) := by
    simp only [s4, List.length_drop, hr3_len]; omega
  have hp1 : base + BitVec.ofNat 64 (4 * (2 * n.toNat)) = idx0P := by
    dsimp only [idx0P]; congr 1; bv_omega
  have hp2 : idx0P + BitVec.ofNat 64 (4 * n.toNat) = idx1P := by
    dsimp only [idx1P]; congr 1; bv_omega
  have hp3 : idx1P + BitVec.ofNat 64 (4 * n.toNat) = cntP := by
    dsimp only [idx1P, idx0P, cntP]; bv_omega
  have hp4 : cntP + BitVec.ofNat 64 (4 * 512) = tailP := by
    dsimp only [cntP, tailP]; bv_omega
  rw [array_i32_split_at base sb (2 * n.toNat) (by omega)] at hm
  change ((array (t := i32) base s0 ⋆
    array (t := i32) (base + BitVec.ofNat 64 (4 * (2 * n.toNat))) r1) ⋆ R) m at hm
  rw [hp1, array_i32_split_at idx0P r1 n.toNat (by omega)] at hm
  change ((array (t := i32) base s0 ⋆ (array (t := i32) idx0P s1 ⋆
    array (t := i32) (idx0P + BitVec.ofNat 64 (4 * n.toNat)) r2)) ⋆ R) m at hm
  rw [hp2, array_i32_split_at idx1P r2 n.toNat (by omega)] at hm
  change ((array (t := i32) base s0 ⋆ (array (t := i32) idx0P s1 ⋆ (array (t := i32) idx1P s2 ⋆
    array (t := i32) (idx1P + BitVec.ofNat 64 (4 * n.toNat)) r3))) ⋆ R) m at hm
  rw [hp3, array_i32_split_at cntP r3 512 (by omega)] at hm
  change ((array (t := i32) base s0 ⋆ (array (t := i32) idx0P s1 ⋆ (array (t := i32) idx1P s2 ⋆
    (array (t := i32) cntP s3 ⋆
      array (t := i32) (cntP + BitVec.ofNat 64 (4 * 512)) s4)))) ⋆ R) m at hm
  rw [hp4, array_i32_eq_array64_pack base s0 (by omega),
    array_i32_eq_array64_pack cntP s3 (by omega)] at hm
  refine ⟨packU32ToU64 s0, s1, s2, packU32ToU64 s3, s4,
    by rw [packU32ToU64_length, hs0_len]; omega, hs1_len, hs2_len,
    by rw [packU32ToU64_length, hs3_len], hs4_len, ?_⟩
  simp only [sep_assoc] at hm ⊢
  exact hm

/-- Merge the `5` radix-sort slices back into a single `array (t := i32) base sb'` preserving
the original buffer length `cap`. -/
public theorem scratch_buf_radix_merge {base : BitVec 64} {n : BitVec 64} {cap : Nat}
    {ranks : List (BitVec 64)} {idx0 idx1 : List (BitVec 32)}
    {cnt : List (BitVec 64)} {tail : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcap : 4 * n.toNat + 512 ≤ cap)
    (hr : ranks.length = n.toNat) (hi0 : idx0.length = n.toNat) (hi1 : idx1.length = n.toNat)
    (hc : cnt.length = 256) (ht : tail.length = cap - (4 * n.toNat + 512))
    (hm : (array64 base ranks ⋆ array (t := i32) (base + (2#64 * n) * 4#64) idx0 ⋆
      array (t := i32) (base + (2#64 * n) * 4#64 + n * 4#64) idx1 ⋆
      array64 (base + (2#64 * n) * 8#64) cnt ⋆
      array (t := i32) (base + BitVec.ofNat 64 (4 * (4 * n.toNat + 512))) tail ⋆ R) m) :
    ∃ sb' : List (BitVec 32), sb'.length = cap ∧ (array (t := i32) base sb' ⋆ R) m := by
  let u0 := unpackU64ToU32 ranks
  let u3 := unpackU64ToU32 cnt
  have hu0_len : u0.length = 2 * n.toNat := by simp [u0, hr]
  have hu3_len : u3.length = 512 := by simp [u3, hc]
  let idx0P := base + (2#64 * n) * 4#64
  let idx1P := idx0P + n * 4#64
  let cntP := base + (2#64 * n) * 8#64
  let tailP := base + BitVec.ofNat 64 (4 * (4 * n.toNat + 512))
  have hp1 : base + BitVec.ofNat 64 ((i32 : Ty).bytes * u0.length) = idx0P := by
    change base + BitVec.ofNat 64 (4 * u0.length) = _
    rw [hu0_len]; dsimp only [idx0P]; congr 1; bv_omega
  have hp2 : idx0P + BitVec.ofNat 64 ((i32 : Ty).bytes * idx0.length) = idx1P := by
    change idx0P + BitVec.ofNat 64 (4 * idx0.length) = _
    rw [hi0]; dsimp only [idx1P]; congr 1; bv_omega
  have hp3 : idx1P + BitVec.ofNat 64 ((i32 : Ty).bytes * idx1.length) = cntP := by
    change idx1P + BitVec.ofNat 64 (4 * idx1.length) = _
    rw [hi1]; dsimp only [idx1P, idx0P, cntP]; bv_omega
  have hp4 : cntP + BitVec.ofNat 64 ((i32 : Ty).bytes * u3.length) = tailP := by
    change cntP + BitVec.ofNat 64 (4 * u3.length) = _
    rw [hu3_len]; dsimp only [cntP, tailP]; bv_omega
  have hmerge :
      array (t := i32) base (u0 ++ (idx0 ++ (idx1 ++ (u3 ++ tail)))) =
        (array64 base ranks ⋆ array (t := i32) idx0P idx0 ⋆ array (t := i32) idx1P idx1 ⋆
          array64 cntP cnt ⋆ array (t := i32) tailP tail) := by
    rw [array_append, hp1, array_append, hp2, array_append, hp3, array_append, hp4,
      ← array64_eq_array_i32_unpack base ranks, ← array64_eq_array_i32_unpack cntP cnt]
    simp only [sep_assoc]
  refine ⟨u0 ++ (idx0 ++ (idx1 ++ (u3 ++ tail))), ?_, ?_⟩
  · simp only [List.length_append, hu0_len, hi0, hi1, hu3_len, ht]; omega
  · rw [hmerge]
    simp only [sep_assoc] at hm ⊢
    exact hm

/-! ## 6. Assigned Literal Count (`assignedLitCount`) for Root-Flush Termination -/

/-- Number of literals `< n` with nonzero `values` entry (`values[l]?.getD 0 ≠ 0`). -/
@[expose] public def assignedLitCount (n : Nat) (vals : List (BitVec 8)) : Nat :=
  (List.range n).countP fun l => vals[l]?.getD 0#8 != 0#8

public theorem assignedLitCount_le (n : Nat) (vals : List (BitVec 8)) :
    assignedLitCount n vals ≤ n := by
  unfold assignedLitCount
  exact Nat.le_trans List.countP_le_length (by simp)

public theorem assignedLitCount_mono {n : Nat} {vals vals' : List (BitVec 8)}
    (hpres : ∀ l < n, vals[l]?.getD 0#8 ≠ 0#8 → vals'[l]? = vals[l]?) :
    assignedLitCount n vals ≤ assignedLitCount n vals' := by
  unfold assignedLitCount
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_append]
    have h1 := ih (fun l hl => hpres l (Nat.lt_succ_of_lt hl))
    simp only [List.countP_cons, List.countP_nil, bne_iff_ne, ne_eq]
    by_cases hz : vals[k]?.getD 0#8 = 0#8
    · simp [hz]; omega
    · have hkeq := hpres k (Nat.lt_succ_self k) hz
      simp [hz, hkeq]; omega

public theorem assignedLitCount_lt {n : Nat} {vals vals' : List (BitVec 8)}
    (hpres : ∀ l < n, vals[l]?.getD 0#8 ≠ 0#8 → vals'[l]? = vals[l]?)
    {l0 : Nat} (hl0 : l0 < n) (hz : vals[l0]?.getD 0#8 = 0#8)
    (hnz : vals'[l0]?.getD 0#8 ≠ 0#8) :
    assignedLitCount n vals < assignedLitCount n vals' := by
  unfold assignedLitCount
  induction n with
  | zero => exact absurd hl0 (Nat.not_lt_zero _)
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil, bne_iff_ne, ne_eq]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl0) with hlt | rfl
    · have hsub := ih (fun l hl => hpres l (Nat.lt_succ_of_lt hl)) hlt
      by_cases hzk : vals[k]?.getD 0#8 = 0#8
      · simp [hzk]; omega
      · have hkeq := hpres k (Nat.lt_succ_self k) hzk
        simp [hzk, hkeq]; omega
    · have hsub := assignedLitCount_mono (n := l0) (vals := vals) (vals' := vals')
        (fun l hl => hpres l (Nat.lt_succ_of_lt hl))
      simp only [assignedLitCount] at hsub
      simp [hz, hnz]; omega

end LeanQbe.T.Examples.Kissat.Proofs.Reduce
