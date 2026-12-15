/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
public import LeanQbe.T.Std.Containers.Spec.ExecCommon
public import LeanQbe.T.Std.Containers.Src.BinaryHeap
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Region

/-!
# `C0BinHeap` Specification & Pure Min-Heap Theory (`Std/Containers/Spec/BinaryHeap.lean`)

Provides:
- `C0BinHeap` (`24` B) `c0_header_record_bytes!` view (`C0BinHeap.At`, `toBytes`, `fromBytes`)
- 0-indexed min-heap invariant `IsMinHeap`, suffix invariant `HeapFrom`, global root-minimum
  theorem `IsMinHeap.root_le_mem`
- Executable pure functional models `siftUpList`, `siftDownList`, `bheapPushList`, `bheapPopList`,
  `heapifyList`, with `List.Perm` multiset-preservation and `IsMinHeap` preservation theorems
- Spatial separation predicate `BinHeap.At pH pData xs cap`
- Bytecode reference model `execBHeapModel`
- Canonical `SpecEntry` list `specs`, `XFree` witnesses, and lookup helpers.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Std.Containers.Spec.BinaryHeap

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Std.Containers.Spec.ExecCommon
open LeanQbe.T.Std.Containers.Src.BinaryHeap

public section

/-! ## 1. Record-Bytes View (`C0BinHeap`, 24 B) -/

c0_header_record_bytes! [C0BinHeap] "c0_std_binheap.h"

/-! ## 2. Min-Heap Invariant & Executable Functional Models -/

/-- Swap elements at indices `i` and `j` of a list (if distinct and in range). -/
@[expose] def listSwap {α : Type _} [Inhabited α] (xs : List α) (i j : Nat) : List α :=
  (xs.set i xs[j]!).set j xs[i]!

/-- Heap-order condition at node `i` (`xs[i] ≤ xs[2*i+1]` and `xs[i] ≤ xs[2*i+2]`). -/
@[expose] def HeapNodeOk (xs : List (BitVec 64)) (i : Nat) : Prop :=
  (2 * i + 1 < xs.length → xs[i]! ≤ xs[2 * i + 1]!) ∧
  (2 * i + 2 < xs.length → xs[i]! ≤ xs[2 * i + 2]!)

/-- Full 0-indexed binary min-heap property. -/
@[expose] def IsMinHeap (xs : List (BitVec 64)) : Prop :=
  ∀ i, i < xs.length → HeapNodeOk xs i

/-- Partial suffix heap invariant for Floyd's bottom-up `heapify`: all nodes `≥ lo` obey
`HeapNodeOk`. -/
@[expose] def HeapFrom (lo : Nat) (xs : List (BitVec 64)) : Prop :=
  ∀ i, lo ≤ i → i < xs.length → HeapNodeOk xs i

/-- Pure functional `sift_up` on a `List (BitVec 64)` matching `c0_bheap_sift_up`. -/
@[expose] def siftUpList (xs : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => xs
  | i + 1 =>
    let idx := i + 1
    if idx < xs.length then
      let p := (idx - 1) / 2
      if xs[idx]! < xs[p]! then
        siftUpList (listSwap xs idx p) p
      else xs
    else xs
termination_by idx => idx
decreasing_by
  exact Nat.lt_succ_of_le (Nat.div_le_self i 2)

/-- Pure functional `sift_down` on a `List (BitVec 64)` matching `c0_bheap_sift_down`. -/
@[expose] def siftDownList (xs : List (BitVec 64)) (idx : Nat) : List (BitVec 64) :=
  if h : idx < xs.length / 2 then
    let left := 2 * idx + 1
    let right := left + 1
    let best := if right < xs.length ∧ xs[right]! < xs[left]! then right else left
    if xs[best]! < xs[idx]! then
      siftDownList (listSwap xs idx best) best
    else xs
  else xs
termination_by xs.length - idx
decreasing_by
  rw [listSwap, List.length_set, List.length_set]
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le h (Nat.div_le_self _ _)) (by
    dsimp [best, right, left]
    split
    · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_mul_of_pos_left idx (Nat.zero_lt_succ 1))
        (Nat.le_succ _))
    · exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left idx (Nat.zero_lt_succ 1)))

/-- Pure push model: append `val` and sift up. -/
@[expose] def bheapPushList (xs : List (BitVec 64)) (val : BitVec 64) : List (BitVec 64) :=
  siftUpList (xs ++ [val]) xs.length

/-- Pure pop model: return `(xs[0], siftDownList (xs.dropLast replaced))`. -/
@[expose] def bheapPopList : List (BitVec 64) → List (BitVec 64)
  | [] => []
  | _ :: tl =>
    List.casesOn tl [] fun y ys =>
      let zs := y :: ys
      siftDownList (zs.getLast (List.cons_ne_nil y ys) :: zs.dropLast) 0

/-- Recursive bottom-up `heapify` pass from `i` down to `0`. -/
@[expose] def heapifyLoop (xs : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => xs
  | i + 1 => heapifyLoop (siftDownList xs i) i

/-- Pure Floyd `O(n)` build-heap model. -/
@[expose] def heapifyList (xs : List (BitVec 64)) : List (BitVec 64) :=
  heapifyLoop xs (xs.length / 2)

/-- Structural invariant on backing array, active length, and capacity. -/
@[expose] def BinHeap.Wf (cap : Nat) (xs slack : List (BitVec 64)) : Prop :=
  cap < 2 ^ 61 ∧ xs.length + slack.length = cap

/-- Spatial ownership of a `C0BinHeap` header + 64-bit array (active `xs` + trailing `slack`)
without requiring `IsMinHeap` (used across raw append + `heapify` phases). -/
@[expose] def BinHeap.RawAt (pH pData : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) :
    Mem 64 → Prop :=
  fun m =>
    ∃ slack : List (BitVec 64),
      BinHeap.Wf cap xs slack ∧
      (bytes pH ({ data := pData
                 , len := BitVec.ofNat 64 xs.length
                 , cap := BitVec.ofNat 64 cap } : C0BinHeap).toBytes ⋆
        array (t := i64) pData (xs ++ slack)) m

/-- Spatial ownership of a valid min-heap `BinHeap.At pH pData xs cap`. -/
@[expose] def BinHeap.At (pH pData : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) :
    Mem 64 → Prop :=
  fun m => IsMinHeap xs ∧ BinHeap.RawAt pH pData xs cap m

/-! ## 3. Pure Heap-Index Helpers, Permutation & Min-Heap Preservation Lemmas -/

private theorem bv_le_of_not_lt {a b : BitVec 64} (h : ¬ a < b) : b ≤ a :=
  BitVec.le_def.mpr (Nat.le_of_not_lt fun hlt => h (BitVec.lt_def.mpr hlt))
private theorem heap_lt_left (i : Nat) : i < 2 * i + 1 :=
  Nat.lt_succ_of_le (Nat.le_mul_of_pos_left i (Nat.zero_lt_succ 1))
private theorem heap_lt_right (i : Nat) : i < 2 * i + 2 :=
  Nat.lt_succ_of_le (Nat.le_of_lt (heap_lt_left i))
private theorem heap_left_lt_of_div2 {i n : Nat} (h : i < n / 2) : 2 * i + 1 < n := by
  have h1 : 2 * (i + 1) ≤ n := Nat.le_trans (Nat.mul_le_mul_left 2 h) (Nat.mul_div_le n 2)
  rw [Nat.mul_succ] at h1; exact Nat.lt_of_succ_le h1
private theorem heap_lt_div2_of_left {i n : Nat} (h : 2 * i + 1 < n) : i < n / 2 := by
  have h1 : (i + 1) * 2 ≤ n := by rw [Nat.mul_comm, Nat.mul_succ]; exact h
  exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (Nat.zero_lt_succ 1)).mpr h1)
private theorem heap_lt_div2_of_right {i n : Nat} (h : 2 * i + 2 < n) : i < n / 2 :=
  heap_lt_div2_of_left (Nat.lt_trans (Nat.lt_succ_self _) h)
private theorem heap_parent_lt {k : Nat} (hk : 0 < k) : (k - 1) / 2 < k :=
  Nat.lt_of_le_of_lt (Nat.div_le_self (k - 1) 2) (Nat.sub_lt hk Nat.zero_lt_one)
private theorem heap_parent_left (i : Nat) : (2 * i + 1 - 1) / 2 = i := by
  rw [Nat.add_sub_cancel, Nat.mul_div_right i (Nat.zero_lt_succ 1)]
private theorem heap_parent_right (i : Nat) : (2 * i + 2 - 1) / 2 = i := by
  change (2 * i + 1) / 2 = i; rw [Nat.mul_add_div (Nat.zero_lt_succ 1)]; exact Nat.add_zero i
private theorem heap_parent_of_child {j c : Nat} (hc : c = 2 * j + 1 ∨ c = 2 * j + 2) :
    (c - 1) / 2 = j ∧ j < c ∧ 0 < c := by
  rcases hc with rfl | rfl
  · exact ⟨heap_parent_left j, heap_lt_left j, Nat.zero_lt_succ _⟩
  · exact ⟨heap_parent_right j, heap_lt_right j, Nat.zero_lt_succ _⟩
private theorem heap_child_cases {k : Nat} (hk : 0 < k) :
    k = 2 * ((k - 1) / 2) + 1 ∨ k = 2 * ((k - 1) / 2) + 2 := by
  have hdm := Nat.div_add_mod (k - 1) 2
  rcases Nat.mod_two_eq_zero_or_one (k - 1) with hm | hm
  · left; rw [hm, Nat.add_zero] at hdm
    exact (Nat.sub_add_cancel hk).symm.trans (congrArg (· + 1) hdm.symm)
  · right; rw [hm] at hdm
    exact (Nat.sub_add_cancel hk).symm.trans (congrArg (· + 1) hdm.symm)
private theorem heap_node_child {xs : List (BitVec 64)} {j c : Nat}
    (hok : HeapNodeOk xs j) (hc : c = 2 * j + 1 ∨ c = 2 * j + 2) (hlt : c < xs.length) :
    xs[j]! ≤ xs[c]! := by
  rcases hc with rfl | rfl; exact hok.1 hlt; exact hok.2 hlt

theorem listSwap_length {α : Type _} [Inhabited α] (xs : List α) (i j : Nat) :
    (listSwap xs i j).length = xs.length := by
  unfold listSwap; rw [List.length_set, List.length_set]

theorem listSwap_perm {α : Type _} [Inhabited α] (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (listSwap xs i j).Perm xs := by
  by_cases heq : i = j
  · subst heq; unfold listSwap
    rw [getElem!_pos xs i hi, List.set_getElem_self, List.set_getElem_self]
  · unfold listSwap
    rw [getElem!_pos xs j hj, getElem!_pos xs i hi]
    classical
    letI : BEq α := instBEqOfDecidableEq
    refine List.perm_iff_count.mpr fun a => ?_
    have hcount : ∀ {l : List α} {p : Nat} (_ : p < l.length) (v : α),
        (l.set p v).count a + (if l[p] == a then 1 else 0) =
          l.count a + (if v == a then 1 else 0) := by
      intro l p hp v
      induction l generalizing p with
      | nil => exact absurd hp (Nat.not_lt_zero _)
      | cons hd tl ih =>
        cases p with
        | zero =>
          simp only [List.set_cons_zero, List.count_cons, List.getElem_cons_zero]
          ac_rfl
        | succ p' =>
          have hp' : p' < tl.length := Nat.lt_of_succ_lt_succ hp
          have ih' := ih hp'
          simp only [List.set_cons_succ, List.count_cons, List.getElem_cons_succ]
          calc (tl.set p' v).count a + (if hd == a then 1 else 0) +
                (if tl[p']'hp' == a then 1 else 0)
              = ((tl.set p' v).count a + (if tl[p']'hp' == a then 1 else 0)) +
                  (if hd == a then 1 else 0) := by ac_rfl
            _ = tl.count a + (if v == a then 1 else 0) + (if hd == a then 1 else 0) := by rw [ih']
            _ = tl.count a + (if hd == a then 1 else 0) + (if v == a then 1 else 0) := by ac_rfl
    have hc1 := hcount hi xs[j]
    have hc2 := hcount (l := xs.set i xs[j]) (p := j) (List.length_set.symm ▸ hj) xs[i]
    rw [List.getElem_set_ne heq] at hc2
    have hsum : ((xs.set i xs[j]).set j xs[i]).count a +
          ((if xs[j] == a then 1 else 0) + (if xs[i] == a then 1 else 0)) =
        xs.count a + ((if xs[j] == a then 1 else 0) + (if xs[i] == a then 1 else 0)) :=
      calc _ = (((xs.set i xs[j]).set j xs[i]).count a + (if xs[j] == a then 1 else 0)) +
                (if xs[i] == a then 1 else 0) := (Nat.add_assoc ..).symm
        _ = (xs.set i xs[j]).count a + (if xs[i] == a then 1 else 0) +
              (if xs[i] == a then 1 else 0) := by rw [hc2]
        _ = xs.count a + (if xs[j] == a then 1 else 0) + (if xs[i] == a then 1 else 0) := by
            rw [hc1]
        _ = _ := Nat.add_assoc ..
    exact Nat.add_right_cancel hsum

theorem listSwap_getElem!_left {α : Type _} [Inhabited α] (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (listSwap xs i j)[i]! = xs[j]! := by
  unfold listSwap
  have hi1 : i < (xs.set i xs[j]!).length := List.length_set.symm ▸ hi
  have hi2 : i < ((xs.set i xs[j]!).set j xs[i]!).length := List.length_set.symm ▸ hi1
  by_cases heq : i = j
  · subst heq
    rw [getElem!_pos _ i hi2, List.getElem_set_self, getElem!_pos _ i hi]
  · rw [getElem!_pos _ i hi2, List.getElem_set_ne (Ne.symm heq), List.getElem_set_self]

theorem listSwap_getElem!_right {α : Type _} [Inhabited α] (xs : List α) {i j : Nat}
    (hj : j < xs.length) :
    (listSwap xs i j)[j]! = xs[i]! := by
  unfold listSwap
  have hj2 : j < ((xs.set i xs[j]!).set j xs[i]!).length := by
    rw [List.length_set, List.length_set]; exact hj
  rw [getElem!_pos _ j hj2, List.getElem_set_self]

theorem listSwap_getElem!_ne {α : Type _} [Inhabited α] (xs : List α) {i j k : Nat}
    (hki : k ≠ i) (hkj : k ≠ j) (hk : k < xs.length) :
    (listSwap xs i j)[k]! = xs[k]! := by
  unfold listSwap
  have hk2 : k < ((xs.set i xs[j]!).set j xs[i]!).length := by
    rw [List.length_set, List.length_set]; exact hk
  rw [getElem!_pos _ k hk2, List.getElem_set_ne hkj.symm, List.getElem_set_ne hki.symm,
    ← getElem!_pos xs k hk]

theorem siftUpList_perm (xs : List (BitVec 64)) (idx : Nat) :
    (siftUpList xs idx).Perm xs := by
  induction idx using Nat.strongRecOn generalizing xs with
  | ind idx ih =>
    cases idx with
    | zero => unfold siftUpList; exact List.Perm.refl xs
    | succ i =>
      unfold siftUpList; dsimp only
      by_cases hlt : i + 1 < xs.length
      · rw [ite_eq_left hlt]
        by_cases hcmp : xs[i + 1]! < xs[(i + 1 - 1) / 2]!
        · rw [ite_eq_left hcmp]
          have hp_lt : (i + 1 - 1) / 2 < i + 1 := heap_parent_lt (Nat.zero_lt_succ i)
          exact (ih _ hp_lt _).trans (listSwap_perm xs hlt (Nat.lt_trans hp_lt hlt))
        · rw [ite_eq_right hcmp]
      · rw [ite_eq_right hlt]

theorem siftUpList_length (xs : List (BitVec 64)) (idx : Nat) :
    (siftUpList xs idx).length = xs.length :=
  (siftUpList_perm xs idx).length_eq

theorem siftDownList_perm (xs : List (BitVec 64)) (idx : Nat) :
    (siftDownList xs idx).Perm xs := by
  suffices h : ∀ d xs idx, xs.length - idx = d → (siftDownList xs idx).Perm xs from
    h _ xs idx rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro xs idx hd
    unfold siftDownList
    by_cases h : idx < xs.length / 2
    · rw [dite_eq_left h]; dsimp only
      let left := 2 * idx + 1
      let right := left + 1
      let best := if right < xs.length ∧ xs[right]! < xs[left]! then right else left
      change (if xs[best]! < xs[idx]! then siftDownList (listSwap xs idx best) best else xs).Perm xs
      by_cases hcmp : xs[best]! < xs[idx]!
      · rw [ite_eq_left hcmp]
        have hidx_lt : idx < xs.length := Nat.lt_of_lt_of_le h (Nat.div_le_self _ _)
        have hbest_lt : best < xs.length := by
          dsimp [best, right, left]; split
          · next hc => exact hc.1
          · exact heap_left_lt_of_div2 h
        have hbest_gt : idx < best := by
          dsimp [best, right, left]; split
          · exact heap_lt_right idx
          · exact heap_lt_left idx
        have hdec : (listSwap xs idx best).length - best < d := by
          rw [listSwap_length, ← hd]
          exact Nat.sub_lt_sub_left hidx_lt hbest_gt
        exact (ih _ hdec _ best rfl).trans (listSwap_perm xs hidx_lt hbest_lt)
      · rw [ite_eq_right hcmp]
    · rw [dite_eq_right h]

theorem siftDownList_length (xs : List (BitVec 64)) (idx : Nat) :
    (siftDownList xs idx).length = xs.length := (siftDownList_perm xs idx).length_eq
theorem heapifyLoop_length (xs : List (BitVec 64)) (k : Nat) :
    (heapifyLoop xs k).length = xs.length := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => exact (ih _).trans (siftDownList_length xs k)
theorem heapifyLoop_perm (xs : List (BitVec 64)) (k : Nat) : (heapifyLoop xs k).Perm xs := by
  induction k generalizing xs with
  | zero => exact List.Perm.refl xs
  | succ k ih => exact (ih _).trans (siftDownList_perm xs k)
theorem heapifyList_length (xs : List (BitVec 64)) : (heapifyList xs).length = xs.length :=
  heapifyLoop_length xs (xs.length / 2)
theorem heapifyList_perm (xs : List (BitVec 64)) : (heapifyList xs).Perm xs :=
  heapifyLoop_perm xs (xs.length / 2)

theorem IsMinHeap.root_le_index {xs : List (BitVec 64)} (h : IsMinHeap xs) (j : Nat)
    (hj : j < xs.length) : xs[0]! ≤ xs[j]! := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    cases j with
    | zero => exact BitVec.le_refl _
    | succ k =>
      have hp_lt : (k + 1 - 1) / 2 < k + 1 := heap_parent_lt (Nat.zero_lt_succ k)
      have hp_len : (k + 1 - 1) / 2 < xs.length := Nat.lt_trans hp_lt hj
      exact BitVec.le_trans (ih _ hp_lt hp_len)
        (heap_node_child (h _ hp_len) (heap_child_cases (Nat.zero_lt_succ k)) hj)

theorem IsMinHeap.root_le_mem {xs : List (BitVec 64)} (h : IsMinHeap xs) (_hne : xs ≠ []) :
    ∀ x ∈ xs, xs[0]! ≤ x := by
  intro x hx
  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
  rw [← getElem!_pos xs i hi]
  exact h.root_le_index i hi

theorem heapFrom_zero_iff (xs : List (BitVec 64)) : HeapFrom 0 xs ↔ IsMinHeap xs :=
  ⟨fun h i hi => h i (Nat.zero_le _) hi, fun h i _ hi => h i hi⟩

theorem heapFrom_half (xs : List (BitVec 64)) : HeapFrom (xs.length / 2) xs := fun _ hlo _ =>
  ⟨fun h => absurd (heap_lt_div2_of_left h) (Nat.not_lt.mpr hlo),
   fun h => absurd (heap_lt_div2_of_right h) (Nat.not_lt.mpr hlo)⟩

/-- Key step invariance for bottom-up / top-down `siftDown`. -/
private theorem heapFrom_siftDown_aux (lo : Nat) (xs : List (BitVec 64)) (bad : Nat)
    (hlo : lo ≤ bad)
    (hother : ∀ j, lo ≤ j → j < xs.length → j ≠ bad → HeapNodeOk xs j)
    (hgp : ∀ (_ : lo < bad), let p := (bad - 1) / 2
      (2 * bad + 1 < xs.length → xs[p]! ≤ xs[2 * bad + 1]!) ∧
      (2 * bad + 2 < xs.length → xs[p]! ≤ xs[2 * bad + 2]!)) :
    HeapFrom lo (siftDownList xs bad) := by
  suffices h : ∀ d xs bad, xs.length - bad = d → lo ≤ bad →
      (∀ j, lo ≤ j → j < xs.length → j ≠ bad → HeapNodeOk xs j) →
      (∀ (_ : lo < bad), let p := (bad - 1) / 2
        (2 * bad + 1 < xs.length → xs[p]! ≤ xs[2 * bad + 1]!) ∧
        (2 * bad + 2 < xs.length → xs[p]! ≤ xs[2 * bad + 2]!)) →
      HeapFrom lo (siftDownList xs bad) from
    h _ xs bad rfl hlo hother hgp
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro xs bad hd hlo hother hgp
    unfold siftDownList
    by_cases hlt : bad < xs.length / 2
    · rw [dite_eq_left hlt]; dsimp only
      let left := 2 * bad + 1
      let right := left + 1
      let best := if right < xs.length ∧ xs[right]! < xs[left]! then right else left
      change HeapFrom lo
        (if xs[best]! < xs[bad]! then siftDownList (listSwap xs bad best) best else xs)
      have hbad_lt : bad < xs.length := Nat.lt_of_lt_of_le hlt (Nat.div_le_self _ _)
      have hbest_cases : best = 2 * bad + 1 ∨ best = 2 * bad + 2 := by
        dsimp [best, right, left]; split
        · exact Or.inr rfl
        · exact Or.inl rfl
      have hbest_lt : best < xs.length := by
        dsimp [best, right, left]; split
        · next hc => exact hc.1
        · exact heap_left_lt_of_div2 hlt
      have hbest_le_left : xs[best]! ≤ xs[left]! := by
        dsimp [best]; split
        · next hc => exact BitVec.le_of_lt hc.2
        · exact BitVec.le_refl _
      have hbest_le_right : right < xs.length → xs[best]! ≤ xs[right]! := fun hr => by
        dsimp [best]; split
        · exact BitVec.le_refl _
        · next hnc => exact bv_le_of_not_lt fun h => hnc ⟨hr, h⟩
      by_cases hbest_lt_bad : xs[best]! < xs[bad]!
      case neg =>
        rw [ite_eq_right hbest_lt_bad]
        have hle_best : xs[bad]! ≤ xs[best]! := bv_le_of_not_lt hbest_lt_bad
        intro i hilo hilt
        by_cases heq : i = bad
        · subst heq
          exact ⟨fun _ => BitVec.le_trans hle_best hbest_le_left,
                 fun h2 => BitVec.le_trans hle_best (hbest_le_right h2)⟩
        · exact hother i hilo hilt heq
      rw [ite_eq_left hbest_lt_bad]
      have ⟨hparent_best, hbest_gt, _⟩ := heap_parent_of_child hbest_cases
      let xs' := listSwap xs bad best
      have hlen' : xs'.length = xs.length := listSwap_length xs bad best
      have hother' : ∀ j, lo ≤ j → j < xs'.length → j ≠ best → HeapNodeOk xs' j := by
        intro j hjlo hjlt hjne
        rw [hlen'] at hjlt
        by_cases heqBad : j = bad
        · subst heqBad
          have hstep : ∀ c, (c = 2 * j + 1 ∨ c = 2 * j + 2) → c < xs.length →
              xs'[j]! ≤ xs'[c]! := fun c hc hclt => by
            rw [listSwap_getElem!_left xs hbad_lt hbest_lt]
            by_cases hbc : best = c
            · rw [← hbc, listSwap_getElem!_right xs hbest_lt]; exact BitVec.le_of_lt hbest_lt_bad
            · have hne : c ≠ j := Nat.ne_of_gt (heap_parent_of_child hc).2.1
              rw [listSwap_getElem!_ne xs hne (Ne.symm hbc) hclt]
              rcases hc with rfl | rfl
              · exact hbest_le_left
              · exact hbest_le_right hclt
          exact ⟨fun h1 => hstep _ (Or.inl rfl) (hlen' ▸ h1),
                 fun h2 => hstep _ (Or.inr rfl) (hlen' ▸ h2)⟩
        · have hjold := hother j hjlo hjlt heqBad
          have hsj : xs'[j]! = xs[j]! := listSwap_getElem!_ne xs heqBad hjne hjlt
          have hstep : ∀ c, (c = 2 * j + 1 ∨ c = 2 * j + 2) → c < xs.length →
              xs'[j]! ≤ xs'[c]! := fun c hc hclt => by
            rw [hsj]
            by_cases hcBad : c = bad
            · have ⟨hjp, hjlt_bad, _⟩ := heap_parent_of_child (hcBad ▸ hc)
              have hg := hgp (Nat.lt_of_le_of_lt hjlo hjlt_bad)
              rw [hcBad, listSwap_getElem!_left xs hbad_lt hbest_lt, ← hjp]
              rcases hbest_cases with hbe | hbe
              · rw [hbe]; exact hg.1 (hbe ▸ hbest_lt)
              · rw [hbe]; exact hg.2 (hbe ▸ hbest_lt)
            · have hcBest : c ≠ best := fun hcb =>
                heqBad ((heap_parent_of_child hc).1.symm.trans
                  (congrArg (fun k => (k - 1) / 2) hcb) |>.trans hparent_best)
              rw [listSwap_getElem!_ne xs hcBad hcBest hclt]
              exact heap_node_child hjold hc hclt
          exact ⟨fun h1 => hstep _ (Or.inl rfl) (hlen' ▸ h1),
                 fun h2 => hstep _ (Or.inr rfl) (hlen' ▸ h2)⟩
      have hgp' : ∀ (_ : lo < best), let p := (best - 1) / 2
          (2 * best + 1 < xs'.length → xs'[p]! ≤ xs'[2 * best + 1]!) ∧
          (2 * best + 2 < xs'.length → xs'[p]! ≤ xs'[2 * best + 2]!) := fun _ => by
        dsimp only; rw [hparent_best, hlen', listSwap_getElem!_left xs hbad_lt hbest_lt]
        have hbestOld := hother best (Nat.le_trans hlo (Nat.le_of_lt hbest_gt)) hbest_lt
          (Nat.ne_of_gt hbest_gt)
        exact ⟨fun h1 => by
            rw [listSwap_getElem!_ne xs (Nat.ne_of_gt (Nat.lt_trans hbest_gt (heap_lt_left best)))
              (Nat.ne_of_gt (heap_lt_left best)) h1]
            exact hbestOld.1 h1,
          fun h2 => by
            rw [listSwap_getElem!_ne xs (Nat.ne_of_gt (Nat.lt_trans hbest_gt (heap_lt_right best)))
              (Nat.ne_of_gt (heap_lt_right best)) h2]
            exact hbestOld.2 h2⟩
      exact ih _ (by rw [← hd, hlen']; exact Nat.sub_lt_sub_left hbad_lt hbest_gt)
        xs' best rfl (Nat.le_trans hlo (Nat.le_of_lt hbest_gt)) hother' hgp'
    · rw [dite_eq_right hlt]
      intro i hilo hilt
      by_cases heq : i = bad
      · subst heq
        exact ⟨fun h1 => absurd (heap_lt_div2_of_left h1) hlt,
               fun h2 => absurd (heap_lt_div2_of_right h2) hlt⟩
      · exact hother i hilo hilt heq

theorem heapFrom_siftDown {lo : Nat} {xs : List (BitVec 64)} (h : HeapFrom (lo + 1) xs) :
    HeapFrom lo (siftDownList xs lo) :=
  heapFrom_siftDown_aux lo xs lo (Nat.le_refl _)
    (fun j hjlo hjlt hjne => h j (Nat.lt_of_le_of_ne hjlo (Ne.symm hjne)) hjlt)
    (fun hlt => absurd hlt (Nat.lt_irrefl _))

theorem isMinHeap_heapifyList (xs : List (BitVec 64)) : IsMinHeap (heapifyList xs) := by
  have hloop : ∀ k xs, HeapFrom k xs → IsMinHeap (heapifyLoop xs k) := by
    intro k
    induction k with
    | zero => intro ys hy; exact (heapFrom_zero_iff ys).mp hy
    | succ k ih => intro ys hy; exact ih (siftDownList ys k) (heapFrom_siftDown hy)
  exact hloop (xs.length / 2) xs (heapFrom_half xs)

theorem isMinHeap_pop {xs : List (BitVec 64)} (h : IsMinHeap xs) :
    IsMinHeap (bheapPopList xs) := by
  cases xs with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons hd tl =>
    cases tl with
    | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | cons b bs =>
      unfold bheapPopList; dsimp only
      rw [← heapFrom_zero_iff]
      apply heapFrom_siftDown
      intro i hi1 hi2
      have hlen_tail : ((b :: bs).getLast (List.cons_ne_nil b bs) :: (b :: bs).dropLast).length =
          (b :: bs).length := by
        rw [List.length_cons, List.length_dropLast, List.length_cons, Nat.add_sub_cancel]
      have hi_tl : i < (b :: bs).length := hlen_tail ▸ hi2
      have horig := h i (Nat.lt_trans hi_tl (Nat.lt_succ_self _))
      have get_eq : ∀ k, 1 ≤ k → k < (b :: bs).length →
          ((b :: bs).getLast (List.cons_ne_nil b bs) :: (b :: bs).dropLast)[k]! =
            (hd :: b :: bs)[k]! := fun k hk1 hk2 => by
        cases k with
        | zero => exact absurd hk1 (Nat.not_succ_le_zero 0)
        | succ k' =>
          have hk'_lt : k' < (b :: bs).dropLast.length := by
            rw [List.length_dropLast, List.length_cons, Nat.add_sub_cancel]
            exact Nat.lt_of_succ_lt_succ hk2
          rw [getElem!_pos _ (k' + 1) (hlen_tail.symm ▸ hk2), List.getElem_cons_succ,
            List.getElem_dropLast hk'_lt,
            getElem!_pos (hd :: b :: bs) (k' + 1) (Nat.lt_trans hk2 (Nat.lt_succ_self _)),
            List.getElem_cons_succ]
      have hstep : ∀ c, (c = 2 * i + 1 ∨ c = 2 * i + 2) →
          c < ((b :: bs).getLast (List.cons_ne_nil b bs) :: (b :: bs).dropLast).length →
          ((b :: bs).getLast (List.cons_ne_nil b bs) :: (b :: bs).dropLast)[i]! ≤
            ((b :: bs).getLast (List.cons_ne_nil b bs) :: (b :: bs).dropLast)[c]! :=
        fun c hc hclt => by
          have hc_tl : c < (b :: bs).length := hlen_tail ▸ hclt
          rw [get_eq i hi1 hi_tl, get_eq c (heap_parent_of_child hc).2.2 hc_tl]
          exact heap_node_child horig hc (Nat.lt_trans hc_tl (Nat.lt_succ_self _))
      exact ⟨hstep _ (Or.inl rfl), hstep _ (Or.inr rfl)⟩

/-- Key invariance step for bottom-up `siftUpList`. -/
private theorem isMinHeap_siftUp_aux (idx : Nat) (xs : List (BitVec 64))
    (hlt : idx < xs.length)
    (hother : ∀ j, j < xs.length → (0 < idx → j ≠ (idx - 1) / 2) → HeapNodeOk xs j)
    (hpsib : 0 < idx → let p := (idx - 1) / 2
      (2 * p + 1 < xs.length → 2 * p + 1 ≠ idx → xs[p]! ≤ xs[2 * p + 1]!) ∧
      (2 * p + 2 < xs.length → 2 * p + 2 ≠ idx → xs[p]! ≤ xs[2 * p + 2]!))
    (hchild : 0 < idx → let p := (idx - 1) / 2
      (2 * idx + 1 < xs.length → xs[p]! ≤ xs[2 * idx + 1]!) ∧
      (2 * idx + 2 < xs.length → xs[p]! ≤ xs[2 * idx + 2]!)) :
    IsMinHeap (siftUpList xs idx) := by
  induction idx using Nat.strongRecOn generalizing xs with
  | ind idx ih =>
    cases idx with
    | zero =>
      unfold siftUpList
      exact fun j hj => hother j hj (fun h => absurd h (Nat.lt_irrefl 0))
    | succ i =>
      let idx := i + 1
      let p := i / 2
      have hp_lt_idx : p < idx := heap_parent_lt (Nat.zero_lt_succ i)
      have hp_lt : p < xs.length := Nat.lt_trans hp_lt_idx hlt
      have hpsib0 := hpsib (Nat.zero_lt_succ i)
      have hch0 := hchild (Nat.zero_lt_succ i)
      dsimp only at hpsib0 hch0
      unfold siftUpList; dsimp only
      rw [ite_eq_left hlt]
      change IsMinHeap (if xs[idx]! < xs[p]! then siftUpList (listSwap xs idx p) p else xs)
      by_cases hlt_pv : xs[idx]! < xs[p]!
      · rw [ite_eq_left hlt_pv]
        let xs' := listSwap xs idx p
        have hlen' : xs'.length = xs.length := listSwap_length xs idx p
        have hp_ok' : HeapNodeOk xs' p := by
          have hstep : ∀ c, (c = 2 * p + 1 ∨ c = 2 * p + 2) → c < xs.length →
              xs'[p]! ≤ xs'[c]! := fun c hc hclt => by
            rw [listSwap_getElem!_right xs hp_lt]
            by_cases hci : c = idx
            · rw [hci, listSwap_getElem!_left xs hlt hp_lt]; exact BitVec.le_of_lt hlt_pv
            · rw [listSwap_getElem!_ne xs hci (Nat.ne_of_gt (heap_parent_of_child hc).2.1) hclt]
              rcases hc with rfl | rfl
              · exact BitVec.le_trans (BitVec.le_of_lt hlt_pv) (hpsib0.1 hclt hci)
              · exact BitVec.le_trans (BitVec.le_of_lt hlt_pv) (hpsib0.2 hclt hci)
          exact ⟨fun h1 => hstep _ (Or.inl rfl) (hlen' ▸ h1),
                 fun h2 => hstep _ (Or.inr rfl) (hlen' ▸ h2)⟩
        have hidx_ok' : HeapNodeOk xs' idx := by
          have hstep : ∀ c, (c = 2 * idx + 1 ∨ c = 2 * idx + 2) → c < xs.length →
              xs'[idx]! ≤ xs'[c]! := fun c hc hclt => by
            have hlt_c := (heap_parent_of_child hc).2.1
            rw [listSwap_getElem!_left xs hlt hp_lt,
              listSwap_getElem!_ne xs (Nat.ne_of_gt hlt_c)
                (Nat.ne_of_gt (Nat.lt_trans hp_lt_idx hlt_c)) hclt]
            rcases hc with rfl | rfl
            · exact hch0.1 hclt
            · exact hch0.2 hclt
          exact ⟨fun h1 => hstep _ (Or.inl rfl) (hlen' ▸ h1),
                 fun h2 => hstep _ (Or.inr rfl) (hlen' ▸ h2)⟩
        have hother' : ∀ j, j < xs'.length → (0 < p → j ≠ (p - 1) / 2) → HeapNodeOk xs' j := by
          intro j hjlt hjne
          rw [hlen'] at hjlt
          by_cases heqp : j = p
          · subst heqp; exact hp_ok'
          · by_cases heqidx : j = idx
            · subst heqidx; exact hidx_ok'
            · have hjold := hother j hjlt (fun _ => heqp)
              have hsj : xs'[j]! = xs[j]! := listSwap_getElem!_ne xs heqidx heqp hjlt
              have hstep : ∀ c, (c = 2 * j + 1 ∨ c = 2 * j + 2) → c < xs.length →
                  xs'[j]! ≤ xs'[c]! := fun c hc hclt => by
                rw [hsj]
                have hcp : c ≠ p := fun h =>
                  let ⟨hpar, _, hppos⟩ := heap_parent_of_child (h ▸ hc)
                  hjne hppos hpar.symm
                have hcidx : c ≠ idx := fun h =>
                  heqp (heap_parent_of_child (h ▸ hc)).1.symm
                rw [listSwap_getElem!_ne xs hcidx hcp hclt]
                exact heap_node_child hjold hc hclt
              exact ⟨fun h1 => hstep _ (Or.inl rfl) (hlen' ▸ h1),
                     fun h2 => hstep _ (Or.inr rfl) (hlen' ▸ h2)⟩
        have hpp_facts : ∀ hppos : 0 < p,
            let pp := (p - 1) / 2
            pp < p ∧ xs'[pp]! = xs[pp]! ∧ HeapNodeOk xs pp ∧ xs[pp]! ≤ xs[p]! := fun hppos => by
          have hpp_lt_p := heap_parent_lt hppos
          have hpp_lt_idx := Nat.lt_trans hpp_lt_p hp_lt_idx
          have hpp_lt_len := Nat.lt_trans hpp_lt_idx hlt
          have hpp_old := hother ((p - 1) / 2) hpp_lt_len (fun _ => Nat.ne_of_lt hpp_lt_p)
          exact ⟨hpp_lt_p,
            listSwap_getElem!_ne xs (Nat.ne_of_lt hpp_lt_idx) (Nat.ne_of_lt hpp_lt_p) hpp_lt_len,
            hpp_old, heap_node_child hpp_old (heap_child_cases hppos) hp_lt⟩
        have hpsib' : 0 < p → let pp := (p - 1) / 2
            (2 * pp + 1 < xs'.length → 2 * pp + 1 ≠ p → xs'[pp]! ≤ xs'[2 * pp + 1]!) ∧
            (2 * pp + 2 < xs'.length → 2 * pp + 2 ≠ p → xs'[pp]! ≤ xs'[2 * pp + 2]!) :=
          fun hppos => by
            have ⟨hpp_lt_p, hpp_eq, hpp_old, _⟩ := hpp_facts hppos
            dsimp only; rw [hpp_eq]
            have hstep : ∀ c, (c = 2 * ((p - 1) / 2) + 1 ∨ c = 2 * ((p - 1) / 2) + 2) →
                c < xs.length → c ≠ p → xs[(p - 1) / 2]! ≤ xs'[c]! := fun c hc hclt hcp => by
              have hcidx : c ≠ idx := fun h =>
                Nat.ne_of_lt hpp_lt_p (heap_parent_of_child (h ▸ hc)).1.symm
              rw [listSwap_getElem!_ne xs hcidx hcp hclt]
              exact heap_node_child hpp_old hc hclt
            exact ⟨fun h1 hne => hstep _ (Or.inl rfl) (hlen' ▸ h1) hne,
                   fun h2 hne => hstep _ (Or.inr rfl) (hlen' ▸ h2) hne⟩
        have hchild' : 0 < p → let pp := (p - 1) / 2
            (2 * p + 1 < xs'.length → xs'[pp]! ≤ xs'[2 * p + 1]!) ∧
            (2 * p + 2 < xs'.length → xs'[pp]! ≤ xs'[2 * p + 2]!) := fun hppos => by
          have ⟨_, hpp_eq, _, hpp_le_p⟩ := hpp_facts hppos
          dsimp only; rw [hpp_eq]
          have hstep : ∀ c, (c = 2 * p + 1 ∨ c = 2 * p + 2) → c < xs.length →
              xs[(p - 1) / 2]! ≤ xs'[c]! := fun c hc hclt => by
            by_cases hci : c = idx
            · rw [hci, listSwap_getElem!_left xs hlt hp_lt]; exact hpp_le_p
            · rw [listSwap_getElem!_ne xs hci (Nat.ne_of_gt (heap_parent_of_child hc).2.1) hclt]
              rcases hc with rfl | rfl
              · exact BitVec.le_trans hpp_le_p (hpsib0.1 hclt hci)
              · exact BitVec.le_trans hpp_le_p (hpsib0.2 hclt hci)
          exact ⟨fun h1 => hstep _ (Or.inl rfl) (hlen' ▸ h1),
                 fun h2 => hstep _ (Or.inr rfl) (hlen' ▸ h2)⟩
        exact ih p hp_lt_idx xs' (hlen'.symm ▸ hp_lt) hother' hpsib' hchild'
      · rw [ite_eq_right hlt_pv]
        have hge_pv : xs[p]! ≤ xs[idx]! := bv_le_of_not_lt hlt_pv
        intro j hj
        by_cases hjp : j = p
        · subst hjp
          exact ⟨fun h1 => by
              by_cases hc : 2 * p + 1 = idx
              · rw [hc]; exact hge_pv
              · exact hpsib0.1 h1 hc,
            fun h2 => by
              by_cases hc : 2 * p + 2 = idx
              · rw [hc]; exact hge_pv
              · exact hpsib0.2 h2 hc⟩
        · exact hother j hj (fun _ => hjp)

private theorem getElem!_append_left {xs : List (BitVec 64)} (val : BitVec 64) {k : Nat}
    (hk : k < xs.length) : (xs ++ [val])[k]! = xs[k]! := by
  have hk' : k < (xs ++ [val]).length := by
    rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hk
  rw [getElem!_pos _ k hk', List.getElem_append_left hk, ← getElem!_pos xs k hk]

theorem isMinHeap_push {xs : List (BitVec 64)} (val : BitVec 64) (h : IsMinHeap xs) :
    IsMinHeap (bheapPushList xs val) := by
  unfold bheapPushList
  have hlen1 : (xs ++ [val]).length = xs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  refine isMinHeap_siftUp_aux xs.length (xs ++ [val]) (hlen1 ▸ Nat.lt_succ_self _) ?_ ?_ ?_
  · intro j hj hne
    rw [hlen1] at hj
    by_cases hlast : j = xs.length
    · subst hlast
      exact ⟨fun h1 => absurd (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq h1 hlen1))
          (Nat.not_le_of_gt (heap_lt_left xs.length)),
        fun h2 => absurd (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq h2 hlen1))
          (Nat.not_le_of_gt (heap_lt_right xs.length))⟩
    · have hj_lt : j < xs.length := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hlast
      have horig := h j hj_lt
      have hstep : ∀ c, (c = 2 * j + 1 ∨ c = 2 * j + 2) → c < (xs ++ [val]).length →
          (xs ++ [val])[j]! ≤ (xs ++ [val])[c]! := fun c hc hclt => by
        have hcne : c ≠ xs.length := fun heq =>
          let ⟨hpar, _, hpos⟩ := heap_parent_of_child (heq ▸ hc)
          hne hpos hpar.symm
        have hc_lt : c < xs.length :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq hclt hlen1)) hcne
        rw [getElem!_append_left val hj_lt, getElem!_append_left val hc_lt]
        exact heap_node_child horig hc hc_lt
      exact ⟨hstep _ (Or.inl rfl), hstep _ (Or.inr rfl)⟩
  · intro hpos
    dsimp only
    let p := (xs.length - 1) / 2
    have hp_lt : p < xs.length := heap_parent_lt hpos
    have horig := h p hp_lt
    have hstep : ∀ c, (c = 2 * p + 1 ∨ c = 2 * p + 2) → c < (xs ++ [val]).length →
        c ≠ xs.length → (xs ++ [val])[p]! ≤ (xs ++ [val])[c]! := fun c hc hclt hcne => by
      have hc_lt : c < xs.length :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq hclt hlen1)) hcne
      rw [getElem!_append_left val hp_lt, getElem!_append_left val hc_lt]
      exact heap_node_child horig hc hc_lt
    exact ⟨hstep _ (Or.inl rfl), hstep _ (Or.inr rfl)⟩
  · intro _
    exact ⟨fun h1 => absurd (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq h1 hlen1))
        (Nat.not_le_of_gt (heap_lt_left _)),
      fun h2 => absurd (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq h2 hlen1))
        (Nat.not_le_of_gt (heap_lt_right _))⟩

/-! ## 4. Bytecode Driver Reference Model (`execBHeapModel`) -/

export ExecCommon (bytesToU64At u64ToLeBytes decodeOpPairs)

/-- Single-step state transition of `c0_bheap_exec` for capacity `cap = 64`. -/
@[expose] def bheapExecStep (xs : List (BitVec 64)) (cap : Nat) (code arg : BitVec 64) :
    List (BitVec 64) × BitVec 64 :=
  if code == 0#64 then
    if xs.length < cap then (bheapPushList xs arg, 1#64) else (xs, 0#64)
  else if code == 1#64 then
    match xs with | [] => ([], 0#64) | v :: _ => (bheapPopList xs, 1#64 ^^^ (v * 3#64))
  else if code == 2#64 then
    match xs with | [] => ([], 0#64) | v :: _ => (xs, 1#64 ^^^ (v * 5#64))
  else if code == 3#64 then ([], 1#64)
  else if code == 4#64 then
    if xs.length < cap then (xs ++ [arg], 1#64) else (xs, 0#64)
  else if code == 5#64 then (heapifyList xs, 1#64)
  else
    let e := if xs.length == 0 then 1#64 else 0#64
    (xs, BitVec.ofNat 64 xs.length ^^^ (e <<< 32))

/-- Complete reference loop model for `c0_bheap_exec`. -/
@[expose] def execBHeapLoop :
    List (BitVec 64 × BitVec 64) → Nat → BitVec 64 → List (BitVec 64) →
      BitVec 64 × List (BitVec 64)
  | [], _, acc, xs => (acc, xs)
  | p :: rest, oi, acc, xs =>
    let r := bheapExecStep xs 64 p.1 p.2
    execBHeapLoop rest (oi + 1) (execAccStep acc r.2 oi) r.1

/-- Reference output `(acc, final_len)` for `c0_bheap_exec`. -/
@[expose] def execBHeapModel (opsBytes : List UInt8) : BitVec 64 × BitVec 64 :=
  let r := execBHeapLoop (decodeOpPairs opsBytes) 0 0#64 []
  (r.1, BitVec.ofNat 64 r.2.length)

/-! ## 5. Weakest-Precondition Function Specifications -/

/-- `c0_bheap_init(h, data, cap) -> ()`. -/
@[expose] def c0BHeapInitSpec : Spec [i64, i64, i64] [] := fun (pH, pData, cap, ()) m Q _ =>
  cap.toNat < 2 ^ 61 ∧
  ∃ (hdr0 : List UInt8) (initData : List (BitVec 64)) (R : Mem 64 → Prop),
    hdr0.length = C0BinHeap.sizeof ∧ initData.length = cap.toNat ∧
    (bytes pH hdr0 ⋆ array (t := i64) pData initData ⋆ R) m ∧
    ∀ m', (BinHeap.At pH pData [] cap.toNat ⋆ R) m' → Q () m'

/-- `c0_bheap_clear(h) -> ()`. -/
@[expose] def c0BHeapClearSpec : Spec [i64] [] := fun (pH, ()) m Q _ =>
  ∃ (pData : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (BinHeap.RawAt pH pData xs cap ⋆ R) m ∧
    ∀ m', (BinHeap.At pH pData [] cap ⋆ R) m' → Q () m'

/-- `c0_bheap_len(h) -> len`. -/
@[expose] def c0BHeapLenSpec : Spec [i64] [i64] := fun (pH, ()) m Q _ =>
  ∃ (pData : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (BinHeap.RawAt pH pData xs cap ⋆ R) m ∧
    ∀ m', (BinHeap.RawAt pH pData xs cap ⋆ R) m' → Q (BitVec.ofNat 64 xs.length, ()) m'

/-- `c0_bheap_empty(h) -> 0|1`. -/
@[expose] def c0BHeapEmptySpec : Spec [i64] [i64] := fun (pH, ()) m Q _ =>
  ∃ (pData : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (BinHeap.RawAt pH pData xs cap ⋆ R) m ∧
    ∀ m', (BinHeap.RawAt pH pData xs cap ⋆ R) m' →
      Q ((if xs.length == 0 then 1#64 else 0#64), ()) m'

/-- `c0_bheap_peek(h, out) -> ok`. -/
@[expose] def c0BHeapPeekSpec : Spec [i64, i64] [i64] := fun (pH, pOut, ()) m Q _ =>
  ∃ (pData oldOut : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (BinHeap.RawAt pH pData xs cap ⋆ cell64 pOut oldOut ⋆ R) m ∧
    ∀ m', match xs with
      | [] => (BinHeap.RawAt pH pData [] cap ⋆ cell64 pOut oldOut ⋆ R) m' → Q (0#64, ()) m'
      | v :: _ => (BinHeap.RawAt pH pData xs cap ⋆ cell64 pOut v ⋆ R) m' → Q (1#64, ()) m'

/-- `c0_bheap_sift_up(data, idx) -> ()`. -/
@[expose] def c0BHeapSiftUpSpec : Spec [i64, i64] [] := fun (pData, idx, ()) m Q _ =>
  ∃ (xs slack : List (BitVec 64)) (R : Mem 64 → Prop),
    idx.toNat < xs.length ∧ xs.length + slack.length < 2 ^ 61 ∧
    (array (t := i64) pData (xs ++ slack) ⋆ R) m ∧
    ∀ m', (array (t := i64) pData (siftUpList xs idx.toNat ++ slack) ⋆ R) m' → Q () m'

/-- `c0_bheap_sift_down(data, len, idx) -> ()`. -/
@[expose] def c0BHeapSiftDownSpec : Spec [i64, i64, i64] [] := fun (pData, len, idx, ()) m Q _ =>
  ∃ (xs slack : List (BitVec 64)) (R : Mem 64 → Prop),
    xs.length = len.toNat ∧ idx.toNat ≤ xs.length ∧
    xs.length + slack.length < 2 ^ 61 ∧ (array (t := i64) pData (xs ++ slack) ⋆ R) m ∧
    ∀ m', (array (t := i64) pData (siftDownList xs idx.toNat ++ slack) ⋆ R) m' → Q () m'

/-- `c0_bheap_push(h, val) -> ok`. -/
@[expose] def c0BHeapPushSpec : Spec [i64, i64] [i64] := fun (pH, val, ()) m Q _ =>
  ∃ (pData : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (BinHeap.RawAt pH pData xs cap ⋆ R) m ∧
    ∀ m', let ok := xs.length < cap; let xs' := if ok then bheapPushList xs val else xs
      (BinHeap.RawAt pH pData xs' cap ⋆ R) m' → Q ((if ok then 1#64 else 0#64), ()) m'

/-- `c0_bheap_pop(h, out) -> ok`. -/
@[expose] def c0BHeapPopSpec : Spec [i64, i64] [i64] := fun (pH, pOut, ()) m Q _ =>
  ∃ (pData oldOut : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (BinHeap.RawAt pH pData xs cap ⋆ cell64 pOut oldOut ⋆ R) m ∧
    ∀ m', match xs with
      | [] => (BinHeap.RawAt pH pData [] cap ⋆ cell64 pOut oldOut ⋆ R) m' → Q (0#64, ()) m'
      | v :: _ =>
        (BinHeap.RawAt pH pData (bheapPopList xs) cap ⋆ cell64 pOut v ⋆ R) m' → Q (1#64, ()) m'

/-- `c0_bheap_heapify(h) -> ()`. -/
@[expose] def c0BHeapHeapifySpec : Spec [i64] [] := fun (pH, ()) m Q _ =>
  ∃ (pData : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (BinHeap.RawAt pH pData xs cap ⋆ R) m ∧
    ∀ m', (BinHeap.At pH pData (heapifyList xs) cap ⋆ R) m' → Q () m'

/-- `c0_bheap_exec(ops, ops_len, work, work_cap) -> acc`. -/
@[expose] def c0BHeapExecSpec : Spec [i64, i64, i64, i64] [i64] :=
  c0ContainerExecSpec 560 execBHeapModel
/-- `c0_bheap_fi6(ops, ops_len, work, work_cap, out, out_len) -> acc`. -/
@[expose] def c0BHeapFi6Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  c0ContainerFi6Spec 560 execBHeapModel

/-! ## 6. Specification Table & `XFree` Witnesses -/

@[expose] def e_c0_bheap_init : SpecEntry :=
  { name := "c0_bheap_init", as := [i64, i64, i64], rs := [], spec := c0BHeapInitSpec }
@[expose] def e_c0_bheap_clear : SpecEntry :=
  { name := "c0_bheap_clear", as := [i64], rs := [], spec := c0BHeapClearSpec }
@[expose] def e_c0_bheap_len : SpecEntry :=
  { name := "c0_bheap_len", as := [i64], rs := [i64], spec := c0BHeapLenSpec }
@[expose] def e_c0_bheap_empty : SpecEntry :=
  { name := "c0_bheap_empty", as := [i64], rs := [i64], spec := c0BHeapEmptySpec }
@[expose] def e_c0_bheap_peek : SpecEntry :=
  { name := "c0_bheap_peek", as := [i64, i64], rs := [i64], spec := c0BHeapPeekSpec }
@[expose] def e_c0_bheap_sift_up : SpecEntry :=
  { name := "c0_bheap_sift_up", as := [i64, i64], rs := [], spec := c0BHeapSiftUpSpec }
@[expose] def e_c0_bheap_sift_down : SpecEntry :=
  { name := "c0_bheap_sift_down", as := [i64, i64, i64], rs := [], spec := c0BHeapSiftDownSpec }
@[expose] def e_c0_bheap_push : SpecEntry :=
  { name := "c0_bheap_push", as := [i64, i64], rs := [i64], spec := c0BHeapPushSpec }
@[expose] def e_c0_bheap_pop : SpecEntry :=
  { name := "c0_bheap_pop", as := [i64, i64], rs := [i64], spec := c0BHeapPopSpec }
@[expose] def e_c0_bheap_heapify : SpecEntry :=
  { name := "c0_bheap_heapify", as := [i64], rs := [], spec := c0BHeapHeapifySpec }
@[expose] def e_c0_bheap_exec : SpecEntry :=
  { name := "c0_bheap_exec", as := [i64, i64, i64, i64], rs := [i64], spec := c0BHeapExecSpec }
@[expose] def e_c0_bheap_fi6 : SpecEntry :=
  { name := "c0_bheap_fi6", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
    spec := c0BHeapFi6Spec }

/-- Canonical specification table aligned 1-to-1 with `c0BinaryHeapMod.fns` (`12` functions). -/
@[expose] def specs : List SpecEntry :=
  [ e_c0_bheap_init, e_c0_bheap_clear, e_c0_bheap_len, e_c0_bheap_empty
  , e_c0_bheap_peek, e_c0_bheap_sift_up, e_c0_bheap_sift_down, e_c0_bheap_push
  , e_c0_bheap_pop, e_c0_bheap_heapify, e_c0_bheap_exec, e_c0_bheap_fi6
  ]

theorem specs_sigs : specs.map SpecEntry.sig = c0BinaryHeapMod.sigs := by decide
theorem specs_nodup : c0BinaryHeapMod.namesNodup :=
  Module.namesNodup_of_checkNamesNodup (by decide)

theorem c0BHeapInitSpec_xfree : Spec.XFree c0BHeapInitSpec := fun _ _ _ _ _ h => h
theorem c0BHeapClearSpec_xfree : Spec.XFree c0BHeapClearSpec := fun _ _ _ _ _ h => h
theorem c0BHeapLenSpec_xfree : Spec.XFree c0BHeapLenSpec := fun _ _ _ _ _ h => h
theorem c0BHeapEmptySpec_xfree : Spec.XFree c0BHeapEmptySpec := fun _ _ _ _ _ h => h
theorem c0BHeapPeekSpec_xfree : Spec.XFree c0BHeapPeekSpec := fun _ _ _ _ _ h => h
theorem c0BHeapSiftUpSpec_xfree : Spec.XFree c0BHeapSiftUpSpec := fun _ _ _ _ _ h => h
theorem c0BHeapSiftDownSpec_xfree : Spec.XFree c0BHeapSiftDownSpec := fun _ _ _ _ _ h => h
theorem c0BHeapPushSpec_xfree : Spec.XFree c0BHeapPushSpec := fun _ _ _ _ _ h => h
theorem c0BHeapPopSpec_xfree : Spec.XFree c0BHeapPopSpec := fun _ _ _ _ _ h => h
theorem c0BHeapHeapifySpec_xfree : Spec.XFree c0BHeapHeapifySpec := fun _ _ _ _ _ h => h
theorem c0BHeapExecSpec_xfree : Spec.XFree c0BHeapExecSpec := fun _ _ _ _ _ h => h
theorem c0BHeapFi6Spec_xfree : Spec.XFree c0BHeapFi6Spec := fun _ _ _ _ _ h => h

theorem has_c0_bheap_init {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_bheap_init" c0BHeapInitSpec :=
  h.has (e := e_c0_bheap_init) (List.mem_of_getElem? (i := 0) rfl) c0BHeapInitSpec_xfree
theorem has_c0_bheap_clear {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_bheap_clear" c0BHeapClearSpec :=
  h.has (e := e_c0_bheap_clear) (List.mem_of_getElem? (i := 1) rfl) c0BHeapClearSpec_xfree
theorem has_c0_bheap_len {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_bheap_len" c0BHeapLenSpec :=
  h.has (e := e_c0_bheap_len) (List.mem_of_getElem? (i := 2) rfl) c0BHeapLenSpec_xfree
theorem has_c0_bheap_empty {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_bheap_empty" c0BHeapEmptySpec :=
  h.has (e := e_c0_bheap_empty) (List.mem_of_getElem? (i := 3) rfl) c0BHeapEmptySpec_xfree
theorem has_c0_bheap_peek {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_bheap_peek" c0BHeapPeekSpec :=
  h.has (e := e_c0_bheap_peek) (List.mem_of_getElem? (i := 4) rfl) c0BHeapPeekSpec_xfree
theorem has_c0_bheap_sift_up {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bheap_sift_up" c0BHeapSiftUpSpec :=
  h.has (e := e_c0_bheap_sift_up) (List.mem_of_getElem? (i := 5) rfl) c0BHeapSiftUpSpec_xfree
theorem has_c0_bheap_sift_down {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bheap_sift_down" c0BHeapSiftDownSpec :=
  h.has (e := e_c0_bheap_sift_down) (List.mem_of_getElem? (i := 6) rfl) c0BHeapSiftDownSpec_xfree
theorem has_c0_bheap_push {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_bheap_push" c0BHeapPushSpec :=
  h.has (e := e_c0_bheap_push) (List.mem_of_getElem? (i := 7) rfl) c0BHeapPushSpec_xfree
theorem has_c0_bheap_pop {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_bheap_pop" c0BHeapPopSpec :=
  h.has (e := e_c0_bheap_pop) (List.mem_of_getElem? (i := 8) rfl) c0BHeapPopSpec_xfree
theorem has_c0_bheap_heapify {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bheap_heapify" c0BHeapHeapifySpec :=
  h.has (e := e_c0_bheap_heapify) (List.mem_of_getElem? (i := 9) rfl) c0BHeapHeapifySpec_xfree
theorem has_c0_bheap_exec {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_bheap_exec" c0BHeapExecSpec :=
  h.has (e := e_c0_bheap_exec) (List.mem_of_getElem? (i := 10) rfl) c0BHeapExecSpec_xfree
theorem has_c0_bheap_fi6 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_bheap_fi6" c0BHeapFi6Spec :=
  h.has (e := e_c0_bheap_fi6) (List.mem_of_getElem? (i := 11) rfl) c0BHeapFi6Spec_xfree

end

end LeanQbe.T.Std.Containers.Spec.BinaryHeap
