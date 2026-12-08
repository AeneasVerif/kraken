/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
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

namespace LeanQbe.T.Std.Containers.Spec.BinaryHeap

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.FC.RegionBytes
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
  omega

/-- Pure functional `sift_down` on a `List (BitVec 64)` matching `c0_bheap_sift_down`. -/
@[expose] def siftDownList (xs : List (BitVec 64)) (idx : Nat) : List (BitVec 64) :=
  if h : idx < xs.length / 2 then
    let left := 2 * idx + 1
    let right := left + 1
    let best := if right < xs.length ∧ xs[right]! < xs[left]! then right else left
    if xs[best]! < xs[idx]! then
      have hlen : (listSwap xs idx best).length = xs.length := by
        simp [listSwap]
      siftDownList (listSwap xs idx best) best
    else xs
  else xs
termination_by xs.length - idx
decreasing_by
  simp only [listSwap, List.length_set]
  dsimp [best, right, left]
  split <;> omega

/-- Pure push model: append `val` and sift up. -/
@[expose] def bheapPushList (xs : List (BitVec 64)) (val : BitVec 64) : List (BitVec 64) :=
  siftUpList (xs ++ [val]) xs.length

/-- Pure pop model: return `(xs[0], siftDownList (xs.dropLast replaced))`. -/
@[expose] def bheapPopList : List (BitVec 64) → List (BitVec 64)
  | [] => []
  | [_] => []
  | _ :: y :: ys =>
      let zs := y :: ys
      siftDownList (zs.getLast (by simp) :: zs.dropLast) 0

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

/-! ## 3. Permutation, Root-Minimum, & Min-Heap Preservation Lemmas -/

theorem listSwap_length {α : Type _} [Inhabited α] (xs : List α) (i j : Nat) :
    (listSwap xs i j).length = xs.length := by
  simp [listSwap]

theorem listSwap_perm {α : Type _} [Inhabited α] (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (listSwap xs i j).Perm xs := by
  by_cases heq : i = j
  · subst heq
    unfold listSwap
    rw [getElem!_pos xs i hi, List.set_getElem_self, List.set_getElem_self]
  · unfold listSwap
    rw [getElem!_pos xs j hj, getElem!_pos xs i hi]
    classical
    letI : BEq α := instBEqOfDecidableEq
    exact List.perm_iff_count.mpr fun a => by
      have hcount : ∀ {l : List α} {p : Nat} (_ : p < l.length) (v : α),
          (l.set p v).count a + (if l[p] == a then 1 else 0) =
            l.count a + (if v == a then 1 else 0) := by
        intro l p hp v
        induction l generalizing p with
        | nil => simp at hp
        | cons hd tl ih =>
          cases p with
          | zero =>
            simp only [List.set_cons_zero, List.count_cons, List.getElem_cons_zero]
            omega
          | succ p' =>
            have ih' := ih (by simp at hp; omega)
            simp only [List.set_cons_succ, List.count_cons, List.getElem_cons_succ]
            omega
      have hc1 := hcount hi xs[j]
      have hc2 := hcount (l := xs.set i xs[j]) (p := j) (by simp [hj]) xs[i]
      rw [List.getElem_set_ne heq] at hc2
      omega

theorem listSwap_getElem!_left {α : Type _} [Inhabited α] (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (listSwap xs i j)[i]! = xs[j]! := by
  unfold listSwap
  by_cases heq : i = j
  · subst heq
    rw [getElem!_pos _ i (by simp [hi]), List.getElem_set_self (by simp [hi]), getElem!_pos _ i hi]
  · rw [getElem!_pos _ i (by simp [hi]), List.getElem_set_ne (Ne.symm heq),
      List.getElem_set_self (by simp [hi])]

theorem listSwap_getElem!_right {α : Type _} [Inhabited α] (xs : List α) {i j : Nat}
    (hj : j < xs.length) :
    (listSwap xs i j)[j]! = xs[i]! := by
  unfold listSwap
  rw [getElem!_pos _ j (by simp [hj]), List.getElem_set_self (by simp [hj])]

theorem listSwap_getElem!_ne {α : Type _} [Inhabited α] (xs : List α) {i j k : Nat}
    (hki : k ≠ i) (hkj : k ≠ j) (hk : k < xs.length) :
    (listSwap xs i j)[k]! = xs[k]! := by
  unfold listSwap
  rw [getElem!_pos _ k (by simp [hk]), List.getElem_set_ne hkj.symm,
    List.getElem_set_ne hki.symm, ← getElem!_pos xs k hk]

theorem siftUpList_length (xs : List (BitVec 64)) :
    ∀ idx : Nat, (siftUpList xs idx).length = xs.length
  | 0 => by simp [siftUpList]
  | i + 1 => by
    unfold siftUpList
    dsimp only
    split
    · split
      · exact (siftUpList_length _ ((i + 1 - 1) / 2)).trans (listSwap_length _ _ _)
      · rfl
    · rfl
termination_by idx => idx

theorem siftUpList_perm (xs : List (BitVec 64)) :
    ∀ idx : Nat, (siftUpList xs idx).Perm xs
  | 0 => by simp [siftUpList]
  | i + 1 => by
    unfold siftUpList
    dsimp only
    split
    · next hlt =>
      split
      · exact (siftUpList_perm _ (i / 2)).trans (listSwap_perm xs hlt (by omega))
      · exact List.Perm.refl xs
    · exact List.Perm.refl xs
termination_by idx => idx

theorem siftDownList_perm (xs : List (BitVec 64)) (idx : Nat) :
    (siftDownList xs idx).Perm xs := by
  unfold siftDownList
  split
  · next h =>
    let left := 2 * idx + 1
    let right := left + 1
    let best := if right < xs.length ∧ xs[right]! < xs[left]! then right else left
    change (if xs[best]! < xs[idx]! then siftDownList (listSwap xs idx best) best else xs).Perm xs
    split
    · have hbest_lt : best < xs.length := by
        dsimp [best, right, left]; split <;> omega
      exact (siftDownList_perm (listSwap xs idx best) best).trans
        (listSwap_perm xs (by omega) hbest_lt)
    · exact List.Perm.refl xs
  · exact List.Perm.refl xs
termination_by xs.length - idx
decreasing_by
  simp only [listSwap, List.length_set]
  try dsimp [best, right, left]
  split <;> omega

theorem siftDownList_length (xs : List (BitVec 64)) (idx : Nat) :
    (siftDownList xs idx).length = xs.length :=
  (siftDownList_perm xs idx).length_eq

theorem heapifyLoop_length (xs : List (BitVec 64)) (k : Nat) :
    (heapifyLoop xs k).length = xs.length := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => simp [heapifyLoop, ih, siftDownList_length]

theorem heapifyLoop_perm (xs : List (BitVec 64)) (k : Nat) :
    (heapifyLoop xs k).Perm xs := by
  induction k generalizing xs with
  | zero => exact List.Perm.refl xs
  | succ k ih => exact (ih _).trans (siftDownList_perm xs k)

theorem heapifyList_length (xs : List (BitVec 64)) :
    (heapifyList xs).length = xs.length :=
  heapifyLoop_length xs (xs.length / 2)

theorem heapifyList_perm (xs : List (BitVec 64)) :
    (heapifyList xs).Perm xs :=
  heapifyLoop_perm xs (xs.length / 2)

theorem IsMinHeap.root_le_index {xs : List (BitVec 64)} (h : IsMinHeap xs) :
    ∀ j, j < xs.length → xs[0]! ≤ xs[j]!
  | 0, _ => BitVec.le_refl _
  | k + 1, hj => by
    let p := k / 2
    have hnode := h p (by omega)
    have hroot_p := h.root_le_index p (by omega)
    by_cases heven : k % 2 = 0
    · have hch : 2 * p + 1 = k + 1 := by omega
      exact BitVec.le_trans hroot_p (hch ▸ hnode.1 (by omega))
    · have hch : 2 * p + 2 = k + 1 := by omega
      exact BitVec.le_trans hroot_p (hch ▸ hnode.2 (by omega))
termination_by j => j

theorem IsMinHeap.root_le_mem {xs : List (BitVec 64)} (h : IsMinHeap xs) (_hne : xs ≠ []) :
    ∀ x ∈ xs, xs[0]! ≤ x := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨i, hi, rfl⟩
  rw [← getElem!_pos xs i hi]
  exact h.root_le_index i hi

theorem heapFrom_zero_iff (xs : List (BitVec 64)) : HeapFrom 0 xs ↔ IsMinHeap xs := by
  constructor
  · intro h i hi; exact h i (Nat.zero_le _) hi
  · intro h i _ hi; exact h i hi

theorem heapFrom_half (xs : List (BitVec 64)) : HeapFrom (xs.length / 2) xs := by
  intro i hlo hi
  exact ⟨fun h => False.elim (by omega), fun h => False.elim (by omega)⟩

private theorem bv_le_of_not_lt {a b : BitVec 64} (h : ¬ a < b) : b ≤ a := by
  rw [BitVec.le_def]; rw [BitVec.lt_def] at h; omega

/-- Key step invariance for bottom-up / top-down `siftDown`. -/
private theorem heapFrom_siftDown_aux (lo : Nat) (xs : List (BitVec 64)) (bad : Nat)
    (hlo : lo ≤ bad)
    (hother : ∀ j, lo ≤ j → j < xs.length → j ≠ bad → HeapNodeOk xs j)
    (hgp : ∀ (_ : lo < bad), let p := (bad - 1) / 2
      (2 * bad + 1 < xs.length → xs[p]! ≤ xs[2 * bad + 1]!) ∧
      (2 * bad + 2 < xs.length → xs[p]! ≤ xs[2 * bad + 2]!)) :
    HeapFrom lo (siftDownList xs bad) := by
  unfold siftDownList
  split
  · next hlt =>
    let left := 2 * bad + 1
    let right := left + 1
    let best := if right < xs.length ∧ xs[right]! < xs[left]! then right else left
    change HeapFrom lo
      (if xs[best]! < xs[bad]! then siftDownList (listSwap xs bad best) best else xs)
    have hbest_def :
        best = if right < xs.length ∧ xs[right]! < xs[left]! then right else left := rfl
    have hleft_lt : left < xs.length := by dsimp [left]; omega
    have hbest_lt : best < xs.length := by rw [hbest_def]; dsimp [left, right]; split <;> omega
    have hbest_cases : best = 2 * bad + 1 ∨ best = 2 * bad + 2 := by
      rw [hbest_def]; dsimp [left, right]; split <;> omega
    by_cases hbest_lt_bad : xs[best]! < xs[bad]!
    case neg =>
      rw [ite_eq_right hbest_lt_bad]
      have hle_best : xs[bad]! ≤ xs[best]! := bv_le_of_not_lt hbest_lt_bad
      have hbad_ok : HeapNodeOk xs bad := by
        constructor
        · intro h1
          rw [hbest_def] at hle_best
          split at hle_best
          · next hc => exact BitVec.le_trans hle_best (BitVec.le_of_lt hc.2)
          · exact hle_best
        · intro h2
          rw [hbest_def] at hle_best
          split at hle_best
          · exact hle_best
          · next hnc =>
            exact BitVec.le_trans hle_best (bv_le_of_not_lt fun h => hnc ⟨h2, h⟩)
      intro i hilo hilt
      by_cases heq : i = bad
      · subst heq; exact hbad_ok
      · exact hother i hilo hilt heq
    rw [ite_eq_left hbest_lt_bad]
    have hbest_gt : bad < best := by rw [hbest_def]; dsimp [left, right]; split <;> omega
    have hparent_best : (best - 1) / 2 = bad := by
      rw [hbest_def]; dsimp [left, right]; split <;> omega
    have hbest_le_left : xs[best]! ≤ xs[left]! := by
      rw [hbest_def]; split
      · next hc => exact BitVec.le_of_lt hc.2
      · exact BitVec.le_refl _
    have hbest_le_right : right < xs.length → xs[best]! ≤ xs[right]! := by
      intro hr; rw [hbest_def]; split
      · exact BitVec.le_refl _
      · next hnc => exact bv_le_of_not_lt fun h => hnc ⟨hr, h⟩
    let xs' := listSwap xs bad best
    have hlen' : xs'.length = xs.length := listSwap_length xs bad best
    have hother' : ∀ j, lo ≤ j → j < xs'.length → j ≠ best → HeapNodeOk xs' j := by
      intro j hjlo hjlt hjne
      rw [hlen'] at hjlt
      by_cases heqBad : j = bad
      · subst heqBad
        constructor
        · intro hl'
          rw [hlen'] at hl'
          rw [listSwap_getElem!_left xs (by omega) hbest_lt]
          by_cases hbl : best = 2 * j + 1
          · rw [← hbl, listSwap_getElem!_right xs hbest_lt]
            exact BitVec.le_of_lt hbest_lt_bad
          · have hneq_bad : 2 * j + 1 ≠ j := by omega
            rw [listSwap_getElem!_ne xs hneq_bad (fun h => hbl h.symm) hl']
            exact hbest_le_left
        · intro hr'
          rw [hlen'] at hr'
          rw [listSwap_getElem!_left xs (by omega) hbest_lt]
          by_cases hbr : best = 2 * j + 2
          · rw [← hbr, listSwap_getElem!_right xs hbest_lt]
            exact BitVec.le_of_lt hbest_lt_bad
          · have hneq_bad : 2 * j + 2 ≠ j := by omega
            rw [listSwap_getElem!_ne xs hneq_bad (fun h => hbr h.symm) hr']
            exact hbest_le_right hr'
      · have hjold := hother j hjlo hjlt heqBad
        have hsj : xs'[j]! = xs[j]! := listSwap_getElem!_ne xs heqBad hjne hjlt
        constructor
        · intro hl'
          rw [hlen'] at hl'
          rw [hsj]
          by_cases hcBad : 2 * j + 1 = bad
          · have hgtLo : lo < bad := by omega
            rw [hcBad, listSwap_getElem!_left xs (by omega) hbest_lt]
            have hjp : j = (bad - 1) / 2 := by omega
            have h1 := hjold.1 (by omega)
            have h2 := hjold.2 (by omega)
            have hg := hgp hgtLo; dsimp only at hg
            by_cases hbeven : best = 2 * bad + 1
            · rw [hbeven, hjp]; exact hg.1 (by omega)
            · have hbeven2 : best = 2 * bad + 2 := by
                rw [hbest_def] at hbeven ⊢; dsimp [left, right] at hbeven ⊢
                by_cases hcr : 2 * bad + 2 < xs.length ∧ xs[2 * bad + 2]! < xs[2 * bad + 1]! <;>
                  simp [hcr] at hbeven ⊢ <;> omega
              rw [hbeven2, hjp]; exact hg.2 (by omega)
          · have hcBest : 2 * j + 1 ≠ best := by omega
            rw [listSwap_getElem!_ne xs hcBad hcBest hl']
            exact hjold.1 hl'
        · intro hr'
          rw [hlen'] at hr'
          rw [hsj]
          by_cases hcBad : 2 * j + 2 = bad
          · have hgtLo : lo < bad := by omega
            rw [hcBad, listSwap_getElem!_left xs (by omega) hbest_lt]
            have hjp : j = (bad - 1) / 2 := by omega
            have hg := hgp hgtLo; dsimp only at hg
            by_cases hbeven : best = 2 * bad + 1
            · rw [hbeven, hjp]; exact hg.1 (by omega)
            · have hbeven2 : best = 2 * bad + 2 := by
                rw [hbest_def] at hbeven ⊢; dsimp [left, right] at hbeven ⊢
                by_cases hcr : 2 * bad + 2 < xs.length ∧ xs[2 * bad + 2]! < xs[2 * bad + 1]! <;>
                  simp [hcr] at hbeven ⊢ <;> omega
              rw [hbeven2, hjp]; exact hg.2 (by omega)
          · have hcBest : 2 * j + 2 ≠ best := by omega
            rw [listSwap_getElem!_ne xs hcBad hcBest hr']
            exact hjold.2 hr'
    have hgp' : ∀ (_ : lo < best), let p := (best - 1) / 2
        (2 * best + 1 < xs'.length → xs'[p]! ≤ xs'[2 * best + 1]!) ∧
        (2 * best + 2 < xs'.length → xs'[p]! ≤ xs'[2 * best + 2]!) := by
      intro _
      dsimp only
      rw [hparent_best]
      have hbestOld := hother best (by omega) hbest_lt (by omega)
      rw [hlen', listSwap_getElem!_left xs (by omega) hbest_lt]
      constructor
      · intro h1
        rw [listSwap_getElem!_ne xs (by omega) (by omega) h1]
        exact hbestOld.1 h1
      · intro h2
        rw [listSwap_getElem!_ne xs (by omega) (by omega) h2]
        exact hbestOld.2 h2
    exact heapFrom_siftDown_aux lo xs' best (by omega) hother' hgp'
  · next hge =>
    intro i hilo hilt
    by_cases heq : i = bad
    · subst heq
      exact ⟨fun h => False.elim (by omega), fun h => False.elim (by omega)⟩
    · exact hother i hilo hilt heq
termination_by xs.length - bad
decreasing_by
  simp only [listSwap, List.length_set]
  try dsimp [best, right, left]
  split <;> omega

theorem heapFrom_siftDown {lo : Nat} {xs : List (BitVec 64)} (h : HeapFrom (lo + 1) xs) :
    HeapFrom lo (siftDownList xs lo) :=
  heapFrom_siftDown_aux lo xs lo (Nat.le_refl _)
    (fun j hjlo hjlt hjne => h j (by omega) hjlt)
    (fun hlt => False.elim (by omega))

theorem isMinHeap_heapifyList (xs : List (BitVec 64)) : IsMinHeap (heapifyList xs) := by
  have hloop : ∀ k xs, HeapFrom k xs → IsMinHeap (heapifyLoop xs k) := by
    intro k
    induction k with
    | zero =>
      intro ys hy
      exact (heapFrom_zero_iff ys).mp hy
    | succ k ih =>
      intro ys hy
      exact ih (siftDownList ys k) (heapFrom_siftDown hy)
  exact hloop (xs.length / 2) xs (heapFrom_half xs)

theorem isMinHeap_pop {xs : List (BitVec 64)} (h : IsMinHeap xs) :
    IsMinHeap (bheapPopList xs) := by
  cases xs with
  | nil => simp [bheapPopList, IsMinHeap]
  | cons hd tl =>
    cases tl with
    | nil => simp [bheapPopList, IsMinHeap]
    | cons b bs =>
      unfold bheapPopList
      rw [← heapFrom_zero_iff]
      apply heapFrom_siftDown
      intro i hi1 hi2
      have hlen_tail : ((b :: bs).getLast (by simp) :: (b :: bs).dropLast).length =
          (b :: bs).length := by
        simp
      have hi_orig : i + 1 < (hd :: b :: bs).length := by simpa [hlen_tail] using hi2
      have horig := h i (by omega)
      have hn : 1 ≤ i := hi1
      have get_eq : ∀ k, 1 ≤ k → k < (b :: bs).length →
          ((b :: bs).getLast (by simp) :: (b :: bs).dropLast)[k]! = (hd :: b :: bs)[k]! := by
        intro k hk1 hk2
        cases k with
        | zero => omega
        | succ k' =>
          simp only [List.length_cons] at hk2
          rw [getElem!_pos _ (k' + 1)
                (by simp only [List.length_cons, List.length_dropLast]; omega),
            List.getElem_cons_succ,
            List.getElem_dropLast (by simp only [List.length_dropLast, List.length_cons]; omega),
            getElem!_pos _ (k' + 1) (by simp only [List.length_cons]; omega),
            List.getElem_cons_succ]
      constructor
      · intro h1
        simp only [List.length_cons, List.length_dropLast] at h1
        rw [get_eq i hn (by omega),
          get_eq (2 * i + 1) (by omega) (by simp only [List.length_cons]; omega)]
        exact horig.1 (by simp only [List.length_cons]; omega)
      · intro h2
        simp only [List.length_cons, List.length_dropLast] at h2
        rw [get_eq i hn (by omega),
          get_eq (2 * i + 2) (by omega) (by simp only [List.length_cons]; omega)]
        exact horig.2 (by simp only [List.length_cons]; omega)

/-- Key invariance step for bottom-up `siftUpList`. -/
private theorem isMinHeap_siftUp_aux :
    ∀ idx (xs : List (BitVec 64)),
      idx < xs.length →
      (∀ j, j < xs.length → (0 < idx → j ≠ (idx - 1) / 2) → HeapNodeOk xs j) →
      (0 < idx →
        let p := (idx - 1) / 2
        (2 * p + 1 < xs.length → 2 * p + 1 ≠ idx → xs[p]! ≤ xs[2 * p + 1]!) ∧
        (2 * p + 2 < xs.length → 2 * p + 2 ≠ idx → xs[p]! ≤ xs[2 * p + 2]!)) →
      (0 < idx →
        let p := (idx - 1) / 2
        (2 * idx + 1 < xs.length → xs[p]! ≤ xs[2 * idx + 1]!) ∧
        (2 * idx + 2 < xs.length → xs[p]! ≤ xs[2 * idx + 2]!)) →
      IsMinHeap (siftUpList xs idx)
  | 0, xs, _, hother, _, _ => by
    intro j hj
    simp only [siftUpList] at hj ⊢
    exact hother j hj (fun h => False.elim (by omega))
  | i + 1, xs, hlt, hother, hpsib, hchild => by
    let idx := i + 1
    let p := i / 2
    unfold siftUpList
    dsimp only
    rw [ite_eq_left hlt]
    change IsMinHeap (if xs[idx]! < xs[p]! then siftUpList (listSwap xs idx p) p else xs)
    by_cases hlt_pv : xs[idx]! < xs[p]!
    · rw [ite_eq_left hlt_pv]
      let xs' := listSwap xs idx p
      have hlen' : xs'.length = xs.length := listSwap_length xs idx p
      have hp_lt : p < xs.length := by omega
      have hpsib0 := hpsib (by omega)
      have hch0 := hchild (by omega)
      dsimp only at hpsib0 hch0
      have hp_ok' : HeapNodeOk xs' p := by
        constructor
        · intro h1
          rw [hlen'] at h1
          rw [listSwap_getElem!_right xs hp_lt]
          by_cases hc : 2 * p + 1 = idx
          · rw [hc, listSwap_getElem!_left xs hlt hp_lt]
            exact BitVec.le_of_lt hlt_pv
          · rw [listSwap_getElem!_ne xs (by omega) (by omega) h1]
            exact BitVec.le_trans (BitVec.le_of_lt hlt_pv) (hpsib0.1 h1 hc)
        · intro h2
          rw [hlen'] at h2
          rw [listSwap_getElem!_right xs hp_lt]
          by_cases hc : 2 * p + 2 = idx
          · rw [hc, listSwap_getElem!_left xs hlt hp_lt]
            exact BitVec.le_of_lt hlt_pv
          · rw [listSwap_getElem!_ne xs (by omega) (by omega) h2]
            exact BitVec.le_trans (BitVec.le_of_lt hlt_pv) (hpsib0.2 h2 hc)
      have hidx_ok' : HeapNodeOk xs' idx := by
        constructor
        · intro h1
          rw [hlen'] at h1
          rw [listSwap_getElem!_left xs hlt hp_lt,
            listSwap_getElem!_ne xs (by omega) (by omega) h1]
          exact hch0.1 h1
        · intro h2
          rw [hlen'] at h2
          rw [listSwap_getElem!_left xs hlt hp_lt,
            listSwap_getElem!_ne xs (by omega) (by omega) h2]
          exact hch0.2 h2
      have hother' : ∀ j, j < xs'.length → (0 < p → j ≠ (p - 1) / 2) → HeapNodeOk xs' j := by
        intro j hjlt hjne
        rw [hlen'] at hjlt
        by_cases heqp : j = p
        · subst heqp; exact hp_ok'
        · by_cases heqidx : j = idx
          · subst heqidx; exact hidx_ok'
          · have hjold := hother j hjlt (fun _ => by omega)
            have hsj : xs'[j]! = xs[j]! := listSwap_getElem!_ne xs heqidx heqp hjlt
            constructor
            · intro h1
              rw [hlen'] at h1
              rw [hsj]
              by_cases hcp : 2 * j + 1 = p
              · omega
              · by_cases hcidx : 2 * j + 1 = idx
                · omega
                · rw [listSwap_getElem!_ne xs hcidx hcp h1]
                  exact hjold.1 h1
            · intro h2
              rw [hlen'] at h2
              rw [hsj]
              by_cases hcp : 2 * j + 2 = p
              · omega
              · by_cases hcidx : 2 * j + 2 = idx
                · omega
                · rw [listSwap_getElem!_ne xs hcidx hcp h2]
                  exact hjold.2 h2
      have hpsib' : 0 < p →
          let pp := (p - 1) / 2
          (2 * pp + 1 < xs'.length → 2 * pp + 1 ≠ p → xs'[pp]! ≤ xs'[2 * pp + 1]!) ∧
          (2 * pp + 2 < xs'.length → 2 * pp + 2 ≠ p → xs'[pp]! ≤ xs'[2 * pp + 2]!) := by
        intro hppos
        dsimp only
        have hpp_old := hother ((p - 1) / 2) (by omega) (fun _ => by omega)
        have hpp_eq : xs'[(p - 1) / 2]! = xs[(p - 1) / 2]! :=
          listSwap_getElem!_ne xs (by omega) (by omega) (by omega)
        rw [hpp_eq]
        constructor
        · intro h1 _
          rw [hlen'] at h1
          rw [listSwap_getElem!_ne xs (by omega) (by omega) h1]
          exact hpp_old.1 h1
        · intro h2 _
          rw [hlen'] at h2
          rw [listSwap_getElem!_ne xs (by omega) (by omega) h2]
          exact hpp_old.2 h2
      have hchild' : 0 < p →
          let pp := (p - 1) / 2
          (2 * p + 1 < xs'.length → xs'[pp]! ≤ xs'[2 * p + 1]!) ∧
          (2 * p + 2 < xs'.length → xs'[pp]! ≤ xs'[2 * p + 2]!) := by
        intro hppos
        dsimp only
        have hpp_old := hother ((p - 1) / 2) (by omega) (fun _ => by omega)
        have hpp_eq : xs'[(p - 1) / 2]! = xs[(p - 1) / 2]! :=
          listSwap_getElem!_ne xs (by omega) (by omega) (by omega)
        have hpp_le_p : xs[(p - 1) / 2]! ≤ xs[p]! := by
          by_cases hodd : p = 2 * ((p - 1) / 2) + 1
          · rw [congrArg (fun k => xs[k]!) hodd]
            exact hpp_old.1 (by omega)
          · have hev : p = 2 * ((p - 1) / 2) + 2 := by omega
            rw [congrArg (fun k => xs[k]!) hev]
            exact hpp_old.2 (by omega)
        rw [hpp_eq]
        constructor
        · intro h1
          rw [hlen'] at h1
          by_cases hc : 2 * p + 1 = idx
          · rw [hc, listSwap_getElem!_left xs hlt hp_lt]; exact hpp_le_p
          · rw [listSwap_getElem!_ne xs hc (by omega) h1]
            exact BitVec.le_trans hpp_le_p (hpsib0.1 h1 hc)
        · intro h2
          rw [hlen'] at h2
          by_cases hc : 2 * p + 2 = idx
          · rw [hc, listSwap_getElem!_left xs hlt hp_lt]; exact hpp_le_p
          · rw [listSwap_getElem!_ne xs hc (by omega) h2]
            exact BitVec.le_trans hpp_le_p (hpsib0.2 h2 hc)
      exact isMinHeap_siftUp_aux p xs' (by omega) hother' hpsib' hchild'
    · rw [ite_eq_right hlt_pv]
      have hge_pv : xs[p]! ≤ xs[idx]! := bv_le_of_not_lt hlt_pv
      have hpsib0 := hpsib (by omega)
      dsimp only at hpsib0
      intro j hj
      by_cases hjp : j = p
      · subst hjp
        constructor
        · intro h1
          by_cases hc : 2 * p + 1 = idx
          · rw [hc]; exact hge_pv
          · exact hpsib0.1 h1 hc
        · intro h2
          by_cases hc : 2 * p + 2 = idx
          · rw [hc]; exact hge_pv
          · exact hpsib0.2 h2 hc
      · exact hother j hj (fun _ => hjp)
termination_by idx _ => idx
decreasing_by
  omega

theorem isMinHeap_push {xs : List (BitVec 64)} (val : BitVec 64) (h : IsMinHeap xs) :
    IsMinHeap (bheapPushList xs val) := by
  unfold bheapPushList
  refine isMinHeap_siftUp_aux xs.length (xs ++ [val]) (by simp) ?_ ?_ ?_
  · intro j hj hne
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlast : j = xs.length
    · subst hlast
      exact ⟨fun h => by simp only [List.length_append, List.length_singleton] at h; omega,
        fun h => by simp only [List.length_append, List.length_singleton] at h; omega⟩
    · have hj_lt : j < xs.length := by omega
      have horig := h j hj_lt
      have hsj : (xs ++ [val])[j]! = xs[j]! := by
        rw [getElem!_pos _ j (by simp; omega), List.getElem_append_left hj_lt,
          getElem!_pos _ j hj_lt]
      constructor
      · intro h1
        rw [hsj]
        by_cases hc : 2 * j + 1 = xs.length
        · omega
        · have h1' : 2 * j + 1 < xs.length := by simp at h1; omega
          rw [getElem!_pos _ (2 * j + 1) (by simp; omega), List.getElem_append_left h1',
            ← getElem!_pos _ (2 * j + 1) h1']
          exact horig.1 h1'
      · intro h2
        rw [hsj]
        by_cases hc : 2 * j + 2 = xs.length
        · omega
        · have h2' : 2 * j + 2 < xs.length := by simp at h2; omega
          rw [getElem!_pos _ (2 * j + 2) (by simp; omega), List.getElem_append_left h2',
            ← getElem!_pos _ (2 * j + 2) h2']
          exact horig.2 h2'
  · intro hpos
    dsimp only
    let p := (xs.length - 1) / 2
    have horig := h p (by omega)
    have hp_lt : p < xs.length := by omega
    have hsp : (xs ++ [val])[p]! = xs[p]! := by
      rw [getElem!_pos _ p (by simp; omega), List.getElem_append_left hp_lt,
        getElem!_pos _ p hp_lt]
    constructor
    · intro h1 hne
      have h1' : 2 * p + 1 < xs.length := by simp at h1; omega
      rw [hsp, getElem!_pos _ (2 * p + 1) (by simp; omega), List.getElem_append_left h1',
        ← getElem!_pos _ (2 * p + 1) h1']
      exact horig.1 h1'
    · intro h2 hne
      have h2' : 2 * p + 2 < xs.length := by simp at h2; omega
      rw [hsp, getElem!_pos _ (2 * p + 2) (by simp; omega), List.getElem_append_left h2',
        ← getElem!_pos _ (2 * p + 2) h2']
      exact horig.2 h2'
  · intro _
    exact ⟨fun h => False.elim (by simp at h; omega),
      fun h => False.elim (by simp at h; omega)⟩

/-! ## 4. Bytecode Driver Reference Model (`execBHeapModel`) -/

/-- Decode little-endian `u64` from `8` bytes at `off`. -/
@[expose] def bytesToU64At (xs : List UInt8) (off : Nat) : BitVec 64 :=
  (List.range 8).foldl
    (fun acc i => acc ||| (BitVec.ofNat 64 (xs.getD (off + i) 0).toNat <<< BitVec.ofNat 64 (8 * i)))
    0#64

/-- Encode a `BitVec 64` as 8 little-endian bytes. -/
@[expose] def u64ToLeBytes (x : BitVec 64) : List UInt8 :=
  (List.range 8).map (fun i => UInt8.ofNat ((x >>> BitVec.ofNat 64 (8 * i)).toNat % 256))

/-- Decode 16-byte `(opcode, arg)` pairs. -/
@[expose] def decodeOpPairs (opsBytes : List UInt8) : List (BitVec 64 × BitVec 64) :=
  (List.range (opsBytes.length / 16)).map fun oi =>
    (bytesToU64At opsBytes (16 * oi), bytesToU64At opsBytes (16 * oi + 8))

/-- Single-step state transition of `c0_bheap_exec` for capacity `cap = 64`. -/
@[expose] def bheapExecStep (xs : List (BitVec 64)) (cap : Nat) (code arg : BitVec 64) :
    List (BitVec 64) × BitVec 64 :=
  if code == 0#64 then
    if xs.length < cap then (bheapPushList xs arg, 1#64) else (xs, 0#64)
  else if code == 1#64 then
    match xs with
    | [] => ([], 0#64)
    | v :: _ => (bheapPopList xs, 1#64 ^^^ (v * 3#64))
  else if code == 2#64 then
    match xs with
    | [] => ([], 0#64)
    | v :: _ => (xs, 1#64 ^^^ (v * 5#64))
  else if code == 3#64 then
    ([], 1#64)
  else if code == 4#64 then
    if xs.length < cap then (xs ++ [arg], 1#64) else (xs, 0#64)
  else if code == 5#64 then
    (heapifyList xs, 1#64)
  else
    let e := if xs.length == 0 then 1#64 else 0#64
    (xs, BitVec.ofNat 64 xs.length ^^^ (e <<< 32))

/-- Complete reference loop model for `c0_bheap_exec`. -/
@[expose] def execBHeapLoop :
    List (BitVec 64 × BitVec 64) → Nat → BitVec 64 → List (BitVec 64) →
      BitVec 64 × List (BitVec 64)
  | [], _, acc, xs => (acc, xs)
  | (code, arg) :: rest, oi, acc, xs =>
    let (xs', res) := bheapExecStep xs 64 code arg
    let acc' := (acc * 1315423911#64) ^^^ (res + BitVec.ofNat 64 oi * 17#64 + 1#64)
    execBHeapLoop rest (oi + 1) acc' xs'

/-- Reference output `(acc, final_len)` for `c0_bheap_exec`. -/
@[expose] def execBHeapModel (opsBytes : List UInt8) : BitVec 64 × BitVec 64 :=
  let (acc, xs) := execBHeapLoop (decodeOpPairs opsBytes) 0 0#64 []
  (acc, BitVec.ofNat 64 xs.length)

/-! ## 5. Weakest-Precondition Function Specifications -/

/-- `c0_bheap_init(h, data, cap) -> ()`. -/
@[expose] def c0BHeapInitSpec : Spec [i64, i64, i64] [] :=
  fun (pH, pData, cap, ()) m Q _ =>
    cap.toNat < 2 ^ 61 ∧
    ∃ (hdr0 : List UInt8) (initData : List (BitVec 64)) (R : Mem 64 → Prop),
      hdr0.length = C0BinHeap.sizeof ∧
      initData.length = cap.toNat ∧
      (bytes pH hdr0 ⋆ array (t := i64) pData initData ⋆ R) m ∧
      ∀ m', (BinHeap.At pH pData [] cap.toNat ⋆ R) m' → Q () m'

/-- `c0_bheap_clear(h) -> ()`. -/
@[expose] def c0BHeapClearSpec : Spec [i64] [] :=
  fun (pH, ()) m Q _ =>
    ∃ (pData : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
      (BinHeap.RawAt pH pData xs cap ⋆ R) m ∧
      ∀ m', (BinHeap.At pH pData [] cap ⋆ R) m' → Q () m'

/-- `c0_bheap_len(h) -> len`. -/
@[expose] def c0BHeapLenSpec : Spec [i64] [i64] :=
  fun (pH, ()) m Q _ =>
    ∃ (pData : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
      (BinHeap.RawAt pH pData xs cap ⋆ R) m ∧
      ∀ m', (BinHeap.RawAt pH pData xs cap ⋆ R) m' → Q (BitVec.ofNat 64 xs.length, ()) m'

/-- `c0_bheap_empty(h) -> 0|1`. -/
@[expose] def c0BHeapEmptySpec : Spec [i64] [i64] :=
  fun (pH, ()) m Q _ =>
    ∃ (pData : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
      (BinHeap.RawAt pH pData xs cap ⋆ R) m ∧
      ∀ m', (BinHeap.RawAt pH pData xs cap ⋆ R) m' →
        Q ((if xs.length == 0 then 1#64 else 0#64), ()) m'

/-- `c0_bheap_peek(h, out) -> ok`. -/
@[expose] def c0BHeapPeekSpec : Spec [i64, i64] [i64] :=
  fun (pH, pOut, ()) m Q _ =>
    ∃ (pData oldOut : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
      (BinHeap.RawAt pH pData xs cap ⋆ cell64 pOut oldOut ⋆ R) m ∧
      ∀ m',
        match xs with
        | [] => (BinHeap.RawAt pH pData [] cap ⋆ cell64 pOut oldOut ⋆ R) m' → Q (0#64, ()) m'
        | v :: _ => (BinHeap.RawAt pH pData xs cap ⋆ cell64 pOut v ⋆ R) m' → Q (1#64, ()) m'

/-- `c0_bheap_sift_up(data, idx) -> ()`. -/
@[expose] def c0BHeapSiftUpSpec : Spec [i64, i64] [] :=
  fun (pData, idx, ()) m Q _ =>
    ∃ (xs slack : List (BitVec 64)) (R : Mem 64 → Prop),
      idx.toNat < xs.length ∧
      xs.length + slack.length < 2 ^ 61 ∧
      (array (t := i64) pData (xs ++ slack) ⋆ R) m ∧
      ∀ m',
        (array (t := i64) pData (siftUpList xs idx.toNat ++ slack) ⋆ R) m' → Q () m'

/-- `c0_bheap_sift_down(data, len, idx) -> ()`. -/
@[expose] def c0BHeapSiftDownSpec : Spec [i64, i64, i64] [] :=
  fun (pData, len, idx, ()) m Q _ =>
    ∃ (xs slack : List (BitVec 64)) (R : Mem 64 → Prop),
      xs.length = len.toNat ∧
      idx.toNat ≤ xs.length ∧
      xs.length + slack.length < 2 ^ 61 ∧
      (array (t := i64) pData (xs ++ slack) ⋆ R) m ∧
      ∀ m',
        (array (t := i64) pData (siftDownList xs idx.toNat ++ slack) ⋆ R) m' → Q () m'

/-- `c0_bheap_push(h, val) -> ok`. -/
@[expose] def c0BHeapPushSpec : Spec [i64, i64] [i64] :=
  fun (pH, val, ()) m Q _ =>
    ∃ (pData : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
      (BinHeap.RawAt pH pData xs cap ⋆ R) m ∧
      ∀ m',
        let ok := xs.length < cap
        let xs' := if ok then bheapPushList xs val else xs
        (BinHeap.RawAt pH pData xs' cap ⋆ R) m' →
        Q ((if ok then 1#64 else 0#64), ()) m'

/-- `c0_bheap_pop(h, out) -> ok`. -/
@[expose] def c0BHeapPopSpec : Spec [i64, i64] [i64] :=
  fun (pH, pOut, ()) m Q _ =>
    ∃ (pData oldOut : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
      (BinHeap.RawAt pH pData xs cap ⋆ cell64 pOut oldOut ⋆ R) m ∧
      ∀ m',
        match xs with
        | [] => (BinHeap.RawAt pH pData [] cap ⋆ cell64 pOut oldOut ⋆ R) m' → Q (0#64, ()) m'
        | v :: _ =>
          (BinHeap.RawAt pH pData (bheapPopList xs) cap ⋆ cell64 pOut v ⋆ R) m' → Q (1#64, ()) m'

/-- `c0_bheap_heapify(h) -> ()`. -/
@[expose] def c0BHeapHeapifySpec : Spec [i64] [] :=
  fun (pH, ()) m Q _ =>
    ∃ (pData : BitVec 64) (xs : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
      (BinHeap.RawAt pH pData xs cap ⋆ R) m ∧
      ∀ m', (BinHeap.At pH pData (heapifyList xs) cap ⋆ R) m' → Q () m'

/-- `c0_bheap_exec(ops, ops_len, work, work_cap) -> acc`. -/
@[expose] def c0BHeapExecSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pOps, opsLen, pWork, workCap, ()) m Q _ =>
    560 ≤ workCap.toNat ∧
    workCap.toNat < 2 ^ 64 ∧
    ∃ (opsBytes : List UInt8) (workRem : Nat) (R : Mem 64 → Prop),
      opsBytes.length = opsLen.toNat ∧
      opsBytes.length < 2 ^ 64 ∧
      workRem = workCap.toNat - 16 ∧
      (byteArr pOps opsBytes ⋆ region pWork 16 ⋆
        region (pWork + 16#64) workRem ⋆ R) m ∧
      ∀ m',
        let (acc, len) := execBHeapModel opsBytes
        (byteArr pOps opsBytes ⋆
          byteArr pWork (u64ToLeBytes acc ++ u64ToLeBytes len) ⋆
          region (pWork + 16#64) workRem ⋆ R) m' →
        Q (acc, ()) m'

/-- `c0_bheap_fi6(ops, ops_len, work, work_cap, out, out_len) -> acc`. -/
@[expose] def c0BHeapFi6Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pOps, opsLen, pWork, workCap, pOut, outLen, ()) m Q _ =>
    560 ≤ workCap.toNat ∧
    workCap.toNat < 2 ^ 64 ∧
    16 ≤ outLen.toNat ∧
    outLen.toNat < 2 ^ 64 ∧
    ∃ (opsBytes : List UInt8) (workRem : Nat) (outTail : Nat) (R : Mem 64 → Prop),
      opsBytes.length = opsLen.toNat ∧
      opsBytes.length < 2 ^ 64 ∧
      workRem = workCap.toNat - 16 ∧
      outTail = outLen.toNat - 16 ∧
      (byteArr pOps opsBytes ⋆
        region pWork 16 ⋆ region (pWork + 16#64) workRem ⋆
        region pOut 16 ⋆ region (pOut + 16#64) outTail ⋆ R) m ∧
      ∀ m',
        let (acc, len) := execBHeapModel opsBytes
        let outBs := u64ToLeBytes acc ++ u64ToLeBytes len
        (byteArr pOps opsBytes ⋆
          byteArr pWork outBs ⋆ region (pWork + 16#64) workRem ⋆
          byteArr pOut outBs ⋆ region (pOut + 16#64) outTail ⋆ R) m' →
        Q (acc, ()) m'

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

theorem has_c0_bheap_init {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bheap_init" c0BHeapInitSpec :=
  h.has (e := e_c0_bheap_init) (by simp [specs]) c0BHeapInitSpec_xfree

theorem has_c0_bheap_clear {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bheap_clear" c0BHeapClearSpec :=
  h.has (e := e_c0_bheap_clear) (by simp [specs]) c0BHeapClearSpec_xfree

theorem has_c0_bheap_len {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bheap_len" c0BHeapLenSpec :=
  h.has (e := e_c0_bheap_len) (by simp [specs]) c0BHeapLenSpec_xfree

theorem has_c0_bheap_empty {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bheap_empty" c0BHeapEmptySpec :=
  h.has (e := e_c0_bheap_empty) (by simp [specs]) c0BHeapEmptySpec_xfree

theorem has_c0_bheap_peek {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bheap_peek" c0BHeapPeekSpec :=
  h.has (e := e_c0_bheap_peek) (by simp [specs]) c0BHeapPeekSpec_xfree

theorem has_c0_bheap_sift_up {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bheap_sift_up" c0BHeapSiftUpSpec :=
  h.has (e := e_c0_bheap_sift_up) (by simp [specs]) c0BHeapSiftUpSpec_xfree

theorem has_c0_bheap_sift_down {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bheap_sift_down" c0BHeapSiftDownSpec :=
  h.has (e := e_c0_bheap_sift_down) (by simp [specs]) c0BHeapSiftDownSpec_xfree

theorem has_c0_bheap_push {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bheap_push" c0BHeapPushSpec :=
  h.has (e := e_c0_bheap_push) (by simp [specs]) c0BHeapPushSpec_xfree

theorem has_c0_bheap_pop {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bheap_pop" c0BHeapPopSpec :=
  h.has (e := e_c0_bheap_pop) (by simp [specs]) c0BHeapPopSpec_xfree

theorem has_c0_bheap_heapify {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bheap_heapify" c0BHeapHeapifySpec :=
  h.has (e := e_c0_bheap_heapify) (by simp [specs]) c0BHeapHeapifySpec_xfree

theorem has_c0_bheap_exec {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bheap_exec" c0BHeapExecSpec :=
  h.has (e := e_c0_bheap_exec) (by simp [specs]) c0BHeapExecSpec_xfree

theorem has_c0_bheap_fi6 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_bheap_fi6" c0BHeapFi6Spec :=
  h.has (e := e_c0_bheap_fi6) (by simp [specs]) c0BHeapFi6Spec_xfree

end

end LeanQbe.T.Std.Containers.Spec.BinaryHeap
