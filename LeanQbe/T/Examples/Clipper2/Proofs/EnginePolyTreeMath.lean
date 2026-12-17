/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.EnginePolyTree
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.EnginePolyTreeMath: Machine-checked proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.EnginePolyTree`:
  1. `path2ContainsPath1_double_no_overflow`: exact `2x` doubled coordinate & midpoint bounds.
  2. `path2ContainsPath1_rotate_invariant` & `path2ContainsPath1_reverse_invariant`:
     cyclic-rotation and reversal invariance (`p1.size ≤ 8` or non-crossing).
  3. `path2ContainsPath1_boundary_touching_island_sound`:
     exact soundness for boundary-touching islands (and exterior paths) via vertex + midpoint vote.
  4. `rebuildPostSpliceTree_acyclic_and_area_monotone`:
     strict parent index decrease, strict `|area2|` monotonicity, tightest parent, and acyclicity.
  5. `rebuildPostSpliceTree_alternating_parity`:
     strict opposite-orientation parent edges and depth-parity / `treeSignsOk` soundness.
  6. `rebuildPostSpliceTree_preserves_contours_and_area`:
     exact nonzero contour multiset permutation, signed area sum conservation, descending order.
  7. `unionFixpointLoop_sound` & `pathsCanonicallyEqual_earlyExit_counterexample`:
     fixpoint convergence, zero-sweep fast path, and concrete rotated figure-8 pinch counterexample.

  Pure Lean 4 (`Init` only), `0 omega`, `0 grind`, `0 sorry`, `0 native_decide`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Zero-`omega`, Zero-`grind` Private Micro-Helpers -/

private theorem n_le_sub1_of_succ_le {a b : Nat} (h : a + 1 ≤ b) : a ≤ b - 1 :=
  Nat.le_sub_of_add_le h

private theorem not_decide_mod2_eq1 (d : Nat) :
    (!decide (d % 2 = 1)) = decide ((1 + d) % 2 = 1) := by
  have hlt : d % 2 < 2 := Nat.mod_lt d (by decide)
  rw [Nat.add_mod 1 d 2]
  match hm : d % 2 with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    rw [hm] at hlt
    exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 2 k))

private theorem perm_countP {α : Type} (f : α → Bool) {l1 l2 : List α} (h : l1.Perm l2) :
    l1.countP f = l2.countP f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.countP_cons, ih]
  | swap x y l =>
    simp only [List.countP_cons]
    cases f x <;> cases f y <;> simp [Nat.add_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem countP_eq_zero_of_all {α : Type} (f : α → Bool) (l : List α)
    (hall : ∀ x ∈ l, f x = false) : l.countP f = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.countP_cons, hall a (List.Mem.head _)]
    exact ih fun x hx => hall x (List.Mem.tail _ hx)

private theorem countP_pos_of_mem {α : Type} (f : α → Bool) {l : List α} {x : α}
    (hx : x ∈ l) (hfx : f x = true) : 0 < l.countP f := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    rw [List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [hfx]; exact Nat.succ_pos _
    · have hp := ih hmem
      cases f a
      · exact hp
      · exact Nat.lt_trans hp (Nat.lt_succ_self _)

private theorem validCoord_add_bounds {a b : Int} (ha : ValidCoord a) (hb : ValidCoord b) :
    -(2^62 - 2 : Int) ≤ a + b ∧ a + b ≤ (2^62 - 2 : Int) := by
  have ha' := validCoord_bounds ha
  have hb' := validCoord_bounds hb
  have hlo0 : -(2^62 - 2 : Int) ≤ -(2^61 - 1 : Int) + -(2^61 - 1 : Int) := by decide
  have hhi0 : (2^61 - 1 : Int) + (2^61 - 1 : Int) ≤ (2^62 - 2 : Int) := by decide
  exact ⟨Int.le_trans hlo0 (Int.add_le_add ha'.1 hb'.1),
         Int.le_trans (Int.add_le_add ha'.2 hb'.2) hhi0⟩

private theorem doubled_sub_bounds {u v : Int}
    (hu : -(2^62 - 2 : Int) ≤ u ∧ u ≤ (2^62 - 2 : Int))
    (hv : -(2^62 - 2 : Int) ≤ v ∧ v ≤ (2^62 - 2 : Int)) :
    -(2^63 : Int) < u - v ∧ u - v < (2^63 : Int) := by
  rw [Int.sub_eq_add_neg]
  have hnv1 : -(2^62 - 2 : Int) ≤ -v := Int.neg_le_neg hv.2
  have hnv2 : -v ≤ (2^62 - 2 : Int) := by
    have h := Int.neg_le_neg hv.1
    rwa [Int.neg_neg] at h
  have hlo0 : -(2^63 : Int) < -(2^62 - 2 : Int) + -(2^62 - 2 : Int) := by decide
  have hhi0 : (2^62 - 2 : Int) + (2^62 - 2 : Int) < (2^63 : Int) := by decide
  exact ⟨Int.lt_of_lt_of_le hlo0 (Int.add_le_add hu.1 hnv1),
         Int.lt_of_le_of_lt (Int.add_le_add hu.2 hnv2) hhi0⟩

/-! ## 1. `Path2ContainsPath1` `2x` Coordinate & Midpoint Overflow-Freedom -/

/--
  `path2ContainsPath1_double_no_overflow`:
  For any valid `Point64` coordinates (`|x|, |y| ≤ MAX_COORD = 2^61 - 1`), exact `2x` doubled
  coordinates (`doublePt`) and exact doubled edge midpoints (`edgeMidpoint2`) stay within
  `[-(2^62 - 2), 2^62 - 2]`, and all pairwise coordinate differences stay strictly inside
  `(-2^63, 2^63)` (zero signed `int64_t` overflow in `CrossProductSign`).
-/
public theorem path2ContainsPath1_double_no_overflow (p1 p2 : Point64)
    (h1 : ValidPoint p1) (h2 : ValidPoint p2) :
    let d1 := doublePt p1
    let d2 := doublePt p2
    let m := edgeMidpoint2 p1 p2
    (-(2^62 - 2 : Int) ≤ d1.x ∧ d1.x ≤ (2^62 - 2 : Int)) ∧
    (-(2^62 - 2 : Int) ≤ d1.y ∧ d1.y ≤ (2^62 - 2 : Int)) ∧
    (-(2^62 - 2 : Int) ≤ m.x ∧ m.x ≤ (2^62 - 2 : Int)) ∧
    (-(2^62 - 2 : Int) ≤ m.y ∧ m.y ≤ (2^62 - 2 : Int)) ∧
    (-(2^63 : Int) < d1.x - d2.x ∧ d1.x - d2.x < (2^63 : Int)) ∧
    (-(2^63 : Int) < d1.y - d2.y ∧ d1.y - d2.y < (2^63 : Int)) ∧
    (-(2^63 : Int) < m.x - d2.x ∧ m.x - d2.x < (2^63 : Int)) ∧
    (-(2^63 : Int) < m.y - d2.y ∧ m.y - d2.y < (2^63 : Int)) := by
  dsimp only [doublePt, edgeMidpoint2]
  have hd1x : -(2^62 - 2 : Int) ≤ 2 * p1.x ∧ 2 * p1.x ≤ (2^62 - 2 : Int) := by
    rw [Int.two_mul]; exact validCoord_add_bounds h1.1 h1.1
  have hd1y : -(2^62 - 2 : Int) ≤ 2 * p1.y ∧ 2 * p1.y ≤ (2^62 - 2 : Int) := by
    rw [Int.two_mul]; exact validCoord_add_bounds h1.2 h1.2
  have hd2x : -(2^62 - 2 : Int) ≤ 2 * p2.x ∧ 2 * p2.x ≤ (2^62 - 2 : Int) := by
    rw [Int.two_mul]; exact validCoord_add_bounds h2.1 h2.1
  have hd2y : -(2^62 - 2 : Int) ≤ 2 * p2.y ∧ 2 * p2.y ≤ (2^62 - 2 : Int) := by
    rw [Int.two_mul]; exact validCoord_add_bounds h2.2 h2.2
  have hmx : -(2^62 - 2 : Int) ≤ p1.x + p2.x ∧ p1.x + p2.x ≤ (2^62 - 2 : Int) :=
    validCoord_add_bounds h1.1 h2.1
  have hmy : -(2^62 - 2 : Int) ≤ p1.y + p2.y ∧ p1.y + p2.y ≤ (2^62 - 2 : Int) :=
    validCoord_add_bounds h1.2 h2.2
  exact ⟨hd1x, hd1y, hmx, hmy,
    doubled_sub_bounds hd1x hd2x, doubled_sub_bounds hd1y hd2y,
    doubled_sub_bounds hmx hd2x, doubled_sub_bounds hmy hd2y⟩

/-! ## 2. `Path2ContainsPath1` Cyclic-Rotation & Reversal Invariance -/

private theorem countPipInOut_foldl (p2d : Path64) (pts : List Point64) (a b : Nat) :
    pts.foldl (fun (acc : Nat × Nat) pt =>
      match pointInPolygon64 pt p2d with
      | .isInside  => (acc.1 + 1, acc.2)
      | .isOutside => (acc.1, acc.2 + 1)
      | .isOn      => acc) (a, b) =
    (a + pts.countP (fun pt => pointInPolygon64 pt p2d == .isInside),
     b + pts.countP (fun pt => pointInPolygon64 pt p2d == .isOutside)) := by
  induction pts generalizing a b with
  | nil => simp
  | cons pt rest ih =>
    simp only [List.foldl_cons, List.countP_cons]
    cases h : pointInPolygon64 pt p2d with
    | isInside =>
      simp only [beq_self_eq_true, reduceCtorEq, beq_iff_eq, ↓reduceIte, Nat.add_zero]
      rw [ih (a + 1) b, Nat.add_assoc, Nat.add_comm 1]
    | isOutside =>
      simp only [beq_self_eq_true, reduceCtorEq, beq_iff_eq, ↓reduceIte, Nat.add_zero]
      rw [ih a (b + 1), Nat.add_assoc, Nat.add_comm 1]
    | isOn =>
      simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte, Nat.add_zero]
      exact ih a b

private theorem countPipInOut_eq (p2d : Path64) (pts : List Point64) :
    countPipInOut p2d pts =
      (pts.countP (fun pt => pointInPolygon64 pt p2d == .isInside),
       pts.countP (fun pt => pointInPolygon64 pt p2d == .isOutside)) := by
  have h := countPipInOut_foldl p2d pts 0 0
  rw [Nat.zero_add, Nat.zero_add] at h
  exact h

private theorem countPipInOut_perm (p2d : Path64) {l1 l2 : List Point64} (h : l1.Perm l2) :
    countPipInOut p2d l1 = countPipInOut p2d l2 := by
  rw [countPipInOut_eq, countPipInOut_eq, perm_countP _ h, perm_countP _ h]

private theorem rotateList_perm {α : Type} (l : List α) (k : Nat) :
    (rotateList l k).Perm l := by
  unfold rotateList
  cases l with
  | nil => exact List.Perm.refl _
  | cons a rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])

private theorem rotateArray_toList_perm (p : Path64) (k : Nat) :
    (rotateArray p k).toList.Perm p.toList := by
  unfold rotateArray
  rw [List.toList_toArray]
  exact rotateList_perm p.toList k

private theorem reverse_zip_eq {α β : Type} (xs : List α) (ys : List β)
    (hlen : xs.length = ys.length) :
    (xs.zip ys).reverse = xs.reverse.zip ys.reverse := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons a as ih =>
    cases ys with
    | nil => cases hlen
    | cons b bs =>
      have hsub : as.length = bs.length := Nat.succ.inj hlen
      have hrev : as.reverse.length = bs.reverse.length := by
        rw [List.length_reverse, List.length_reverse]; exact hsub
      simp only [List.zip_cons_cons, List.reverse_cons]
      rw [ih bs hsub, List.zip_append hrev]
      rfl

private theorem map_swap_zip {α β : Type} (xs : List α) (ys : List β) :
    (xs.zip ys).map Prod.swap = ys.zip xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a as ih =>
    cases ys with
    | nil => rfl
    | cons b bs => simp only [List.zip_cons_cons, List.map_cons, Prod.swap_prod_mk, ih]

private theorem cyclicPairs_cons_append_cons {α : Type} (a b : α) (u v : List α) :
    cyclicPairs ((a :: u) ++ (b :: v)) =
      (a :: u).zip (u ++ [b]) ++ (b :: v).zip (v ++ [a]) := by
  change (a :: (u ++ (b :: v))).zip ((u ++ (b :: v)) ++ [a]) = _
  have hL : a :: (u ++ (b :: v)) = (a :: u) ++ (b :: v) := rfl
  have hR : (u ++ (b :: v)) ++ [a] = (u ++ [b]) ++ (v ++ [a]) := by
    rw [List.append_assoc, show (b :: v) ++ [a] = [b] ++ (v ++ [a]) from rfl, ← List.append_assoc]
  have hlen : (a :: u).length = (u ++ [b]).length := by
    simp [List.length_append]
  rw [hL, hR, List.zip_append hlen]

private theorem cyclicPairs_append_perm {α : Type} (u v : List α) :
    (cyclicPairs (v ++ u)).Perm (cyclicPairs (u ++ v)) := by
  cases u with
  | nil => rw [List.append_nil, List.nil_append]
  | cons a u' =>
    cases v with
    | nil => rw [List.append_nil, List.nil_append]
    | cons b v' =>
      rw [cyclicPairs_cons_append_cons, cyclicPairs_cons_append_cons]
      exact List.perm_append_comm

private theorem cyclicPairs_rotateList_perm {α : Type} (l : List α) (k : Nat) :
    (cyclicPairs (rotateList l k)).Perm (cyclicPairs l) := by
  unfold rotateList
  cases l with
  | nil => exact List.Perm.refl _
  | cons a rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    let r := k % (a :: rest).length
    have h1 := cyclicPairs_append_perm ((a :: rest).take r) ((a :: rest).drop r)
    rwa [List.take_append_drop] at h1

private theorem cyclicPairs_reverse_perm_swap {α : Type} (l : List α) :
    (cyclicPairs l.reverse).Perm ((cyclicPairs l).map Prod.swap) := by
  cases l with
  | nil => exact List.Perm.refl _
  | cons a rest =>
    rw [List.reverse_cons]
    have hrot := cyclicPairs_append_perm [a] rest.reverse
    have hrev : cyclicPairs ([a] ++ rest.reverse) =
        ((cyclicPairs (a :: rest)).reverse).map Prod.swap := by
      change (a :: rest.reverse).zip (rest.reverse ++ [a]) =
        (((a :: rest).zip (rest ++ [a])).reverse).map Prod.swap
      have hlen : (a :: rest).length = (rest ++ [a]).length := by
        simp [List.length_append]
      rw [reverse_zip_eq _ _ hlen, map_swap_zip, List.reverse_cons, List.reverse_append]
      rfl
    rw [hrev] at hrot
    exact hrot.trans ((List.reverse_perm _).map Prod.swap)

private theorem edgeMidpoint2_comm (a b : Point64) :
    edgeMidpoint2 b a = edgeMidpoint2 a b := by
  unfold edgeMidpoint2
  rw [Int.add_comm b.x a.x, Int.add_comm b.y a.y]

private theorem edgeMidpoints2_rotate_perm (p : Path64) (k : Nat) :
    (edgeMidpoints2 (rotateArray p k)).Perm (edgeMidpoints2 p) := by
  unfold edgeMidpoints2 rotateArray
  rw [List.toList_toArray]
  exact (cyclicPairs_rotateList_perm p.toList k).map _

private theorem edgeMidpoints2_reverse_perm (p : Path64) :
    (edgeMidpoints2 p.reverse).Perm (edgeMidpoints2 p) := by
  unfold edgeMidpoints2
  rw [Array.toList_reverse]
  have h1 := (cyclicPairs_reverse_perm_swap p.toList).map (fun e => edgeMidpoint2 e.1 e.2)
  rw [List.map_map] at h1
  have hfn : ((fun e : Point64 × Point64 => edgeMidpoint2 e.1 e.2) ∘ Prod.swap) =
      (fun e : Point64 × Point64 => edgeMidpoint2 e.1 e.2) := by
    funext e; exact edgeMidpoint2_comm e.1 e.2
  rwa [hfn] at h1

private def rectBoundsInv (acc : Rect64) (seen : List Point64) : Prop :=
  (∀ pt ∈ seen, acc.left ≤ pt.x ∧ pt.x ≤ acc.right ∧ acc.top ≤ pt.y ∧ pt.y ≤ acc.bottom) ∧
  (∃ pt ∈ seen, pt.x = acc.left) ∧ (∃ pt ∈ seen, pt.x = acc.right) ∧
  (∃ pt ∈ seen, pt.y = acc.top) ∧ (∃ pt ∈ seen, pt.y = acc.bottom)

private def rectStep (acc : Rect64) (p : Point64) : Rect64 :=
  { left := min acc.left p.x
    top := min acc.top p.y
    right := max acc.right p.x
    bottom := max acc.bottom p.y }

private theorem rectBoundsInv_step {acc : Rect64} {seen : List Point64} {p : Point64}
    (h : rectBoundsInv acc seen) :
    rectBoundsInv (rectStep acc p) (p :: seen) := by
  rcases h with ⟨hall, ⟨pl, hpl, hplx⟩, ⟨pr, hpr, hprx⟩, ⟨pt_, hpt, hpty⟩, ⟨pb, hpb, hpby⟩⟩
  refine ⟨fun q hq => ?_, ?_, ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp hq with rfl | hmem
    · exact ⟨i_min_le_r _ _, i_le_max_r _ _, i_min_le_r _ _, i_le_max_r _ _⟩
    · rcases hall q hmem with ⟨h1, h2, h3, h4⟩
      exact ⟨Int.le_trans (i_min_le_l _ _) h1, Int.le_trans h2 (i_le_max_l _ _),
             Int.le_trans (i_min_le_l _ _) h3, Int.le_trans h4 (i_le_max_l _ _)⟩
  · by_cases hle : acc.left ≤ p.x
    · refine ⟨pl, List.Mem.tail _ hpl, ?_⟩
      change pl.x = if acc.left ≤ p.x then acc.left else p.x
      rw [ite_eq_left hle]; exact hplx
    · refine ⟨p, List.Mem.head _, ?_⟩
      change p.x = if acc.left ≤ p.x then acc.left else p.x
      rw [ite_eq_right hle]
  · by_cases hle : acc.right ≤ p.x
    · refine ⟨p, List.Mem.head _, ?_⟩
      change p.x = if acc.right ≤ p.x then p.x else acc.right
      rw [ite_eq_left hle]
    · refine ⟨pr, List.Mem.tail _ hpr, ?_⟩
      change pr.x = if acc.right ≤ p.x then p.x else acc.right
      rw [ite_eq_right hle]; exact hprx
  · by_cases hle : acc.top ≤ p.y
    · refine ⟨pt_, List.Mem.tail _ hpt, ?_⟩
      change pt_.y = if acc.top ≤ p.y then acc.top else p.y
      rw [ite_eq_left hle]; exact hpty
    · refine ⟨p, List.Mem.head _, ?_⟩
      change p.y = if acc.top ≤ p.y then acc.top else p.y
      rw [ite_eq_right hle]
  · by_cases hle : acc.bottom ≤ p.y
    · refine ⟨p, List.Mem.head _, ?_⟩
      change p.y = if acc.bottom ≤ p.y then p.y else acc.bottom
      rw [ite_eq_left hle]
    · refine ⟨pb, List.Mem.tail _ hpb, ?_⟩
      change pb.y = if acc.bottom ≤ p.y then p.y else acc.bottom
      rw [ite_eq_right hle]; exact hpby

private theorem rectBoundsInv_mem_iff {acc : Rect64} {l1 l2 : List Point64}
    (hiff : ∀ pt, pt ∈ l1 ↔ pt ∈ l2) (h : rectBoundsInv acc l1) :
    rectBoundsInv acc l2 := by
  rcases h with ⟨hall, ⟨pl, hpl, hplx⟩, ⟨pr, hpr, hprx⟩, ⟨pt_, hpt, hpty⟩, ⟨pb, hpb, hpby⟩⟩
  exact ⟨fun q hq => hall q ((hiff q).mpr hq),
    ⟨pl, (hiff pl).mp hpl, hplx⟩, ⟨pr, (hiff pr).mp hpr, hprx⟩,
    ⟨pt_, (hiff pt_).mp hpt, hpty⟩, ⟨pb, (hiff pb).mp hpb, hpby⟩⟩

private theorem rectBoundsInv_foldl (rest : List Point64) (acc : Rect64) (seen : List Point64)
    (h : rectBoundsInv acc seen) :
    rectBoundsInv (rest.foldl rectStep acc) (rest ++ seen) := by
  induction rest generalizing acc seen with
  | nil => exact h
  | cons a tl ih =>
    rw [List.foldl_cons]
    have h1 := ih (rectStep acc a) (a :: seen) (rectBoundsInv_step h)
    refine rectBoundsInv_mem_iff (fun pt => ?_) h1
    simp only [List.mem_append, List.mem_cons]
    exact ⟨fun hmem => hmem.elim (fun htl => Or.inl (Or.inr htl))
             (fun h2 => h2.elim (fun ha => Or.inl (Or.inl ha)) Or.inr),
           fun hmem => hmem.elim
             (fun h2 => h2.elim (fun ha => Or.inr (Or.inl ha)) Or.inl)
             (fun hs => Or.inr (Or.inr hs))⟩

private theorem getBoundsPath_spec (p : Path64) (hne : p.size ≠ 0) :
    ∃ r, getBoundsPath p = some r ∧ rectBoundsInv r p.toList := by
  unfold getBoundsPath
  rw [dite_eq_right hne]
  have hpos : 0 < p.size := Nat.pos_of_ne_zero hne
  let p0 := p[0]'hpos
  have hp0Mem : p0 ∈ p.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hpos)
  let init : Rect64 := { left := p0.x, top := p0.y, right := p0.x, bottom := p0.y }
  have hinit : rectBoundsInv init [p0] :=
    ⟨fun q hq => by
       rcases List.mem_singleton.mp hq with rfl
       exact ⟨Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _⟩,
     ⟨p0, List.Mem.head _, rfl⟩, ⟨p0, List.Mem.head _, rfl⟩,
     ⟨p0, List.Mem.head _, rfl⟩, ⟨p0, List.Mem.head _, rfl⟩⟩
  have hfold := rectBoundsInv_foldl p.toList init [p0] hinit
  refine ⟨p.toList.foldl rectStep init, ?_, ?_⟩
  · change some (p.foldl rectStep init) = some (p.toList.foldl rectStep init)
    rw [← Array.foldl_toList]
  · refine rectBoundsInv_mem_iff (fun pt => ?_) hfold
    simp only [List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.elim id (fun heq => heq ▸ hp0Mem), Or.inl⟩

private theorem rectBoundsInv_unique {r1 r2 : Rect64} {l1 l2 : List Point64}
    (hiff : ∀ pt, pt ∈ l1 ↔ pt ∈ l2)
    (h1 : rectBoundsInv r1 l1) (h2 : rectBoundsInv r2 l2) :
    r1 = r2 := by
  rcases h1 with ⟨ha1, ⟨pl1, hpl1, epl1⟩, ⟨pr1, hpr1, epr1⟩, ⟨pt1, hpt1, ept1⟩, ⟨pb1, hpb1, epb1⟩⟩
  rcases h2 with ⟨ha2, ⟨pl2, hpl2, epl2⟩, ⟨pr2, hpr2, epr2⟩, ⟨pt2, hpt2, ept2⟩, ⟨pb2, hpb2, epb2⟩⟩
  have hL : r1.left = r2.left :=
    Int.le_antisymm
      (epl2 ▸ (ha1 pl2 ((hiff pl2).mpr hpl2)).1)
      (epl1 ▸ (ha2 pl1 ((hiff pl1).mp hpl1)).1)
  have hR : r1.right = r2.right :=
    Int.le_antisymm
      (epr1 ▸ (ha2 pr1 ((hiff pr1).mp hpr1)).2.1)
      (epr2 ▸ (ha1 pr2 ((hiff pr2).mpr hpr2)).2.1)
  have hT : r1.top = r2.top :=
    Int.le_antisymm
      (ept2 ▸ (ha1 pt2 ((hiff pt2).mpr hpt2)).2.2.1)
      (ept1 ▸ (ha2 pt1 ((hiff pt1).mp hpt1)).2.2.1)
  have hB : r1.bottom = r2.bottom :=
    Int.le_antisymm
      (epb1 ▸ (ha2 pb1 ((hiff pb1).mp hpb1)).2.2.2)
      (epb2 ▸ (ha1 pb2 ((hiff pb2).mpr hpb2)).2.2.2)
  cases r1; cases r2
  dsimp only at hL hR hT hB
  rw [hL, hT, hR, hB]

private theorem bboxMid2_perm {p q : Path64} (hp : p.toList.Perm q.toList) :
    bboxMid2 p = bboxMid2 q := by
  unfold bboxMid2
  have hsz : p.size = q.size := by
    rw [← Array.length_toList, ← Array.length_toList]; exact hp.length_eq
  by_cases h0 : p.size = 0
  · have hq0 : q.size = 0 := hsz ▸ h0
    unfold getBoundsPath; rw [dite_eq_left h0, dite_eq_left hq0]
  · have hq0 : q.size ≠ 0 := hsz ▸ h0
    rcases getBoundsPath_spec p h0 with ⟨r1, heq1, hinv1⟩
    rcases getBoundsPath_spec q hq0 with ⟨r2, heq2, hinv2⟩
    rw [heq1, heq2, rectBoundsInv_unique (fun pt => hp.mem_iff) hinv1 hinv2]

private theorem path2ContainsPath1Small_of_perms {p1 q1 p2 : Path64}
    (hv : p1.toList.Perm q1.toList)
    (hm : (edgeMidpoints2 p1).Perm (edgeMidpoints2 q1)) :
    path2ContainsPath1Small p1 p2 = path2ContainsPath1Small q1 p2 := by
  unfold path2ContainsPath1Small resolveByMidpoints2
  dsimp only
  rw [countPipInOut_perm _ (hv.map doublePt),
      countPipInOut_perm _ hm,
      bboxMid2_perm hv]

private theorem pipVertexScanEarly_small_bound (p2d : Path64) (pts : List Point64)
    (sc in0 out0 : Nat) (hle : sc + pts.length ≤ 8) :
    pipVertexScanEarly p2d pts sc in0 out0 =
      (none,
       in0 + (countPipInOut p2d (pts.map doublePt)).1,
       out0 + (countPipInOut p2d (pts.map doublePt)).2) := by
  induction pts generalizing sc in0 out0 with
  | nil => simp [pipVertexScanEarly, countPipInOut]
  | cons pt rest ih =>
    have hsc_le : sc + 1 ≤ 8 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) sc)
        (by simpa [List.length_cons, Nat.add_assoc] using hle)
    have hnot8 : ¬(sc + 1 > 8) := Nat.not_lt.mpr hsc_le
    have hnot8B : decide (sc + 1 > 8) = false := decide_eq_false hnot8
    have hle' : (sc + 1) + rest.length ≤ 8 := by
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hle
    unfold pipVertexScanEarly
    dsimp only
    rw [countPipInOut_eq, List.map_cons, List.countP_cons, List.countP_cons]
    cases h : pointInPolygon64 (doublePt pt) p2d with
    | isOutside =>
      simp only [hnot8B, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                 beq_self_eq_true, reduceCtorEq, beq_iff_eq, Nat.add_zero]
      rw [ih (sc + 1) in0 (out0 + 1) hle', countPipInOut_eq]
      simp [Nat.add_assoc, Nat.add_comm 1]
    | isInside =>
      simp only [hnot8B, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                 beq_self_eq_true, reduceCtorEq, beq_iff_eq, Nat.add_zero]
      rw [ih (sc + 1) (in0 + 1) out0 hle', countPipInOut_eq]
      simp [Nat.add_assoc, Nat.add_comm 1]
    | isOn =>
      simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte, Nat.add_zero]
      rw [ih (sc + 1) in0 out0 hle', countPipInOut_eq]

private theorem pipVertexScanEarly_no_outside (p2d : Path64) (pts : List Point64)
    (sc in0 : Nat)
    (hno : ∀ v ∈ pts, pointInPolygon64 (doublePt v) p2d ≠ .isOutside) :
    let res := pipVertexScanEarly p2d pts sc in0 0
    match res.1 with
    | some b => b = true ∧ 0 < in0 + (countPipInOut p2d (pts.map doublePt)).1
    | none =>
      res.2.1 = in0 + (countPipInOut p2d (pts.map doublePt)).1 ∧ res.2.2 = 0 := by
  induction pts generalizing sc in0 with
  | nil => simp [pipVertexScanEarly, countPipInOut]
  | cons pt rest ih =>
    have hpt := hno pt (List.Mem.head _)
    have hrest : ∀ v ∈ rest, pointInPolygon64 (doublePt v) p2d ≠ .isOutside :=
      fun v hv => hno v (List.Mem.tail _ hv)
    dsimp only
    unfold pipVertexScanEarly
    dsimp only
    rw [countPipInOut_eq]
    dsimp only
    rw [List.map_cons, List.countP_cons]
    cases h : pointInPolygon64 (doublePt pt) p2d with
    | isOutside => exact absurd h hpt
    | isInside =>
      simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte]
      by_cases hex : (decide (sc + 1 > 8) && decide (in0 + 1 > 1)) = true
      · simp only [hex, ↓reduceIte]
        exact ⟨trivial, Nat.add_pos_right _ (Nat.succ_pos _)⟩
      · simp only [Bool.eq_false_iff.mpr hex, Bool.false_eq_true, ↓reduceIte]
        have hih := ih (sc + 1) (in0 + 1) hrest
        dsimp only at hih
        rw [countPipInOut_eq] at hih
        dsimp only at hih
        rw [Nat.add_assoc, Nat.add_comm 1] at hih
        exact hih
    | isOn =>
      simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte, Nat.add_zero]
      have hih := ih (sc + 1) in0 hrest
      dsimp only at hih
      rw [countPipInOut_eq] at hih
      exact hih

private theorem pipVertexScanEarly_no_inside (p2d : Path64) (pts : List Point64)
    (sc out0 : Nat)
    (hno : ∀ v ∈ pts, pointInPolygon64 (doublePt v) p2d ≠ .isInside) :
    let res := pipVertexScanEarly p2d pts sc 0 out0
    match res.1 with
    | some b => b = false ∧ 0 < out0 + (countPipInOut p2d (pts.map doublePt)).2
    | none =>
      res.2.1 = 0 ∧ res.2.2 = out0 + (countPipInOut p2d (pts.map doublePt)).2 := by
  induction pts generalizing sc out0 with
  | nil => simp [pipVertexScanEarly, countPipInOut]
  | cons pt rest ih =>
    have hpt := hno pt (List.Mem.head _)
    have hrest : ∀ v ∈ rest, pointInPolygon64 (doublePt v) p2d ≠ .isInside :=
      fun v hv => hno v (List.Mem.tail _ hv)
    dsimp only
    unfold pipVertexScanEarly
    dsimp only
    rw [countPipInOut_eq]
    dsimp only
    rw [List.map_cons, List.countP_cons]
    cases h : pointInPolygon64 (doublePt pt) p2d with
    | isInside => exact absurd h hpt
    | isOutside =>
      simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte]
      by_cases hex : (decide (sc + 1 > 8) && decide (out0 + 1 > 1)) = true
      · simp only [hex, ↓reduceIte]
        exact ⟨trivial, Nat.add_pos_right _ (Nat.succ_pos _)⟩
      · simp only [Bool.eq_false_iff.mpr hex, Bool.false_eq_true, ↓reduceIte]
        have hih := ih (sc + 1) (out0 + 1) hrest
        dsimp only at hih
        rw [countPipInOut_eq] at hih
        dsimp only at hih
        rw [Nat.add_assoc, Nat.add_comm 1] at hih
        exact hih
    | isOn =>
      simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte, Nat.add_zero]
      have hih := ih (sc + 1) out0 hrest
      dsimp only at hih
      rw [countPipInOut_eq] at hih
      exact hih

private theorem path2ContainsPath1Exact_eq_small (p1 p2 : Path64)
    (hguard :
      p1.size ≤ 8 ∨
      (∀ v ∈ p1.toList, pointInPolygon64 (doublePt v) (p2.map doublePt) ≠ .isOutside) ∨
      (∀ v ∈ p1.toList, pointInPolygon64 (doublePt v) (p2.map doublePt) ≠ .isInside)) :
    path2ContainsPath1Exact p1 p2 = path2ContainsPath1Small p1 p2 := by
  let p2d := p2.map doublePt
  rcases hguard with hle | hnoOut | hnoIn
  · unfold path2ContainsPath1Exact path2ContainsPath1Small
    dsimp only
    have hlen : 0 + p1.toList.length ≤ 8 := by rw [Nat.zero_add, Array.length_toList]; exact hle
    rw [pipVertexScanEarly_small_bound p2d p1.toList 0 0 0 hlen, Nat.zero_add, Nat.zero_add]
  · have hout0 : (countPipInOut p2d (p1.toList.map doublePt)).2 = 0 := by
      rw [countPipInOut_eq]
      refine countP_eq_zero_of_all _ _ fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact beq_false_of_ne (hnoOut v hv)
    have hscan := pipVertexScanEarly_no_outside p2d p1.toList 0 0 hnoOut
    dsimp only at hscan
    unfold path2ContainsPath1Exact path2ContainsPath1Small
    dsimp only
    cases he : (pipVertexScanEarly p2d p1.toList 0 0 0).1 with
    | some b =>
      rw [he] at hscan
      rcases hscan with ⟨rfl, hpos⟩
      rw [Nat.zero_add] at hpos
      dsimp only
      rw [hout0, ite_eq_left (bne_iff_ne.mpr (Nat.ne_of_gt hpos))]
      exact (decide_eq_true hpos).symm
    | none =>
      rw [he] at hscan
      rcases hscan with ⟨h1, h2⟩
      rw [Nat.zero_add] at h1
      dsimp only
      rw [h1, h2, hout0]
  · have hin0 : (countPipInOut p2d (p1.toList.map doublePt)).1 = 0 := by
      rw [countPipInOut_eq]
      refine countP_eq_zero_of_all _ _ fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact beq_false_of_ne (hnoIn v hv)
    have hscan := pipVertexScanEarly_no_inside p2d p1.toList 0 0 hnoIn
    dsimp only at hscan
    unfold path2ContainsPath1Exact path2ContainsPath1Small
    dsimp only
    cases he : (pipVertexScanEarly p2d p1.toList 0 0 0).1 with
    | some b =>
      rw [he] at hscan
      rcases hscan with ⟨rfl, hpos⟩
      rw [Nat.zero_add] at hpos
      dsimp only
      rw [hin0, ite_eq_left (bne_iff_ne.mpr (Nat.ne_of_lt hpos))]
      exact (decide_eq_false (Nat.not_lt.mpr (Nat.zero_le _))).symm
    | none =>
      rw [he] at hscan
      rcases hscan with ⟨h1, h2⟩
      rw [Nat.zero_add] at h2
      dsimp only
      rw [h1, h2, hin0]

private theorem guard_of_perm {p1 q1 p2 : Path64} (hp : q1.toList.Perm p1.toList)
    (hguard :
      p1.size ≤ 8 ∨
      (∀ v ∈ p1.toList, pointInPolygon64 (doublePt v) (p2.map doublePt) ≠ .isOutside) ∨
      (∀ v ∈ p1.toList, pointInPolygon64 (doublePt v) (p2.map doublePt) ≠ .isInside)) :
    q1.size ≤ 8 ∨
    (∀ v ∈ q1.toList, pointInPolygon64 (doublePt v) (p2.map doublePt) ≠ .isOutside) ∨
    (∀ v ∈ q1.toList, pointInPolygon64 (doublePt v) (p2.map doublePt) ≠ .isInside) := by
  rcases hguard with hle | hnoOut | hnoIn
  · left
    rw [← Array.length_toList, hp.length_eq, Array.length_toList]
    exact hle
  · exact Or.inr (Or.inl fun v hv => hnoOut v (hp.mem_iff.mp hv))
  · exact Or.inr (Or.inr fun v hv => hnoIn v (hp.mem_iff.mp hv))

/--
  `path2ContainsPath1_rotate_invariant`:
  Cyclic rotation of `p1` preserves `path2ContainsPath1Exact p1 p2` identically whenever
  `p1.size ≤ 8` OR `p1` is non-crossing w.r.t. `p2` (zero outside vertices or zero inside
  vertices). Rules out cyclic vertex-order bugs (`subj807`, `s1697`, `s68`, `ci563`).
-/
public theorem path2ContainsPath1_rotate_invariant (p1 p2 : Path64) (k : Nat)
    (hguard :
      p1.size ≤ 8 ∨
      (∀ v ∈ p1.toList, pointInPolygon64 (doublePt v) (p2.map doublePt) ≠ .isOutside) ∨
      (∀ v ∈ p1.toList, pointInPolygon64 (doublePt v) (p2.map doublePt) ≠ .isInside)) :
    path2ContainsPath1Exact (rotateArray p1 k) p2 = path2ContainsPath1Exact p1 p2 := by
  have hperm := rotateArray_toList_perm p1 k
  rw [path2ContainsPath1Exact_eq_small _ _ (guard_of_perm hperm hguard),
      path2ContainsPath1Exact_eq_small _ _ hguard]
  exact path2ContainsPath1Small_of_perms hperm (edgeMidpoints2_rotate_perm p1 k)

/--
  `path2ContainsPath1_reverse_invariant`:
  Vertex-order reversal (`p1.reverse`) preserves `path2ContainsPath1Exact p1 p2` identically
  whenever `p1.size ≤ 8` OR `p1` is non-crossing w.r.t. `p2`.
-/
public theorem path2ContainsPath1_reverse_invariant (p1 p2 : Path64)
    (hguard :
      p1.size ≤ 8 ∨
      (∀ v ∈ p1.toList, pointInPolygon64 (doublePt v) (p2.map doublePt) ≠ .isOutside) ∨
      (∀ v ∈ p1.toList, pointInPolygon64 (doublePt v) (p2.map doublePt) ≠ .isInside)) :
    path2ContainsPath1Exact p1.reverse p2 = path2ContainsPath1Exact p1 p2 := by
  have hperm : p1.reverse.toList.Perm p1.toList := by
    rw [Array.toList_reverse]; exact List.reverse_perm p1.toList
  rw [path2ContainsPath1Exact_eq_small _ _ (guard_of_perm hperm hguard),
      path2ContainsPath1Exact_eq_small _ _ hguard]
  exact path2ContainsPath1Small_of_perms hperm (edgeMidpoints2_reverse_perm p1)

/-! ## 3. Boundary-Touching Island & Exterior Soundness -/

/--
  `path2ContainsPath1_boundary_touching_island_sound`:
  - Inside soundness: if no vertex of `p1` is `.isOutside` in `2x` `p2`, and either at least one
    vertex is `.isInside`, OR all vertices are `.isOn` with no edge midpoint `.isOutside` and at
    least one edge midpoint `.isInside`, then `path2ContainsPath1Exact p1 p2 = true`.
  - Symmetric outside soundness: if no vertex of `p1` is `.isInside` in `2x` `p2`, and either at
    least one vertex is `.isOutside`, OR all vertices are `.isOn` with no edge midpoint
    `.isInside` and at least one edge midpoint `.isOutside`, then
    `path2ContainsPath1Exact p1 p2 = false`.
  Rules out Round-4 & Round-7 boundary-touching island bugs (`subj2288`, `subj67`, `cur707`).
-/
public theorem path2ContainsPath1_boundary_touching_island_sound (p1 p2 : Path64) :
    let p2d := p2.map doublePt
    ((∀ v ∈ p1.toList, pointInPolygon64 (doublePt v) p2d ≠ .isOutside) →
     ((∃ v ∈ p1.toList, pointInPolygon64 (doublePt v) p2d = .isInside) ∨
      ((∀ v ∈ p1.toList, pointInPolygon64 (doublePt v) p2d = .isOn) ∧
       (∀ m ∈ edgeMidpoints2 p1, pointInPolygon64 m p2d ≠ .isOutside) ∧
       (∃ m ∈ edgeMidpoints2 p1, pointInPolygon64 m p2d = .isInside))) →
     path2ContainsPath1Exact p1 p2 = true) ∧
    ((∀ v ∈ p1.toList, pointInPolygon64 (doublePt v) p2d ≠ .isInside) →
     ((∃ v ∈ p1.toList, pointInPolygon64 (doublePt v) p2d = .isOutside) ∨
      ((∀ v ∈ p1.toList, pointInPolygon64 (doublePt v) p2d = .isOn) ∧
       (∀ m ∈ edgeMidpoints2 p1, pointInPolygon64 m p2d ≠ .isInside) ∧
       (∃ m ∈ edgeMidpoints2 p1, pointInPolygon64 m p2d = .isOutside))) →
     path2ContainsPath1Exact p1 p2 = false) := by
  dsimp only
  let p2d := p2.map doublePt
  constructor
  · intro hnoOut hcase
    rw [path2ContainsPath1Exact_eq_small p1 p2 (Or.inr (Or.inl hnoOut))]
    unfold path2ContainsPath1Small
    dsimp only
    have hout0 : (countPipInOut p2d (p1.toList.map doublePt)).2 = 0 := by
      rw [countPipInOut_eq]
      refine countP_eq_zero_of_all _ _ fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact beq_false_of_ne (hnoOut v hv)
    rcases hcase with ⟨v, hv, hvIn⟩ | ⟨hallOn, hmidNoOut, ⟨m, hm, hmIn⟩⟩
    · have hinPos : 0 < (countPipInOut p2d (p1.toList.map doublePt)).1 := by
        rw [countPipInOut_eq]
        exact countP_pos_of_mem _ (List.mem_map.mpr ⟨v, hv, rfl⟩) (beq_iff_eq.mpr hvIn)
      rw [hout0, ite_eq_left (bne_iff_ne.mpr (Nat.ne_of_gt hinPos))]
      exact decide_eq_true hinPos
    · have hin0 : (countPipInOut p2d (p1.toList.map doublePt)).1 = 0 := by
        rw [countPipInOut_eq]
        refine countP_eq_zero_of_all _ _ fun x hx => ?_
        rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
        rw [hallOn v hv]; rfl
      rw [hin0, hout0]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      unfold resolveByMidpoints2
      dsimp only
      have hmOut0 : (countPipInOut p2d (edgeMidpoints2 p1)).2 = 0 := by
        rw [countPipInOut_eq]
        exact countP_eq_zero_of_all _ _ fun x hx => beq_false_of_ne (hmidNoOut x hx)
      have hmInPos : 0 < (countPipInOut p2d (edgeMidpoints2 p1)).1 := by
        rw [countPipInOut_eq]
        exact countP_pos_of_mem _ hm (beq_iff_eq.mpr hmIn)
      rw [hmOut0, ite_eq_left (bne_iff_ne.mpr (Nat.ne_of_gt hmInPos))]
      exact decide_eq_true hmInPos
  · intro hnoIn hcase
    rw [path2ContainsPath1Exact_eq_small p1 p2 (Or.inr (Or.inr hnoIn))]
    unfold path2ContainsPath1Small
    dsimp only
    have hin0 : (countPipInOut p2d (p1.toList.map doublePt)).1 = 0 := by
      rw [countPipInOut_eq]
      refine countP_eq_zero_of_all _ _ fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact beq_false_of_ne (hnoIn v hv)
    rcases hcase with ⟨v, hv, hvOut⟩ | ⟨hallOn, hmidNoIn, ⟨m, hm, hmOut⟩⟩
    · have houtPos : 0 < (countPipInOut p2d (p1.toList.map doublePt)).2 := by
        rw [countPipInOut_eq]
        exact countP_pos_of_mem _ (List.mem_map.mpr ⟨v, hv, rfl⟩) (beq_iff_eq.mpr hvOut)
      rw [hin0, ite_eq_left (bne_iff_ne.mpr (Nat.ne_of_lt houtPos))]
      exact decide_eq_false (Nat.not_lt.mpr (Nat.zero_le _))
    · have hout0 : (countPipInOut p2d (p1.toList.map doublePt)).2 = 0 := by
        rw [countPipInOut_eq]
        refine countP_eq_zero_of_all _ _ fun x hx => ?_
        rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
        rw [hallOn v hv]; rfl
      rw [hin0, hout0]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      unfold resolveByMidpoints2
      dsimp only
      have hmIn0 : (countPipInOut p2d (edgeMidpoints2 p1)).1 = 0 := by
        rw [countPipInOut_eq]
        exact countP_eq_zero_of_all _ _ fun x hx => beq_false_of_ne (hmidNoIn x hx)
      have hmOutPos : 0 < (countPipInOut p2d (edgeMidpoints2 p1)).2 := by
        rw [countPipInOut_eq]
        exact countP_pos_of_mem _ hm (beq_iff_eq.mpr hmOut)
      rw [hmIn0, ite_eq_left (bne_iff_ne.mpr (Nat.ne_of_lt hmOutPos))]
      exact decide_eq_false (Nat.not_lt.mpr (Nat.zero_le _))

/--
  Concrete witness of a boundary-touching inscribed diamond whose every vertex lies `.isOn` the
  outer square boundary, resolved strictly `.isInside` via exact `2x` edge midpoints (invariant
  under rotation & reversal), contrasted with an exterior boundary-touching triangle (`false`).
-/
public theorem boundary_touching_island_witness :
    let outer : Path64 := #[⟨0, 0, 0⟩, ⟨4, 0, 0⟩, ⟨4, 4, 0⟩, ⟨0, 4, 0⟩]
    let diamond : Path64 := #[⟨2, 0, 0⟩, ⟨4, 2, 0⟩, ⟨2, 4, 0⟩, ⟨0, 2, 0⟩]
    let extTri : Path64 := #[⟨0, 0, 0⟩, ⟨4, 0, 0⟩, ⟨2, -2, 0⟩]
    path2ContainsPath1Exact diamond outer = true ∧
    path2ContainsPath1Exact (rotateArray diamond 1) outer = true ∧
    path2ContainsPath1Exact diamond.reverse outer = true ∧
    path2ContainsPath1Exact extTri outer = false := by
  dsimp only
  have hm : (#[⟨0, 0, 0⟩, ⟨4, 0, 0⟩, ⟨4, 4, 0⟩, ⟨0, 4, 0⟩] : Path64).map doublePt =
      #[⟨0, 0, 0⟩, ⟨8, 0, 0⟩, ⟨8, 8, 0⟩, ⟨0, 8, 0⟩] := by
    simp [doublePt]
  have hrev : (#[⟨2, 0, 0⟩, ⟨4, 2, 0⟩, ⟨2, 4, 0⟩, ⟨0, 2, 0⟩] : Path64).reverse =
      #[⟨0, 2, 0⟩, ⟨2, 4, 0⟩, ⟨4, 2, 0⟩, ⟨2, 0, 0⟩] := by
    simp
  rw [hrev]
  unfold path2ContainsPath1Exact
  rw [hm]
  decide

/-! ## 4 & 5 & 6. `RebuildPostSpliceTree` Acyclicity, Parity, & Area Conservation -/

private theorem insertByAbsAreaDesc_perm (c : ContourNode) (l : List ContourNode) :
    (insertByAbsAreaDesc c l).Perm (c :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    change (if absAreaGt c x then c :: x :: xs else x :: insertByAbsAreaDesc c xs).Perm
      (c :: x :: xs)
    by_cases h : absAreaGt c x = true
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact (List.Perm.cons x ih).trans (List.Perm.swap c x xs)

private theorem sortByAbsAreaDesc_perm (l : List ContourNode) :
    (sortByAbsAreaDesc l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons c cs ih => exact (insertByAbsAreaDesc_perm c _).trans (List.Perm.cons c ih)

private theorem insertByAbsAreaDesc_sorted (c : ContourNode) {l : List ContourNode}
    (hs : l.Pairwise fun a b => b.area2.natAbs ≤ a.area2.natAbs) :
    (insertByAbsAreaDesc c l).Pairwise fun a b => b.area2.natAbs ≤ a.area2.natAbs := by
  induction hs with
  | nil => exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | @cons x xs hx hxs ih =>
    change List.Pairwise _ (if absAreaGt c x then c :: x :: xs else x :: insertByAbsAreaDesc c xs)
    by_cases h : absAreaGt c x = true
    · rw [ite_eq_left h]
      have hgt : x.area2.natAbs < c.area2.natAbs := of_decide_eq_true h
      refine List.Pairwise.cons ?_ (List.Pairwise.cons hx hxs)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact Nat.le_of_lt hgt
      · exact Nat.le_trans (hx z hmem) (Nat.le_of_lt hgt)
    · rw [ite_eq_right h]
      have hle : c.area2.natAbs ≤ x.area2.natAbs :=
        Nat.not_lt.mp (of_decide_eq_false (Bool.eq_false_iff.mpr h))
      refine List.Pairwise.cons ?_ ih
      intro z hz
      rcases List.mem_cons.mp ((insertByAbsAreaDesc_perm c xs).subset hz) with rfl | hmem
      · exact hle
      · exact hx z hmem

private theorem sortByAbsAreaDesc_sorted (l : List ContourNode) :
    (sortByAbsAreaDesc l).Pairwise fun a b => b.area2.natAbs ≤ a.area2.natAbs := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons c cs ih => exact insertByAbsAreaDesc_sorted c ih

private theorem findParentIdxAux_spec (contains : Path64 → Path64 → Bool)
    (sorted : Array ContourNode) (cur : ContourNode) (rem : Nat) :
    ∀ j, findParentIdxAux contains sorted cur rem = some j →
      j < rem ∧
      ∃ (hj : j < sorted.size),
        sorted[j].area2.natAbs > cur.area2.natAbs ∧
        sorted[j].isHole != cur.isHole ∧
        contains cur.path sorted[j].path = true ∧
        ∀ (k : Nat) (hk : k < sorted.size), j < k → k < rem →
          !(sorted[k].area2.natAbs > cur.area2.natAbs &&
            sorted[k].isHole != cur.isHole &&
            contains cur.path sorted[k].path) := by
  induction rem with
  | zero => intro j hj; cases hj
  | succ m ih =>
    intro j hj
    unfold findParentIdxAux at hj
    by_cases hm : m < sorted.size
    · rw [dite_eq_left hm] at hj
      dsimp only at hj
      by_cases hcond :
          (sorted[m].area2.natAbs > cur.area2.natAbs &&
           sorted[m].isHole != cur.isHole &&
           contains cur.path sorted[m].path) = true
      · rw [ite_eq_left hcond] at hj
        cases hj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        refine ⟨Nat.lt_succ_self m, hm, hcond.1.1, hcond.1.2, hcond.2, ?_⟩
        intro k _ hlt1 hlt2
        exact absurd (Nat.lt_of_lt_of_le hlt1 (Nat.le_of_lt_succ hlt2)) (Nat.lt_irrefl _)
      · rw [ite_eq_right hcond] at hj
        rcases ih j hj with ⟨hjLt, hjSz, hA, hH, hC, hMax⟩
        refine ⟨Nat.lt_trans hjLt (Nat.lt_succ_self m), hjSz, hA, hH, hC, ?_⟩
        intro k hk hjk hkLt
        by_cases hkm : k = m
        · subst hkm
          rw [Bool.eq_false_iff.mpr hcond]; rfl
        · exact hMax k hk hjk (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hkLt) hkm)
    · rw [dite_eq_right hm] at hj
      rcases ih j hj with ⟨hjLt, hjSz, hA, hH, hC, hMax⟩
      refine ⟨Nat.lt_trans hjLt (Nat.lt_succ_self m), hjSz, hA, hH, hC, ?_⟩
      intro k hk hjk hkLt
      by_cases hkm : k = m
      · subst hkm; exact absurd hk hm
      · exact hMax k hk hjk (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hkLt) hkm)

private theorem rebuildPostSpliceTree_parent_spec (contains : Path64 → Path64 → Bool)
    (cs : List ContourNode) (i : Nat) (hi : i < (rebuildPostSpliceTree contains cs).size)
    (j : Nat) (hp : (rebuildPostSpliceTree contains cs)[i].2 = some j) :
    let tree := rebuildPostSpliceTree contains cs
    j < i ∧
    ∃ (hj : j < tree.size),
      tree[j].1.area2.natAbs > tree[i].1.area2.natAbs ∧
      tree[j].1.isHole != tree[i].1.isHole ∧
      contains tree[i].1.path tree[j].1.path = true ∧
      ∀ (k : Nat) (hk : k < tree.size), j < k → k < i →
        !(tree[k].1.area2.natAbs > tree[i].1.area2.natAbs &&
          tree[k].1.isHole != tree[i].1.isHole &&
          contains tree[i].1.path tree[k].1.path) := by
  unfold rebuildPostSpliceTree at hi hp ⊢
  dsimp only at hi hp ⊢
  let sorted := (sortByAbsAreaDesc (cs.filter fun c => c.area2 != 0)).toArray
  have hiS : i < sorted.size := by rw [Array.size_ofFn] at hi; exact hi
  rw [Array.getElem_ofFn] at hp
  dsimp only at hp
  unfold findParentIdx at hp
  rw [dite_eq_left hiS] at hp
  rcases findParentIdxAux_spec contains sorted sorted[i] i j hp with
    ⟨hji, hjS, hA, hH, hC, hMax⟩
  have hjT : j < (Array.ofFn fun (idx : Fin sorted.size) =>
      (sorted[idx.val], findParentIdx contains sorted idx.val)).size := by
    rw [Array.size_ofFn]; exact hjS
  refine ⟨hji, hjT, ?_, ?_, ?_, ?_⟩
  · rw [Array.getElem_ofFn, Array.getElem_ofFn]; exact hA
  · rw [Array.getElem_ofFn, Array.getElem_ofFn]; exact hH
  · rw [Array.getElem_ofFn, Array.getElem_ofFn]; exact hC
  · intro k hk hjk hki
    have hkS : k < sorted.size := by rw [Array.size_ofFn] at hk; exact hk
    rw [Array.getElem_ofFn, Array.getElem_ofFn]; exact hMax k hkS hjk hki

private theorem nodeDepth_acyclic_aux (tree : Array (ContourNode × Option Nat))
    (hdec : ∀ (i : Nat) (hi : i < tree.size) (j : Nat), tree[i].2 = some j → j < i) :
    ∀ n i, i < n → i < tree.size →
      nodeDepth tree i (i + 1) ≤ i ∧
      ∀ fuel, i + 1 ≤ fuel → nodeDepth tree i fuel = nodeDepth tree i (i + 1) := by
  intro n
  induction n with
  | zero => intro i h; cases h
  | succ m ih =>
    intro i hiM hiT
    have hstep : ∀ fuel, 1 ≤ fuel →
        nodeDepth tree i fuel =
          match tree[i].2 with
          | none => 0
          | some p => 1 + nodeDepth tree p (fuel - 1) := by
      intro fuel hf
      cases fuel with
      | zero => cases hf
      | succ f =>
        change (if h : i < tree.size then
          match tree[i].2 with
          | none => 0
          | some p => 1 + nodeDepth tree p f
          else 0) = _
        rw [dite_eq_left hiT, Nat.add_sub_cancel]
    cases hp : tree[i].2 with
    | none =>
      have h0 : nodeDepth tree i (i + 1) = 0 := by
        rw [hstep (i + 1) (Nat.succ_pos _), hp]
      refine ⟨h0 ▸ Nat.zero_le i, fun fuel hle => ?_⟩
      rw [hstep fuel (Nat.le_trans (Nat.succ_pos i) hle), hp, h0]
    | some p =>
      have hpi : p < i := hdec i hiT p hp
      have hpM : p < m := Nat.lt_of_lt_of_le hpi (Nat.le_of_lt_succ hiM)
      have hpT : p < tree.size := Nat.lt_trans hpi hiT
      rcases ih p hpM hpT with ⟨hdpLe, hdpStab⟩
      have hp1LeI : p + 1 ≤ i := Nat.succ_le_of_lt hpi
      have hdI : nodeDepth tree i (i + 1) = 1 + nodeDepth tree p (p + 1) := by
        rw [hstep (i + 1) (Nat.succ_pos _), hp]
        dsimp only
        rw [Nat.add_sub_cancel, hdpStab i hp1LeI]
      refine ⟨?_, fun fuel hle => ?_⟩
      · rw [hdI]
        exact Nat.le_trans (Nat.add_le_add_left hdpLe 1) (Nat.add_comm 1 p ▸ hp1LeI)
      · have hf1 : 1 ≤ fuel := Nat.le_trans (Nat.succ_pos i) hle
        have hp1LeF : p + 1 ≤ fuel - 1 := Nat.le_trans hp1LeI (n_le_sub1_of_succ_le hle)
        rw [hstep fuel hf1, hp]
        dsimp only
        rw [hdpStab (fuel - 1) hp1LeF, ← hdI]

/--
  `rebuildPostSpliceTree_acyclic_and_area_monotone`:
  Every parent edge `parent = some j` in `rebuildPostSpliceTree` satisfies:
  - strict index decrease `j < i` (already placed, zero cycles, zero null-parent crashes),
  - strict area monotonicity `|area2(j)| > |area2(i)|`,
  - containment soundness `contains path_i path_j = true`,
  - tightest-parent maximality (no `j < k < i` qualifies),
  - bounded acyclic depth `nodeDepth tree i (i + 1) ≤ i` independent of all extra `fuel ≥ i + 1`.
-/
public theorem rebuildPostSpliceTree_acyclic_and_area_monotone
    (contains : Path64 → Path64 → Bool) (cs : List ContourNode) :
    let tree := rebuildPostSpliceTree contains cs
    (∀ (i : Nat) (hi : i < tree.size) (j : Nat),
      tree[i].2 = some j →
      j < i ∧
      ∃ (hj : j < tree.size),
        tree[j].1.area2.natAbs > tree[i].1.area2.natAbs ∧
        contains tree[i].1.path tree[j].1.path = true ∧
        ∀ (k : Nat) (hk : k < tree.size), j < k → k < i →
          !(tree[k].1.area2.natAbs > tree[i].1.area2.natAbs &&
            tree[k].1.isHole != tree[i].1.isHole &&
            contains tree[i].1.path tree[k].1.path)) ∧
    (∀ (i : Nat), i < tree.size →
      nodeDepth tree i (i + 1) ≤ i ∧
      ∀ (fuel : Nat), i + 1 ≤ fuel → nodeDepth tree i fuel = nodeDepth tree i (i + 1)) := by
  dsimp only
  let tree := rebuildPostSpliceTree contains cs
  have hdec : ∀ (i : Nat) (hi : i < tree.size) (j : Nat), tree[i].2 = some j → j < i :=
    fun i hi j hp => (rebuildPostSpliceTree_parent_spec contains cs i hi j hp).1
  refine ⟨fun i hi j hp => ?_, fun i hi => nodeDepth_acyclic_aux tree hdec tree.size i hi hi⟩
  rcases rebuildPostSpliceTree_parent_spec contains cs i hi j hp with
    ⟨hji, hjT, hA, _, hC, hMax⟩
  exact ⟨hji, hjT, hA, hC, hMax⟩

private theorem alternating_parity_aux (tree : Array (ContourNode × Option Nat))
    (hdec : ∀ (i : Nat) (hi : i < tree.size) (j : Nat), tree[i].2 = some j → j < i)
    (halt : ∀ (i : Nat) (hi : i < tree.size) (j : Nat),
      tree[i].2 = some j → ∃ (hj : j < tree.size), tree[i].1.isHole = !tree[j].1.isHole)
    (hroot : ∀ (r : Nat) (hr : r < tree.size), tree[r].2 = none → tree[r].1.isHole = false) :
    ∀ n i, i < n → (hi : i < tree.size) →
      tree[i].1.isHole = decide (nodeDepth tree i (i + 1) % 2 = 1) := by
  intro n
  induction n with
  | zero => intro i h; cases h
  | succ m ih =>
    intro i hiM hiT
    cases hp : tree[i].2 with
    | none =>
      have hd0 : nodeDepth tree i (i + 1) = 0 := by
        change (if h : i < tree.size then
          match tree[i].2 with | none => 0 | some p => 1 + nodeDepth tree p i else 0) = 0
        rw [dite_eq_left hiT, hp]
      rw [hd0, hroot i hiT hp]; decide
    | some p =>
      have hpi : p < i := hdec i hiT p hp
      have hpM : p < m := Nat.lt_of_lt_of_le hpi (Nat.le_of_lt_succ hiM)
      have hpT : p < tree.size := Nat.lt_trans hpi hiT
      rcases halt i hiT p hp with ⟨_, hflip⟩
      have hstab := (nodeDepth_acyclic_aux tree hdec tree.size p hpT hpT).2 i
        (Nat.succ_le_of_lt hpi)
      have hdI : nodeDepth tree i (i + 1) = 1 + nodeDepth tree p (p + 1) := by
        change (if h : i < tree.size then
          match tree[i].2 with | none => 0 | some q => 1 + nodeDepth tree q i else 0) = _
        rw [dite_eq_left hiT, hp]
        dsimp only
        rw [hstab]
      rw [hflip, ih p hpM hpT, hdI, not_decide_mod2_eq1]

/--
  `rebuildPostSpliceTree_alternating_parity`:
  Every parent edge `parent = some j` satisfies `tree[i].1.isHole = !tree[j].1.isHole`.
  Consequently, whenever every root contour is an outer (`isHole = false`), EVERY node
  satisfies `tree[i].1.isHole = decide (nodeDepth tree i tree.size % 2 = 1)` and
  `treeSignsOk tree = true`. Rules out Round-5 & Round-7 hole/outer inversion bugs
  (`subj113`, `s1715`, `s446`, `s413`).
-/
public theorem rebuildPostSpliceTree_alternating_parity
    (contains : Path64 → Path64 → Bool) (cs : List ContourNode) :
    let tree := rebuildPostSpliceTree contains cs
    (∀ (i : Nat) (hi : i < tree.size) (j : Nat),
      tree[i].2 = some j →
      ∃ (hj : j < tree.size), tree[i].1.isHole = !tree[j].1.isHole) ∧
    ((∀ (r : Nat) (hr : r < tree.size), tree[r].2 = none → tree[r].1.isHole = false) →
      (∀ (i : Nat) (hi : i < tree.size),
        tree[i].1.isHole = decide (nodeDepth tree i tree.size % 2 = 1)) ∧
      treeSignsOk tree = true) := by
  dsimp only
  let tree := rebuildPostSpliceTree contains cs
  have hdec : ∀ (i : Nat) (hi : i < tree.size) (j : Nat), tree[i].2 = some j → j < i :=
    fun i hi j hp => (rebuildPostSpliceTree_parent_spec contains cs i hi j hp).1
  have halt : ∀ (i : Nat) (hi : i < tree.size) (j : Nat),
      tree[i].2 = some j → ∃ (hj : j < tree.size), tree[i].1.isHole = !tree[j].1.isHole := by
    intro i hi j hp
    rcases rebuildPostSpliceTree_parent_spec contains cs i hi j hp with ⟨_, hj, _, hne, _, _⟩
    refine ⟨hj, ?_⟩
    cases hiB : tree[i].1.isHole <;> cases hjB : tree[j].1.isHole
    · rw [hiB, hjB] at hne; cases hne
    · rfl
    · rfl
    · rw [hiB, hjB] at hne; cases hne
  refine ⟨halt, fun hroot => ?_⟩
  have hpar : ∀ (i : Nat) (hi : i < tree.size),
      tree[i].1.isHole = decide (nodeDepth tree i tree.size % 2 = 1) := by
    intro i hi
    have hstab := (nodeDepth_acyclic_aux tree hdec tree.size i hi hi).2 tree.size
      (Nat.succ_le_of_lt hi)
    rw [hstab]
    exact alternating_parity_aux tree hdec halt hroot tree.size i hi hi
  refine ⟨hpar, ?_⟩
  unfold treeSignsOk
  rw [List.all_eq_true]
  intro i hi
  have hiT : i < tree.size := List.mem_range.mp hi
  rw [dite_eq_left hiT, hpar i hiT, beq_self_eq_true]

private theorem sumContourArea2_perm {l1 l2 : List ContourNode} (h : l1.Perm l2) :
    sumContourArea2 l1 = sumContourArea2 l2 := by
  induction h with
  | nil => rfl
  | cons c _ ih =>
    change c.area2 + sumContourArea2 _ = c.area2 + sumContourArea2 _
    rw [ih]
  | swap c1 c2 l =>
    change c2.area2 + (c1.area2 + sumContourArea2 l) = c1.area2 + (c2.area2 + sumContourArea2 l)
    rw [← Int.add_assoc, Int.add_comm c2.area2 c1.area2, Int.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sumContourArea2_filter_nonzero (cs : List ContourNode) :
    sumContourArea2 (cs.filter fun c => c.area2 != 0) = sumContourArea2 cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    rw [List.filter_cons]
    by_cases hz : c.area2 = 0
    · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      change sumContourArea2 _ = c.area2 + sumContourArea2 rest
      rw [hz, Int.zero_add, ih]
    · have hne : (c.area2 != 0) = true := bne_iff_ne.mpr hz
      rw [ite_eq_left hne]
      change c.area2 + sumContourArea2 _ = c.area2 + sumContourArea2 rest
      rw [ih]

private theorem rebuildPostSpliceTree_nodes_eq (contains : Path64 → Path64 → Bool)
    (cs : List ContourNode) :
    (rebuildPostSpliceTree contains cs).toList.map Prod.fst =
      sortByAbsAreaDesc (cs.filter fun c => c.area2 != 0) := by
  unfold rebuildPostSpliceTree
  dsimp only
  let l := sortByAbsAreaDesc (cs.filter fun c => c.area2 != 0)
  let sorted := l.toArray
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hiS : i < sorted.size := by simpa [sorted] using h2
    simp only [List.getElem_map, Array.getElem_toList, Array.getElem_ofFn]
    exact List.getElem_toArray hiS

/--
  `rebuildPostSpliceTree_preserves_contours_and_area`:
  The output nodes of `rebuildPostSpliceTree` are an exact permutation of all nonzero-area input
  contours, preserve total signed `area2` identically, contain zero zero-area contours, and are
  sorted descending by `|area2|`.
-/
public theorem rebuildPostSpliceTree_preserves_contours_and_area
    (contains : Path64 → Path64 → Bool) (cs : List ContourNode) :
    let tree := rebuildPostSpliceTree contains cs
    let nodes := tree.toList.map Prod.fst
    nodes.Perm (cs.filter fun c => c.area2 != 0) ∧
    sumContourArea2 nodes = sumContourArea2 cs ∧
    (∀ c ∈ nodes, c.area2 ≠ 0) ∧
    nodes.Pairwise (fun a b => b.area2.natAbs ≤ a.area2.natAbs) := by
  dsimp only
  rw [rebuildPostSpliceTree_nodes_eq]
  have hperm := sortByAbsAreaDesc_perm (cs.filter fun c => c.area2 != 0)
  refine ⟨hperm, ?_, ?_, sortByAbsAreaDesc_sorted _⟩
  · exact (sumContourArea2_perm hperm).trans (sumContourArea2_filter_nonzero cs)
  · intro c hc
    have hmem := (List.mem_filter.mp (hperm.subset hc)).2
    exact bne_iff_ne.mp hmem

/-! ## 7. Bounded `Union` Fixpoint Soundness & `PathsCanonicallyEqual` Counterexample -/

private theorem unionFixpointStep_converged_spec {α : Type}
    (unionStep : α → α) (eqRaw : α → α → Bool) :
    ∀ (fuel : Nat) (cur res : α),
      unionFixpointStep unionStep eqRaw fuel cur = (res, true) →
      eqRaw res (unionStep res) = true := by
  intro fuel
  induction fuel with
  | zero => intro cur res h; cases h
  | succ f ih =>
    intro cur res h
    unfold unionFixpointStep at h
    dsimp only at h
    by_cases heq : eqRaw cur (unionStep cur) = true
    · rw [ite_eq_left heq] at h
      have hcr : cur = res := Prod.mk.inj h |>.1
      exact hcr ▸ heq
    · rw [ite_eq_right heq] at h
      exact ih (unionStep cur) res h

/--
  `unionFixpointLoop_sound`:
  1. Whenever `unionFixpointStep` converges (`converged = true`), the returned `res` is an exact
     raw fixed point (`eqRaw res (unionStep res) = true`).
  2. Whenever `treeSignsOk = true` and `needsCleanup orig = false`, `unionWithCleanupGate`
     returns `(orig, false)` independently of `unionStep` (zero extra sweeps, preserving
     `PolyTree` child order verbatim).
  3. Whenever `treeSignsOk = false`, `unionWithCleanupGate` always requests a `PolyTree` rebuild
     (`shouldRebuildTree = true`).
-/
public theorem unionFixpointLoop_sound {α : Type}
    (unionStep : α → α) (eqRaw eqCanon : α → α → Bool)
    (needsCleanup : α → Bool) (maxIter : Nat) (orig : α) :
    (∀ res, unionFixpointStep unionStep eqRaw maxIter orig = (res, true) →
      eqRaw res (unionStep res) = true) ∧
    (needsCleanup orig = false →
      unionWithCleanupGate unionStep eqRaw eqCanon needsCleanup true maxIter orig =
        (orig, false) ∧
      ∀ unionStep2,
        unionWithCleanupGate unionStep2 eqRaw eqCanon needsCleanup true maxIter orig =
          (orig, false)) ∧
    (∀ res conv,
      unionFixpointStep unionStep eqRaw maxIter orig = (res, conv) →
      unionWithCleanupGate unionStep eqRaw eqCanon needsCleanup false maxIter orig =
        (res, true)) := by
  refine ⟨fun res h => unionFixpointStep_converged_spec unionStep eqRaw maxIter orig res h,
    fun hno => ⟨by unfold unionWithCleanupGate; simp [hno],
      fun u2 => by unfold unionWithCleanupGate; simp [hno]⟩,
    fun res conv hfp => by unfold unionWithCleanupGate; simp [hfp]⟩

/--
  `pathsCanonicallyEqual_earlyExit_counterexample`:
  Concrete witness (`base544`/`in318`) showing why using `PathsCanonicallyEqual` inside the
  fixpoint loop discards rotated figure-8 pinches after 1 pass (`(orig, true)` with
  `shouldRebuildTree = false`), whereas raw equality (`pathsRawEqual`) continues past the
  rotated intermediate contour and converges on the cleanly split contours (`(resolved, true)`
  with `shouldRebuildTree = true`).
-/
public theorem pathsCanonicallyEqual_earlyExit_counterexample :
    let orig : List Path64 :=
      [#[⟨0, 0, 0⟩, ⟨2, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 2, 0⟩, ⟨1, 1, 0⟩]]
    let rot : List Path64 :=
      [#[⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨0, 2, 0⟩, ⟨1, 1, 0⟩, ⟨0, 0, 0⟩, ⟨2, 0, 0⟩]]
    let resolved : List Path64 :=
      [#[⟨0, 0, 0⟩, ⟨2, 0, 0⟩, ⟨1, 1, 0⟩], #[⟨2, 2, 0⟩, ⟨0, 2, 0⟩, ⟨1, 1, 0⟩]]
    let step : List Path64 → List Path64 := fun cur =>
      if pathsRawEqual cur orig then rot
      else if pathsRawEqual cur rot then resolved
      else cur
    pathsCanonicallyEqual orig rot = true ∧
    pathsRawEqual orig rot = false ∧
    pathsCanonicallyEqual orig resolved = false ∧
    unionFixpointStep step pathsCanonicallyEqual 8 orig = (orig, true) ∧
    pathsRawEqual orig (step orig) = false ∧
    unionFixpointStep step pathsRawEqual 8 orig = (resolved, true) ∧
    pathsRawEqual resolved (step resolved) = true ∧
    unionWithCleanupGate step pathsCanonicallyEqual pathsCanonicallyEqual
      (fun _ => true) true 8 orig = (orig, false) ∧
    unionWithCleanupGate step pathsRawEqual pathsCanonicallyEqual
      (fun _ => true) true 8 orig = (resolved, true) := by
  decide

end LeanQbe.T.Examples.Clipper2.Proofs
