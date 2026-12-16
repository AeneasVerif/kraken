/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Triangulation
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMeshMath: Track A machine-checked polygon
  cleaning, shoelace algebra, and `AddPath` rollback/thin-triangle proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.Triangulation` (complemented by `TriangulationMeshMathFlip`):
  1. `shoelace2` / `chainShoe` algebra (triangle, reverse, vertex erasure, hole-bridge splicing).
  2. `pushLocMinOnce_count_le_one`, `rollbackPath_preserves_incidence`,
     `addPathClean_preserves_area_and_strips_spikes`, `thinTallTriangle_preserved_witness`.

  Pure Lean 4 `Init` only, `0` `sorry`, `0` `native_decide`, `<= std3` axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Compact Shared Helpers & `chainShoe` Algebra -/

private theorem i_add_neg_self' (c : Int) : c + -c = 0 := by rw [← Int.sub_eq_add_neg, Int.sub_self]

private theorem n_mod_prev_pos {k n : Nat} (hk0 : 0 < k) (hkn : k < n) :
    (k + n - 1) % n = k - 1 := by
  have h1 : k + n - 1 = (k - 1) + n := by
    rw [Nat.add_comm k n, Nat.add_sub_assoc hk0 n, Nat.add_comm]
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hkn)]

public theorem tmesh_n_lt3_cases {k : Nat} (hk : k < 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  match k with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | j + 3 => exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 3 j))

private theorem n_mod3_cases (j : Nat) : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 :=
  tmesh_n_lt3_cases (Nat.mod_lt j (d_true rfl))

private theorem n_mod_succ_eq (a m : Nat) : (a % m + 1) % m = (a + 1) % m := by
  rw [Nat.add_mod (a % m) 1 m, Nat.mod_mod, ← Nat.add_mod a 1 m]

private theorem triSign_zero_iff' {z : Int} : triSign z = 0 ↔ z = 0 :=
  ⟨triSign_eq_zero, fun h => by rw [h]; rfl⟩

private theorem eq2D_iff (a b : Point64) : a.eq2D b = true ↔ a.x = b.x ∧ a.y = b.y := by
  unfold Point64.eq2D; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]

private theorem eq2D_false_iff (a b : Point64) : a.eq2D b = false ↔ a.x ≠ b.x ∨ a.y ≠ b.y := by
  unfold Point64.eq2D; rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]

@[expose] public def tmesh_edgeShoe (a b : Point64) : Int := a.x * b.y - a.y * b.x

public theorem tmesh_edgeShoe_swap (a b : Point64) : tmesh_edgeShoe b a = -tmesh_edgeShoe a b := by
  unfold tmesh_edgeShoe; rw [Int.neg_sub, Int.mul_comm b.x a.y, Int.mul_comm b.y a.x]

private theorem edgeShoe_self (a : Point64) : tmesh_edgeShoe a a = 0 := by
  unfold tmesh_edgeShoe; rw [Int.mul_comm a.y a.x, Int.sub_self]

private theorem i_sub_sub_sub (a b c d : Int) : (a - b) - (c - d) = (a - c) + (d - b) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc a (-b), Int.add_left_comm (-b) (-c),
    Int.add_comm (-b) d, ← Int.add_assoc a (-c)]

private theorem i_add_sub_add (a b c d : Int) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add,
    Int.add_assoc a b, Int.add_left_comm b (-c), ← Int.add_assoc a (-c)]

public theorem tmesh_edgeShoe_merge (a b c : Point64) :
    tmesh_edgeShoe a b + tmesh_edgeShoe b c - tmesh_edgeShoe a c = cross2 a b c := by
  unfold tmesh_edgeShoe cross2
  have h : ∀ ax ay bx by_ cx cy : Int,
      (ax * by_ - ay * bx) + (bx * cy - by_ * cx) - (ax * cy - ay * cx) =
        (bx - ax) * (cy - by_) - (by_ - ay) * (cx - bx) := fun ax ay bx by_ cx cy => by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
      i_sub_sub_sub (bx * cy) (bx * by_), Int.mul_comm by_ bx,
      i_sub_sub_sub (by_ * cx) (bx * by_), i_add_sub_add, i_sub_sub_cancel, i_sub_sub_sub,
      ← Int.neg_sub (ax * cy), ← Int.sub_eq_add_neg, Int.add_comm, Int.sub_eq_add_neg,
      Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (ax * by_ - ay * bx), ← Int.add_assoc,
      ← Int.sub_eq_add_neg]
  exact h a.x a.y b.x b.y c.x c.y

private theorem list_app_singleton {α : Type} (l1 l2 : List α) (x : α) :
    (l1 ++ [x]) ++ l2 = l1 ++ x :: l2 := by rw [List.append_assoc]; rfl

public theorem cross2_cyc (a b c : Point64) : cross2 a b c = cross2 b c a := by
  rw [← tmesh_edgeShoe_merge a b c, ← tmesh_edgeShoe_merge b c a, tmesh_edgeShoe_swap c a,
    tmesh_edgeShoe_swap b a, Int.sub_neg, Int.sub_eq_add_neg, Int.add_comm (-tmesh_edgeShoe b a),
    Int.add_assoc, Int.add_comm (-tmesh_edgeShoe b a), ← Int.add_assoc]

public theorem cross2_swap_mid (a b c : Point64) : cross2 a b c = -cross2 a c b := by
  rw [← tmesh_edgeShoe_merge a b c, ← tmesh_edgeShoe_merge a c b, tmesh_edgeShoe_swap c b,
    Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_neg,
    Int.add_comm (tmesh_edgeShoe a b), Int.add_comm (-tmesh_edgeShoe c b + tmesh_edgeShoe a b),
    Int.add_assoc]

public theorem cross2_eq_zero_l (a c : Point64) : cross2 a a c = 0 := by
  unfold cross2; rw [Int.sub_self, Int.sub_self, Int.zero_mul, Int.zero_mul, Int.sub_self]
public theorem cross2_eq_zero_r (a b : Point64) : cross2 a b b = 0 := by
  rw [cross2_cyc, cross2_eq_zero_l]
public theorem cross2_eq_zero_mid (a b : Point64) : cross2 a b a = 0 := by
  rw [cross2_cyc, cross2_cyc, cross2_eq_zero_l]

private def chainShoe : List Point64 → Int
  | a :: b :: rest => tmesh_edgeShoe a b + chainShoe (b :: rest)
  | _ => 0

private theorem chainShoe_append (l1 l2 : List Point64) (a : Point64) :
    chainShoe (l1 ++ a :: l2) = chainShoe (l1 ++ [a]) + chainShoe (a :: l2) := by
  induction l1 with
  | nil => rw [List.nil_append, List.nil_append]; dsimp only [chainShoe]; rw [Int.zero_add]
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [List.cons_append, List.nil_append, List.cons_append, List.nil_append]
      dsimp only [chainShoe]; rw [Int.add_zero]
    | cons y ys =>
      rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append]
      dsimp only [chainShoe]
      rw [← List.cons_append (a := y), ih, List.cons_append (a := y), Int.add_assoc]

private theorem chainShoe_reverse (l : List Point64) : chainShoe l.reverse = -chainShoe l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      have h1 : (a :: b :: tl).reverse = tl.reverse ++ b :: [a] := by
        rw [List.reverse_cons, List.reverse_cons, List.append_assoc]; rfl
      rw [h1, chainShoe_append, (List.reverse_cons).symm, ih]
      dsimp only [chainShoe]; rw [tmesh_edgeShoe_swap a b, Int.add_zero, Int.neg_add, Int.add_comm]

private theorem chainShoe_erase_mid (l1 l2 : List Point64) (a b c : Point64) :
    chainShoe (l1 ++ a :: b :: c :: l2) = chainShoe (l1 ++ a :: c :: l2) + cross2 a b c := by
  rw [chainShoe_append l1 (b :: c :: l2) a, chainShoe_append l1 (c :: l2) a]
  dsimp only [chainShoe]; rw [← tmesh_edgeShoe_merge a b c]
  have hre : ∀ S T ab bc ac : Int, S + (ab + (bc + T)) = S + (ac + T) + (ab + bc - ac) :=
    fun S T ab bc ac => by
      rw [Int.sub_eq_add_neg, Int.add_comm (ab + bc) (-ac),
        ← Int.add_assoc (S + (ac + T)) (-ac) (ab + bc), Int.add_assoc S (ac + T) (-ac),
        Int.add_comm ac T, Int.add_assoc T ac (-ac), i_add_neg_self', Int.add_zero,
        Int.add_assoc S T (ab + bc), Int.add_comm T (ab + bc), Int.add_assoc ab bc T]
  exact hre _ _ _ _ _

private theorem chainShoe_rotate (l1 l2 : List Point64) (a b : Point64) :
    chainShoe ((a :: l1) ++ b :: (l2 ++ [a])) = chainShoe ((b :: l2) ++ a :: (l1 ++ [b])) := by
  rw [chainShoe_append (a :: l1) (l2 ++ [a]) b, chainShoe_append (b :: l2) (l1 ++ [b]) a,
    List.cons_append, List.cons_append]; exact Int.add_comm _ _

private theorem list_take_last (p : Path64) (h : 1 ≤ p.size) :
    p.toList = p.toList.take (p.size - 1) ++ [p[p.size - 1]!] := by
  have hlt : p.size - 1 < p.size :=
    Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one h) Nat.zero_lt_one
  have h1 := List.take_succ_eq_append_getElem (l := p.toList) (i := p.size - 1)
    (by rw [Array.length_toList]; exact hlt)
  have h2 : p.toList.take (p.size - 1 + 1) = p.toList := by
    rw [Nat.sub_add_cancel h,
      List.take_of_length_le (by rw [Array.length_toList]; exact Nat.le_refl _)]
  have h3 := h2.symm.trans h1
  rwa [Array.getElem_toList, ← getElem!_pos p (p.size - 1) hlt] at h3

private theorem list_app_take_last (p : Path64) (h : 1 ≤ p.size) (xs : List Point64) :
    p.toList ++ xs = p.toList.take (p.size - 1) ++ p[p.size - 1]! :: xs := by
  conv => lhs; rw [list_take_last p h]
  exact list_app_singleton _ _ _

private theorem list_take_drop_split (p : Path64) {i : Nat} (hi : i < p.size) :
    p.toList = p.toList.take i ++ p[i]! :: p.toList.drop (i + 1) := by
  have h2 : p.toList.drop i = p[i]! :: p.toList.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hi),
      getElem!_pos p i hi, Array.getElem_toList]
  rw [← h2, List.take_append_drop]

private theorem shoelace2_eq_chainShoe (p : Path64) (h : 3 ≤ p.size) :
    shoelace2 p = chainShoe (p.toList ++ [p[0]!]) := by
  unfold shoelace2; rw [ite_eq_right (Nat.not_lt.mpr h)]
  have hpos : 0 < p.size := Nat.lt_of_lt_of_le (d_true rfl) h
  have hfold : ∀ (m : Nat), 1 ≤ m → m ≤ p.size →
      (List.range m).foldl (fun acc i =>
        acc + tmesh_edgeShoe p[(i + p.size - 1) % p.size]! p[i]!) 0 =
      tmesh_edgeShoe p[p.size - 1]! p[0]! + chainShoe (p.toList.take m) := by
    intro m hm hle; induction m with
    | zero => exact absurd hm (d_false rfl)
    | succ k ih =>
      rw [List.range_succ, List.foldl_append]; dsimp only [List.foldl_cons, List.foldl_nil]
      cases k with
      | zero =>
        rw [List.range_zero, List.foldl_nil, Int.zero_add, Nat.zero_add,
          Nat.mod_eq_of_lt (Nat.sub_lt hpos Nat.zero_lt_one),
          List.take_succ_eq_append_getElem (by rw [Array.length_toList]; exact hpos),
          List.take_zero, List.nil_append, Array.getElem_toList, ← getElem!_pos p 0 hpos]
        dsimp only [chainShoe]; rw [Int.add_zero]
      | succ j =>
        have hj1lt : j + 1 < p.size := hle
        have hjlt : j < p.size := Nat.lt_trans (Nat.lt_succ_self j) hj1lt
        rw [ih (Nat.succ_le_succ (Nat.zero_le j)) (Nat.le_of_lt hj1lt),
          show (j + 1 + p.size - 1) % p.size = j by
            rw [Nat.add_assoc, Nat.add_comm 1 p.size, ← Nat.add_assoc, Nat.add_sub_cancel,
              Nat.add_mod_right, Nat.mod_eq_of_lt hjlt],
          List.take_succ_eq_append_getElem (i := j + 1) (by rw [Array.length_toList]; exact hj1lt),
          List.take_succ_eq_append_getElem (i := j) (by rw [Array.length_toList]; exact hjlt),
          List.append_assoc, Array.getElem_toList, Array.getElem_toList,
          ← getElem!_pos p j hjlt, ← getElem!_pos p (j + 1) hj1lt]
        change _ + _ = _ + chainShoe (p.toList.take j ++ p[j]! :: [p[j + 1]!])
        rw [chainShoe_append (p.toList.take j) [p[j + 1]!] p[j]!]
        dsimp only [chainShoe]; rw [Int.add_zero, Int.add_assoc]
  change (List.range p.size).foldl (fun acc i =>
    acc + tmesh_edgeShoe p[(i + p.size - 1) % p.size]! p[i]!) 0 = _
  rw [hfold p.size hpos (Nat.le_refl _),
    List.take_of_length_le (by rw [Array.length_toList]; exact Nat.le_refl _),
    list_app_take_last p hpos [p[0]!], chainShoe_append, ← list_take_last p hpos]
  dsimp only [chainShoe]; rw [Int.add_zero, Int.add_comm]

public theorem shoelace2_tri (p : Path64) (h3 : p.size = 3) :
    shoelace2 p = cross2 p[0]! p[1]! p[2]! := by
  rw [shoelace2_eq_chainShoe p (h3 ▸ Nat.le_refl 3)]
  have htake : ∀ i, i < 3 → p.toList.take (i + 1) = p.toList.take i ++ [p[i]!] := fun i hi => by
    rw [List.take_succ_eq_append_getElem (by rw [Array.length_toList, h3]; exact hi),
      Array.getElem_toList, ← getElem!_pos p i (h3.symm ▸ hi)]
  have hl : p.toList = [p[0]!, p[1]!, p[2]!] := by
    have h := List.take_of_length_le (l := p.toList) (i := 3)
      (by rw [Array.length_toList, h3]; exact Nat.le_refl _)
    rw [← h, htake 2 (d_true rfl), htake 1 (d_true rfl), htake 0 (d_true rfl), List.take_zero]
    rfl
  rw [hl]; dsimp only [List.cons_append, List.nil_append, chainShoe]
  rw [Int.add_zero, ← tmesh_edgeShoe_merge p[0]! p[1]! p[2]!, tmesh_edgeShoe_swap p[2]! p[0]!,
    Int.sub_eq_add_neg, Int.neg_neg, Int.add_assoc]

public theorem shoelace2_reverse (p : Path64) : shoelace2 p.reverse = -shoelace2 p := by
  by_cases h3 : p.size < 3
  · unfold shoelace2; rw [Array.size_reverse, ite_eq_left h3, ite_eq_left h3]; rfl
  · have hge : 3 ≤ p.size := Nat.not_lt.mp h3
    have hpos : 0 < p.size := Nat.lt_of_lt_of_le (d_true rfl) hge
    have hlt1 : p.size - 1 < p.size := Nat.sub_lt hpos Nat.zero_lt_one
    rw [shoelace2_eq_chainShoe p hge,
      shoelace2_eq_chainShoe p.reverse (by rw [Array.size_reverse]; exact hge),
      Array.toList_reverse]
    have hrev0 : p.reverse[0]! = p[p.size - 1]! := by
      rw [getElem!_pos p.reverse 0 (by rw [Array.size_reverse]; exact hpos), Array.getElem_reverse]
      exact (getElem!_pos p (p.size - 1) hlt1).symm
    rw [hrev0, ← chainShoe_reverse]
    have hhd : p.toList = p[0]! :: p.toList.drop 1 := by
      have h := list_take_drop_split p hpos; rwa [List.take_zero, List.nil_append] at h
    have hsub2 : p.size - 1 = (p.size - 2) + 1 := by
      have hs := Nat.sub_add_cancel (Nat.le_trans (d_true rfl : 2 ≤ 3) hge)
      conv => lhs; rw [← hs]
      rw [show p.size - 2 + 2 = (p.size - 2 + 1) + 1 from rfl, Nat.add_sub_cancel]
    have htk : p.toList.take (p.size - 1) = p[0]! :: (p.toList.drop 1 |>.take (p.size - 2)) := by
      rw [hhd, hsub2]; rfl
    have hrev_last : p.toList.reverse =
        p[p.size - 1]! :: ((p.toList.drop 1 |>.take (p.size - 2)).reverse ++ [p[0]!]) := by
      conv => lhs; rw [list_take_last p hpos, htk]
      rw [List.reverse_append, List.reverse_cons, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.nil_append]
    have hrev_app : (p.toList ++ [p[0]!]).reverse = p[0]! :: p.toList.reverse := by
      rw [List.reverse_append]; rfl
    rw [hrev_app, hrev_last]
    have hrot := chainShoe_rotate [] (p.toList.drop 1 |>.take (p.size - 2)).reverse
      p[0]! p[p.size - 1]!
    rw [List.cons_append, List.nil_append, List.cons_append, List.nil_append] at hrot
    rw [List.cons_append, List.append_assoc]; exact hrot.symm

private theorem eraseAtPath_size (p : Path64) (k : Nat) (hk : k < p.size) :
    (eraseAtPath p k).size = p.size - 1 := by
  unfold eraseAtPath; rw [Array.size_append, Array.size_extract, Array.size_extract,
    Nat.min_eq_left (Nat.le_of_lt hk), Nat.min_eq_left (Nat.le_refl p.size), Nat.sub_zero,
    Nat.sub_add_eq, Nat.sub_right_comm, Nat.add_sub_of_le (Nat.le_sub_one_of_lt hk)]

private theorem eraseAtPath_toList (p : Path64) (k : Nat) :
    (eraseAtPath p k).toList = p.toList.take k ++ p.toList.drop (k + 1) := by
  unfold eraseAtPath
  rw [Array.toList_append, Array.toList_extract, Array.toList_extract,
    List.extract_eq_take_drop, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero,
    List.take_of_length_le (l := p.toList.drop (k + 1))
      (by rw [List.length_drop, Array.length_toList]; exact Nat.le_refl _)]

public theorem shoelace2_eraseAtPath (p : Path64) (k : Nat) (h4 : 4 ≤ p.size) (hk : k < p.size) :
    shoelace2 p = shoelace2 (eraseAtPath p k) +
      cross2 p[(k + p.size - 1) % p.size]! p[k]! p[(k + 1) % p.size]! := by
  have hsz := eraseAtPath_size p k hk
  have h3p : 3 ≤ p.size := Nat.le_trans (d_true rfl) h4
  have h3e : 3 ≤ (eraseAtPath p k).size := by rw [hsz]; exact Nat.le_sub_of_add_le h4
  have hpos : 0 < p.size := Nat.lt_of_lt_of_le (d_true rfl) h4
  have h1lt : 1 < p.size := Nat.lt_of_lt_of_le (d_true rfl) h4
  have hposE : 0 < (eraseAtPath p k).size := Nat.lt_of_lt_of_le (d_true rfl) h3e
  rw [shoelace2_eq_chainShoe p h3p, shoelace2_eq_chainShoe (eraseAtPath p k) h3e,
    eraseAtPath_toList p k]
  by_cases hk0 : k = 0
  · subst hk0
    have hq0 : (eraseAtPath p 0)[0]! = p[1]! := by
      rw [getElem!_pos _ 0 hposE, ← Array.getElem_toList]
      simp only [eraseAtPath_toList p 0, List.take_zero, List.nil_append, List.getElem_drop,
        Nat.add_zero, Array.getElem_toList]
      exact (getElem!_pos p 1 h1lt).symm
    have hp_sp : p.toList =
        p[0]! :: p[1]! :: (p.toList.drop 2 |>.take (p.size - 3)) ++ [p[p.size - 1]!] := by
      have ha := list_take_drop_split p hpos
      have hb : p.toList.drop 1 = p[1]! :: p.toList.drop 2 := by
        rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact h1lt),
          getElem!_pos p 1 h1lt, Array.getElem_toList]
      rw [List.take_zero, List.nil_append, hb] at ha
      have hsub3 : p.size - 1 = (p.size - 3) + 2 := by
        have hs := Nat.sub_add_cancel h3p; conv => lhs; rw [← hs]
        rw [show p.size - 3 + 3 = (p.size - 3 + 2) + 1 from rfl, Nat.add_sub_cancel]
      have h2 : p.toList.take (p.size - 1) =
          p[0]! :: p[1]! :: (p.toList.drop 2 |>.take (p.size - 3)) := by rw [ha, hsub3]; rfl
      exact (list_take_last p hpos).trans (by rw [h2])
    have hdrop1 : p.toList.drop 1 =
        p[1]! :: (p.toList.drop 2 |>.take (p.size - 3)) ++ [p[p.size - 1]!] := by
      conv => lhs; rw [hp_sp]
      rw [List.cons_append, List.drop_succ_cons, List.drop_zero]
    rw [hq0, List.take_zero, List.nil_append,
      show (0 + p.size - 1) % p.size = p.size - 1 by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hpos Nat.zero_lt_one)],
      show (0 + 1) % p.size = 1 by rw [Nat.zero_add, Nat.mod_eq_of_lt h1lt], hdrop1]
    let mid := p.toList.drop 2 |>.take (p.size - 3)
    have hL : p.toList ++ [p[0]!] = (p[0]! :: p[1]! :: mid) ++ p[p.size - 1]! :: [p[0]!] := by
      conv => lhs; rw [hp_sp]
      exact list_app_singleton _ _ _
    rw [hL, list_app_singleton (p[1]! :: mid) [p[1]!] p[p.size - 1]!,
      chainShoe_append (p[0]! :: p[1]! :: mid), chainShoe_append (p[1]! :: mid),
      List.cons_append, List.cons_append]
    change tmesh_edgeShoe p[0]! p[1]! + chainShoe (p[1]! :: (mid ++ [p[p.size - 1]!])) +
      (tmesh_edgeShoe p[p.size - 1]! p[0]! + (0 : Int)) =
      _ + (tmesh_edgeShoe p[p.size - 1]! p[1]! + (0 : Int)) + _
    rw [Int.add_zero, Int.add_zero, ← tmesh_edgeShoe_merge p[p.size - 1]! p[0]! p[1]!]
    have hre : ∀ a b c d : Int, a + b + c = b + d + (c + a - d) := fun a b c d => by
      rw [Int.sub_eq_add_neg, Int.add_comm (c + a) (-d),
        ← Int.add_assoc (b + d) (-d) (c + a), Int.add_assoc b d (-d), i_add_neg_self',
        Int.add_zero, Int.add_comm c a, ← Int.add_assoc b a c, Int.add_comm b a]
    exact hre _ _ _ _
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hkm1lt : k - 1 < p.size := Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk
    have hq0 : (eraseAtPath p k)[0]! = p[0]! := by
      rw [getElem!_pos _ 0 hposE, ← Array.getElem_toList]
      simp only [eraseAtPath_toList p k]
      have hlen_tk : 0 < (p.toList.take k).length := by
        rw [List.length_take, Array.length_toList, Nat.min_eq_left (Nat.le_of_lt hk)]; exact hkpos
      rw [List.getElem_append_left hlen_tk, List.getElem_take, Array.getElem_toList]
      exact (getElem!_pos p 0 hpos).symm
    have htk : p.toList.take k = p.toList.take (k - 1) ++ [p[k - 1]!] := by
      have h1 := List.take_succ_eq_append_getElem (l := p.toList) (i := k - 1)
        (by rw [Array.length_toList]; exact hkm1lt)
      rwa [Nat.sub_add_cancel hkpos, Array.getElem_toList, ← getElem!_pos p (k - 1) hkm1lt] at h1
    rw [hq0, n_mod_prev_pos hkpos hk]
    by_cases hklast : k + 1 < p.size
    · have hdrop : p.toList.drop (k + 1) = p[k + 1]! :: p.toList.drop (k + 2) := by
        rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hklast),
          getElem!_pos p (k + 1) hklast, Array.getElem_toList]
      rw [Nat.mod_eq_of_lt hklast]
      have hL : p.toList ++ [p[0]!] = p.toList.take (k - 1) ++
          p[k - 1]! :: p[k]! :: p[k + 1]! :: (p.toList.drop (k + 2) ++ [p[0]!]) := by
        conv => lhs; rw [list_take_drop_split p hk, htk, hdrop]
        rw [List.append_assoc, List.append_assoc]; rfl
      have hR : (p.toList.take k ++ p.toList.drop (k + 1)) ++ [p[0]!] = p.toList.take (k - 1) ++
          p[k - 1]! :: p[k + 1]! :: (p.toList.drop (k + 2) ++ [p[0]!]) := by
        rw [htk, hdrop, List.append_assoc, List.append_assoc]; rfl
      rw [hL, hR]; exact chainShoe_erase_mid _ _ _ _ _
    · have hk1eq : k + 1 = p.size := Nat.le_antisymm hk (Nat.not_lt.mp hklast)
      have hdrop : p.toList.drop (k + 1) = [] := by
        rw [List.drop_eq_nil_iff, Array.length_toList, hk1eq]; exact Nat.le_refl _
      rw [show (k + 1) % p.size = 0 by rw [hk1eq, Nat.mod_self], hdrop, List.append_nil]
      have hL : p.toList ++ [p[0]!] =
          p.toList.take (k - 1) ++ p[k - 1]! :: p[k]! :: p[0]! :: [] := by
        conv => lhs; rw [list_take_drop_split p hk, htk, hdrop]
        rw [List.append_assoc, List.append_assoc]; rfl
      have hR : p.toList.take k ++ [p[0]!] = p.toList.take (k - 1) ++ p[k - 1]! :: p[0]! :: [] := by
        rw [htk]; exact list_app_singleton _ _ _
      rw [hL, hR]; exact chainShoe_erase_mid _ _ _ _ _

private theorem foldl_push_toList (m : Nat) (f : Nat → Point64) :
    ((List.range m).foldl (fun (acc : Path64) k => acc.push (f k)) #[]).toList =
      (List.range m).map f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.map_append]
    dsimp only [List.foldl_cons, List.foldl_nil]; rw [Array.toList_push, ih]; rfl

private theorem holeRot_toList_eq (hole : Path64) (j0 : Nat) (hj0 : j0 < hole.size) :
    ((List.range hole.size).foldl (fun acc k => acc.push hole[(j0 + k) % hole.size]!) #[]).toList =
      hole.toList.drop j0 ++ hole.toList.take j0 := by
  rw [foldl_push_toList]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_append, List.length_drop,
      List.length_take, Array.length_toList, Nat.min_eq_left (Nat.le_of_lt hj0),
      Nat.sub_add_cancel (Nat.le_of_lt hj0)]
  · intro k hk1 _
    have hkn : k < hole.size := by rw [List.length_map, List.length_range] at hk1; exact hk1
    rw [List.getElem_map, List.getElem_range]
    by_cases hkj : k < hole.size - j0
    · have hjk_lt : j0 + k < hole.size := by
        have h1 := Nat.add_lt_add_left hkj j0
        rwa [Nat.add_comm j0 (hole.size - j0), Nat.sub_add_cancel (Nat.le_of_lt hj0)] at h1
      rw [List.getElem_append_left (by rw [List.length_drop, Array.length_toList]; exact hkj),
        List.getElem_drop, Array.getElem_toList, Nat.mod_eq_of_lt hjk_lt]
      exact getElem!_pos hole (j0 + k) hjk_lt
    · have hge : hole.size - j0 ≤ k := Nat.not_lt.mp hkj
      have hsub_lt : k - (hole.size - j0) < j0 :=
        Nat.sub_lt_left_of_lt_add hge (Nat.add_comm (hole.size - j0) j0 ▸
          (by rwa [Nat.sub_add_cancel (Nat.le_of_lt hj0)] : k < (hole.size - j0) + j0))
      have hsub_ltH := Nat.lt_trans hsub_lt hj0
      have heq_sum : j0 + k = (k - (hole.size - j0)) + hole.size := by
        have h1 : k = (k - (hole.size - j0)) + (hole.size - j0) := (Nat.sub_add_cancel hge).symm
        conv => lhs; rw [h1]
        rw [Nat.add_comm (k - (hole.size - j0)) (hole.size - j0), ← Nat.add_assoc,
          Nat.add_comm j0, Nat.sub_add_cancel (Nat.le_of_lt hj0), Nat.add_comm]
      rw [List.getElem_append_right (by rw [List.length_drop, Array.length_toList]; exact hge),
        List.getElem_take, Array.getElem_toList, heq_sum, Nat.add_mod_right,
        Nat.mod_eq_of_lt hsub_ltH]
      simp only [List.length_drop, Array.length_toList]
      exact getElem!_pos hole (k - (hole.size - j0)) hsub_ltH

public theorem shoelace2_spliceHoleBridge (outer hole : Path64) (i j : Nat)
    (ho : 3 ≤ outer.size) (hh : 3 ≤ hole.size) :
    shoelace2 (spliceHoleBridge outer hole i j) = shoelace2 outer + shoelace2 hole := by
  have ho_pos : 0 < outer.size := Nat.lt_of_lt_of_le (d_true rfl) ho
  have hh_pos : 0 < hole.size := Nat.lt_of_lt_of_le (d_true rfl) hh
  have hi0 := Nat.mod_lt i ho_pos; have hj0 := Nat.mod_lt j hh_pos
  let i0 := i % outer.size; let j0 := j % hole.size
  let outerPref := outer.extract 0 (i0 + 1)
  let holeRot := (List.range hole.size).foldl
    (fun acc k => acc.push hole[(j0 + k) % hole.size]!) #[]
  let merged := outerPref ++ holeRot.push hole[j0]! ++ outer.extract i0 outer.size
  have hsp : spliceHoleBridge outer hole i j = merged := by
    unfold spliceHoleBridge; dsimp only
    rw [decide_eq_false (Nat.not_lt.mpr ho), decide_eq_false (Nat.not_lt.mpr hh),
      Bool.or_false, ite_eq_right (d_false rfl)]
  have hhr_list := holeRot_toList_eq hole j0 hj0
  have hhr_sz : holeRot.size = hole.size := by
    rw [← Array.length_toList, foldl_push_toList, List.length_map, List.length_range]
  have hszP : outerPref.size = i0 + 1 := by
    dsimp only [outerPref]; rw [Array.size_extract, Nat.sub_zero]
    exact Nat.min_eq_left (Nat.succ_le_of_lt hi0)
  have hszM : 3 ≤ merged.size := by
    dsimp only [merged]; rw [Array.size_append, Array.size_append, Array.size_push, hhr_sz]
    exact Nat.le_trans hh (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
  have hm0 : merged[0]! = outer[0]! := by
    have hltP : 0 < outerPref.size := hszP ▸ Nat.succ_pos i0
    have hlt1 : 0 < (outerPref ++ holeRot.push hole[j0]!).size := by
      rw [Array.size_append]; exact Nat.lt_of_lt_of_le hltP (Nat.le_add_right _ _)
    rw [getElem!_pos merged 0 (Nat.lt_of_lt_of_le (d_true rfl) hszM)]; dsimp only [merged]
    rw [Array.getElem_append_left hlt1, Array.getElem_append_left hltP]
    dsimp only [outerPref]; rw [Array.getElem_extract]; simp only [Nat.zero_add]
    exact (getElem!_pos outer 0 ho_pos).symm
  rw [hsp, shoelace2_eq_chainShoe merged hszM, shoelace2_eq_chainShoe outer ho,
    shoelace2_eq_chainShoe hole hh, hm0]
  have hm_list : merged.toList =
      outer.toList.take (i0 + 1) ++ (holeRot.toList ++ [hole[j0]!]) ++ outer.toList.drop i0 := by
    dsimp only [merged, outerPref]
    rw [Array.toList_append, Array.toList_append, Array.toList_extract, Array.toList_extract,
      Array.toList_push, List.extract_eq_take_drop, List.extract_eq_take_drop,
      List.drop_zero, Nat.sub_zero,
      List.take_of_length_le (l := outer.toList.drop i0)
        (by rw [List.length_drop, Array.length_toList]; exact Nat.le_refl _)]
  have hpref : outer.toList.take (i0 + 1) = outer.toList.take i0 ++ [outer[i0]!] := by
    rw [List.take_succ_eq_append_getElem (by rw [Array.length_toList]; exact hi0),
      Array.getElem_toList, ← getElem!_pos outer i0 hi0]
  have hsuff : outer.toList.drop i0 = outer[i0]! :: outer.toList.drop (i0 + 1) := by
    rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hi0),
      getElem!_pos outer i0 hi0, Array.getElem_toList]
  have hdropJ : hole.toList.drop j0 = hole[j0]! :: hole.toList.drop (j0 + 1) := by
    rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hj0),
      getElem!_pos hole j0 hj0, Array.getElem_toList]
  have hrot_hd : holeRot.toList =
      hole[j0]! :: (hole.toList.drop (j0 + 1) ++ hole.toList.take j0) := by
    rw [hhr_list, hdropJ]; rfl
  have hhole_eq : chainShoe (holeRot.toList ++ [hole[j0]!]) =
      chainShoe (hole.toList ++ [hole[0]!]) := by
    rw [hhr_list]
    by_cases hj0z : j0 = 0
    · rw [hj0z, List.drop_zero, List.take_zero, List.append_nil]
    · have h0split : hole.toList.take j0 = hole[0]! :: (hole.toList.take j0).drop 1 := by
        have h1 := List.drop_eq_getElem_cons (l := hole.toList.take j0) (i := 0)
          (by rw [List.length_take, Array.length_toList, Nat.min_eq_left (Nat.le_of_lt hj0)]
              exact Nat.pos_of_ne_zero hj0z)
        rwa [List.drop_zero, List.getElem_take, Array.getElem_toList,
          ← getElem!_pos hole 0 hh_pos] at h1
      have hA : hole.toList ++ [hole[0]!] = (hole[0]! :: (hole.toList.take j0 |>.drop 1)) ++
          hole[j0]! :: (hole.toList.drop (j0 + 1) ++ [hole[0]!]) := by
        conv => lhs; rw [← List.take_append_drop j0 hole.toList, hdropJ, h0split]
        rw [List.append_assoc]; rfl
      have hB : (hole.toList.drop j0 ++ hole.toList.take j0) ++ [hole[j0]!] =
          (hole[j0]! :: hole.toList.drop (j0 + 1)) ++
          hole[0]! :: ((hole.toList.take j0 |>.drop 1) ++ [hole[j0]!]) := by
        rw [hdropJ, h0split, List.append_assoc]; rfl
      rw [hA, hB]; exact (chainShoe_rotate _ _ hole[0]! hole[j0]!).symm
  let hTail := hole.toList.drop (j0 + 1) ++ hole.toList.take j0
  let oRest := outer.toList.drop (i0 + 1) ++ [outer[0]!]
  rw [hm_list, hpref, hsuff, hrot_hd]
  have hM1 : ((outer.toList.take i0 ++ [outer[i0]!]) ++ ((hole[j0]! :: hTail) ++ [hole[j0]!]) ++
      (outer[i0]! :: outer.toList.drop (i0 + 1))) ++ [outer[0]!] =
      outer.toList.take i0 ++ outer[i0]! :: (hole[j0]! :: hTail ++ hole[j0]! :: outer[i0]! ::
          oRest) := by
    dsimp only [hTail, oRest]
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]; rfl
  rw [hM1, chainShoe_append (outer.toList.take i0) _ outer[i0]!,
    show outer[i0]! :: (hole[j0]! :: hTail ++ hole[j0]! :: outer[i0]! :: oRest) =
      [outer[i0]!] ++ hole[j0]! :: (hTail ++ hole[j0]! :: outer[i0]! :: oRest) from rfl,
    chainShoe_append [outer[i0]!] _ hole[j0]!,
    show hole[j0]! :: (hTail ++ hole[j0]! :: outer[i0]! :: oRest) =
      (hole[j0]! :: hTail) ++ hole[j0]! :: outer[i0]! :: oRest from rfl,
    chainShoe_append (hole[j0]! :: hTail) (outer[i0]! :: oRest) hole[j0]!,
    show hole[j0]! :: hTail = holeRot.toList from hrot_hd.symm, hhole_eq]
  have hO : outer.toList ++ [outer[0]!] = outer.toList.take i0 ++ outer[i0]! :: oRest := by
    conv => lhs; rw [← List.take_append_drop i0 outer.toList, hsuff]
    rw [List.append_assoc]; rfl
  rw [hO, chainShoe_append (outer.toList.take i0) oRest outer[i0]!]
  change _ + ((tmesh_edgeShoe outer[i0]! hole[j0]! + 0) +
    (_ + (tmesh_edgeShoe hole[j0]! outer[i0]! + _))) = _
  rw [Int.add_zero, tmesh_edgeShoe_swap outer[i0]! hole[j0]!]
  have hre : ∀ A e H B : Int, A + (e + (H + (-e + B))) = A + B + H := fun A e H B => by
    rw [Int.add_comm H (-e + B), Int.add_assoc (-e) B H, ← Int.add_assoc e (-e) (B + H),
      i_add_neg_self', Int.zero_add, ← Int.add_assoc]
  exact hre _ _ _ _

/-! ## 1. `AddPath`: Area-Preserving Spike Stripping, `#1075`, `#1089`, & Thin Triangles -/

private def lastOr : Point64 → List Point64 → Point64
  | d, [] => d
  | _, x :: xs => lastOr x xs

private theorem lastOr_list_last (d : Point64) (p : Path64) (h1 : 1 ≤ p.size) :
    lastOr d p.toList = p[p.size - 1]! := by
  rw [list_take_last p h1]
  suffices ∀ (xs : List Point64) (d' x : Point64), lastOr d' (xs ++ [x]) = x from this _ _ _
  intro xs; induction xs with
  | nil => intro _ _; rfl
  | cons a _ ih => intro _ x; exact ih a x

private theorem chainShoe_small_zero (p : Path64) (h1 : 1 ≤ p.size) (h2 : p.size < 3) :
    chainShoe (p.toList ++ [p[0]!]) = 0 := by
  have hlen : p.toList.length = p.size := Array.length_toList
  match hl : p.toList with
  | [] => rw [hl] at hlen; exact absurd (hlen.symm ▸ h1) (d_false rfl)
  | [a] =>
    have h0 : p[0]! = a := by
      rw [getElem!_pos p 0 h1, ← Array.getElem_toList]; simp only [hl, List.getElem_cons_zero]
    rw [h0]; dsimp only [List.cons_append, List.nil_append, chainShoe]
    rw [edgeShoe_self, Int.add_zero]
  | [a, b] =>
    have h0 : p[0]! = a := by
      rw [getElem!_pos p 0 h1, ← Array.getElem_toList]; simp only [hl, List.getElem_cons_zero]
    rw [h0]; dsimp only [List.cons_append, List.nil_append, chainShoe]
    rw [Int.add_zero, tmesh_edgeShoe_swap b a, i_neg_add_self]
  | _ :: _ :: _ :: rest =>
    rw [hl] at hlen; exact absurd h2 (Nat.not_lt.mpr (hlen ▸ Nat.le_add_left 3 rest.length))

private theorem shoelace2_of_lt3 {q : Path64} (hq : q.size < 3) : shoelace2 q = 0 := by
  unfold shoelace2; rw [ite_eq_left hq]

private theorem stripConsecDups64_step (xs : List Point64) (acc : Path64) (ha : 1 ≤ acc.size) :
    let res := xs.foldl (fun (a : Path64) pt =>
      if a.isEmpty || !(a[a.size - 1]!.eq2D pt) then a.push pt else a) acc
    1 ≤ res.size ∧ res[0]! = acc[0]! ∧
    chainShoe res.toList = chainShoe (acc.toList ++ xs) ∧
    res[res.size - 1]!.eq2D (lastOr acc[acc.size - 1]! xs) = true := by
  induction xs generalizing acc with
  | nil =>
    dsimp only [List.foldl_nil, lastOr]; rw [List.append_nil]
    exact ⟨ha, rfl, rfl, (eq2D_iff _ _).mpr ⟨rfl, rfl⟩⟩
  | cons x tl ih =>
    dsimp only [List.foldl_cons, lastOr]
    have hemp : acc.isEmpty = false := decide_eq_false (Nat.ne_of_gt ha)
    rw [hemp, Bool.false_or]
    by_cases heq : acc[acc.size - 1]!.eq2D x = true
    · rw [heq, Bool.not_true, ite_eq_right (d_false rfl)]
      have h := ih acc ha; refine ⟨h.1, h.2.1, ?_, ?_⟩
      · rw [h.2.2.1, list_app_take_last acc ha (x :: tl), list_app_take_last acc ha tl,
          chainShoe_append (acc.toList.take (acc.size - 1)) (x :: tl),
          chainShoe_append (acc.toList.take (acc.size - 1)) tl]
        have hxy := (eq2D_iff _ _).mp heq
        cases tl with
        | nil =>
          dsimp only [chainShoe, tmesh_edgeShoe]
          rw [hxy.1, hxy.2, Int.mul_comm x.y x.x, Int.sub_self, Int.add_zero, Int.add_zero,
            Int.add_zero]
        | cons y ys =>
          change _ + (tmesh_edgeShoe acc[acc.size - 1]! y + chainShoe (y :: ys)) =
            _ + (tmesh_edgeShoe acc[acc.size - 1]! x + (tmesh_edgeShoe x y + chainShoe (y :: ys)))
          unfold tmesh_edgeShoe; rw [hxy.1, hxy.2, Int.mul_comm x.y x.x, Int.sub_self, Int.zero_add]
      · cases tl with
        | nil =>
          have h1 := (eq2D_iff _ _).mp h.2.2.2; have h2 := (eq2D_iff _ _).mp heq
          exact (eq2D_iff _ _).mpr ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
        | cons _ _ => exact h.2.2.2
    · rw [Bool.eq_false_iff.mpr heq, Bool.not_false, ite_eq_left rfl]
      have hsz1 : 1 ≤ (acc.push x).size := by rw [Array.size_push]; exact Nat.succ_pos _
      have h := ih (acc.push x) hsz1
      have hlastP : (acc.push x)[(acc.push x).size - 1]! = x := by
        rw [Array.size_push, Nat.add_sub_cancel,
          getElem!_pos _ _ (by rw [Array.size_push]; exact Nat.lt_succ_self _),
          Array.getElem_push_eq]
      refine ⟨h.1, ?_, ?_, ?_⟩
      · rw [h.2.1, getElem!_pos _ 0 hsz1, Array.getElem_push_lt ha, ← getElem!_pos acc 0 ha]
      · rw [h.2.2.1, Array.toList_push, List.append_assoc]; rfl
      · have hL := h.2.2.2; rwa [hlastP] at hL

private theorem stripConsecDups64_preserves_area (raw : Path64) :
    shoelace2 (stripConsecDups64 raw) = shoelace2 raw := by
  by_cases h0 : raw.size = 0
  · have he := Array.eq_empty_of_size_eq_zero h0; subst he; rfl
  · have hrpos : 0 < raw.size := Nat.pos_of_ne_zero h0
    unfold stripConsecDups64; rw [← Array.foldl_toList]
    have hhd : raw.toList = raw[0]! :: raw.toList.drop 1 := by
      have h := list_take_drop_split raw hrpos; rwa [List.take_zero, List.nil_append] at h
    have hrun : raw.toList.foldl (fun (a : Path64) pt =>
        if a.isEmpty || !(a[a.size - 1]!.eq2D pt) then a.push pt else a) #[] =
        (raw.toList.drop 1).foldl (fun (a : Path64) pt =>
          if a.isEmpty || !(a[a.size - 1]!.eq2D pt) then a.push pt else a) #[raw[0]!] := by
      rw [hhd]; rfl
    rw [hrun]
    let dedup := (raw.toList.drop 1).foldl (fun (a : Path64) pt =>
      if a.isEmpty || !(a[a.size - 1]!.eq2D pt) then a.push pt else a) #[raw[0]!]
    have hsp := stripConsecDups64_step (raw.toList.drop 1) #[raw[0]!] (Nat.le_refl 1)
    have hch' : chainShoe dedup.toList = chainShoe raw.toList := by
      have he : (#[raw[0]!] : Path64).toList ++ raw.toList.drop 1 = raw.toList := by rw [hhd]; rfl
      exact hsp.2.2.1.trans (congrArg chainShoe he)
    have hlast : dedup[dedup.size - 1]!.eq2D raw[raw.size - 1]! = true := by
      have h1 : lastOr raw[0]! (raw.toList.drop 1) = raw[raw.size - 1]! := by
        rw [← lastOr_list_last raw[0]! raw hrpos, hhd]; rfl
      exact h1 ▸ hsp.2.2.2
    have h0' : dedup[0]! = raw[0]! := hsp.2.1
    have hclose : chainShoe (dedup.toList ++ [dedup[0]!]) =
        chainShoe (raw.toList ++ [raw[0]!]) := by
      rw [list_app_take_last dedup hsp.1 [dedup[0]!], list_app_take_last raw hrpos [raw[0]!],
        chainShoe_append (dedup.toList.take (dedup.size - 1)) [dedup[0]!],
        chainShoe_append (raw.toList.take (raw.size - 1)) [raw[0]!],
        ← list_take_last dedup hsp.1, ← list_take_last raw hrpos, hch', h0']
      have hxy := (eq2D_iff _ _).mp hlast; dsimp only [chainShoe, tmesh_edgeShoe]; rw [hxy.1, hxy.2]
    by_cases hd3 : 3 ≤ dedup.size <;> by_cases hr3 : 3 ≤ raw.size
    · exact (shoelace2_eq_chainShoe dedup hd3).trans
        (hclose.trans (shoelace2_eq_chainShoe raw hr3).symm)
    · rw [shoelace2_of_lt3 (Nat.not_le.mp hr3)]
      exact (shoelace2_eq_chainShoe dedup hd3).trans
        (hclose.trans (chainShoe_small_zero raw hrpos (Nat.not_le.mp hr3)))
    · rw [shoelace2_of_lt3 (Nat.not_le.mp hd3)]
      exact ((chainShoe_small_zero dedup hsp.1 (Nat.not_le.mp hd3)).symm.trans hclose).trans
        (shoelace2_eq_chainShoe raw hr3).symm
    · rw [shoelace2_of_lt3 (Nat.not_le.mp hd3), shoelace2_of_lt3 (Nat.not_le.mp hr3)]

private theorem stripWrapDupsAux_preserves_area (fuel : Nat) (p : Path64) :
    shoelace2 (stripWrapDupsAux fuel p) = shoelace2 p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ f ih =>
    unfold stripWrapDupsAux
    by_cases hcond : (decide (p.size > 1) && p[p.size - 1]!.eq2D p[0]!) = true
    · rw [ite_eq_left hcond, ih]
      rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hpos : 0 < p.size := Nat.lt_trans Nat.zero_lt_one hcond.1
      have hpop_pos : 0 < p.pop.size := by rw [Array.size_pop]; exact Nat.sub_pos_of_lt hcond.1
      have hxy := (eq2D_iff _ _).mp hcond.2
      have hpop_sz : p.pop.size = p.size - 1 := Array.size_pop
      have hpop_l : p.pop.toList = p.toList.take (p.size - 1) := by
        apply List.ext_getElem
        · rw [Array.length_toList, Array.size_pop, List.length_take, Array.length_toList,
            Nat.min_eq_left (Nat.sub_le _ _)]
        · intro i _ _
          rw [Array.getElem_toList, Array.getElem_pop, List.getElem_take, Array.getElem_toList]
      have hpop0 : p.pop[0]! = p[0]! := by
        rw [getElem!_pos p.pop 0 hpop_pos, Array.getElem_pop, ← getElem!_pos p 0 hpos]
      have hch_eq : chainShoe (p.pop.toList ++ [p.pop[0]!]) = chainShoe (p.toList ++ [p[0]!]) := by
        rw [list_app_take_last p hpos [p[0]!], hpop_l, hpop0,
          chainShoe_append (p.toList.take (p.size - 1)) [p[0]!]]
        have hch_end : chainShoe (p[p.size - 1]! :: [p[0]!]) = 0 := by
          dsimp only [chainShoe, tmesh_edgeShoe]
          rw [hxy.1, hxy.2, Int.mul_comm p[0]!.y p[0]!.x, Int.sub_self, Int.add_zero]
        rw [hch_end, Int.add_zero, ← hpop_l, list_app_take_last p.pop hpop_pos [p[0]!],
          list_app_take_last p.pop hpop_pos [p[p.size - 1]!],
          chainShoe_append (p.pop.toList.take (p.pop.size - 1)) [p[0]!],
          chainShoe_append (p.pop.toList.take (p.pop.size - 1)) [p[p.size - 1]!]]
        dsimp only [chainShoe, tmesh_edgeShoe]; rw [hxy.1, hxy.2]
      by_cases h4 : 4 ≤ p.size
      · rw [shoelace2_eq_chainShoe p.pop (hpop_sz.symm ▸ Nat.le_sub_of_add_le h4),
          shoelace2_eq_chainShoe p (Nat.le_trans (d_true rfl) h4), hch_eq]
      · by_cases h3 : p.size = 3
        · have hltpop : p.pop.size < 3 := by rw [hpop_sz, h3]; exact d_true rfl
          rw [shoelace2_of_lt3 hltpop, shoelace2_eq_chainShoe p (h3 ▸ Nat.le_refl 3), ← hch_eq,
            chainShoe_small_zero p.pop hpop_pos hltpop]
        · have hlt3 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Nat.not_le.mp h4)) h3
          rw [shoelace2_of_lt3 (hpop_sz.symm ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt3),
            shoelace2_of_lt3 hlt3]
    · rw [ite_eq_right hcond]

private def StripPassPost (p : Path64) (k : Nat) (st : Bool) (res : Path64 × Bool) : Prop :=
  shoelace2 res.1 = shoelace2 p ∧ res.1.size ≤ p.size ∧
  (st = false → res.2 = true → res.1.size < p.size) ∧
  (st = false → res.2 = false → 3 ≤ p.size → res.1 = p ∧
    ∀ j, k ≤ j → j < p.size →
      p[j]!.eq2D p[(j + p.size - 1) % p.size]! = false ∧
      p[j]!.eq2D p[(j + 1) % p.size]! = false ∧
      cross2 p[(j + p.size - 1) % p.size]! p[j]! p[(j + 1) % p.size]! ≠ 0)

private theorem stripSpikesPass_true_stays (f : Nat) (p : Path64) (k : Nat) :
    (stripSpikesPass f p k true).2 = true := by
  induction f generalizing p k with
  | zero => rfl
  | succ f' ih =>
    unfold stripSpikesPass; dsimp only
    by_cases h1 : (decide (p.size < 3) || decide (k ≥ p.size)) = true
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : (p[k]!.eq2D p[(k + p.size - 1) % p.size]! ||
          p[k]!.eq2D p[(k + 1) % p.size]! ||
          (crossProductSign64 p[(k + p.size - 1) % p.size]! p[k]! p[(k + 1) % p.size]! == 0)) =
            true
      · rw [ite_eq_left h2]
        by_cases h3 : (eraseAtPath p k).size < 3
        · rw [ite_eq_left h3]
        · rw [ite_eq_right h3]; exact ih _ _
      · rw [ite_eq_right h2]; exact ih _ _

private theorem stripSpikesPass_spec (fuel : Nat) (p : Path64) (k : Nat) (st : Bool)
    (hfuel : p.size - k < fuel) : StripPassPost p k st (stripSpikesPass fuel p k st) := by
  induction fuel generalizing p k st with
  | zero => exact absurd hfuel (Nat.not_lt_zero _)
  | succ f ih =>
    unfold stripSpikesPass; dsimp only
    by_cases hdone : (decide (p.size < 3) || decide (k ≥ p.size)) = true
    · rw [ite_eq_left hdone]
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hdone
      exact ⟨rfl, Nat.le_refl _, fun h1 h2 => (by rw [h1] at h2; cases h2),
        fun _ _ h3 => ⟨rfl, fun j hj1 hj2 => hdone.elim
          (fun hlt3 => absurd hlt3 (Nat.not_lt.mpr h3))
          (fun hge => absurd (Nat.le_trans hge hj1) (Nat.not_le.mpr hj2))⟩⟩
    · rw [ite_eq_right hdone]
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, not_or] at hdone
      have h3 : 3 ≤ p.size := Nat.not_lt.mp hdone.1
      have hk : k < p.size := Nat.not_le.mp hdone.2
      by_cases hbad : (p[k]!.eq2D p[(k + p.size - 1) % p.size]! ||
          p[k]!.eq2D p[(k + 1) % p.size]! ||
          (crossProductSign64 p[(k + p.size - 1) % p.size]! p[k]! p[(k + 1) % p.size]! == 0)) =
            true
      · rw [ite_eq_left hbad]
        have hcr0 : cross2 p[(k + p.size - 1) % p.size]! p[k]! p[(k + 1) % p.size]! = 0 := by
          rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, crossProductSign64_exact,
            triSign_zero_iff'] at hbad
          rcases hbad with (h1 | h2) | h3'
          · have hxy := (eq2D_iff _ _).mp h1
            unfold cross2; rw [hxy.1, hxy.2, Int.sub_self, Int.sub_self, Int.zero_mul,
              Int.zero_mul, Int.sub_self]
          · have hxy := (eq2D_iff _ _).mp h2
            unfold cross2; rw [hxy.1, hxy.2, Int.sub_self, Int.sub_self, Int.mul_zero,
              Int.mul_zero, Int.sub_self]
          · exact h3'
        have hsz' := eraseAtPath_size p k hk
        have hsz_lt : (eraseAtPath p k).size < p.size := by
          rw [hsz']; exact Nat.sub_lt (Nat.lt_of_lt_of_le (d_true rfl) h3) Nat.zero_lt_one
        have harea' : shoelace2 (eraseAtPath p k) = shoelace2 p := by
          by_cases h4 : 4 ≤ p.size
          · have he := shoelace2_eraseAtPath p k h4 hk; rw [hcr0, Int.add_zero] at he; exact he.symm
          · have hp3 : p.size = 3 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.not_le.mp h4)) h3
            have hcyc : cross2 p[0]! p[1]! p[2]! =
                cross2 p[(k + p.size - 1) % p.size]! p[k]! p[(k + 1) % p.size]! := by
              rw [hp3]
              rcases tmesh_n_lt3_cases (hp3 ▸ hk) with rfl | rfl | rfl
              · exact (cross2_cyc p[0]! p[1]! p[2]!).trans (cross2_cyc p[1]! p[2]! p[0]!)
              · rfl
              · exact cross2_cyc p[0]! p[1]! p[2]!
            rw [shoelace2_of_lt3 (by rw [hsz', hp3]; exact d_true rfl), shoelace2_tri p hp3,
              hcyc, hcr0]
        by_cases hlt3 : (eraseAtPath p k).size < 3
        · rw [ite_eq_left hlt3]
          exact ⟨harea', Nat.le_of_lt hsz_lt, fun _ _ => hsz_lt, fun _ h => (by cases h)⟩
        · rw [ite_eq_right hlt3]
          have hf' : (eraseAtPath p k).size - k < f := by
            rw [hsz', Nat.sub_right_comm]
            exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.sub_pos_of_lt hk) Nat.zero_lt_one)
              (Nat.le_of_lt_succ hfuel)
          have hrec := ih (eraseAtPath p k) k true hf'
          have htr := stripSpikesPass_true_stays f (eraseAtPath p k) k
          exact ⟨hrec.1.trans harea', Nat.le_trans hrec.2.1 (Nat.le_of_lt hsz_lt),
            fun _ _ => Nat.lt_of_le_of_lt hrec.2.1 hsz_lt,
            fun _ h => (by rw [htr] at h; cases h)⟩
      · rw [ite_eq_right hbad]
        have hf' : p.size - (k + 1) < f := by
          rw [Nat.sub_add_eq]
          exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.sub_pos_of_lt hk) Nat.zero_lt_one)
            (Nat.le_of_lt_succ hfuel)
        have hrec := ih p (k + 1) st hf'
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun hst hres hp3 => ?_⟩
        have hall := hrec.2.2.2 hst hres hp3
        refine ⟨hall.1, fun j hj1 hj2 => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, crossProductSign64_exact,
            triSign_zero_iff', not_or, not_or] at hbad
          exact ⟨Bool.eq_false_iff.mpr hbad.1.1, Bool.eq_false_iff.mpr hbad.1.2, hbad.2⟩
        · exact hall.2 j (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hj1 (Ne.symm hjk))) hj2

private theorem stripSpikesLoop_spec (fuel : Nat) (p : Path64) (hfuel : p.size < fuel) :
    let q := stripSpikesLoop fuel p
    shoelace2 q = shoelace2 p ∧ q.size ≤ p.size ∧
    (3 ≤ q.size → ∀ j, j < q.size →
      q[j]!.eq2D q[(j + q.size - 1) % q.size]! = false ∧
      q[j]!.eq2D q[(j + 1) % q.size]! = false ∧
      cross2 q[(j + q.size - 1) % q.size]! q[j]! q[(j + 1) % q.size]! ≠ 0) := by
  induction fuel generalizing p with
  | zero => exact absurd hfuel (Nat.not_lt_zero _)
  | succ f ih =>
    dsimp only; unfold stripSpikesLoop; dsimp only
    by_cases h3 : p.size < 3
    · rw [ite_eq_left h3]; exact ⟨rfl, Nat.le_refl _, fun h => absurd h3 (Nat.not_lt.mpr h)⟩
    · rw [ite_eq_right h3]
      have hpass := stripSpikesPass_spec (p.size + 1) p 0 false
        (by rw [Nat.sub_zero]; exact Nat.lt_succ_self _)
      cases hst : (stripSpikesPass (p.size + 1) p 0 false).2
      · rw [Bool.false_and, ite_eq_right (d_false rfl)]
        have hall := hpass.2.2.2 rfl hst (Nat.not_lt.mp h3)
        exact ⟨hpass.1, hpass.2.1, fun _ j hj => by
          rw [hall.1] at hj ⊢; exact hall.2 j (Nat.zero_le j) hj⟩
      · rw [Bool.true_and]
        by_cases h3' : 3 ≤ (stripSpikesPass (p.size + 1) p 0 false).1.size
        · rw [decide_eq_true h3', ite_eq_left rfl]
          have hrec := ih _ (Nat.lt_of_lt_of_le (hpass.2.2.1 rfl hst) (Nat.le_of_lt_succ hfuel))
          exact ⟨hrec.1.trans hpass.1, Nat.le_trans hrec.2.1 hpass.2.1, hrec.2.2⟩
        · rw [decide_eq_false h3', ite_eq_right (d_false rfl)]
          exact ⟨hpass.1, hpass.2.1, fun h => absurd h h3'⟩

public theorem pushLocMinOnce_count_le_one (vPrev : Nat) (steps : List Bool) (stack : List Nat) :
    let res := steps.foldl (fun (st : Bool × List Nat) isCol =>
      pushLocMinOnce vPrev st.1 isCol st.2) (false, stack)
    (steps.all id = true → res = (false, stack)) ∧
    (steps.any (· == false) = true → res = (true, vPrev :: stack)) := by
  suffices ∀ (st : Bool × List Nat) (ss : List Bool),
      let r := ss.foldl (fun s c => pushLocMinOnce vPrev s.1 c s.2) st
      (st.1 = true → r = st) ∧
      (st.1 = false → ss.all id = true → r = st) ∧
      (st.1 = false → ss.any (· == false) = true → r = (true, vPrev :: st.2)) by
    have h := this (false, stack) steps; exact ⟨h.2.1 rfl, h.2.2 rfl⟩
  intro st ss; induction ss generalizing st with
  | nil => exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ h => by cases h⟩
  | cons c cs ih =>
    dsimp only [List.foldl_cons, List.all_cons, List.any_cons]
    cases c
    · cases hp : st.1
      · have h1 : pushLocMinOnce vPrev false false st.2 = (true, vPrev :: st.2) := rfl
        rw [h1]; have hrec := ih (true, vPrev :: st.2)
        exact ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ _ => hrec.1 rfl⟩
      · have h1 : pushLocMinOnce vPrev true false st.2 = (true, st.2) := rfl
        rw [h1]; have hrec := ih (true, st.2)
        exact ⟨fun _ => (by rw [hrec.1 rfl]; cases st; cases hp; rfl),
               fun h => (by cases h), fun h => (by cases h)⟩
    · have h1 : pushLocMinOnce vPrev st.1 true st.2 = st := by
        unfold pushLocMinOnce; rw [ite_eq_left rfl]
      rw [h1]; have hrec := ih st
      exact ⟨hrec.1,
        fun hf hall => hrec.2.1 hf (by
          rw [show id true = true from rfl, Bool.true_and] at hall; exact hall),
        fun hf hany => hrec.2.2 hf (by
          rw [show (true == false) = false from rfl, Bool.false_or] at hany; exact hany)⟩

private def AddPathExtends (s0 s : AddPathState) : Prop :=
  (s0.vertices.size ≤ s.vertices.size ∧ s0.edges.size ≤ s.edges.size ∧
   s0.locMinStack.length ≤ s.locMinStack.length) ∧
  (s.vertEdges.size = s.vertices.size ∧ s.sectors.size = s.vertices.size ∧
   s.innerLM.size = s.vertices.size) ∧
  (s.vertices.extract 0 s0.vertices.size = s0.vertices ∧
   s.edges.extract 0 s0.edges.size = s0.edges ∧
   s.vertEdges.extract 0 s0.vertices.size = s0.vertEdges ∧
   s.sectors.extract 0 s0.vertices.size = s0.sectors ∧
   s.innerLM.extract 0 s0.vertices.size = s0.innerLM ∧
   s.locMinStack.drop (s.locMinStack.length - s0.locMinStack.length) = s0.locMinStack)

private theorem extract_push_prefix {α : Type} (a : Array α) (x : α) (n : Nat) (hn : n ≤ a.size) :
    (a.push x).extract 0 n = a.extract 0 n := by
  apply Array.ext
  · rw [Array.size_extract, Array.size_extract, Array.size_push, Nat.sub_zero, Nat.sub_zero,
      Nat.min_eq_left (Nat.le_trans hn (Nat.le_succ _)), Nat.min_eq_left hn]
  · intro i _ hi2
    rw [Array.getElem_extract, Array.getElem_extract]; simp only [Nat.zero_add]
    rw [Array.size_extract, Nat.sub_zero, Nat.min_eq_left hn] at hi2
    exact Array.getElem_push_lt (Nat.lt_of_lt_of_le hi2 hn)

private theorem extract_modify_hi {α : Type} (a : Array α) (idx : Nat) (f : α → α) (n : Nat)
    (hge : n ≤ idx) : (a.modify idx f).extract 0 n = a.extract 0 n := by
  apply Array.ext
  · rw [Array.size_extract, Array.size_extract, Array.size_modify]
  · intro i _ hi2
    rw [Array.getElem_extract, Array.getElem_extract]; simp only [Nat.zero_add]
    rw [Array.size_extract, Nat.sub_zero] at hi2
    rw [Array.getElem_modify, ite_eq_right
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi2 (Nat.min_le_left _ _)) hge))]

private theorem extract_all {α : Type} (a : Array α) : a.extract 0 a.size = a := by
  apply Array.ext
  · rw [Array.size_extract, Nat.sub_zero, Nat.min_self]
  · intro i _ _; rw [Array.getElem_extract]; simp only [Nat.zero_add]

private theorem extract_set!_hi {α : Type} (a : Array α) (idx : Nat) (v : α) (n : Nat)
    (hge : n ≤ idx) : (a.set! idx v).extract 0 n = a.extract 0 n := by
  rw [Array.set!_eq_setIfInBounds]; apply Array.ext
  · rw [Array.size_extract, Array.size_extract, Array.size_setIfInBounds]
  · intro i _ hi2
    rw [Array.size_extract, Nat.sub_zero] at hi2
    have hlt := Nat.lt_of_lt_of_le hi2 (Nat.min_le_left _ _)
    have hia := Nat.lt_of_lt_of_le hi2 (Nat.min_le_right _ _)
    rw [Array.getElem_extract, Array.getElem_extract]; simp only [Nat.zero_add]
    by_cases hidx : idx < a.size
    · simp only [Array.setIfInBounds, hidx, ↓reduceDIte]
      exact Array.getElem_set_ne hidx hia (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hge))
    · simp only [Array.setIfInBounds, hidx, ↓reduceDIte]

private theorem getElem!_push_last {α : Type} [Inhabited α] (a : Array α) (x : α) (k : Nat)
    (hk : k = a.size) : (a.push x)[k]! = x := by
  subst hk; rw [getElem!_pos _ _ (by rw [Array.size_push]; exact Nat.lt_succ_self _),
    Array.getElem_push_eq]

private theorem getElem!_push_lt {α : Type} [Inhabited α] (a : Array α) (x : α) (k : Nat)
    (hk : k < a.size) : (a.push x)[k]! = a[k]! := by
  rw [getElem!_pos _ _ (by rw [Array.size_push]; exact Nat.lt_trans hk (Nat.lt_succ_self _)),
    Array.getElem_push_lt hk, ← getElem!_pos a k hk]

private theorem addVertex_extends {s0 s : AddPathState} (h : AddPathExtends s0 s) (pt : Point64)
    (b : Bool) : AddPathExtends s0 (s.addVertex pt b).1 := by
  unfold AddPathState.addVertex; dsimp only
  have hv := h.1.1; have hveS := h.2.1.1; have hscS := h.2.1.2.1; have hlmS := h.2.1.2.2
  have hE := h.2.2
  exact ⟨⟨by rw [Array.size_push]; exact Nat.le_trans hv (Nat.le_succ _), h.1.2.1, h.1.2.2⟩,
    ⟨by rw [Array.size_push, Array.size_push, hveS],
     by rw [Array.size_push, Array.size_push, hscS],
     by rw [Array.size_push, Array.size_push, hlmS]⟩,
    ⟨by rw [extract_push_prefix _ _ _ hv]; exact hE.1, hE.2.1,
     by rw [extract_push_prefix _ _ _ (hveS ▸ hv)]; exact hE.2.2.1,
     by rw [extract_push_prefix _ _ _ (hscS ▸ hv)]; exact hE.2.2.2.1,
     by rw [extract_push_prefix _ _ _ (hlmS ▸ hv)]; exact hE.2.2.2.2.1, hE.2.2.2.2.2⟩⟩

private theorem addEdge_extends {s0 s : AddPathState} (h : AddPathExtends s0 s) {v1 v2 : Nat}
    (h1 : s0.vertices.size ≤ v1) (h2 : s0.vertices.size ≤ v2) (k : EdgeKind) :
    AddPathExtends s0 (s.addEdge v1 v2 k) := by
  unfold AddPathState.addEdge; dsimp only; have hE := h.2.2
  exact ⟨⟨h.1.1, by rw [Array.size_push]; exact Nat.le_trans h.1.2.1 (Nat.le_succ _), h.1.2.2⟩,
    ⟨by rw [Array.size_modify, Array.size_modify, h.2.1.1], h.2.1.2.1, h.2.1.2.2⟩,
    ⟨hE.1, by rw [extract_push_prefix _ _ _ h.1.2.1]; exact hE.2.1,
     by rw [extract_modify_hi _ _ _ _ h2, extract_modify_hi _ _ _ _ h1]; exact hE.2.2.1,
     hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2⟩⟩

private theorem ape_setLM {s0 s : AddPathState} (h : AddPathExtends s0 s) {v : Nat}
    (hv : s0.vertices.size ≤ v) (b : Bool) :
    AddPathExtends s0 { s with innerLM := s.innerLM.set! v b } :=
  ⟨h.1, ⟨h.2.1.1, h.2.1.2.1, (Array.size_set! _ _ _).trans h.2.1.2.2⟩,
   ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    by rw [extract_set!_hi _ _ _ _ hv]; exact h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩⟩

private theorem ape_pushLM {s0 s : AddPathState} (h : AddPathExtends s0 s) (v : Nat) :
    AddPathExtends s0 { s with locMinStack := v :: s.locMinStack } :=
  ⟨⟨h.1.1, h.1.2.1, by rw [List.length_cons]; exact Nat.le_trans h.1.2.2 (Nat.le_succ _)⟩, h.2.1,
   ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    by rw [List.length_cons, Nat.sub_add_comm h.1.2.2, List.drop_succ_cons]
       exact h.2.2.2.2.2.2.2⟩⟩

private theorem updateLowermost_extends {s0 st : AddPathState} (hst : AddPathExtends s0 st)
    (v : Nat) : AddPathExtends s0 (st.updateLowermost v) := by
  unfold AddPathState.updateLowermost; dsimp only
  cases st.lowermostVertex with
  | none => exact hst
  | some lo =>
    dsimp only
    by_cases hc :
        (decide (st.vertices[v]!.y > st.vertices[lo]!.y) ||
         (st.vertices[v]!.y == st.vertices[lo]!.y &&
          decide (st.vertices[v]!.x < st.vertices[lo]!.x))) = true
    · rw [ite_eq_left hc]; exact hst
    · rw [ite_eq_right hc]; exact hst

private theorem addPathBuildChains_extends (fuel : Nat) (path : Path64) (i0 : Nat)
    (s0 s : AddPathState) (vPrev i : Nat) (pushed asc : Bool) (vPrevPrev : Nat)
    (hext : AddPathExtends s0 s) (hvP : s0.vertices.size ≤ vPrev) :
    let res := addPathBuildChains fuel path i0 s vPrev i pushed asc vPrevPrev
    AddPathExtends s0 res.1 ∧ s0.vertices.size ≤ res.2 := by
  induction fuel generalizing s vPrev i pushed asc vPrevPrev with
  | zero => exact ⟨hext, hvP⟩
  | succ f ih =>
    unfold addPathBuildChains; dsimp only
    by_cases hcol :
        (crossProductSign64 s.vertices[vPrev]! path[i]! path[(i + 1) % path.size]! == 0) = true
    · rw [ite_eq_left hcol]
      by_cases hdone : (i == i0) = true
      · rw [ite_eq_left hdone]; exact ⟨hext, hvP⟩
      · rw [ite_eq_right hdone]; exact ih _ _ _ _ _ _ hext hvP
    · rw [ite_eq_right hcol]
      cases asc
      · rw [ite_eq_right (d_false rfl)]
        by_cases hi0 : (i == i0) = true
        · rw [ite_eq_left hi0]; exact ⟨hext, hvP⟩
        · rw [ite_eq_right hi0]
          by_cases hdesc : path[i]!.y ≥ s.vertices[vPrev]!.y
          · rw [ite_eq_left hdesc]
            exact ih _ _ _ _ _ _ (addEdge_extends (addVertex_extends hext path[i]! false)
              hext.1.1 hvP .descend) hext.1.1
          · rw [ite_eq_right hdesc]
            exact ih _ vPrev i false true vPrevPrev (ape_setLM hext hvP _) hvP
      · rw [ite_eq_left rfl]
        have hstep_asc : ∀ (s1 : AddPathState), AddPathExtends s0 s1 →
            (let r := if path[i]!.y ≤ s.vertices[vPrev]!.y then
                let (s2, v) := s1.addVertex path[i]! false
                let s3 := s2.addEdge vPrev v .ascend
                if ((i + 1) % path.size == i0) = true then (s3, v)
                else addPathBuildChains f path i0 s3 v ((i + 1) % path.size) true true vPrev
              else addPathBuildChains f path i0 s1 vPrev i true false vPrev
             AddPathExtends s0 r.1 ∧ s0.vertices.size ≤ r.2) := by
          intro s1 hs1; dsimp only
          by_cases hasc : path[i]!.y ≤ s.vertices[vPrev]!.y
          · rw [ite_eq_left hasc]
            have hs3 := addEdge_extends (addVertex_extends hs1 path[i]! false) hvP hs1.1.1 .ascend
            by_cases hdone : ((i + 1) % path.size == i0) = true
            · rw [ite_eq_left hdone]; exact ⟨hs3, hs1.1.1⟩
            · rw [ite_eq_right hdone]; exact ih _ _ _ _ _ _ hs3 hs1.1.1
          · rw [ite_eq_right hasc]; exact ih _ vPrev i true false vPrev hs1 hvP
        cases pushed
        · rw [Bool.not_false, ite_eq_left rfl]
          exact hstep_asc _ (updateLowermost_extends (ape_pushLM hext vPrev) vPrev)
        · rw [Bool.not_true, ite_eq_right Bool.false_ne_true]
          exact hstep_asc s hext

private theorem addPathState_rollback_exact (s0 s : AddPathState) (hext : AddPathExtends s0 s) :
    s.rollback s0.vertices.size s0.edges.size s0.locMinStack.length s0.lowermostVertex = s0 := by
  have hE := hext.2.2; unfold AddPathState.rollback; cases s0; dsimp only at hE ⊢
  rw [hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2]

private theorem apbc_body_congr {st : AddPathState} {vP vPP : Nat} {pu asc : Bool}
    {cur1 cur2 nxt1 nxt2 : Point64} {eq1 eq2 neq1 neq2 : Bool}
    {rec1 rec2 : AddPathState → Nat → Bool → Bool → Nat → AddPathState × Nat}
    {same1 same2 : AddPathState → Nat → Bool → Bool → Nat → AddPathState × Nat}
    (hcur : cur1 = cur2) (hnxt : nxt1 = nxt2) (heq : eq1 = eq2) (hneq : neq1 = neq2)
    (hrec : ∀ s v a b c, rec1 s v a b c = rec2 s v a b c)
    (hsame : ∀ s v a b c, same1 s v a b c = same2 s v a b c) :
    (if (crossProductSign64 st.vertices[vP]! cur1 nxt1 == 0) = true then
      if eq1 = true then (st, vP) else rec1 st vP pu asc vPP
    else if asc = true then
      let p1 := if (!pu) = true then
        (({ st with locMinStack := vP :: st.locMinStack }).updateLowermost vP, true) else (st, true)
      if cur1.y ≤ st.vertices[vP]!.y then
        let (s2, v) := p1.1.addVertex cur1 false; let s3 := s2.addEdge vP v .ascend
        if neq1 = true then (s3, v) else rec1 s3 v p1.2 true vP
      else same1 p1.1 vP p1.2 false vP
    else if eq1 = true then (st, vP)
    else if cur1.y ≥ st.vertices[vP]!.y then
      let (s2, v) := st.addVertex cur1 false; rec1 (s2.addEdge v vP .descend) v pu false vP
    else same1 { st with innerLM := st.innerLM.set! vP (decide (crossProductSign64
      st.vertices[vPP]! st.vertices[vP]! cur1 < 0)) } vP false true vPP) =
    (if (crossProductSign64 st.vertices[vP]! cur2 nxt2 == 0) = true then
      if eq2 = true then (st, vP) else rec2 st vP pu asc vPP
    else if asc = true then
      let p1 := if (!pu) = true then
        (({ st with locMinStack := vP :: st.locMinStack }).updateLowermost vP, true) else (st, true)
      if cur2.y ≤ st.vertices[vP]!.y then
        let (s2, v) := p1.1.addVertex cur2 false; let s3 := s2.addEdge vP v .ascend
        if neq2 = true then (s3, v) else rec2 s3 v p1.2 true vP
      else same2 p1.1 vP p1.2 false vP
    else if eq2 = true then (st, vP)
    else if cur2.y ≥ st.vertices[vP]!.y then
      let (s2, v) := st.addVertex cur2 false; rec2 (s2.addEdge v vP .descend) v pu false vP
    else same2 { st with innerLM := st.innerLM.set! vP (decide (crossProductSign64
      st.vertices[vPP]! st.vertices[vP]! cur2 < 0)) } vP false true vPP) := by
  subst hcur hnxt heq hneq
  have h1 : rec1 = rec2 := funext fun s => funext fun v => funext fun a => funext fun b =>
    funext fun c => hrec s v a b c
  have h2 : same1 = same2 := funext fun s => funext fun v => funext fun a => funext fun b =>
    funext fun c => hsame s v a b c
  rw [h1, h2]

private theorem addPathBuildChains_tri_rot (a b c p0 p1 p2 : Point64) (k0 : Nat)
    (hcase : (k0 = 0 ∧ p0 = a ∧ p1 = b ∧ p2 = c) ∨ (k0 = 1 ∧ p0 = b ∧ p1 = c ∧ p2 = a) ∨
      (k0 = 2 ∧ p0 = c ∧ p1 = a ∧ p2 = b)) :
    ∀ (f : Nat) (st : AddPathState) (vP j : Nat) (pu asc : Bool) (vPP : Nat),
      addPathBuildChains f #[a, b, c] k0 st vP ((j + k0) % 3) pu asc vPP =
      addPathBuildChains f #[p0, p1, p2] 0 st vP (j % 3) pu asc vPP := by
  have hget : ∀ m, (#[a, b, c] : Path64)[(m + k0) % 3]! = (#[p0, p1, p2] : Path64)[m % 3]! :=
    fun m => by
      rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases n_mod3_cases m with h | h | h <;> rw [Nat.add_mod, h] <;> rfl
  have heq0 : ∀ m, ((m + k0) % 3 == k0) = (m % 3 == 0) := fun m => by
    rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    rcases n_mod3_cases m with h | h | h <;> rw [Nat.add_mod, h] <;> rfl
  intro f; induction f with
  | zero => intros; rfl
  | succ f' ih =>
    intro st vP j pu asc vPP
    unfold addPathBuildChains; dsimp only
    have hshift : ((j + k0) % 3 + 1) % 3 = (j + 1 + k0) % 3 := by
      rw [n_mod_succ_eq, Nat.add_assoc, Nat.add_comm k0 1, ← Nat.add_assoc]
    have hsucc : (j % 3 + 1) % 3 = (j + 1) % 3 := n_mod_succ_eq j 3
    have hszA : (#[a, b, c] : Path64).size = 3 := rfl
    have hszP : (#[p0, p1, p2] : Path64).size = 3 := rfl
    have hnxt : (#[a, b, c] : Path64)[((j + k0) % 3 + 1) % (#[a, b, c] : Path64).size]! =
        (#[p0, p1, p2] : Path64)[(j % 3 + 1) % (#[p0, p1, p2] : Path64).size]! := by
      rw [hszA, hszP, hshift, hsucc]; exact hget (j + 1)
    have hneq : ((((j + k0) % 3 + 1) % (#[a, b, c] : Path64).size) == k0) =
        (((j % 3 + 1) % (#[p0, p1, p2] : Path64).size) == 0) := by
      rw [hszA, hszP, hshift, hsucc]; exact heq0 (j + 1)
    have hrec : ∀ s v pu' asc' vpp',
        addPathBuildChains f' #[a, b, c] k0 s v (((j + k0) % 3 + 1) % (#[a, b, c] : Path64).size)
          pu' asc' vpp' =
        addPathBuildChains f' #[p0, p1, p2] 0 s v ((j % 3 + 1) % (#[p0, p1, p2] : Path64).size)
          pu' asc' vpp' := fun s v pu' asc' vpp' => by
      rw [hszA, hszP, hshift, hsucc]; exact ih s v (j + 1) pu' asc' vpp'
    exact apbc_body_congr (hget j) hnxt (heq0 j) hneq hrec
      (fun s v pu' asc' vpp' => ih s v j pu' asc' vpp')

private theorem findLocMinClimb_le (f : Nat) (p : Path64) (i0 idx : Nat)
    (hle : p[(idx + 1) % p.size]!.y ≤ p[idx]!.y) (hne : (idx + 1) % p.size ≠ i0) :
    findLocMinClimb (f + 1) p i0 idx = findLocMinClimb f p i0 ((idx + 1) % p.size) := by
  conv => lhs; unfold findLocMinClimb
  dsimp only; rw [ite_eq_left hle, beq_false_of_ne hne, ite_eq_right Bool.false_ne_true]
private theorem findLocMinClimb_gt (f : Nat) (p : Path64) (i0 idx : Nat)
    (hgt : ¬ p[(idx + 1) % p.size]!.y ≤ p[idx]!.y) :
    findLocMinClimb (f + 1) p i0 idx = some idx := by
  conv => lhs; unfold findLocMinClimb; dsimp only; rw [ite_eq_right hgt]
private theorem findLocMinDesc_ge (f : Nat) (p : Path64) (idx : Nat)
    (hge : p[(idx + 1) % p.size]!.y ≥ p[idx]!.y) :
    findLocMinDesc (f + 1) p idx = findLocMinDesc f p ((idx + 1) % p.size) := by
  conv => lhs; unfold findLocMinDesc; dsimp only; rw [ite_eq_left hge]
private theorem findLocMinDesc_lt (f : Nat) (p : Path64) (idx : Nat)
    (hlt : ¬ p[(idx + 1) % p.size]!.y ≥ p[idx]!.y) : findLocMinDesc (f + 1) p idx = idx := by
  conv => lhs; unfold findLocMinDesc; dsimp only; rw [ite_eq_right hlt]

private theorem thin_tri_findLocMin (a b c : Point64) (hnotFlat : ¬(a.y = b.y ∧ b.y = c.y)) :
    let tri : Path64 := #[a, b, c]
    ∃ i0, i0 < 3 ∧ findLocMinIdx tri 0 = some i0 ∧ tri[(i0 + 1) % 3]!.y < tri[i0]!.y := by
  let tri : Path64 := #[a, b, c]
  have hcl_ok : ∀ i1 : Nat, findLocMinClimb 3 tri 0 0 = some i1 →
      findLocMinIdx tri 0 = some (findLocMinDesc 3 tri i1) := fun i1 h => by
    unfold findLocMinIdx; dsimp only
    rw [show tri.size = 3 from rfl, ite_eq_right (d_false rfl), show 0 % 3 = 0 from rfl, h]
  have h01 : tri[(0 + 1) % tri.size]! = b := by rw [show tri.size = 3 from rfl]; rfl
  have h12 : tri[(1 + 1) % tri.size]! = c := by rw [show tri.size = 3 from rfl]; rfl
  have h20 : tri[(2 + 1) % tri.size]! = a := by rw [show tri.size = 3 from rfl]; rfl
  have hd0_ge : ∀ f, b.y ≥ a.y → findLocMinDesc (f + 1) tri 0 = findLocMinDesc f tri 1 :=
    fun f h => findLocMinDesc_ge f tri 0 (h01.symm ▸ h)
  have hd1_ge : ∀ f, c.y ≥ b.y → findLocMinDesc (f + 1) tri 1 = findLocMinDesc f tri 2 :=
    fun f h => findLocMinDesc_ge f tri 1 (h12.symm ▸ h)
  have hd2_ge : ∀ f, a.y ≥ c.y → findLocMinDesc (f + 1) tri 2 = findLocMinDesc f tri 0 :=
    fun f h => (show (2 + 1) % tri.size = 0 by rw [show tri.size = 3 from rfl]) ▸
      findLocMinDesc_ge f tri 2 (h20.symm ▸ h)
  have hd0_lt : ∀ f, ¬ b.y ≥ a.y → findLocMinDesc (f + 1) tri 0 = 0 :=
    fun f h => findLocMinDesc_lt f tri 0 (h01.symm ▸ h)
  have hd1_lt : ∀ f, ¬ c.y ≥ b.y → findLocMinDesc (f + 1) tri 1 = 1 :=
    fun f h => findLocMinDesc_lt f tri 1 (h12.symm ▸ h)
  have hd2_lt : ∀ f, ¬ a.y ≥ c.y → findLocMinDesc (f + 1) tri 2 = 2 :=
    fun f h => findLocMinDesc_lt f tri 2 (h20.symm ▸ h)
  by_cases hab : b.y ≤ a.y
  · have hc0 := findLocMinClimb_le 2 tri 0 0 (h01.symm ▸ hab) (d_false rfl)
    by_cases hbc : c.y ≤ b.y
    · have hca : ¬ a.y ≤ c.y := fun h => hnotFlat
        ⟨Int.le_antisymm (Int.le_trans h hbc) hab, Int.le_antisymm (Int.le_trans hab h) hbc⟩
      have hcl : findLocMinClimb 3 tri 0 0 = some 2 :=
        hc0.trans ((findLocMinClimb_le 1 tri 0 1 (h12.symm ▸ hbc) (d_false rfl)).trans
          (findLocMinClimb_gt 0 tri 0 2 (h20.symm ▸ hca)))
      have hge := Int.le_of_lt (Int.not_le.mp hca)
      by_cases hba : b.y ≥ a.y
      · have hcb : ¬ c.y ≥ b.y := fun h => hnotFlat ⟨Int.le_antisymm hba hab, Int.le_antisymm h hbc⟩
        exact ⟨1, d_true rfl, by rw [hcl_ok 2 hcl, hd2_ge 2 hge, hd0_ge 1 hba, hd1_lt 0 hcb],
          Int.not_le.mp hcb⟩
      · exact ⟨0, d_true rfl, by rw [hcl_ok 2 hcl, hd2_ge 2 hge, hd0_lt 1 hba], Int.not_le.mp hba⟩
    · have hcl : findLocMinClimb 3 tri 0 0 = some 1 :=
        hc0.trans (findLocMinClimb_gt 1 tri 0 1 (h12.symm ▸ hbc))
      have hge := Int.le_of_lt (Int.not_le.mp hbc)
      by_cases hac : a.y ≥ c.y
      · have hba : ¬ b.y ≥ a.y := fun h =>
          Int.not_le.mpr (Int.lt_of_lt_of_le (Int.not_le.mp hbc) hac) h
        exact ⟨0, d_true rfl, by rw [hcl_ok 1 hcl, hd1_ge 2 hge, hd2_ge 1 hac, hd0_lt 0 hba],
          Int.not_le.mp hba⟩
      · exact ⟨2, d_true rfl, by rw [hcl_ok 1 hcl, hd1_ge 2 hge, hd2_lt 1 hac], Int.not_le.mp hac⟩
  · have hcl : findLocMinClimb 3 tri 0 0 = some 0 := findLocMinClimb_gt 2 tri 0 0 (h01.symm ▸ hab)
    have hge := Int.le_of_lt (Int.not_le.mp hab)
    by_cases hcb : c.y ≥ b.y
    · have hac : ¬ a.y ≥ c.y := fun h =>
        Int.not_le.mpr (Int.lt_of_lt_of_le (Int.not_le.mp hab) hcb) h
      exact ⟨2, d_true rfl, by rw [hcl_ok 0 hcl, hd0_ge 2 hge, hd1_ge 1 hcb, hd2_lt 0 hac],
        Int.not_le.mp hac⟩
    · exact ⟨1, d_true rfl, by rw [hcl_ok 0 hcl, hd0_ge 2 hge, hd1_lt 1 hcb], Int.not_le.mp hcb⟩

private theorem thin_tri_strip (a b c : Point64)
    (hneAB : a.eq2D b = false) (hneBA : b.eq2D a = false)
    (hneBC : b.eq2D c = false) (hneCB : c.eq2D b = false)
    (hneCA : c.eq2D a = false) (hneAC : a.eq2D c = false)
    (hcs0 : (crossProductSign64 c a b == 0) = false)
    (hcs1 : (crossProductSign64 a b c == 0) = false)
    (hcs2 : (crossProductSign64 b c a == 0) = false) :
    stripSpikesClean #[a, b, c] = #[a, b, c] := by
  let tri : Path64 := #[a, b, c]
  have hcd : stripConsecDups64 tri = tri := by
    unfold stripConsecDups64; rw [← Array.foldl_toList]
    let f : Path64 → Point64 → Path64 := fun acc pt =>
      if acc.isEmpty || !(acc[acc.size - 1]!.eq2D pt) then acc.push pt else acc
    have h2 : f #[a] b = #[a, b] := by
      change (if false || !a.eq2D b then #[a, b] else #[a]) = #[a, b]; rw [hneAB]; rfl
    have h3 : f #[a, b] c = #[a, b, c] := by
      change (if false || !b.eq2D c then #[a, b, c] else #[a, b]) = #[a, b, c]; rw [hneBC]; rfl
    change [a, b, c].foldl f #[] = #[a, b, c]
    rw [List.foldl_cons, show f #[] a = #[a] from rfl, List.foldl_cons, h2,
      List.foldl_cons, h3, List.foldl_nil]
  have hwd : stripWrapDupsAux 3 tri = tri := by
    unfold stripWrapDupsAux; dsimp only [tri]
    rw [show (#[a, b, c] : Path64).size = 3 from rfl,
      show (#[a, b, c] : Path64)[3 - 1]! = c from rfl,
      show (#[a, b, c] : Path64)[0]! = a from rfl, hneCA, Bool.and_false,
      ite_eq_right Bool.false_ne_true]
  have hpass_keep : ∀ (f k : Nat), k < 3 →
      tri[k]!.eq2D tri[(k + 2) % 3]! = false → tri[k]!.eq2D tri[(k + 1) % 3]! = false →
      (crossProductSign64 tri[(k + 2) % 3]! tri[k]! tri[(k + 1) % 3]! == 0) = false →
      stripSpikesPass (f + 1) tri k false = stripSpikesPass f tri (k + 1) false :=
    fun f k hk h1 h2 h3 => by
      conv => lhs; unfold stripSpikesPass
      dsimp only
      rw [show tri.size = 3 from rfl,
        show (decide (3 < 3) || decide (k ≥ 3)) = false by
          rw [decide_eq_false (Nat.not_lt.mpr (Nat.le_refl 3)),
            decide_eq_false (Nat.not_le.mpr hk)]; rfl,
        ite_eq_right Bool.false_ne_true, show k + 3 - 1 = k + 2 from rfl,
        h1, h2, h3, Bool.false_or, Bool.false_or, ite_eq_right Bool.false_ne_true]
  have hpass : stripSpikesPass 4 tri 0 false = (tri, false) := by
    rw [hpass_keep 3 0 (d_true rfl) hneAC hneAB hcs0,
      hpass_keep 2 1 (d_true rfl) hneBA hneBC hcs1,
      hpass_keep 1 2 (d_true rfl) hneCB hneCA hcs2]; unfold stripSpikesPass; rfl
  unfold stripSpikesClean stripConsecAndWrapDups; dsimp only
  rw [hcd, show tri.size = 3 from rfl, hwd]; unfold stripSpikesLoop; dsimp only
  rw [show tri.size = 3 from rfl, ite_eq_right (d_false rfl), hpass,
    Bool.false_and, ite_eq_right Bool.false_ne_true]

private theorem apbc_step_asc_le_cont (f : Nat) (p : Path64) (i0 : Nat) (s : AddPathState)
    (vP i vPP : Nat)
    (hcol : (crossProductSign64 s.vertices[vP]! p[i]! p[(i + 1) % p.size]! == 0) = false)
    (hle : p[i]!.y ≤ s.vertices[vP]!.y) (hne : ((i + 1) % p.size == i0) = false) :
    let s1 := ({ s with locMinStack := vP :: s.locMinStack }).updateLowermost vP
    let (s2, v) := s1.addVertex p[i]! false
    addPathBuildChains (f + 1) p i0 s vP i false true vPP =
      addPathBuildChains f p i0 (s2.addEdge vP v .ascend) v ((i + 1) % p.size) true true vP := by
  dsimp only; conv => lhs; unfold addPathBuildChains
  dsimp only; rw [hcol, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, Bool.not_false,
    ite_eq_left rfl, ite_eq_left hle, hne, ite_eq_right Bool.false_ne_true]
private theorem apbc_step_asc_le_done (f : Nat) (p : Path64) (i0 : Nat) (s : AddPathState)
    (vP i vPP : Nat)
    (hcol : (crossProductSign64 s.vertices[vP]! p[i]! p[(i + 1) % p.size]! == 0) = false)
    (hle : p[i]!.y ≤ s.vertices[vP]!.y) (heq : ((i + 1) % p.size == i0) = true) :
    let (s2, v) := s.addVertex p[i]! false
    addPathBuildChains (f + 1) p i0 s vP i true true vPP = (s2.addEdge vP v .ascend, v) := by
  dsimp only; conv => lhs; unfold addPathBuildChains
  dsimp only; rw [hcol, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, Bool.not_true,
    ite_eq_right Bool.false_ne_true, ite_eq_left hle, heq, ite_eq_left rfl]
private theorem apbc_step_asc_gt (f : Nat) (p : Path64) (i0 : Nat) (s : AddPathState)
    (vP i vPP : Nat)
    (hcol : (crossProductSign64 s.vertices[vP]! p[i]! p[(i + 1) % p.size]! == 0) = false)
    (hgt : ¬ p[i]!.y ≤ s.vertices[vP]!.y) :
    addPathBuildChains (f + 1) p i0 s vP i true true vPP =
      addPathBuildChains f p i0 s vP i true false vP := by
  conv => lhs; unfold addPathBuildChains
  dsimp only; rw [hcol, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, Bool.not_true,
    ite_eq_right Bool.false_ne_true, ite_eq_right hgt]
private theorem apbc_step_desc_ge (f : Nat) (p : Path64) (i0 : Nat) (s : AddPathState)
    (vP i vPP : Nat)
    (hcol : (crossProductSign64 s.vertices[vP]! p[i]! p[(i + 1) % p.size]! == 0) = false)
    (hne : (i == i0) = false) (hge : p[i]!.y ≥ s.vertices[vP]!.y) :
    let (s2, v) := s.addVertex p[i]! false
    addPathBuildChains (f + 1) p i0 s vP i true false vPP =
      addPathBuildChains f p i0 (s2.addEdge v vP .descend) v ((i + 1) % p.size) true false vP := by
  dsimp only; conv => lhs; unfold addPathBuildChains
  dsimp only; rw [hcol, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, hne,
    ite_eq_right Bool.false_ne_true, ite_eq_left hge]
private theorem apbc_step_desc_done (f : Nat) (p : Path64) (i0 : Nat) (s : AddPathState)
    (vP vPP : Nat)
    (hcol : (crossProductSign64 s.vertices[vP]! p[i0]! p[(i0 + 1) % p.size]! == 0) = false) :
    addPathBuildChains (f + 1) p i0 s vP i0 true false vPP = (s, vP) := by
  conv => lhs; unfold addPathBuildChains
  dsimp only; rw [hcol, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
    beq_self_eq_true, ite_eq_left rfl]

private theorem updateLowermost_ve (st : AddPathState) (v : Nat) :
    (st.updateLowermost v).vertices = st.vertices ∧ (st.updateLowermost v).edges = st.edges := by
  unfold AddPathState.updateLowermost; dsimp only
  cases st.lowermostVertex with
  | none => exact ⟨rfl, rfl⟩
  | some lo =>
    dsimp only
    by_cases hc : (decide (st.vertices[v]!.y > st.vertices[lo]!.y) ||
      (st.vertices[v]!.y == st.vertices[lo]!.y &&
       decide (st.vertices[v]!.x < st.vertices[lo]!.x))) = true
    · rw [ite_eq_left hc]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hc]; exact ⟨rfl, rfl⟩

private theorem thin_tri_build (s : AddPathState) (p0 p1 p2 : Point64)
    (h012 : (crossProductSign64 p0 p1 p2 == 0) = false)
    (h120 : (crossProductSign64 p1 p2 p0 == 0) = false)
    (h201 : (crossProductSign64 p2 p0 p1 == 0) = false) (hlt1 : p1.y < p0.y) :
    let s0 := (s.addVertex p0 (decide (crossProductSign64 p2 p0 p1 < 0))).1
    let v0 := s.vertices.size
    let res := addPathBuildChains 8 #[p0, p1, p2] 0 s0 v0 1 false true v0
    let s2 := res.1.addEdge v0 res.2 .descend
    s2.vertices.size = s.vertices.size + 3 ∧ s2.edges.size = s.edges.size + 3 ∧
    s2.vertices[v0]! = p0 ∧ s2.vertices[v0 + 1]! = p1 ∧ s2.vertices[v0 + 2]! = p2 := by
  intro s0 v0; let p : Path64 := #[p0, p1, p2]
  have hszP : p.size = 3 := rfl
  have hp0 : p[0]! = p0 := rfl; have hp1 : p[1]! = p1 := rfl; have hp2 : p[2]! = p2 := rfl
  have hv0_eq : s0.vertices[v0]! = p0 := getElem!_push_last s.vertices p0 v0 rfl
  have hs0_sz : s0.vertices.size = v0 + 1 := Array.size_push _
  let s1 := ({ s0 with locMinStack := v0 :: s0.locMinStack }).updateLowermost v0
  have hup := updateLowermost_ve { s0 with locMinStack := v0 :: s0.locMinStack } v0
  let s2a := ((s1.addVertex p1 false).1).addEdge v0 (v0 + 1) .ascend
  have hs1_v : s1.vertices = s0.vertices := hup.1
  have hs2a_verts : s2a.vertices = s0.vertices.push p1 := by
    unfold s2a AddPathState.addVertex AddPathState.addEdge; dsimp only; rw [hs1_v]
  have hs2a_sz : s2a.vertices.size = v0 + 2 := by rw [hs2a_verts, Array.size_push, hs0_sz]
  have hs2a_v0 : s2a.vertices[v0]! = p0 := by
    rw [hs2a_verts, getElem!_push_lt _ _ _ (hs0_sz ▸ Nat.lt_succ_self _)]; exact hv0_eq
  have hs2a_v1 : s2a.vertices[v0 + 1]! = p1 := by
    rw [hs2a_verts, getElem!_push_last _ _ _ hs0_sz.symm]
  have hs2a_e : s2a.edges.size = s.edges.size + 1 := by
    unfold s2a AddPathState.addVertex AddPathState.addEdge; dsimp only
    rw [Array.size_push, hup.2]; rfl
  have hcol1 : (crossProductSign64 s0.vertices[v0]! p[1]! p[(1 + 1) % p.size]! == 0) = false := by
    rw [hszP, hv0_eq, hp1, show (1 + 1) % 3 = 2 from rfl, hp2]; exact h012
  have hstep1 : addPathBuildChains 8 p 0 s0 v0 1 false true v0 =
      addPathBuildChains 7 p 0 s2a (v0 + 1) 2 true true v0 := by
    have h := apbc_step_asc_le_cont 7 p 0 s0 v0 1 v0 hcol1
      (by rw [hv0_eq, hp1]; exact Int.le_of_lt hlt1) (by rw [hszP]; rfl)
    dsimp only at h; rw [hszP, show (1 + 1) % 3 = 2 from rfl] at h
    have hs1_sz : s1.vertices.size = v0 + 1 := hs1_v ▸ hs0_sz
    have hv1 : (s1.addVertex p1 false).2 = v0 + 1 := hs1_sz
    change _ = addPathBuildChains 7 p 0 ((s1.addVertex p1 false).1.addEdge v0 (v0 + 1) .ascend)
      (v0 + 1) 2 true true v0
    rw [← hv1]; exact h
  have hcol2 : (crossProductSign64 s2a.vertices[v0 + 1]! p[2]! p[(2 + 1) % p.size]! == 0) =
      false := by rw [hszP, hs2a_v1, hp2, show (2 + 1) % 3 = 0 from rfl, hp0]; exact h120
  have hres_eq : ∃ s3 vL, addPathBuildChains 8 p 0 s0 v0 1 false true v0 = (s3, vL) ∧
      s3.vertices = s2a.vertices.push p2 ∧ s3.edges.size = s.edges.size + 2 := by
    by_cases hp21 : p2.y ≤ p1.y
    · have h2 := apbc_step_asc_le_done 6 p 0 s2a (v0 + 1) 2 v0 hcol2
        (by rw [hs2a_v1, hp2]; exact hp21) (by rw [hszP]; rfl)
      dsimp only at h2; rw [hp2] at h2
      exact ⟨_, _, hstep1.trans h2, rfl, by
        unfold AddPathState.addEdge AddPathState.addVertex; dsimp only
        rw [Array.size_push, hs2a_e]⟩
    · have h2 := apbc_step_asc_gt 6 p 0 s2a (v0 + 1) 2 v0 hcol2 (by rw [hs2a_v1, hp2]; exact hp21)
      have h3 := apbc_step_desc_ge 5 p 0 s2a (v0 + 1) 2 (v0 + 1) hcol2 rfl
        (by rw [hs2a_v1, hp2]; exact Int.le_of_lt (Int.not_le.mp hp21))
      dsimp only at h3; rw [hszP, show (2 + 1) % 3 = 0 from rfl, hp2] at h3
      let s3a := ((s2a.addVertex p2 false).1).addEdge s2a.vertices.size (v0 + 1) .descend
      have hs3a_v2 : s3a.vertices[s2a.vertices.size]! = p2 :=
        getElem!_push_last s2a.vertices p2 _ rfl
      have hcol3 : (crossProductSign64 s3a.vertices[s2a.vertices.size]! p[0]!
          p[(0 + 1) % p.size]! == 0) = false := by
        rw [hszP, hs3a_v2, hp0, show (0 + 1) % 3 = 1 from rfl, hp1]; exact h201
      have h4 := apbc_step_desc_done 4 p 0 s3a s2a.vertices.size (v0 + 1) hcol3
      exact ⟨s3a, s2a.vertices.size, hstep1.trans (h2.trans (h3.trans h4)), rfl, by
        unfold s3a AddPathState.addVertex AddPathState.addEdge; dsimp only
        rw [Array.size_push, hs2a_e]⟩
  rcases hres_eq with ⟨s3, vL, hres, hs3v, hs3e⟩
  change let res := addPathBuildChains 8 p 0 s0 v0 1 false true v0
    let s2 := res.1.addEdge v0 res.2 .descend
    s2.vertices.size = v0 + 3 ∧ s2.edges.size = s.edges.size + 3 ∧
    s2.vertices[v0]! = p0 ∧ s2.vertices[v0 + 1]! = p1 ∧ s2.vertices[v0 + 2]! = p2
  rw [hres]; dsimp only; unfold AddPathState.addEdge; dsimp only
  have hlt2_0 : v0 < s2a.vertices.size :=
    hs2a_sz ▸ Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  exact ⟨by rw [hs3v, Array.size_push, hs2a_sz], by rw [Array.size_push, hs3e],
    by rw [hs3v, getElem!_push_lt _ _ _ hlt2_0]; exact hs2a_v0,
    by rw [hs3v, getElem!_push_lt _ _ _ (hs2a_sz ▸ Nat.lt_succ_self _)]; exact hs2a_v1,
    by rw [hs3v, getElem!_push_last _ _ _ hs2a_sz.symm]⟩

private theorem addPathClean_tri_ok (s : AddPathState) (path : Path64) (i0 : Nat)
    (p0 p1 p2 : Point64) (hstrip : stripSpikesClean path = path) (hsz : path.size = 3)
    (hfind : findLocMinIdx path 0 = some i0)
    (hcsPrev : (crossProductSign64 path[(i0 + 2) % 3]! path[i0]! path[(i0 + 1) % 3]! == 0) = false)
    (hbuild :
      let s0 := (s.addVertex path[i0]!
        (decide (crossProductSign64 path[(i0 + 2) % 3]! path[i0]! path[(i0 + 1) % 3]! < 0))).1
      let v0 := s.vertices.size
      let res := addPathBuildChains 8 path i0 s0 v0 ((i0 + 1) % 3) false true v0
      let s2 := res.1.addEdge v0 res.2 .descend
      s2.vertices.size = s.vertices.size + 3 ∧ s2.edges.size = s.edges.size + 3 ∧
      s2.vertices[v0]! = p0 ∧ s2.vertices[v0 + 1]! = p1 ∧ s2.vertices[v0 + 2]! = p2)
    (hcs : (crossProductSign64 p0 p1 p2 == 0) = false) :
    (addPathClean s path).vertices.size = s.vertices.size + 3 ∧
    (addPathClean s path).edges.size = s.edges.size + 3 := by
  unfold addPathClean; dsimp only
  rw [hstrip, hsz, ite_eq_right (d_false rfl), hfind]
  dsimp only; rw [show i0 + 3 - 1 = i0 + 2 from rfl, hcsPrev, ite_eq_right Bool.false_ne_true]
  dsimp only at hbuild ⊢
  suffices ∀ s2 : AddPathState,
      s2.vertices.size = s.vertices.size + 3 → s2.edges.size = s.edges.size + 3 →
      s2.vertices[s.vertices.size]! = p0 → s2.vertices[s.vertices.size + 1]! = p1 →
      s2.vertices[s.vertices.size + 2]! = p2 →
      let added := s2.vertices.size - s.vertices.size
      let sf := if (decide (added < 3) || (added == 3 &&
          crossProductSign64 s2.vertices[s.vertices.size]! s2.vertices[s.vertices.size + 1]!
            s2.vertices[s.vertices.size + 2]! == 0)) = true then
          s2.rollback s.vertices.size s.edges.size s.locMinStack.length s.lowermostVertex
        else
          { s2 with sectors :=
            ((List.range added).foldl (fun (acc : Array (List SolidSector)) k =>
              acc.modify (s.vertices.size + k) (fun prev =>
                { prevPt := s2.vertices[s.vertices.size + ((k + added - 1) % added)]!,
                  nextPt := s2.vertices[s.vertices.size + ((k + 1) % added)]! } :: prev))
              s2.sectors) }
      sf.vertices.size = s.vertices.size + 3 ∧ sf.edges.size = s.edges.size + 3 from
    this _ hbuild.1 hbuild.2.1 hbuild.2.2.1 hbuild.2.2.2.1 hbuild.2.2.2.2
  intro s2 hv he h0 h1 h2
  have hbad : (decide (s2.vertices.size - s.vertices.size < 3) ||
      (s2.vertices.size - s.vertices.size == 3 &&
        crossProductSign64 s2.vertices[s.vertices.size]! s2.vertices[s.vertices.size + 1]!
          s2.vertices[s.vertices.size + 2]! == 0)) = false := by
    rw [hv, h0, h1, h2, hcs, Nat.add_sub_cancel_left]; rfl
  dsimp only; rw [hbad, ite_eq_right Bool.false_ne_true]; exact ⟨hv, he⟩

private theorem addPathClean_thin_tri_preserved (s : AddPathState) (a b c : Point64)
    (hcr : cross2 a b c ≠ 0) :
    let tri : Path64 := #[a, b, c]
    (addPathClean s tri).vertices.size = s.vertices.size + 3 ∧
    (addPathClean s tri).edges.size = s.edges.size + 3 := by
  let tri : Path64 := #[a, b, c]
  have hneOf : ∀ x y z, cross2 x y z ≠ 0 → x.eq2D y = false ∧ y.eq2D x = false := fun x y z h => by
    have hxy : x.x ≠ y.x ∨ x.y ≠ y.y :=
      if hx : x.x = y.x then Or.inr fun hy => h (by
        unfold cross2; rw [hx, hy, Int.sub_self, Int.sub_self, Int.zero_mul, Int.zero_mul,
          Int.sub_self])
      else Or.inl hx
    exact ⟨(eq2D_false_iff x y).mpr hxy,
      (eq2D_false_iff y x).mpr (hxy.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm))⟩
  have hcr2 : cross2 b c a ≠ 0 := fun h => hcr ((cross2_cyc a b c).trans h)
  have hcr3 : cross2 c a b ≠ 0 := fun h => hcr2 ((cross2_cyc b c a).trans h)
  have hAB := hneOf a b c hcr; have hBC := hneOf b c a hcr2; have hCA := hneOf c a b hcr3
  have hcs0 : (crossProductSign64 c a b == 0) = false := by
    rw [crossProductSign64_exact]; exact beq_false_of_ne (mt triSign_zero_iff'.mp hcr3)
  have hcs1 : (crossProductSign64 a b c == 0) = false := by
    rw [crossProductSign64_exact]; exact beq_false_of_ne (mt triSign_zero_iff'.mp hcr)
  have hcs2 : (crossProductSign64 b c a == 0) = false := by
    rw [crossProductSign64_exact]; exact beq_false_of_ne (mt triSign_zero_iff'.mp hcr2)
  have hstrip := thin_tri_strip a b c hAB.1 hAB.2 hBC.1 hBC.2 hCA.1 hCA.2 hcs0 hcs1 hcs2
  have hnotFlat : ¬(a.y = b.y ∧ b.y = c.y) := fun h => hcr (by
    unfold cross2; rw [h.1, h.2, Int.sub_self, Int.mul_zero, Int.zero_mul, Int.sub_self])
  rcases thin_tri_findLocMin a b c hnotFlat with ⟨i0, hi0, hfind, hltY⟩
  rcases tmesh_n_lt3_cases hi0 with rfl | rfl | rfl
  · exact addPathClean_tri_ok s tri 0 a b c hstrip rfl hfind hcs0
      (thin_tri_build s a b c hcs1 hcs2 hcs0 hltY) hcs1
  · have hre := addPathBuildChains_tri_rot a b c b c a 1 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) 8
      (s.addVertex b (decide (crossProductSign64 a b c < 0))).1 s.vertices.size 1 false true
      s.vertices.size
    exact addPathClean_tri_ok s tri 1 b c a hstrip rfl hfind hcs1
      (by have hb := thin_tri_build s b c a hcs2 hcs0 hcs1 hltY; dsimp only at hb ⊢
          rw [show tri[1]! = b from rfl, show tri[(1 + 2) % 3]! = a from rfl,
            show tri[(1 + 1) % 3]! = c from rfl, hre]; exact hb) hcs2
  · have hre := addPathBuildChains_tri_rot a b c c a b 2 (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) 8
      (s.addVertex c (decide (crossProductSign64 b c a < 0))).1 s.vertices.size 1 false true
      s.vertices.size
    exact addPathClean_tri_ok s tri 2 c a b hstrip rfl hfind hcs2
      (by have hb := thin_tri_build s c a b hcs0 hcs1 hcs2 hltY; dsimp only at hb ⊢
          rw [show tri[2]! = c from rfl, show tri[(2 + 2) % 3]! = b from rfl,
            show tri[(2 + 1) % 3]! = a from rfl, show (2 + 1) % 3 = (1 + 2) % 3 from rfl, hre]
          exact hb) hcs0

public section

/--
  **TRACK A THEOREM 4 (`addPathClean_preserves_area_and_strips_spikes`)**:
  Complete verification of `Delaunay::AddPath`:
  1. `stripSpikesClean` preserves exact signed area `shoelace2` unconditionally and eliminates every
     duplicate/collinear consecutive triple.
  2. `#1075`: `pushLocMinOnce` pushes a local minimum at most once and never on collinear steps.
  3. `#1089`: `addPathBuildChains` + closing `addEdge` extend `s` cleanly so rollback restores `s`
     EXACTLY across all 7 state fields.
  4. Thin-triangle preservation: ANY non-degenerate triangle (`cross2 a b c ≠ 0`, even with
     `distSqrInt ≤ 1`) is preserved with all 3 vertices and all 3 edges!
-/
theorem addPathClean_preserves_area_and_strips_spikes (raw : Path64) :
    (shoelace2 (stripSpikesClean raw) = shoelace2 raw ∧
     (3 ≤ (stripSpikesClean raw).size → ∀ j, j < (stripSpikesClean raw).size →
       let q := stripSpikesClean raw
       q[j]!.eq2D q[(j + q.size - 1) % q.size]! = false ∧
       q[j]!.eq2D q[(j + 1) % q.size]! = false ∧
       cross2 q[(j + q.size - 1) % q.size]! q[j]! q[(j + 1) % q.size]! ≠ 0)) ∧
    (∀ (vPrev : Nat) (steps : List Bool) (stack : List Nat),
      let r := steps.foldl (fun st c => pushLocMinOnce vPrev st.1 c st.2) (false, stack)
      (steps.all id = true → r = (false, stack)) ∧
      (steps.any (· == false) = true → r = (true, vPrev :: stack))) ∧
    (∀ (s : AddPathState) (path : Path64) (i0 : Nat), s.valid →
      let (s0, v0) := s.addVertex path[i0]! false
      let (s1, vLast) :=
        addPathBuildChains (2 * path.size + 2) path i0 s0 v0 ((i0 + 1) % path.size) false true v0
      let s2 := s1.addEdge v0 vLast .descend
      s2.rollback s.vertices.size s.edges.size s.locMinStack.length s.lowermostVertex = s) ∧
    (∀ (s : AddPathState) (a b c : Point64), cross2 a b c ≠ 0 →
      (addPathClean s #[a, b, c]).vertices.size = s.vertices.size + 3 ∧
      (addPathClean s #[a, b, c]).edges.size = s.edges.size + 3) := by
  refine ⟨?_, pushLocMinOnce_count_le_one, ?_, addPathClean_thin_tri_preserved⟩
  · unfold stripSpikesClean stripConsecAndWrapDups
    let d := stripWrapDupsAux (stripConsecDups64 raw).size (stripConsecDups64 raw)
    have hloop := stripSpikesLoop_spec (d.size + 1) d (Nat.lt_succ_self d.size)
    exact ⟨hloop.1.trans ((stripWrapDupsAux_preserves_area _ _).trans
      (stripConsecDups64_preserves_area raw)), hloop.2.2⟩
  · intro s path i0 hval
    have hrefl : AddPathExtends s s :=
      ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, ⟨hval.1, hval.2.1, hval.2.2.1⟩,
       ⟨extract_all _, extract_all _, by rw [← hval.1]; exact extract_all _,
        by rw [← hval.2.1]; exact extract_all _,
        by rw [← hval.2.2.1]; exact extract_all _, by rw [Nat.sub_self, List.drop_zero]⟩⟩
    have he0 := addVertex_extends hrefl path[i0]! false
    have he1 := addPathBuildChains_extends (2 * path.size + 2) path i0 s _ s.vertices.size
      ((i0 + 1) % path.size) false true s.vertices.size he0 (Nat.le_refl _)
    exact addPathState_rollback_exact s _ (addEdge_extends he1.1 (Nat.le_refl _) he1.2 .descend)

theorem thinTallTriangle_preserved_witness :
    let tri : Path64 := #[⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 100000, 0⟩]
    distSqrInt ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ = 1 ∧
    (addPathClean {} tri).vertices.size = 3 ∧
    (addPathClean {} tri).edges.size = 3 := by
  have h := addPathClean_thin_tri_preserved {} ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ ⟨0, 100000, 0⟩ (d_false rfl)
  exact ⟨rfl, h.1, h.2⟩

theorem rollbackPath_preserves_incidence (g : TriGraph) (prevV prevE : Nat)
    (hvalid : g.incidenceValid)
    (hVle : prevV ≤ g.vertCount) (hEle : prevE ≤ g.edges.size)
    (hold : ∀ ei, ei < prevE → (g.edges[ei]!).1 < prevV ∧ (g.edges[ei]!).2 < prevV)
    (hnoNew : ∀ v, v < prevV → ∀ ei ∈ g.vertEdges[v]!, ei < prevE) :
    (rollbackPath g prevV prevE).incidenceValid := by
  unfold TriGraph.incidenceValid at hvalid ⊢; unfold rollbackPath
  have hveSz := hvalid.1; have hEdge := hvalid.2.1
  have hveS : (g.vertEdges.extract 0 prevV).size = prevV := by
    rw [Array.size_extract, Nat.sub_zero, Nat.min_eq_left (hveSz ▸ hVle)]
  have heS : (g.edges.extract 0 prevE).size = prevE := by
    rw [Array.size_extract, Nat.sub_zero, Nat.min_eq_left hEle]
  have hgetE : ∀ ei, ei < prevE → (g.edges.extract 0 prevE)[ei]! = g.edges[ei]! := fun ei hi => by
    rw [getElem!_pos _ ei (heS.symm ▸ hi), Array.getElem_extract]
    simp only [Nat.zero_add]; exact (getElem!_pos g.edges ei (Nat.lt_of_lt_of_le hi hEle)).symm
  have hgetV : ∀ v, v < prevV → (g.vertEdges.extract 0 prevV)[v]! = g.vertEdges[v]! :=
    fun v hv => by
      rw [getElem!_pos _ v (hveS.symm ▸ hv), Array.getElem_extract]
      simp only [Nat.zero_add]
      exact (getElem!_pos g.vertEdges v (Nat.lt_of_lt_of_le hv (hveSz ▸ hVle))).symm
  refine ⟨hveS, fun ei hei => ?_, fun v hv ei hmem => ?_⟩
  · rw [heS] at hei; rw [hgetE ei hei]
    have hO := hold ei hei; have hEd := hEdge ei (Nat.lt_of_lt_of_le hei hEle)
    rcases heq : g.edges[ei]! with ⟨u, v⟩
    rw [heq] at hO hEd; dsimp only
    rw [hgetV u hO.1, hgetV v hO.2]; exact ⟨hO.1, hO.2, hEd.2.2.1, hEd.2.2.2⟩
  · rw [hgetV v hv] at hmem; rw [heS]; exact hnoNew v hv ei hmem

end

end LeanQbe.T.Examples.Clipper2.Proofs
