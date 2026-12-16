/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.EngineTriBBoxMath: Machine-checked `EliminateZeroWidthBridges`
  soundness & termination plus PolyClipping `#24`, `#25`, and `#27` upgraded faithful proofs
  for `LeanQbe.T.Examples.Clipper2.Ref.Engine` (split from `EngineSweepMath`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs
open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Arithmetic & List Micro-Helpers -/

private theorem i_eq_of_sub_zero {a b : Int} (h : a - b = 0) : a = b := by
  rw [← Int.sub_add_cancel a b, h, Int.zero_add]
private theorem i_mul_two (a : Int) : 2 * a = a + a := by
  change (1 + 1 : Int) * a = a + a; rw [Int.add_mul, Int.one_mul]
private theorem i_mul_three (a : Int) : 3 * a = a + a + a := by
  change (1 + 1 + 1 : Int) * a = a + a + a; rw [Int.add_mul, Int.add_mul, Int.one_mul]
private theorem i_two_mul_lt {a b : Int} (h : a < b) : 2 * a < 2 * b := by
  rw [i_mul_two, i_mul_two]; exact Int.add_lt_add h h
private theorem i_pos_of_two_mul {z : Int} (h : 0 < 2 * z) : 0 < z :=
    Classical.byContradiction fun hnz => Int.not_le.mpr h
    (by rw [i_mul_two]; exact Int.add_nonpos (Int.not_lt.mp hnz) (Int.not_lt.mp hnz))
private theorem i_neg_of_two_mul {z : Int} (h : 2 * z < 0) : z < 0 :=
    Classical.byContradiction fun hnz => Int.not_le.mpr h
    (by rw [i_mul_two]; exact Int.add_nonneg (Int.not_lt.mp hnz) (Int.not_lt.mp hnz))
private theorem i_add_pos_np {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b :=
    Int.add_comm a b ▸ i_add_pos_nn hb ha
private theorem i_add_neg_pn {a b : Int} (ha : a ≤ 0) (hb : b < 0) : a + b < 0 := by
  have hp := i_add_pos_nn (Int.neg_nonneg_of_nonpos ha) (Int.neg_pos.mpr hb)
  rw [← Int.neg_add] at hp; exact Int.neg_pos.mp hp
private theorem i_add_neg_np {a b : Int} (ha : a < 0) (hb : b ≤ 0) : a + b < 0 :=
    Int.add_comm a b ▸ i_add_neg_pn hb ha
private theorem eq2D_iff (a b : Point64) : a.eq2D b = true ↔ a.x = b.x ∧ a.y = b.y := by
  unfold Point64.eq2D; simp
private theorem i_neg_of_add_zero {a b : Int} (h : a + b = 0) : a = -b := by
  have h1 := congrArg (· + -b) h
  rwa [Int.add_assoc, Int.add_right_neg, Int.add_zero, Int.zero_add] at h1
private theorem i_two_mul_le {a b : Int} (h : a ≤ b) : 2 * a ≤ 2 * b := by
  rw [i_mul_two, i_mul_two]; exact Int.add_le_add h h
private theorem i_pos_of_mul_eq {u v w z : Int} (hu : 0 < u) (hv : 0 < v) (heq : u * w =
    v * z) (hw : 0 < w) : 0 < z :=
    Classical.byContradiction fun hnz => Int.not_le.mpr (heq ▸ Int.mul_pos hu hw)
    (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hv) (Int.not_lt.mp hnz))
private theorem i_sign_lt_iff_of_mul_eq {u v w z : Int} (hu : 0 < u) (hv : 0 < v) (heq : u * w =
    v * z) : w < 0 ↔ z < 0 := by
  have hneg : u * (-w) = v * (-z) := by rw [Int.mul_neg, Int.mul_neg, heq]
  exact ⟨fun hw => Int.neg_pos.mp (i_pos_of_mul_eq hu hv hneg (Int.neg_pos.mpr hw)),
    fun hz => Int.neg_pos.mp (i_pos_of_mul_eq hv hu hneg.symm (Int.neg_pos.mpr hz))⟩
private theorem foldl_int_shift {α : Type} (f : α →
    Int) (l : List α) (init : Int) : l.foldl (fun acc e => acc + f e) init =
    init + l.foldl (fun acc e => acc + f e) 0 := by
  induction l generalizing init with
  | nil => exact (Int.add_zero init).symm
  | cons x xs ih =>
    simp only [List.foldl_cons]; rw [ih (init + f x), ih (0 + f x), Int.zero_add, Int.add_assoc]
private theorem foldl_nat_shift {α : Type} (f : α →
    Nat) (l : List α) (init : Nat) : l.foldl (fun acc e => acc + f e) init =
    init + l.foldl (fun acc e => acc + f e) 0 := by
  induction l generalizing init with
  | nil => exact (Nat.add_zero init).symm
  | cons x xs ih =>
    simp only [List.foldl_cons]; rw [ih (init + f x), ih (0 + f x), Nat.zero_add, Nat.add_assoc]
private theorem eq2D_refl (a : Point64) : a.eq2D a = true := (eq2D_iff a a).mpr ⟨rfl, rfl⟩
private theorem r_min_eq_left {a b : Rat} (h : a ≤ b) : min a b = a := ite_eq_left (c := a ≤ b) h
private theorem r_max_eq_right {a b : Rat} (h : a ≤ b) : max a b = b := ite_eq_left (c := a ≤ b) h
private theorem r_min_eq_right {a b : Rat} (h : b ≤ a) : min a b = b :=
    if h' : a ≤ b then (ite_eq_left (c := a ≤ b) h').trans (Rat.le_antisymm h' h)
  else ite_eq_right (c := a ≤ b) h'
private theorem r_max_eq_left {a b : Rat} (h : b ≤ a) : max a b = a :=
    if h' : a ≤ b then (ite_eq_left (c := a ≤ b) h').trans (Rat.le_antisymm h h')
  else ite_eq_right (c := a ≤ b) h'
private theorem rat_cvx_bounds {s : Rat} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (u v : Rat) : min u v ≤ (1 -
    s) * u + s * v ∧ (1 - s) * u + s * v ≤ max u v := by
  have hs1' : 0 ≤ 1 - s := (Rat.le_iff_sub_nonneg _ _).mp hs1
  have hc : ∀ c : Rat, c = (1 - s) * c + s * c := fun c => by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.one_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg,
      Rat.sub_add_cancel]
  by_cases h : u ≤ v
  · rw [r_min_eq_left h, r_max_eq_right h]
    exact ⟨by conv => lhs; rw [hc u]
              exact rat_add_le_add Rat.le_refl (rat_mul_le_mul_of_nonneg_left h hs0),
      by conv => rhs; rw [hc v]
         exact rat_add_le_add (rat_mul_le_mul_of_nonneg_left h hs1') Rat.le_refl⟩
  · have h' := Rat.le_of_lt (Rat.not_le.mp h); rw [r_min_eq_right h', r_max_eq_left h']
    exact ⟨by conv => lhs; rw [hc v]
              exact rat_add_le_add (rat_mul_le_mul_of_nonneg_left h' hs1') Rat.le_refl,
      by conv => rhs; rw [hc u]
         exact rat_add_le_add Rat.le_refl (rat_mul_le_mul_of_nonneg_left h' hs0)⟩

/-! ## 1. PolyClipping `#24`: BBox-Disjoint Ring Zero Winding & `triHalfCentroid2` -/

private theorem edgeWind2_side_alg (ax ay bx by_ qx qy : Int) :
    2 * ((bx - ax) * (qy - 2 * ay) - (by_ - ay) * (qx - 2 * ax)) =
      (2 * bx - qx) * (qy - 2 * ay) + (2 * ax - qx) * (2 * by_ - qy) := by grind
private theorem edgeWind2_side_signs (a b q2 : Point64) :
    let side := (b.x - a.x) * (q2.y - 2 * a.y) - (b.y - a.y) * (q2.x - 2 * a.x)
    (2 * a.x > q2.x → 2 * b.x > q2.x → 2 * a.y ≤ q2.y → 2 * b.y > q2.y → 0 < side) ∧
    (2 * a.x > q2.x → 2 * b.x > q2.x → 2 * a.y > q2.y → 2 * b.y ≤ q2.y → side < 0) ∧
    (2 * a.x < q2.x → 2 * b.x < q2.x → 2 * a.y ≤ q2.y → 2 * b.y > q2.y → side < 0) ∧
    (2 * a.x < q2.x → 2 * b.x < q2.x → 2 * a.y > q2.y → 2 * b.y ≤ q2.y → 0 < side) := by
  dsimp only; have hid := edgeWind2_side_alg a.x a.y b.x b.y q2.x q2.y
  exact ⟨fun hax hbx hay hby => i_pos_of_two_mul (hid.symm ▸ i_add_pos_nn (Int.mul_nonneg
    (Int.le_of_lt (Int.sub_pos.mpr hbx)) (Int.sub_nonneg.mpr hay)) (Int.mul_pos (Int.sub_pos.mpr
    hax) (Int.sub_pos.mpr hby))),
    fun hax hbx hay hby => i_neg_of_two_mul (hid.symm ▸ i_add_neg_np (Int.mul_neg_of_pos_of_neg
    (Int.sub_pos.mpr hbx) (i_sub_neg hay)) (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt
    (Int.sub_pos.mpr hax)) (i_sub_nonpos hby))),
    fun hax hbx hay hby => i_neg_of_two_mul (hid.symm ▸ i_add_neg_pn
    (Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt (i_sub_neg hbx)) (Int.sub_nonneg.mpr hay))
    (Int.mul_neg_of_neg_of_pos (i_sub_neg hax) (Int.sub_pos.mpr hby))),
    fun hax hbx hay hby => i_pos_of_two_mul (hid.symm ▸ i_add_pos_np (Int.mul_pos_of_neg_of_neg
    (i_sub_neg hbx) (i_sub_neg hay)) (Int.mul_nonneg_of_nonpos_of_nonpos (Int.le_of_lt (i_sub_neg
    hax)) (i_sub_nonpos hby)))⟩
private theorem edgeWind2_sep (a b q2 : Point64) : (2 * a.y < q2.y → 2 * b.y < q2.y →
    edgeWind2 a b q2 = 0) ∧ (2 * a.y > q2.y → 2 * b.y > q2.y → edgeWind2 a b q2 = 0) ∧
    (2 * a.x > q2.x → 2 * b.x > q2.x → edgeWind2 a b q2 = 0) ∧
    (2 * a.x < q2.x → 2 * b.x < q2.x →
    edgeWind2 a b q2 =
    (if 2 * b.y ≤ q2.y then (0 : Int) else 1) - (if 2 * a.y ≤ q2.y then (0 : Int) else 1)) := by
  have sg := edgeWind2_side_signs a b q2
  refine ⟨fun ha hb => ?_, fun ha hb => ?_, fun ha hb => ?_,
    fun ha hb => ?_⟩ <;> (unfold edgeWind2; dsimp only)
  · rw [ite_eq_left (Int.le_of_lt ha), ite_eq_right fun hc => Int.not_lt.mpr (Int.le_of_lt hb) hc.1]
  · rw [ite_eq_right (Int.not_le.mpr ha), ite_eq_right fun hc => Int.not_le.mpr hb hc.1]
  · by_cases hay : 2 * a.y ≤ q2.y
    · rw [ite_eq_left hay,
        ite_eq_right fun hc => Int.not_lt.mpr (Int.le_of_lt (sg.1 ha hb hay hc.1)) hc.2]
    · rw [ite_eq_right hay,
        ite_eq_right fun hc => Int.not_lt.mpr (Int.le_of_lt (sg.2.1 ha hb (Int.not_le.mp hay) hc.1))
        hc.2]
  · by_cases hay : 2 * a.y ≤ q2.y <;> by_cases hby : 2 * b.y ≤ q2.y
    · rw [ite_eq_left hay, ite_eq_left hby, ite_eq_left hay,
        ite_eq_right fun hc => Int.not_lt.mpr hby hc.1]; rfl
    · have hbg := Int.not_le.mp hby; rw [ite_eq_left hay, ite_eq_right hby, ite_eq_left hay,
        ite_eq_left ⟨hbg, sg.2.2.1 ha hb hay hbg⟩]; rfl
    · have hag := Int.not_le.mp hay; rw [ite_eq_right hay, ite_eq_left hby, ite_eq_right hay,
        ite_eq_left ⟨hby, sg.2.2.2 ha hb hag hby⟩]; rfl
    · rw [ite_eq_right hay, ite_eq_right hby, ite_eq_right hay,
        ite_eq_right fun hc => hby hc.1]; rfl
private theorem foldl_range_tele_eq (g f : Nat → Int) (n : Nat) (hg : ∀ i < n,
    g i = f ((i + 1) % n) - f i) : (List.range n).foldl (fun acc i => acc + g i) 0 = 0 := by
  have h : ∀ k ≤ n, (List.range k).foldl (fun acc i => acc + g i) 0 = f (k % n) - f 0 := by
    intro k hk; induction k with
    | zero => simp [Nat.zero_mod n]
    | succ m ih =>
      have hm := Nat.lt_of_succ_le hk; rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih (Nat.le_of_lt hm), hg m hm, Nat.mod_eq_of_lt hm, Int.add_comm (f m - f 0),
        i_sub_add_sub]
  rw [h n (Nat.le_refl _), Nat.mod_self, Int.sub_self]
private theorem list_getElem_bang_mem {ring : List Point64} {i : Nat} (hi : i < ring.length) :
    ring[i]! ∈ ring := by rw [getElem!_pos (c := ring) (i := i) hi]; exact List.getElem_mem hi
private theorem rightRay_same_y (a b q2 : Point64) (hbe : (decide (2 * a.y ≤ q2.y) == decide (2 *
    b.y ≤ q2.y)) = true) (hsep : (2 * a.x ≠ q2.x ∧ 2 * b.x ≠ q2.x ∧ ¬((2 * a.x ≤ q2.x ∧
    q2.x ≤ 2 * b.x) ∨ (2 * b.x ≤ q2.x ∧ q2.x ≤ 2 * a.x))) ∨ (2 * a.y ≠ q2.y ∧
    2 * b.y ≠ q2.y)) : addEdgeWindingRightRay a b q2 = some 0 := by
  unfold addEdgeWindingRightRay; dsimp only; rw [ite_eq_left hbe]
  have hc1 : ¬((2 * a.y == q2.y && 2 * b.y == q2.y &&
      (decide (2 * a.x ≤ q2.x) && decide (q2.x ≤ 2 * b.x) ||
       decide (2 * b.x ≤ q2.x) && decide (q2.x ≤ 2 * a.x))) = true) := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact fun h => hsep.elim (fun s => s.2.2 h.2) (fun s => s.1 h.1.1)
  have hc2 : ¬(((2 * a.y == q2.y && 2 * a.x == q2.x) ||
      (2 * b.y == q2.y && 2 * b.x == q2.x)) = true) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact fun hpt => hsep.elim (fun s => hpt.elim (fun p => s.1 p.2) (fun p => s.2.1 p.2)) (fun s =>
      hpt.elim (fun p => s.1 p.1) (fun p => s.2 p.1))
  rw [ite_eq_right hc1, ite_eq_right hc2]
private theorem addEdgeWindingRightRay_sep (a b q2 : Point64) : (2 * a.x < q2.x → 2 * b.x < q2.x →
    addEdgeWindingRightRay a b q2 = some 0) ∧
    (2 * a.y < q2.y → 2 * b.y < q2.y → addEdgeWindingRightRay a b q2 = some 0) ∧
    (2 * a.y > q2.y → 2 * b.y > q2.y → addEdgeWindingRightRay a b q2 = some 0) ∧
    (2 * a.x > q2.x → 2 * b.x > q2.x →
    addEdgeWindingRightRay a b q2 =
    some ((if 2 * b.y ≤ q2.y then 0 else 1) - (if 2 * a.y ≤ q2.y then 0 else 1))) := by
  have sg := edgeWind2_side_signs a b q2
  have hdiff : ∀ (hny : (decide (2 * a.y ≤ q2.y) == decide (2 * b.y ≤ q2.y)) =
    false) (hs : (b.x - a.x) * (q2.y - 2 * a.y) - (b.y - a.y) * (q2.x - 2 * a.x) ≠ 0),
    addEdgeWindingRightRay a b q2 =
    if (decide (b.y > a.y) == decide ((b.x - a.x) * (q2.y - 2 * a.y) - (b.y - a.y) * (q2.x -
    2 * a.x) > 0)) =
    true then some (triSign ((b.x - a.x) * (q2.y - 2 * a.y) - (b.y - a.y) * (q2.x - 2 * a.x)))
        else some 0 := fun hny hs => by
    unfold addEdgeWindingRightRay; dsimp only
    simp only [hny, beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte]
  have hby_gt : 2 * a.y ≤ q2.y → 2 * b.y > q2.y → b.y > a.y := fun hay hbg => Int.sub_pos.mp
    (i_pos_of_two_mul (by rw [Int.mul_sub]; exact Int.sub_pos.mpr (Int.lt_of_le_of_lt hay hbg)))
  have hby_ng : 2 * a.y > q2.y → 2 * b.y ≤ q2.y →
    ¬(b.y > a.y) :=
    fun hag hby hgt => Int.not_le.mpr (Int.lt_of_le_of_lt hby hag) (Int.le_of_lt (i_two_mul_lt hgt))
  refine ⟨fun ha hb => ?_,
    fun ha hb => rightRay_same_y a b q2 (by simp [Int.le_of_lt ha, Int.le_of_lt hb])
      (Or.inr ⟨Int.ne_of_lt ha, Int.ne_of_lt hb⟩),
    fun ha hb => rightRay_same_y a b q2 (by simp [Int.not_le.mpr ha, Int.not_le.mpr hb])
      (Or.inr ⟨Int.ne_of_gt ha, Int.ne_of_gt hb⟩), fun ha hb => ?_⟩
  · have hxs : (2 * a.x ≠ q2.x ∧ 2 * b.x ≠ q2.x ∧ ¬((2 * a.x ≤ q2.x ∧
      q2.x ≤ 2 * b.x) ∨ (2 * b.x ≤ q2.x ∧ q2.x ≤ 2 * a.x))) ∨ (2 * a.y ≠ q2.y ∧
      2 * b.y ≠ q2.y) := Or.inl ⟨Int.ne_of_lt ha, Int.ne_of_lt hb,
      fun h => h.elim (fun p => Int.not_le.mpr hb p.2) (fun p => Int.not_le.mpr ha p.2)⟩
    by_cases hay : 2 * a.y ≤ q2.y <;> by_cases hby : 2 * b.y ≤ q2.y
    · exact rightRay_same_y a b q2 (by simp [hay, hby]) hxs
    · have hbg := Int.not_le.mp hby; have hs := sg.2.2.1 ha hb hay hbg
      rw [hdiff (by simp [hay, hby]) (Int.ne_of_lt hs)]
      simp only [hby_gt hay hbg, Int.not_lt.mpr (Int.le_of_lt hs), decide_true, decide_false]; rfl
    · have hag := Int.not_le.mp hay; have hs := sg.2.2.2 ha hb hag hby
      rw [hdiff (by simp [hay, hby]) (Int.ne_of_gt hs)]
      simp only [hby_ng hag hby, hs, decide_false, decide_true]; rfl
    · exact rightRay_same_y a b q2 (by simp [hay, hby]) hxs
  · have hxs : (2 * a.x ≠ q2.x ∧ 2 * b.x ≠ q2.x ∧ ¬((2 * a.x ≤ q2.x ∧
      q2.x ≤ 2 * b.x) ∨ (2 * b.x ≤ q2.x ∧ q2.x ≤ 2 * a.x))) ∨ (2 * a.y ≠ q2.y ∧
      2 * b.y ≠ q2.y) := Or.inl ⟨Int.ne_of_gt ha, Int.ne_of_gt hb,
      fun h => h.elim (fun p => Int.not_le.mpr ha p.1) (fun p => Int.not_le.mpr hb p.1)⟩
    by_cases hay : 2 * a.y ≤ q2.y <;> by_cases hby : 2 * b.y ≤ q2.y
    · simp only [hay, hby, ↓reduceIte, Int.sub_self]
      exact rightRay_same_y a b q2 (by simp [hay, hby]) hxs
    · have hbg := Int.not_le.mp hby; have hs := sg.1 ha hb hay hbg
      rw [hdiff (by simp [hay, hby]) (Int.ne_of_gt hs)]
      simp only [hay, hby, hby_gt hay hbg, hs, decide_true, beq_self_eq_true, triSign, ↓reduceIte]
      rfl
    · have hag := Int.not_le.mp hay; have hs := sg.2.1 ha hb hag hby
      rw [hdiff (by simp [hay, hby]) (Int.ne_of_lt hs)]
      simp only [hay, hby, hby_ng hag hby, hs, Int.not_lt.mpr (Int.le_of_lt hs), decide_false,
        beq_self_eq_true, triSign, ↓reduceIte]; rfl
    · simp only [hay, hby, ↓reduceIte, Int.sub_self]
      exact rightRay_same_y a b q2 (by simp [hay, hby]) hxs
private theorem ringBBoxDisjoint_sep {ring : List Point64} {l r t b : Int} {q2 : Point64} (hdisj :
    ringBBoxDisjoint ring l r t b =
    true) (hl : 2 * l ≤ q2.x) (hr : q2.x ≤ 2 * r) (ht : 2 * t ≤ q2.y) (hb : q2.y ≤ 2 * b) : (∀ p ∈
    ring, 2 * p.x < q2.x) ∨ (∀ p ∈ ring, 2 * p.x > q2.x) ∨ (∀ p ∈ ring,
    2 * p.y < q2.y) ∨ (∀ p ∈ ring, 2 * p.y > q2.y) := by
  unfold ringBBoxDisjoint at hdisj
  simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at hdisj
  rcases hdisj with ((h1 | h2) | h3) | h4
  · exact Or.inl fun p hp => Int.lt_of_lt_of_le (i_two_mul_lt (h1 p hp)) hl
  · exact Or.inr (Or.inl fun p hp => Int.lt_of_le_of_lt hr (i_two_mul_lt (h2 p hp)))
  · exact Or.inr (Or.inr (Or.inl fun p hp => Int.lt_of_lt_of_le (i_two_mul_lt (h3 p hp)) ht))
  · exact Or.inr (Or.inr (Or.inr fun p hp => Int.lt_of_le_of_lt hb (i_two_mul_lt (h4 p hp))))

/-! ## 2. PolyClipping `#25` & `#27` Helpers -/

private theorem two_mul_tri_div2 (s : Nat) : 2 * (s * (s + 1) / 2) = s * (s + 1) := by
  induction s with
  | zero => rfl
  | succ k ih =>
    have h : (k + 1) * (k + 2) = k * (k + 1) + (k + 1) * 2 := by
      rw [Nat.mul_add (k + 1) k 2, Nat.mul_comm (k + 1) k]
    rw [show k + 1 + 1 = k + 2 from rfl, h, Nat.add_mul_div_right _ _ (by decide : 0 < 2),
        Nat.mul_add, ih, Nat.mul_comm 2 (k + 1)]
private theorem cantorPair_inj {a1 b1 a2 b2 : Nat} (h : cantorPair a1 b1 = cantorPair a2 b2) : a1 =
    a2 ∧ b1 = b2 := by
  unfold cantorPair at h
  have hd : (a1 + b1) * (a1 + b1 + 1) + 2 * b1 = (a2 + b2) * (a2 + b2 + 1) + 2 * b2 := by
    have h2 := congrArg (2 * ·) h; rwa [Nat.mul_add 2 (_ / 2), Nat.mul_add 2 (_ / 2),
      two_mul_tri_div2 (a1 + b1), two_mul_tri_div2 (a2 + b2)] at h2
  have hno_lt : ∀ s1 y s2 v : Nat, s1 < s2 → y ≤ s1 →
      s1 * (s1 + 1) + 2 * y = s2 * (s2 + 1) + 2 * v → False := fun s1 y s2 v hlt hy heq => by
    have hid : (s1 + 1) * (s1 + 2) = s1 * (s1 + 1) + (2 * s1 + 2) := by
      rw [Nat.mul_add (s1 + 1) s1 2, Nat.mul_comm (s1 + 1) s1, Nat.add_mul s1 1 2, Nat.one_mul,
        Nat.mul_comm s1 2]
    have h1 : s1 * (s1 + 1) + 2 * y < (s1 + 1) * (s1 + 2) :=
      hid ▸ Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.mul_le_mul_left 2 hy))) _
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (heq ▸ h1) (Nat.le_trans (Nat.mul_le_mul hlt
      (Nat.succ_le_succ hlt)) (Nat.le_add_right _ (2 * v))))
  have hsum : a1 + b1 = a2 + b2 :=
    if hlt : a1 + b1 < a2 +
    b2 then absurd hd (hno_lt _ b1 _ b2 hlt (Nat.le_add_left _ _)) else if hgt : a2 + b2 < a1 +
    b1 then absurd hd.symm (hno_lt _ b2 _ b1 hgt (Nat.le_add_left _ _)) else Nat.le_antisymm
    (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt)
  rw [hsum] at hd
  have hb := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_left_cancel hd)
  subst hb; exact ⟨Nat.add_right_cancel hsum, rfl⟩
private theorem dedupMinimaAux_cons (n : Nat) (seen : List MinimaEntry) (m : MinimaEntry)
    (rest : List MinimaEntry) : dedupMinimaAux n seen (m :: rest) =
      { m with cycleId := clonedCycleId n m.cycleId (countMinimaKey seen m.cycleId m.offset) } ::
      dedupMinimaAux n (m :: seen) rest := rfl
private theorem dedupMinimaAux_length (n : Nat) (seen ms : List MinimaEntry) : (dedupMinimaAux n
    seen ms).length = ms.length := by
  induction ms generalizing seen with
  | nil => rfl | cons _ _ ih => rw [dedupMinimaAux_cons]; exact congrArg Nat.succ (ih _)
private theorem dedupMinimaAux_getElem (n : Nat) (seen ms : List MinimaEntry)
    (i : Nat) (hi : i < ms.length) :
    (dedupMinimaAux n seen ms)[i]'(by rw [dedupMinimaAux_length]; exact hi) =
      { ms[i] with
        cycleId := clonedCycleId n ms[i].cycleId
          (countMinimaKey seen ms[i].cycleId ms[i].offset +
           countMinimaKey (ms.take i) ms[i].cycleId ms[i].offset) } := by
  induction ms generalizing seen i with
  | nil => exact nomatch hi
  | cons m rest ih =>
    cases i with
    | zero => simp [dedupMinimaAux_cons, countMinimaKey]
    | succ k =>
      simp only [dedupMinimaAux_cons, List.getElem_cons_succ]
      rw [ih (m :: seen) k (Nat.lt_of_succ_lt_succ hi)]; congr 2
      simp only [List.take_succ_cons, countMinimaKey, List.countP_cons]
      rw [Nat.add_assoc, Nat.add_comm _ (List.countP _ (rest.take k)), ← Nat.add_assoc]
private theorem countMinimaKey_take_lt {ms : List MinimaEntry} {i j : Nat} (hij : i < j) (hj : j <
    ms.length) (hcid : ms[i].cycleId = ms[j].cycleId) (hoff : ms[i].offset =
    ms[j].offset) : countMinimaKey (ms.take i) ms[j].cycleId ms[j].offset < countMinimaKey (ms.take
    j) ms[j].cycleId ms[j].offset := by
  induction ms generalizing i j with
  | nil => exact nomatch hj
  | cons _ _ ih =>
    cases j with
    | zero => exact nomatch hij
    | succ j' =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hcid hoff
        simp only [List.take_zero, List.take_succ_cons, List.getElem_cons_succ, countMinimaKey,
          List.countP_cons, List.countP_nil, ← hcid, ← hoff, beq_self_eq_true, Bool.and_self,
          ↓reduceIte]; exact Nat.succ_pos _
      | succ i' =>
        simp only [List.getElem_cons_succ] at hcid hoff ⊢
        simp only [List.take_succ_cons, countMinimaKey, List.countP_cons]
        exact Nat.add_lt_add_right (ih (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj) hcid
          hoff) _
private theorem autoNextFreshId_gt (ms : List MinimaEntry) : ∀ m ∈ ms,
    m.cycleId < autoNextFreshId ms := by
  have hgen : ∀ (l : List MinimaEntry) (init : Nat),
      init ≤ l.foldl (fun acc m => max acc m.cycleId) init ∧
      ∀ m ∈ l, m.cycleId ≤ l.foldl (fun acc m => max acc m.cycleId) init := fun l => by
    induction l with
    | nil => exact fun _ => ⟨Nat.le_refl _, fun _ h => nomatch h⟩
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons]; have r := ih (max init x.cycleId)
      exact ⟨Nat.le_trans (Nat.le_max_left _ _) r.1, fun m hm => (List.mem_cons.mp hm).elim
        (fun h => by subst h; exact Nat.le_trans (Nat.le_max_right _ _) r.1) (r.2 m)⟩
  intro m hm; unfold autoNextFreshId
  rw [Nat.add_comm]; exact Nat.lt_succ_of_le ((hgen ms 0).2 m hm)
private theorem crossQ_lerp_alg (ux uy vx vy ax ay bx by_ s : Rat) :
    (vx - ux) * ((1 - s) * ay + s * by_ - uy) - (vy - uy) * ((1 - s) * ax + s * bx - ux) =
      (1 - s) * ((vx - ux) * (ay - vy) - (vy - uy) * (ax - vx)) +
      s * ((vx - ux) * (by_ - vy) - (vy - uy) * (bx - vx)) := by grind
private theorem cross_bary_alg (x0 y0 x1 y1 x2 y2 ax ay bx by_ s : Rat) :
    let px := (1 - s) * ax + s * bx; let py := (1 - s) * ay + s * by_
    ((x2 - x1) * (py - y1) - (y2 - y1) * (px - x1)) *
      ((bx - ax) * (y0 - by_) - (by_ - ay) * (x0 - bx)) +
    ((x0 - x2) * (py - y2) - (y0 - y2) * (px - x2)) *
      ((bx - ax) * (y1 - by_) - (by_ - ay) * (x1 - bx)) +
    ((x1 - x0) * (py - y0) - (y1 - y0) * (px - x0)) *
      ((bx - ax) * (y2 - by_) - (by_ - ay) * (x2 - bx)) = 0 := by dsimp only; grind
private theorem collinear3_id (ax ay bx by_ x0 y0 x1 y1 x2 y2 : Int) :
    let z (x y : Int) := (bx - ax) * (y - by_) - (by_ - ay) * (x - bx)
    let cr := (x1 - x0) * (y2 - y1) - (y1 - y0) * (x2 - x1)
    (x1 - x0) * (z x2 y2 - z x1 y1) - (x2 - x1) * (z x1 y1 - z x0 y0) = (bx - ax) * cr ∧
    (y1 - y0) * (z x2 y2 - z x1 y1) - (y2 - y1) * (z x1 y1 - z x0 y0) = (by_ - ay) * cr :=
  ⟨by dsimp only; grind, by dsimp only; grind⟩
private theorem rat_pos_comb3 {a b c d e f : Rat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤
    d) (he : 0 ≤ e) (hf : 0 ≤ f) (hpos : 0 < d ∨ 0 < e ∨ 0 < f) : 0 < a * d + b * e + c * f := by
  have hadd : ∀ u v : Rat, 0 < u → 0 ≤ v → 0 < u + v := fun u v hu hv => rat_lt_of_lt_of_le hu
    (by have h := rat_add_le_add (Rat.le_refl (a := u)) hv; rwa [Rat.add_zero] at h)
  have h1 := Rat.mul_nonneg (Rat.le_of_lt ha) hd; have h2 := Rat.mul_nonneg (Rat.le_of_lt hb) he
  have h3 := Rat.mul_nonneg (Rat.le_of_lt hc) hf; rcases hpos with hp | hp | hp
  · rw [Rat.add_assoc]; exact hadd _ _ (Rat.mul_pos ha hp)
      (by have h := rat_add_le_add h2 h3; rwa [Rat.add_zero] at h)
  · rw [Rat.add_comm (a * d), Rat.add_assoc]; exact hadd _ _ (Rat.mul_pos hb hp)
      (by have h := rat_add_le_add h1 h3; rwa [Rat.add_zero] at h)
  · rw [Rat.add_comm (_ + _)]; exact hadd _ _ (Rat.mul_pos hc hp)
      (by have h := rat_add_le_add h1 h2; rwa [Rat.add_zero] at h)

/-! ## 3. `EliminateZeroWidthBridges` Conservation & Bridge Freedom Helpers -/

private theorem cross2_swap12_alg (ax ay bx by_ mx my : Int) :
    (ax - bx) * (my - ay) - (ay - by_) * (mx - ax) =
      -((bx - ax) * (my - by_) - (by_ - ay) * (mx - bx)) := by grind
private theorem cross2_swap12 (a b m : Point64) : cross2 b a m = -cross2 a b m :=
    cross2_swap12_alg a.x a.y b.x b.y m.x m.y
private theorem area2_split_id (ax ay mx my bx by_ : Int) :
    ((ay + my) * (ax - mx) + (my + by_) * (mx - bx)) - (ay + by_) * (ax - bx) =
      -((bx - ax) * (my - by_) - (by_ - ay) * (mx - bx)) := by grind
private theorem area2Term_zero_of_eq2D (e : DirectedEdge64) (h : e.a.eq2D e.b =
    true) : e.area2Term = 0 := by
  have hx := ((eq2D_iff e.a e.b).mp h).1
  unfold DirectedEdge64.area2Term; rw [hx, Int.sub_self, Int.mul_zero]
private theorem area2Term_rev_raw (a b : Point64) : (a.y + b.y) * (a.x - b.x) + (b.y +
    a.y) * (b.x - a.x) = 0 := by
  rw [Int.add_comm b.y a.y, ← Int.neg_sub a.x b.x, Int.mul_neg, Int.add_right_neg]
private theorem area2Term_rev_cancel (e1 e2 : DirectedEdge64) (h1 : e1.a.eq2D e2.b =
    true) (h2 : e1.b.eq2D e2.a = true) : e1.area2Term + e2.area2Term = 0 := by
  have p1 := (eq2D_iff e1.a e2.b).mp h1; have p2 := (eq2D_iff e1.b e2.a).mp h2
  unfold DirectedEdge64.area2Term; rw [p1.1, p1.2, p2.1, p2.2]; exact area2Term_rev_raw e2.b e2.a
private theorem area2Term_collinear_split (a m b : Point64) (hcol : cross2 a b m =
    0) : (DirectedEdge64.mk a m).area2Term + (DirectedEdge64.mk m b).area2Term =
    (DirectedEdge64.mk a b).area2Term := by
  have hid := area2_split_id a.x a.y m.x m.y b.x b.y
  change _ = -cross2 a b m at hid; rw [hcol] at hid; exact i_eq_of_sub_zero hid
private theorem edgeWind2_zero_of_eq2D (a b q2 : Point64) (h : a.eq2D b = true) : edgeWind2 a b q2 =
    0 := by
  have ⟨hx, hy⟩ := (eq2D_iff a b).mp h; unfold edgeWind2; dsimp only; rw [hx, hy]
  by_cases hle : 2 * b.y ≤ q2.y
  · rw [ite_eq_left hle, ite_eq_right fun hc => Int.not_lt.mpr hle hc.1]
  · rw [ite_eq_right hle, ite_eq_right fun hc => hle hc.1]
private theorem edgeWind2_side_rev_alg (ax ay bx by_ qx qy : Int) :
    (bx - ax) * (qy - 2 * ay) - (by_ - ay) * (qx - 2 * ax) =
      -((ax - bx) * (qy - 2 * by_) - (ay - by_) * (qx - 2 * bx)) := by grind
private theorem edgeWind2_side_rev (a b q2 : Point64) : (b.x - a.x) * (q2.y - 2 * a.y) - (b.y -
    a.y) * (q2.x - 2 * a.x) = -((a.x - b.x) * (q2.y - 2 * b.y) - (a.y - b.y) * (q2.x - 2 * b.x)) :=
    edgeWind2_side_rev_alg a.x a.y b.x b.y q2.x q2.y
private theorem edgeWind2_rev_cancel (a b a' b' q2 : Point64) (h1 : a.eq2D b' =
    true) (h2 : b.eq2D a' = true) : edgeWind2 a b q2 + edgeWind2 a' b' q2 = 0 := by
  have p1 := (eq2D_iff a b').mp h1; have p2 := (eq2D_iff b a').mp h2
  have hsr := edgeWind2_side_rev b' a' q2; unfold edgeWind2; rw [p1.1, p1.2, p2.1, p2.2]
  change (if 2 * b'.y ≤ q2.y then if 2 * a'.y > q2.y ∧
    ((a'.x - b'.x) * (q2.y - 2 * b'.y) - (a'.y - b'.y) * (q2.x -
    2 * b'.x)) < 0 then 1 else 0 else if 2 * a'.y ≤ q2.y ∧
    ((a'.x - b'.x) * (q2.y - 2 * b'.y) - (a'.y - b'.y) * (q2.x - 2 * b'.x)) > 0 then -1 else 0) +
    (if 2 * a'.y ≤ q2.y then if 2 * b'.y > q2.y ∧
    ((b'.x - a'.x) * (q2.y - 2 * a'.y) - (b'.y - a'.y) * (q2.x -
    2 * a'.x)) < 0 then 1 else 0 else if 2 * b'.y ≤ q2.y ∧
    ((b'.x - a'.x) * (q2.y - 2 * a'.y) - (b'.y - a'.y) * (q2.x - 2 * a'.x)) > 0 then -1 else 0) = 0
  rw [hsr]; generalize (b'.x - a'.x) * (q2.y - 2 * a'.y) - (b'.y - a'.y) * (q2.x - 2 * a'.x) = s
  by_cases hb : 2 * b'.y ≤ q2.y <;> by_cases ha : 2 * a'.y ≤ q2.y
  · rw [ite_eq_left hb, ite_eq_left ha, ite_eq_right fun hc => Int.not_lt.mpr ha hc.1,
      ite_eq_right fun hc => Int.not_lt.mpr hb hc.1]; rfl
  · rw [ite_eq_left hb, ite_eq_right ha]; have hag := Int.not_le.mp ha
    by_cases hs : s > 0
    · rw [ite_eq_left ⟨hag, Int.neg_neg_of_pos hs⟩, ite_eq_left ⟨hb, hs⟩]; rfl
    · rw [ite_eq_right fun hc => hs (Int.neg_neg_iff_pos.mp hc.2),
        ite_eq_right fun hc => hs hc.2]; rfl
  · rw [ite_eq_right hb, ite_eq_left ha]; have hbg := Int.not_le.mp hb
    by_cases hs : s < 0
    · rw [ite_eq_left ⟨ha, Int.neg_pos.mpr hs⟩, ite_eq_left ⟨hbg, hs⟩]; rfl
    · rw [ite_eq_right fun hc => hs (Int.neg_pos.mp hc.2), ite_eq_right fun hc => hs hc.2]; rfl
  · rw [ite_eq_right hb, ite_eq_right ha, ite_eq_right fun hc => ha hc.1,
      ite_eq_right fun hc => hb hc.1]; rfl
private theorem edgeWind2_side_rel_id (ax ay mx my bx by_ qx qy : Int) :
    (by_ - ay) * ((mx - ax) * (qy - 2 * ay) - (my - ay) * (qx - 2 * ax)) -
    (my - ay) * ((bx - ax) * (qy - 2 * ay) - (by_ - ay) * (qx - 2 * ax)) =
      -(qy - 2 * ay) * ((bx - ax) * (my - by_) - (by_ - ay) * (mx - bx)) := by grind
private theorem edgeWind2_side_rel1 (a m b q2 : Point64) (hcol : cross2 a b m =
    0) : (b.y - a.y) * ((m.x - a.x) * (q2.y - 2 * a.y) - (m.y - a.y) * (q2.x - 2 * a.x)) =
    (m.y - a.y) * ((b.x - a.x) * (q2.y - 2 * a.y) - (b.y - a.y) * (q2.x - 2 * a.x)) := by
  have hid := edgeWind2_side_rel_id a.x a.y m.x m.y b.x b.y q2.x q2.y
  change _ = -(q2.y - 2 * a.y) * cross2 a b m at hid
  rw [hcol, Int.mul_zero] at hid; exact i_eq_of_sub_zero hid
private theorem edgeWind2_collinear_up (a m b q2 : Point64) (hcol : cross2 a b m =
    0) (h1 : a.y ≤ m.y) (h2 : m.y ≤ b.y) : edgeWind2 a m q2 + edgeWind2 m b q2 = edgeWind2 a b q2 :=
    by
  have rel1 := edgeWind2_side_rel1 a m b q2 hcol
  have rel2 : (b.y - a.y) * ((b.x - m.x) * (q2.y - 2 * m.y) - (b.y - m.y) * (q2.x - 2 * m.x)) =
      (b.y - m.y) * ((b.x - a.x) * (q2.y - 2 * a.y) - (b.y - a.y) * (q2.x - 2 * a.x)) := by
    have hr := edgeWind2_side_rel1 b m a q2 (by rw [cross2_swap12, hcol]; rfl)
    rw [edgeWind2_side_rev m b q2, edgeWind2_side_rev a b q2, Int.mul_neg, Int.mul_neg,
      ← Int.neg_mul, ← Int.neg_mul, Int.neg_sub, Int.neg_sub]
    exact hr
  unfold edgeWind2
  change (if 2 * a.y ≤ q2.y then if 2 * m.y > q2.y ∧
    _ < 0 then 1 else 0 else _) + (if 2 * m.y ≤ q2.y then if 2 * b.y > q2.y ∧
    _ < 0 then 1 else 0 else _) = (if 2 * a.y ≤ q2.y then if 2 * b.y > q2.y ∧
    _ < 0 then 1 else 0 else _)
  generalize (b.x - a.x) * (q2.y - 2 * a.y) - (b.y - a.y) * (q2.x - 2 * a.x) = sAB at rel1 rel2 ⊢
  generalize (m.x - a.x) * (q2.y - 2 * a.y) - (m.y - a.y) * (q2.x - 2 * a.x) = sAM at rel1 ⊢
  generalize (b.x - m.x) * (q2.y - 2 * m.y) - (b.y - m.y) * (q2.x - 2 * m.x) = sMB at rel2 ⊢
  by_cases hay : 2 * a.y ≤ q2.y
  · rw [ite_eq_left hay, ite_eq_left hay]
    by_cases hmy' : 2 * m.y ≤ q2.y
    · rw [ite_eq_right fun hc => Int.not_lt.mpr hmy' hc.1, Int.zero_add, ite_eq_left hmy']
      by_cases hby : 2 * b.y ≤ q2.y
      · rw [ite_eq_right fun hc => Int.not_lt.mpr hby hc.1,
          ite_eq_right fun hc => Int.not_lt.mpr hby hc.1]
      · have hbg := Int.not_le.mp hby
        have hbm : 0 < b.y - m.y :=
          Int.sub_pos.mpr (Classical.byContradiction fun hle => hby (Int.le_trans (i_two_mul_le
          (Int.not_lt.mp hle)) hmy'))
        have hba := Int.sub_pos.mpr (Int.lt_of_le_of_lt h1 (Int.sub_pos.mp hbm))
        simp only [hbg, true_and, i_sign_lt_iff_of_mul_eq hba hbm rel2]
    · have hmg := Int.not_le.mp hmy'; have hbg := Int.lt_of_lt_of_le hmg (i_two_mul_le h2)
      have hby := Int.not_le.mpr hbg
      rw [ite_eq_right hmy', ite_eq_right (c := 2 * b.y ≤ q2.y ∧ sMB > 0) fun hc => hby hc.1,
        Int.add_zero]
      have hma : 0 < m.y - a.y :=
        Int.sub_pos.mpr (Classical.byContradiction fun hle => hmy' (Int.le_trans (i_two_mul_le
        (Int.not_lt.mp hle)) hay))
      have hba := Int.sub_pos.mpr (Int.lt_of_lt_of_le (Int.sub_pos.mp hma) h2)
      simp only [hmg, hbg, true_and, i_sign_lt_iff_of_mul_eq hba hma rel1]
  · have hmy' : ¬(2 * m.y ≤ q2.y) := fun hm => hay (Int.le_trans (i_two_mul_le h1) hm)
    have hby : ¬(2 * b.y ≤ q2.y) := fun hb => hmy' (Int.le_trans (i_two_mul_le h2) hb)
    rw [ite_eq_right hay, ite_eq_right hmy', ite_eq_right hay, ite_eq_right fun hc => hmy' hc.1,
      ite_eq_right fun hc => hby hc.1, ite_eq_right fun hc => hby hc.1]; rfl
private theorem edgeWind2_collinear_split (a m b q2 : Point64) (hcol : cross2 a b m = 0)
    (hmy : (a.y ≤ m.y ∧ m.y ≤ b.y) ∨ (b.y ≤ m.y ∧ m.y ≤ a.y)) :
    edgeWind2 a m q2 + edgeWind2 m b q2 = edgeWind2 a b q2 :=
  hmy.elim (fun h => edgeWind2_collinear_up a m b q2 hcol h.1 h.2) fun h => by
    have hup := edgeWind2_collinear_up b m a q2 (by rw [cross2_swap12, hcol]; rfl) h.1 h.2
    rw [i_neg_of_add_zero (edgeWind2_rev_cancel a m m a q2 (eq2D_refl a) (eq2D_refl m)),
      i_neg_of_add_zero (edgeWind2_rev_cancel m b b m q2 (eq2D_refl m) (eq2D_refl b)),
      i_neg_of_add_zero (edgeWind2_rev_cancel a b b a q2 (eq2D_refl a) (eq2D_refl b)),
      ← Int.neg_add, Int.add_comm (edgeWind2 m a q2), hup]
private noncomputable def chainSum64Aux (f : Point64 → Point64 → Int) : Point64 → List Point64 → Int
  | _, [] => 0
  | a, b :: rest => f a b + chainSum64Aux f b rest
private theorem chainSum64Aux_append (f : Point64 → Point64 →
    Int) (a : Point64) (xs : List Point64) (y : Point64) (zs : List Point64) : chainSum64Aux f a (xs
    ++ y :: zs) = chainSum64Aux f a (xs ++ [y]) + chainSum64Aux f y zs := by
  induction xs generalizing a with
  | nil => change f a y + chainSum64Aux f y zs =
      (f a y + 0) + chainSum64Aux f y zs; rw [Int.add_zero]
  | cons b bs ih =>
    change f a b + chainSum64Aux f b (bs ++ y :: zs) =
      (f a b + chainSum64Aux f b (bs ++ [y])) + chainSum64Aux f y zs
    rw [ih b, Int.add_assoc]
private theorem ringToEdges64_foldl_eq_chain (f : Point64 → Point64 → Int) (hdiag : ∀ p,
    f p p = 0) (v : Point64) (vs : List Point64) : (ringToEdges64 (v :: vs)).foldl (fun acc e => acc
    + f e.a e.b) 0 = chainSum64Aux f v (vs ++ [v]) := by
  unfold ringToEdges64; cases vs with
  | nil => change 0 = f v v + 0; rw [hdiag v, Int.add_zero]
  | cons w ws =>
    simp only [show ¬ ((v :: w :: ws).length < 2) by simp, ↓reduceIte]
    have hmap : ∀ (xs : List Nat) (g : Nat → DirectedEdge64) (init : Int),
        (xs.map g).foldl (fun acc e => acc + f e.a e.b) init =
        xs.foldl (fun acc i => acc + f (g i).a (g i).b) init := fun xs g => by
      induction xs with | nil => exact fun _ => rfl | cons _ _ ih => exact fun _ => ih _
    rw [hmap]
    have hidx : ∀ (tail : List Point64) (k : Nat), k ≤ (v :: tail).length →
        (List.range k).foldl (fun acc i =>
          acc + f (v :: tail)[i]! (v :: tail)[(i + 1) % (v :: tail).length]!) 0 =
        chainSum64Aux f v (((v :: tail).take k).drop 1 ++
          [(v :: tail)[k % (v :: tail).length]!]) := fun tail => by
      intro k hk; induction k with
      | zero => change 0 = f v v + 0; rw [hdiag v, Int.add_zero]
      | succ m ih =>
        have hm := Nat.lt_of_succ_le hk
        rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
        rw [ih (Nat.le_of_lt hm), Nat.mod_eq_of_lt hm]
        cases m with
        | zero =>
          simp only [List.take_zero, List.drop_nil, List.nil_append,
            show ((v :: tail).take 1).drop 1 = [] from rfl, show (v :: tail)[0]! = v from rfl]
          change (f v v + 0) + f v _ = f v _ + 0
          rw [hdiag v, Int.add_zero, Int.zero_add, Int.add_zero]
        | succ m' =>
          have htake : ((v :: tail).take (m' + 1 + 1)).drop 1 =
              ((v :: tail).take (m' + 1)).drop 1 ++ [(v :: tail)[m' + 1]!] := by
            simp only [List.take_succ_cons, List.drop_succ_cons, List.drop_zero]
            rw [List.take_add_one, List.getElem?_eq_getElem (Nat.lt_of_succ_lt_succ hm),
              Option.toList_some]
            simp [getElem!_pos (c := v :: tail) (i := m' + 1) hm]
          rw [htake, List.append_assoc, List.singleton_append,
            chainSum64Aux_append f v _ (v :: tail)[m' + 1]! [(v :: tail)[(m' + 1 +
            1) % (v :: tail).length]!]]
          change _ + f (v :: tail)[m' + 1]! _ =
            _ + (f (v :: tail)[m' + 1]! _ + 0); rw [Int.add_zero]
    rw [hidx (w :: ws) (v :: w :: ws).length (Nat.le_refl _), List.take_length, Nat.mod_self]; rfl
private theorem splice_conserves (f : Point64 → Point64 → Int) (hdiag : ∀ p,
    f p p = 0) (hrev : ∀ p q,
    f p q + f q p =
    0) (p q : Point64) (mid1 mid2 : List Point64) : (ringToEdges64 (p :: q :: (mid1 ++ q :: p ::
    mid2))).foldl (fun acc e => acc + f e.a e.b) 0 =
    (ringToEdges64 (spliceSameRing64 p q mid1 mid2).1).foldl (fun acc e => acc + f e.a e.b) 0 +
    (ringToEdges64 (spliceSameRing64 p q mid1 mid2).2).foldl (fun acc e => acc + f e.a e.b) 0 ∧
    (ringToEdges64 (p :: q :: mid1)).foldl (fun acc e => acc + f e.a e.b) 0 +
    (ringToEdges64 (q :: p :: mid2)).foldl (fun acc e => acc + f e.a e.b) 0 =
    (ringToEdges64 (spliceTwoRings64 p q mid1 mid2)).foldl (fun acc e => acc + f e.a e.b) 0 := by
  unfold spliceSameRing64 spliceTwoRings64; repeat rw [ringToEdges64_foldl_eq_chain f hdiag]
  have hcan := hrev p q; constructor
  · rw [show (q :: (mid1 ++ q :: p :: mid2)) ++ [p] =
        (q :: mid1) ++ q :: (p :: mid2 ++ [p]) by simp [List.append_assoc],
        chainSum64Aux_append f p (q :: mid1) q (p :: mid2 ++ [p])]
    change (f p q + chainSum64Aux f q (mid1 ++ [q])) + (f q p + chainSum64Aux f p (mid2 ++ [p])) =
      chainSum64Aux f p (mid2 ++ [p]) + chainSum64Aux f q (mid1 ++ [q])
    rw [Int.add_assoc (f p q), Int.add_left_comm (chainSum64Aux f q _), ← Int.add_assoc (f p q),
      hcan, Int.zero_add, Int.add_comm]
  · rw [show (mid2 ++ q :: mid1) ++ [p] = mid2 ++ q :: (mid1 ++ [p]) by simp [List.append_assoc],
        chainSum64Aux_append f p mid2 q (mid1 ++ [p])]
    change (f p q + chainSum64Aux f q (mid1 ++ [p])) + (f q p + chainSum64Aux f p (mid2 ++ [q])) =
      chainSum64Aux f p (mid2 ++ [q]) + chainSum64Aux f q (mid1 ++ [p])
    rw [Int.add_assoc (f p q), Int.add_left_comm (chainSum64Aux f q _), ← Int.add_assoc (f p q),
      hcan, Int.zero_add, Int.add_comm]
private theorem totalL1Len64_cons (e : DirectedEdge64) (es : List DirectedEdge64) : totalL1Len64 (e
    :: es) = e.l1Len + totalL1Len64 es := by
  unfold totalL1Len64; simp only [List.foldl_cons, Nat.zero_add]; exact foldl_nat_shift _ es _
private theorem totalArea2Edges64_cons (e : DirectedEdge64) (es : List DirectedEdge64) :
    totalArea2Edges64 (e :: es) = e.area2Term + totalArea2Edges64 es := by
  unfold totalArea2Edges64; simp only [List.foldl_cons, Int.zero_add]; exact foldl_int_shift _ es _

public section

/-- Exact winding sum over a list of directed integer edges at half-unit point `q2 / 2`. -/
def totalWind2Edges64 (es : List DirectedEdge64) (q2 : Point64) : Int :=
    es.foldl (fun acc e => acc + edgeWind2 e.a e.b q2) 0
/-- No zero-length edges and no opposing-edge pairs `(a→b, b→a)` (up to 2D equality). -/
def NoOpposingEdges64 (es : List DirectedEdge64) : Prop := (∀ e ∈ es,
    e.a.eq2D e.b = false) ∧ (∀ e1 ∈ es, ∀ e2 ∈ es,
    ¬ (e1.a.eq2D e2.b = true ∧ e1.b.eq2D e2.a = true))
private theorem totalWind2Edges64_cons (e : DirectedEdge64) (es : List DirectedEdge64) (q2 :
    Point64) : totalWind2Edges64 (e :: es) q2 = edgeWind2 e.a e.b q2 + totalWind2Edges64 es q2 := by
  unfold totalWind2Edges64; simp only [List.foldl_cons, Int.zero_add]
  exact foldl_int_shift (fun x => edgeWind2 x.a x.b q2) es _
private theorem removeFirstEdge64_cons (t e : DirectedEdge64) (es : List DirectedEdge64) :
    removeFirstEdge64 t (e :: es) =
    if e.a.eq2D t.a && e.b.eq2D t.b then some es else (removeFirstEdge64 t es).map (e :: ·) := by
  change (if (e.a.eq2D t.a && e.b.eq2D t.b) = true then some es else
    match removeFirstEdge64 t es with | some r => some (e :: r) | none => none) = _
  cases e.a.eq2D t.a && e.b.eq2D t.b <;> cases removeFirstEdge64 t es <;> rfl
private theorem removeFirstEdge64_some_spec (target : DirectedEdge64) (es rest : List
    DirectedEdge64) (h : removeFirstEdge64 target es = some rest) : rest.length + 1 = es.length ∧
    ∃ e0 : DirectedEdge64,
    e0.a.eq2D target.a = true ∧ e0.b.eq2D target.b = true ∧
    totalL1Len64 es = totalL1Len64 rest + e0.l1Len ∧
    totalArea2Edges64 es = totalArea2Edges64 rest + e0.area2Term ∧ (∀ q2,
    totalWind2Edges64 es q2 = totalWind2Edges64 rest q2 + edgeWind2 e0.a e0.b q2) ∧ (∀ x ∈ rest,
    x ∈ es) := by
  induction es generalizing rest with
  | nil => cases h
  | cons e tail ih =>
    rw [removeFirstEdge64_cons] at h
    by_cases hm : (e.a.eq2D target.a && e.b.eq2D target.b) = true
    · rw [ite_eq_left hm] at h; injection h with hr; subst hr
      have hb := Bool.and_eq_true _ _ |>.mp hm
      exact ⟨rfl, e, hb.1, hb.2, by rw [totalL1Len64_cons, Nat.add_comm],
        by rw [totalArea2Edges64_cons, Int.add_comm],
        fun q2 => by rw [totalWind2Edges64_cons, Int.add_comm], fun _ => List.mem_cons_of_mem _⟩
    · rw [ite_eq_right hm] at h
      cases hrec : removeFirstEdge64 target tail with
      | none => rw [hrec] at h; cases h
      | some rest' =>
        rw [hrec] at h; injection h with hr; subst hr; have r := ih rest' hrec
        exact ⟨congrArg Nat.succ r.1, r.2.elim fun e0 he0 => ⟨e0, he0.1, he0.2.1,
          by rw [totalL1Len64_cons, totalL1Len64_cons, he0.2.2.1, Nat.add_assoc],
          by rw [totalArea2Edges64_cons, totalArea2Edges64_cons, he0.2.2.2.1, Int.add_assoc],
          fun q2 => by rw [totalWind2Edges64_cons, totalWind2Edges64_cons, he0.2.2.2.2.1 q2,
                           Int.add_assoc],
          fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ List.mem_cons_self ..)
            (fun hm' => List.mem_cons_of_mem _ (he0.2.2.2.2.2 x hm'))⟩⟩
private theorem removeFirstEdge64_none_spec (target : DirectedEdge64) (es : List DirectedEdge64) (h
    : removeFirstEdge64 target es = none) : ∀ e ∈ es,
    ¬ (e.a.eq2D target.a = true ∧ e.b.eq2D target.b = true) := by
  induction es with
  | nil => intro _ hm; exact nomatch hm
  | cons e tail ih =>
    rw [removeFirstEdge64_cons] at h
    by_cases hm : (e.a.eq2D target.a && e.b.eq2D target.b) = true
    · rw [ite_eq_left hm] at h; cases h
    · rw [ite_eq_right hm] at h
      cases hrec : removeFirstEdge64 target tail with
      | some _ => rw [hrec] at h; cases h
      | none =>
        exact fun x hx hb => (List.mem_cons.mp hx).elim
          (fun he => hm (by subst he; exact Bool.and_eq_true _ _ |>.mpr hb))
          (fun ht => ih hrec x ht hb)
private theorem cancelOneOpposing64_cons (e : DirectedEdge64) (es : List DirectedEdge64) :
    cancelOneOpposing64 (e :: es) =
      if e.a.eq2D e.b then (cancelOneOpposing64 es).map (e :: ·)
      else match removeFirstEdge64 e.rev es with
        | some rest => some rest | none => (cancelOneOpposing64 es).map (e :: ·) := by
  change (if e.a.eq2D e.b = true then _ else _) = _
  cases e.a.eq2D e.b <;> cases removeFirstEdge64 e.rev es <;> cases cancelOneOpposing64 es <;> rfl
private theorem cancelOneOpposing64_some_spec (es es' : List DirectedEdge64) (h :
    cancelOneOpposing64 es = some es') : es'.length + 2 = es.length ∧
    totalL1Len64 es' + 2 ≤ totalL1Len64 es ∧ totalArea2Edges64 es' = totalArea2Edges64 es ∧ (∀ q2,
    totalWind2Edges64 es' q2 = totalWind2Edges64 es q2) ∧ (∀ x ∈ es', x ∈ es) := by
  induction es generalizing es' with
  | nil => cases h
  | cons e tail ih =>
    have hmap : (cancelOneOpposing64 tail).map (e :: ·) = some es' →
        es'.length + 2 = (e :: tail).length ∧ totalL1Len64 es' + 2 ≤ totalL1Len64 (e :: tail) ∧
        totalArea2Edges64 es' = totalArea2Edges64 (e :: tail) ∧
        (∀ q2, totalWind2Edges64 es' q2 = totalWind2Edges64 (e :: tail) q2) ∧
        (∀ x ∈ es', x ∈ e :: tail) := fun hm => by
      cases hrec : cancelOneOpposing64 tail with
      | none => rw [hrec] at hm; cases hm
      | some rest =>
        rw [hrec] at hm; injection hm with heq; subst heq; have r := ih rest hrec
        exact ⟨congrArg Nat.succ r.1,
          by rw [totalL1Len64_cons, totalL1Len64_cons, Nat.add_assoc]
             exact Nat.add_le_add_left r.2.1 _,
          by rw [totalArea2Edges64_cons, totalArea2Edges64_cons, r.2.2.1],
          fun q2 => by rw [totalWind2Edges64_cons, totalWind2Edges64_cons, r.2.2.2.1 q2],
          fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ List.mem_cons_self ..)
            (fun hm => List.mem_cons_of_mem _ (r.2.2.2.2 x hm))⟩
    rw [cancelOneOpposing64_cons] at h
    by_cases hdeg : e.a.eq2D e.b = true
    · rw [ite_eq_left hdeg] at h; exact hmap h
    · rw [ite_eq_right hdeg] at h
      cases hrem : removeFirstEdge64 e.rev tail with
      | none => rw [hrem] at h; exact hmap h
      | some rest =>
        rw [hrem] at h; injection h with heq; subst heq
        have r := removeFirstEdge64_some_spec e.rev tail rest hrem
        refine ⟨congrArg Nat.succ r.1, r.2.elim fun e0 he0 => ?_⟩
        have he_l1 : 1 ≤ e.l1Len := Nat.pos_of_ne_zero fun hz => hdeg ((eq2D_iff e.a e.b).mpr (by
          unfold DirectedEdge64.l1Len at hz
          exact ⟨(i_eq_of_sub_zero (Int.natAbs_eq_zero.mp
                   (Nat.eq_zero_of_le_zero (hz ▸ Nat.le_add_right _ _)))).symm,
                 (i_eq_of_sub_zero (Int.natAbs_eq_zero.mp
                   (Nat.eq_zero_of_le_zero (hz ▸ Nat.le_add_left _ _)))).symm⟩))
        have he0_l1 : e0.l1Len = e.l1Len := by
          have p1 := (eq2D_iff e0.a e.b).mp he0.1; have p2 := (eq2D_iff e0.b e.a).mp he0.2.1
          unfold DirectedEdge64.l1Len
          rw [p1.1, p1.2, p2.1, p2.2, ← Int.neg_sub e.b.x, ← Int.neg_sub e.b.y, Int.natAbs_neg,
            Int.natAbs_neg]
        exact ⟨by rw [totalL1Len64_cons, he0.2.2.1, he0_l1, Nat.add_comm e.l1Len, Nat.add_assoc]
                  exact Nat.add_le_add_left (Nat.add_le_add he_l1 he_l1) _,
          by rw [totalArea2Edges64_cons, he0.2.2.2.1, Int.add_comm e.area2Term, Int.add_assoc,
                 area2Term_rev_cancel e0 e he0.1 he0.2.1, Int.add_zero],
          fun q2 => by rw [totalWind2Edges64_cons, he0.2.2.2.2.1 q2,
                           Int.add_comm (edgeWind2 e.a e.b q2), Int.add_assoc,
                           edgeWind2_rev_cancel e0.a e0.b e.a e.b q2 he0.1 he0.2.1, Int.add_zero],
          fun x hx => List.mem_cons_of_mem _ (he0.2.2.2.2.2 x hx)⟩
private theorem cancelOneOpposing64_none_spec (es : List DirectedEdge64) (hnd : ∀ e ∈ es,
    e.a.eq2D e.b = false) (h : cancelOneOpposing64 es = none) : NoOpposingEdges64 es := by
  refine ⟨hnd, ?_⟩; induction es with
  | nil => intro _ hm; exact nomatch hm
  | cons e tail ih =>
    have hnd_e := hnd e (List.mem_cons_self ..)
    rw [cancelOneOpposing64_cons, hnd_e, ite_eq_right Bool.false_ne_true] at h
    cases hrem : removeFirstEdge64 e.rev tail with
    | some _ => rw [hrem] at h; cases h
    | none =>
      rw [hrem] at h; cases hrec : cancelOneOpposing64 tail with
      | some _ => rw [hrec] at h; cases h
      | none =>
        have hnone := removeFirstEdge64_none_spec e.rev tail hrem
        have htail := ih (fun x hx => hnd x (List.mem_cons_of_mem _ hx)) hrec
        intro e1 h1 e2 h2 hboth
        refine (List.mem_cons.mp h1).elim (fun h1e => ?_) (fun h1t => ?_)
        · subst h1e; refine (List.mem_cons.mp h2).elim (fun h2e => ?_) (fun h2t => ?_)
          · subst h2e; rw [hboth.1] at hnd_e; cases hnd_e
          · have p1 := (eq2D_iff e1.a e2.b).mp hboth.1; have p2 := (eq2D_iff e1.b e2.a).mp hboth.2
            exact hnone e2 h2t ⟨(eq2D_iff e2.a e1.b).mpr ⟨p2.1.symm, p2.2.symm⟩,
              (eq2D_iff e2.b e1.a).mpr ⟨p1.1.symm, p1.2.symm⟩⟩
        · exact (List.mem_cons.mp h2).elim (fun h2e => by subst h2e; exact hnone e1 h1t hboth)
            (fun h2t => htail e1 h1t e2 h2t hboth)
/-- HEADLINE TRACK-A THEOREM 4 (`EliminateZeroWidthBridges` Soundness & Strict Termination). -/
theorem eliminateZeroWidthBridges_sound (es : List DirectedEdge64) : (∀ a m b q2 : Point64,
    cross2 a b m = 0 → ((a.y ≤ m.y ∧ m.y ≤ b.y) ∨ (b.y ≤ m.y ∧
    m.y ≤ a.y)) →
    (DirectedEdge64.mk a m).area2Term + (DirectedEdge64.mk m b).area2Term =
    (DirectedEdge64.mk a b).area2Term ∧ edgeWind2 a m q2 + edgeWind2 m b q2 = edgeWind2 a b q2) ∧
    (∀ p q q2 : Point64, ∀ mid1 mid2 : List Point64,
    totalArea2Edges64 (ringToEdges64 (p :: q :: (mid1 ++ q :: p :: mid2))) =
    totalArea2Edges64 (ringToEdges64 (spliceSameRing64 p q mid1 mid2).1) +
    totalArea2Edges64 (ringToEdges64 (spliceSameRing64 p q mid1 mid2).2) ∧
    totalWind2Edges64 (ringToEdges64 (p :: q :: (mid1 ++ q :: p :: mid2))) q2 =
    totalWind2Edges64 (ringToEdges64 (spliceSameRing64 p q mid1 mid2).1) q2 +
    totalWind2Edges64 (ringToEdges64 (spliceSameRing64 p q mid1 mid2).2) q2 ∧
    totalArea2Edges64 (ringToEdges64 (p :: q :: mid1)) +
    totalArea2Edges64 (ringToEdges64 (q :: p :: mid2)) =
    totalArea2Edges64 (ringToEdges64 (spliceTwoRings64 p q mid1 mid2)) ∧
    totalWind2Edges64 (ringToEdges64 (p :: q :: mid1)) q2 +
    totalWind2Edges64 (ringToEdges64 (q :: p :: mid2)) q2 =
    totalWind2Edges64 (ringToEdges64 (spliceTwoRings64 p q mid1 mid2)) q2) ∧ (∀ es1 es2,
    cancelOneOpposing64 es1 = some es2 → es2.length + 2 = es1.length ∧
    totalL1Len64 es2 + 2 ≤ totalL1Len64 es1) ∧
    totalArea2Edges64 (cancelOpposingEdges64 es) = totalArea2Edges64 es ∧ (∀ q2,
    totalWind2Edges64 (cancelOpposingEdges64 es) q2 = totalWind2Edges64 es q2) ∧
    NoOpposingEdges64 (cancelOpposingEdges64 es) := by
  have haux : ∀ (fuel : Nat) (l : List DirectedEdge64),
      l.length ≤ fuel → (∀ e ∈ l, e.a.eq2D e.b = false) →
      totalArea2Edges64 (cancelOpposingEdges64Aux fuel l) = totalArea2Edges64 l ∧
      (∀ q2, totalWind2Edges64 (cancelOpposingEdges64Aux fuel l) q2 = totalWind2Edges64 l q2) ∧
      NoOpposingEdges64 (cancelOpposingEdges64Aux fuel l) := by
    intro fuel; induction fuel with
    | zero =>
      intro l hlen _; cases l with
      | nil => exact ⟨rfl, fun _ => rfl, ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩⟩
      | cons _ _ => exact absurd hlen (Nat.not_le_of_gt (Nat.succ_pos _))
    | succ f ih =>
      intro l hlen hnd
      have hstep_eq : cancelOpposingEdges64Aux (f + 1) l =
          match cancelOneOpposing64 l with
          | some l' => cancelOpposingEdges64Aux f l' | none => l := rfl
      rw [hstep_eq]
      cases hstep : cancelOneOpposing64 l with
      | none => exact ⟨rfl, fun _ => rfl, cancelOneOpposing64_none_spec l hnd hstep⟩
      | some l' =>
        have r := cancelOneOpposing64_some_spec l l' hstep
        have hlen' :=
          Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ (l'.length + 1)) (r.1.symm ▸ hlen))
        have hrec := ih l' hlen' fun x hx => hnd x (r.2.2.2.2 x hx)
        exact ⟨hrec.1.trans r.2.2.1, fun q2 => (hrec.2.1 q2).trans (r.2.2.2.1 q2), hrec.2.2⟩
  have hfilt : ∀ (l : List DirectedEdge64), let nd := l.filter fun e => !(e.a.eq2D e.b)
      totalArea2Edges64 nd = totalArea2Edges64 l ∧
      (∀ q2, totalWind2Edges64 nd q2 = totalWind2Edges64 l q2) ∧
      (∀ e ∈ nd, e.a.eq2D e.b = false) := fun l => by
    induction l with
    | nil => exact ⟨rfl, fun _ => rfl, fun _ h => nomatch h⟩
    | cons e tail ih =>
      by_cases hdeg : e.a.eq2D e.b = true
      · simp only [List.filter_cons, hdeg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by rw [ih.1, totalArea2Edges64_cons, area2Term_zero_of_eq2D e hdeg, Int.zero_add],
          fun q2 => by rw [ih.2.1 q2, totalWind2Edges64_cons,
                           edgeWind2_zero_of_eq2D e.a e.b q2 hdeg, Int.zero_add], ih.2.2⟩
      · have hf := Bool.eq_false_iff.mpr hdeg
        simp only [List.filter_cons, hf, Bool.not_false, ↓reduceIte]
        exact ⟨by rw [totalArea2Edges64_cons, totalArea2Edges64_cons, ih.1],
          fun q2 => by rw [totalWind2Edges64_cons, totalWind2Edges64_cons, ih.2.1 q2],
          fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hf) (ih.2.2 x)⟩
  have hmain :=
    haux (es.filter fun e => !(e.a.eq2D e.b)).length (es.filter fun e => !(e.a.eq2D e.b))
    (Nat.le_refl _) (hfilt es).2.2
  exact ⟨fun a m b q2 hcol hmy =>
      ⟨area2Term_collinear_split a m b hcol, edgeWind2_collinear_split a m b q2 hcol hmy⟩,
    fun p q q2 mid1 mid2 =>
      let hspA := splice_conserves (fun a b => (a.y + b.y) * (a.x - b.x))
        (fun _ => by rw [Int.sub_self, Int.mul_zero]) area2Term_rev_raw p q mid1 mid2
      let hspW := splice_conserves (fun a b => edgeWind2 a b q2)
        (fun x => edgeWind2_zero_of_eq2D x x q2 (eq2D_refl x))
        (fun x y => edgeWind2_rev_cancel x y y x q2 (eq2D_refl x) (eq2D_refl y)) p q mid1 mid2
      ⟨hspA.1, hspW.1, hspA.2, hspW.2⟩,
    fun es1 es2 h => let r := cancelOneOpposing64_some_spec es1 es2 h; ⟨r.1, r.2.1⟩,
    hmain.1.trans (hfilt es).1,
    fun q2 => (hmain.2.1 q2).trans ((hfilt es).2.1 q2), hmain.2.2⟩

/-- PolyClipping `#24`: bbox-disjoint closed ring has identically zero winding `ringWind2`. -/
theorem bboxDisjoint_ring_zero_winding (ring : List Point64) (q2 : Point64) (hsep : (∀ p ∈ ring,
    2 * p.x < q2.x) ∨ (∀ p ∈ ring, 2 * p.x > q2.x) ∨ (∀ p ∈ ring, 2 * p.y < q2.y) ∨ (∀ p ∈ ring,
    2 * p.y > q2.y)) : ringWind2 ring q2 = 0 := by
  unfold ringWind2; by_cases hn : ring.length = 0
  · simp [hn]
  · have hpos := Nat.pos_of_ne_zero hn; rw [ite_eq_right (beq_false_of_ne hn ▸ Bool.false_ne_true)]
    have hz : (∀ i < ring.length,
      edgeWind2 ring[i]! ring[(i + 1) % ring.length]! q2 = 0) →
      (List.range ring.length).foldl (fun acc i => acc + edgeWind2 ring[i]! ring[(i +
      1) % ring.length]! q2) 0 = 0 := fun h => foldl_range_tele_eq _ (fun _ => 0) _ h
    rcases hsep with hxlt | hxgt | hylt | hygt
    · exact foldl_range_tele_eq _ (fun i => if 2 * ring[i]!.y ≤ q2.y then 0 else 1) _ fun i hi =>
        (edgeWind2_sep _ _ _).2.2.2 (hxlt _ (list_getElem_bang_mem hi)) (hxlt _
        (list_getElem_bang_mem (Nat.mod_lt _ hpos)))
    · exact hz fun i hi => (edgeWind2_sep _ _ _).2.2.1 (hxgt _ (list_getElem_bang_mem hi)) (hxgt _
        (list_getElem_bang_mem (Nat.mod_lt _ hpos)))
    · exact hz fun i hi => (edgeWind2_sep _ _ _).1 (hylt _ (list_getElem_bang_mem hi)) (hylt _
        (list_getElem_bang_mem (Nat.mod_lt _ hpos)))
    · exact hz fun i hi => (edgeWind2_sep _ _ _).2.1 (hygt _ (list_getElem_bang_mem hi)) (hygt _
        (list_getElem_bang_mem (Nat.mod_lt _ hpos)))
/-- Unconditional discharge of `hl, hr, ht, hb` for `triHalfCentroid2` in `[l, r] × [t, b]`. -/
theorem triHalfCentroid2_in_bbox (c0 c1 c2 : Point64) :
    let l := min c0.x (min c1.x c2.x); let r := max c0.x (max c1.x c2.x)
    let t := min c0.y (min c1.y c2.y); let b := max c0.y (max c1.y c2.y)
    let q2 := triHalfCentroid2 c0 c1 c2
    2 * l ≤ q2.x ∧ q2.x ≤ 2 * r ∧ 2 * t ≤ q2.y ∧ q2.y ≤ 2 * b := by
  have hr1 : ∀ x : Int, (x : Rat) = (x : Rat) / ((1 : Int) : Rat) := fun x => by
    have h1 : ((1 : Int) : Rat)⁻¹ = 1 :=
      (Rat.one_mul _).symm.trans (Rat.mul_inv_cancel _ (by decide))
    rw [Rat.div_def, h1, Rat.mul_one]
  have halg : ∀ m a b c : Int, (2 * m - 2 * a) * 3 = 2 * ((m - a) + (m - a) + (m - a)) ∧
      2 * (b - a + c - a) = 2 * ((a - a) + (b - a) + (c - a)) := fun m a b c =>
    ⟨by rw [← Int.mul_sub 2 m a, Int.mul_assoc 2, Int.mul_comm (m - a) 3, i_mul_three],
     by rw [Int.sub_self, Int.zero_add, Int.add_sub_assoc]⟩
  have h1d : ∀ a b c : Int,
      2 * min a (min b c) ≤ 2 * a + roundRat ((2 * (b - a + c - a) : Int) / (3 : Rat)) ∧
      2 * a + roundRat ((2 * (b - a + c - a) : Int) / (3 : Rat)) ≤ 2 * max a (max b c) :=
    fun a b c => by
      have hlo_i : (2 * min a (min b c) - 2 * a) * 3 ≤ 2 * (b - a + c - a) * 1 := by
        rw [Int.mul_one, (halg (min a (min b c)) a b c).1, (halg 0 a b c).2]
        exact Int.mul_le_mul_of_nonneg_left
          (Int.add_le_add (Int.add_le_add (Int.sub_le_sub_right (i_min_le_l a _) a)
            (Int.sub_le_sub_right (Int.le_trans (i_min_le_r a _) (i_min_le_l b c)) a))
            (Int.sub_le_sub_right (Int.le_trans (i_min_le_r a _) (i_min_le_r b c)) a)) (by decide)
      have hhi_i : 2 * (b - a + c - a) ≤ (2 * max a (max b c) - 2 * a) * 3 := by
        rw [(halg (max a (max b c)) a b c).1, (halg 0 a b c).2]
        exact Int.mul_le_mul_of_nonneg_left
          (Int.add_le_add (Int.add_le_add (Int.sub_le_sub_right (i_le_max_l a _) a)
            (Int.sub_le_sub_right (Int.le_trans (i_le_max_l b c) (i_le_max_r a _)) a))
            (Int.sub_le_sub_right (Int.le_trans (i_le_max_r b c) (i_le_max_r a _)) a)) (by decide)
      have hlo : ((2 * min a (min b c) - 2 * a : Int) : Rat) ≤
          ((2 * (b - a + c - a) : Int) : Rat) / ((3 : Int) : Rat) :=
        hr1 (2 * min a (min b c) - 2 * a) ▸ rat_div_le_div (by decide) (by decide) hlo_i
      have bds := roundRat_mono_bounds hlo (rat_div_le_int (by decide) hhi_i)
      have h1 := Int.add_le_add_left bds.1 (2 * a); have h2 := Int.add_le_add_left bds.2 (2 * a)
      rw [Int.add_comm (2 * a) (_ - 2 * a), Int.sub_add_cancel] at h1
      rw [Int.add_comm (2 * a) (_ - 2 * a), Int.sub_add_cancel] at h2; exact ⟨h1, h2⟩
  exact ⟨(h1d c0.x c1.x c2.x).1, (h1d c0.x c1.x c2.x).2, (h1d c0.y c1.y c2.y).1,
    (h1d c0.y c1.y c2.y).2⟩
private noncomputable def addOptInt (a b : Option Int) : Option Int :=
  match a, b with | some w, some dw => some (w + dw) | _, _ => none
/-- Faithful partial rightward-ray `#24`: `ringBBoxDisjoint` returns `some 0` (0 boundary hits). -/
theorem ringBBoxDisjoint_rightRay_zero (ring : List Point64) (l r t b : Int) (q2 : Point64) (hdisj :
    ringBBoxDisjoint ring l r t b =
    true) (hl : 2 * l ≤ q2.x) (hr : q2.x ≤ 2 * r) (ht : 2 * t ≤ q2.y) (hb : q2.y ≤ 2 * b) :
    ringWindRightRay ring q2 = some 0 := by
  have hsep := ringBBoxDisjoint_sep hdisj hl hr ht hb
  change (if ring.length == 0 then some 0 else (List.range ring.length).foldl (fun acc i =>
    addOptInt acc (addEdgeWindingRightRay ring[i]! ring[(i + 1) % ring.length]! q2)) (some 0)) =
    some 0
  by_cases hn : ring.length = 0
  · rw [ite_eq_left (beq_iff_eq.mpr hn)]
  · have hpos := Nat.pos_of_ne_zero hn; rw [ite_eq_right (beq_false_of_ne hn ▸ Bool.false_ne_true)]
    have htele : ∀ f : Nat → Int, (∀ i < ring.length,
      addEdgeWindingRightRay ring[i]! ring[(i + 1) % ring.length]! q2 =
      some (f ((i + 1) % ring.length) - f i)) →
      (List.range ring.length).foldl (fun acc i => addOptInt acc (addEdgeWindingRightRay ring[i]!
      ring[(i + 1) % ring.length]! q2))
          (some 0) = some 0 := fun f hg => by
      have hf : ∀ k ≤ ring.length, (List.range k).foldl (fun acc i =>
          addOptInt acc (addEdgeWindingRightRay ring[i]! ring[(i + 1) % ring.length]! q2))
          (some 0) = some ((List.range k).foldl (fun acc i =>
            acc + (f ((i + 1) % ring.length) - f i)) 0) := by
        intro k hk; induction k with
        | zero => rfl
        | succ m ih =>
          have hm := Nat.lt_of_succ_le hk
          rw [List.range_succ, List.foldl_append, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]; rw [ih (Nat.le_of_lt hm), hg m hm]; rfl
      rw [hf ring.length (Nat.le_refl _), foldl_range_tele_eq _ f _ fun _ _ => rfl]
    rcases hsep with hxlt | hxgt | hylt | hygt
    · exact htele (fun _ => 0) fun i hi => (addEdgeWindingRightRay_sep _ _ _).1 (hxlt _
        (list_getElem_bang_mem hi)) (hxlt _ (list_getElem_bang_mem (Nat.mod_lt _ hpos)))
    · exact htele (fun i => if 2 * ring[i]!.y ≤ q2.y then 0 else 1) fun i hi =>
        (addEdgeWindingRightRay_sep _ _ _).2.2.2 (hxgt _ (list_getElem_bang_mem hi)) (hxgt _
        (list_getElem_bang_mem (Nat.mod_lt _ hpos)))
    · exact htele (fun _ => 0) fun i hi => (addEdgeWindingRightRay_sep _ _ _).2.1 (hylt _
        (list_getElem_bang_mem hi)) (hylt _ (list_getElem_bang_mem (Nat.mod_lt _ hpos)))
    · exact htele (fun _ => 0) fun i hi => (addEdgeWindingRightRay_sep _ _ _).2.2.1 (hygt _
        (list_getElem_bang_mem hi)) (hygt _ (list_getElem_bang_mem (Nat.mod_lt _ hpos)))
/-- Assumption-free `#24` corollary discharging `hl, hr, ht, hb` from `triHalfCentroid2`. -/
theorem ringBBoxDisjoint_triHalfCentroid2 (ring : List Point64) (c0 c1 c2 : Point64) (hdisj :
    ringBBoxDisjoint ring (min c0.x (min c1.x c2.x)) (max c0.x (max c1.x c2.x)) (min c0.y (min c1.y
    c2.y)) (max c0.y (max c1.y c2.y)) = true) : ringWind2 ring (triHalfCentroid2 c0 c1 c2) = 0 ∧
    ringWindRightRay ring (triHalfCentroid2 c0 c1 c2) = some 0 := by
  have bds := triHalfCentroid2_in_bbox c0 c1 c2
  exact ⟨bboxDisjoint_ring_zero_winding ring _ (ringBBoxDisjoint_sep hdisj bds.1 bds.2.1 bds.2.2.1
    bds.2.2.2),
    ringBBoxDisjoint_rightRay_zero ring _ _ _ _ _ hdisj bds.1 bds.2.1 bds.2.2.1 bds.2.2.2⟩
/-- No-edge-entry theorem for `#24`: no edge of a bbox-disjoint ring enters `[l, r] × [t, b]`. -/
theorem bboxDisjoint_no_edge_enters_tri (ring : List Point64) (l r t b : Int)
    (hdisj : ringBBoxDisjoint ring l r t b = true)
    (i : Nat) (hi : i < ring.length) (s : Rat) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let a := ring[i]!; let bPt := ring[(i + 1) % ring.length]!
    let p := engLerpPtQ a.toPointQ bPt.toPointQ s
    ¬ ((l : Rat) ≤ p.x ∧ p.x ≤ (r : Rat) ∧ (t : Rat) ≤ p.y ∧ p.y ≤ (b : Rat)) := by
  dsimp only; intro hbox; have hpos := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have ha := list_getElem_bang_mem hi; have hb := list_getElem_bang_mem (Nat.mod_lt (i + 1) hpos)
  have hcvx_lt : ∀ {u v c : Rat},
    u < c → v < c →
    (1 - s) * u + s * v < c :=
    fun {u v c} hu hv => rat_lt_of_le_of_lt (rat_cvx_bounds hs0 hs1 u v).2 (if h : u ≤ v then
    (r_max_eq_right h).symm ▸ hv else (r_max_eq_left (Rat.le_of_lt (Rat.not_le.mp h))).symm ▸ hu)
  have hcvx_gt : ∀ {u v c : Rat},
    c < u → c < v →
    c < (1 - s) * u + s * v :=
    fun {u v c} hu hv => rat_lt_of_lt_of_le (if h : u ≤ v then (r_min_eq_left h).symm ▸ hu else
    (r_min_eq_right (Rat.le_of_lt (Rat.not_le.mp h))).symm ▸ hv) (rat_cvx_bounds hs0 hs1 u v).1
  unfold ringBBoxDisjoint at hdisj
  simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at hdisj
  dsimp only [engLerpPtQ, Point64.toPointQ] at hbox; rcases hdisj with ((h1 | h2) | h3) | h4
  · exact Rat.not_lt.mpr hbox.1 (hcvx_lt (rat_intCast_lt (h1 _ ha)) (rat_intCast_lt (h1 _ hb)))
  · exact Rat.not_lt.mpr hbox.2.1 (hcvx_gt (rat_intCast_lt (h2 _ ha)) (rat_intCast_lt (h2 _ hb)))
  · exact Rat.not_lt.mpr hbox.2.2.1 (hcvx_lt (rat_intCast_lt (h3 _ ha)) (rat_intCast_lt (h3 _ hb)))
  · exact Rat.not_lt.mpr hbox.2.2.2 (hcvx_gt (rat_intCast_lt (h4 _ ha)) (rat_intCast_lt (h4 _ hb)))
/-- Upgraded assumption-free PolyClipping `#25` theorem. -/
theorem dedupMinimaAuto_no_shared_vertex (ms : List MinimaEntry) : (dedupMinimaAuto ms).length =
    ms.length ∧
    (∀ (i j : Nat) (hi : i < (dedupMinimaAuto ms).length) (hj : j < (dedupMinimaAuto ms).length),
    i ≠ j → ¬ ((dedupMinimaAuto ms)[i].cycleId = (dedupMinimaAuto ms)[j].cycleId ∧
    (dedupMinimaAuto ms)[i].offset = (dedupMinimaAuto ms)[j].offset)) ∧
    (∀ (i : Nat) (hi : i < ms.length) (ho : i < (dedupMinimaAuto ms).length),
    (dedupMinimaAuto ms)[i].offset = ms[i].offset ∧
    (dedupMinimaAuto ms)[i].polytype = ms[i].polytype ∧
    (dedupMinimaAuto ms)[i].isOpen = ms[i].isOpen ∧
    (dedupMinimaAuto ms)[i].vertices = ms[i].vertices) := by
  have hlen : (dedupMinimaAuto ms).length = ms.length := dedupMinimaAux_length _ [] ms
  have hget : ∀ (i : Nat) (hi : i < ms.length) (ho : i < (dedupMinimaAuto ms).length),
      (dedupMinimaAuto ms)[i]'ho =
        { ms[i] with
          cycleId := clonedCycleId (autoNextFreshId ms) ms[i].cycleId
            (countMinimaKey (ms.take i) ms[i].cycleId ms[i].offset) } := fun i hi _ => by
    have h := dedupMinimaAux_getElem (autoNextFreshId ms) [] ms i hi
    rwa [show countMinimaKey [] ms[i].cycleId ms[i].offset = 0 from rfl, Nat.zero_add] at h
  have hlt_case : ∀ (i j : Nat) (hi : i < (dedupMinimaAuto ms).length)
      (hj : j < (dedupMinimaAuto ms).length), i < j →
      ¬ ((dedupMinimaAuto ms)[i].cycleId = (dedupMinimaAuto ms)[j].cycleId ∧
         (dedupMinimaAuto ms)[i].offset = (dedupMinimaAuto ms)[j].offset) := by
    intro i j hi hj hij ⟨hcid_eq, hoff_eq⟩
    have him : i < ms.length := hlen ▸ hi; have hjm : j < ms.length := hlen ▸ hj
    rw [hget i him hi, hget j hjm hj] at hcid_eq hoff_eq; dsimp only at hcid_eq hoff_eq
    have hci_lt := autoNextFreshId_gt ms _ (List.getElem_mem him)
    have hcj_lt := autoNextFreshId_gt ms _ (List.getElem_mem hjm)
    generalize hI : countMinimaKey (ms.take i) ms[i].cycleId ms[i].offset = occI at hcid_eq
    generalize hJ : countMinimaKey (ms.take j) ms[j].cycleId ms[j].offset = occJ at hcid_eq
    unfold clonedCycleId at hcid_eq; by_cases hi0 : occI = 0 <;> by_cases hj0 : occJ = 0
    · simp only [hi0, hj0, beq_self_eq_true, ↓reduceIte] at hcid_eq
      have hs := countMinimaKey_take_lt hij hjm hcid_eq hoff_eq
      have hI' : countMinimaKey (ms.take i) ms[j].cycleId ms[j].offset = occI := by
        rw [← hcid_eq, ← hoff_eq]; exact hI
      rw [hI', hJ, hi0, hj0] at hs; exact Nat.lt_irrefl 0 hs
    · simp only [hi0, beq_false_of_ne hj0, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte] at hcid_eq; exact Nat.not_le_of_gt hci_lt (hcid_eq ▸ Nat.le_add_right _ _)
    · simp only [beq_false_of_ne hi0, hj0, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte] at hcid_eq; exact Nat.not_le_of_gt hcj_lt (hcid_eq.symm ▸ Nat.le_add_right _ _)
    · simp only [beq_false_of_ne hi0, beq_false_of_ne hj0, Bool.false_eq_true,
        ↓reduceIte] at hcid_eq; have pair := cantorPair_inj (Nat.add_left_cancel hcid_eq)
      have hs := countMinimaKey_take_lt hij hjm pair.1 hoff_eq
      have hI' : countMinimaKey (ms.take i) ms[j].cycleId ms[j].offset = occI := by
        rw [← pair.1, ← hoff_eq]; exact hI
      rw [hI', hJ, pair.2] at hs; exact Nat.lt_irrefl _ hs
  exact ⟨hlen, fun i j hi hj hne hboth => if hij : i < j then hlt_case i j hi hj hij hboth
      else hlt_case j i hj hi (Nat.lt_of_le_of_ne (Nat.not_lt.mp hij) (Ne.symm hne))
        ⟨hboth.1.symm, hboth.2.symm⟩,
    fun i hi ho => by rw [hget i hi ho]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
/-- Specification of overflow-safe Euclidean division by 3 of `s0 + s1 + s2`. -/
theorem div3Floor_spec (s0 s1 s2 : Int) :
    let (q, r) := div3Floor s0 s1 s2; s0 + s1 + s2 = 3 * q + r ∧ 0 ≤ r ∧ r < 3 := by
  unfold div3Floor; dsimp only
  refine ⟨?_, Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hadd3 : ∀ q0 r0 q1 r1 q2 r2 : Int,
      (3 * q0 + r0) + (3 * q1 + r1) + (3 * q2 + r2) = 3 * (q0 + q1 + q2) + (r0 + r1 + r2) :=
    fun _ _ _ _ _ _ => by simp only [Int.mul_add, Int.add_assoc, Int.add_left_comm]
  conv => lhs; rw [← Int.mul_ediv_add_emod s0 3, ← Int.mul_ediv_add_emod s1 3,
                   ← Int.mul_ediv_add_emod s2 3, hadd3]
          arg 2; rw [← Int.mul_ediv_add_emod (s0 % 3 + s1 % 3 + s2 % 3) 3]
  rw [← Int.add_assoc, ← Int.mul_add]
private theorem centroid3_sum_alg (ax ay bx by_ x0 y0 x1 y1 x2 y2 : Int) :
    (bx - ax) * (y0 + y1 + y2 - 3 * ay) - (by_ - ay) * (x0 + x1 + x2 - 3 * ax) =
      ((bx - ax) * (y0 - by_) - (by_ - ay) * (x0 - bx)) +
      ((bx - ax) * (y1 - by_) - (by_ - ay) * (x1 - bx)) +
      ((bx - ax) * (y2 - by_) - (by_ - ay) * (x2 - bx)) := by grind
private theorem centroid3_qr_alg (ax ay bx by_ qx rx qy ry : Int) : (bx - ax) * (3 * qy +
    ry - 3 * ay) - (by_ - ay) * (3 * qx + rx - 3 * ax) =
    3 * ((bx - ax) * (qy - by_) - (by_ - ay) * (qx - bx)) + (bx - ax) * ry - (by_ - ay) * rx := by
  grind
/-- Exact centroid cross-product identities linking `div3Floor` and `crossCentroid3`. -/
theorem crossCentroid3_eq_sum (a b c0 c1 c2 : Point64) :
    let (qx, rx) := div3Floor c0.x c1.x c2.x; let (qy, ry) := div3Floor c0.y c1.y c2.y
    crossCentroid3 a b c0 c1 c2 = cross2 a b c0 + cross2 a b c1 + cross2 a b c2 ∧
    crossCentroid3 a b c0 c1 c2 =
      3 * cross2 a b ⟨qx, qy, 0⟩ + (b.x - a.x) * ry - (b.y - a.y) * rx := by
  have hx := (div3Floor_spec c0.x c1.x c2.x).1; have hy := (div3Floor_spec c0.y c1.y c2.y).1
  dsimp only at hx hy ⊢
  refine ⟨centroid3_sum_alg a.x a.y b.x b.y c0.x c0.y c1.x c1.y c2.x c2.y, ?_⟩
  unfold crossCentroid3 cross2; dsimp only; rw [hx, hy]
  exact centroid3_qr_alg a.x a.y b.x b.y _ _ _ _
private theorem cross2_cycle_alg (x0 y0 x1 y1 x2 y2 : Int) :
    (x2 - x1) * (y0 - y2) - (y2 - y1) * (x0 - x2) =
      (x1 - x0) * (y2 - y1) - (y1 - y0) * (x2 - x1) := by grind
/-- For ANY non-degenerate triangle `(c0, c1, c2)`, all 3 centroid cross products equal `cross2`. -/
theorem centroid3_strictly_inside_triangle (c0 c1 c2 : Point64) (hnd : cross2 c0 c1 c2 ≠ 0) :
    crossCentroid3 c0 c1 c0 c1 c2 = cross2 c0 c1 c2 ∧
    crossCentroid3 c1 c2 c0 c1 c2 = cross2 c0 c1 c2 ∧
    crossCentroid3 c2 c0 c0 c1 c2 = cross2 c0 c1 c2 ∧ crossCentroid3 c0 c1 c0 c1 c2 ≠ 0 ∧
    crossCentroid3 c1 c2 c0 c1 c2 ≠ 0 ∧ crossCentroid3 c2 c0 c0 c1 c2 ≠ 0 := by
  have hza : ∀ a b : Point64, cross2 a b a = 0 := fun a b => by
    unfold cross2; rw [← Int.neg_sub b.y a.y, ← Int.neg_sub b.x a.x, Int.mul_neg, Int.mul_neg,
      Int.mul_comm (b.x - a.x), Int.sub_self]
  have hzb : ∀ a b : Point64, cross2 a b b = 0 := fun a b => by
    unfold cross2; rw [Int.sub_self, Int.mul_zero, Int.sub_self, Int.mul_zero, Int.sub_self]
  have h01 : crossCentroid3 c0 c1 c0 c1 c2 = cross2 c0 c1 c2 := by
    rw [(crossCentroid3_eq_sum c0 c1 c0 c1 c2).1, hza, hzb, Int.zero_add, Int.zero_add]
  have h12 : crossCentroid3 c1 c2 c0 c1 c2 = cross2 c0 c1 c2 := by
    rw [(crossCentroid3_eq_sum c1 c2 c0 c1 c2).1, hza, hzb, Int.add_zero, Int.add_zero]
    exact cross2_cycle_alg c0.x c0.y c1.x c1.y c2.x c2.y
  have h20 : crossCentroid3 c2 c0 c0 c1 c2 = cross2 c0 c1 c2 := by
    rw [(crossCentroid3_eq_sum c2 c0 c0 c1 c2).1, hza, hzb, Int.zero_add, Int.add_zero]
    exact (cross2_cycle_alg c1.x c1.y c2.x c2.y c0.x c0.y).trans (cross2_cycle_alg c0.x c0.y c1.x
      c1.y c2.x c2.y)
  exact ⟨h01, h12, h20, h01 ▸ hnd, h12 ▸ hnd, h20 ▸ hnd⟩
/-- Concrete PolyClipping `#27` witness (0 axioms, kernel reduction). -/
theorem issue27_halfUnit_fails_centroid3_succeeds :
    let c0 : Point64 := ⟨0, 0, 0⟩; let c1 : Point64 := ⟨1, 0, 0⟩; let c2 : Point64 := ⟨0, 1, 0⟩
    roundRat ((2 : Rat) / 3) = 1 ∧ cross2 ⟨2, 0, 0⟩ ⟨0, 2, 0⟩ ⟨1, 1, 0⟩ = 0 ∧
    crossCentroid3 c0 c1 c0 c1 c2 = 1 ∧ crossCentroid3 c1 c2 c0 c1 c2 = 1 ∧
    crossCentroid3 c2 c0 c0 c1 c2 = 1 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  rw [show ((2 : Rat) / 3) = mkRat 2 3 by rw [Rat.mkRat_eq_div]; rfl]; decide
/-- Soundness of `crossesInteriorTri` (`clipper.engine.cpp:2237-2251`). -/
theorem crossesInteriorTri_sound (c0 c1 c2 pa pb : Point64)
    (hnd : cross2 c0 c1 c2 ≠ 0) (hpa_ne : pa.eq2D pb = false)
    (hfalse : crossesInteriorTri c0 c1 c2 pa pb = false) (s : Rat) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let p := engLerpPtQ pa.toPointQ pb.toPointQ s
    let sgn := ((triSign (cross2 c0 c1 c2) : Int) : Rat)
    ¬ (0 < sgn * crossQ c0.toPointQ c1.toPointQ p ∧ 0 < sgn * crossQ c1.toPointQ c2.toPointQ p ∧
       0 < sgn * crossQ c2.toPointQ c0.toPointQ p) := by
  dsimp only; intro hc; have hc0 := hc.1; have hc1 := hc.2.1; have hc2 := hc.2.2
  unfold crossesInteriorTri at hfalse; simp only [hpa_ne, Bool.false_eq_true, ↓reduceIte] at hfalse
  have hle_side : ∀ x y : Int, y ≠ 0 → triSign x ≠ triSign y →
      ((triSign y : Int) : Rat) * (x : Rat) ≤ 0 := fun x y hy hx => by
    rw [← Rat.intCast_mul]; refine rat_intCast_le ?_; unfold triSign at hx ⊢
    by_cases hA : y > 0
    · rw [ite_eq_left hA] at hx ⊢; by_cases hC : x > 0
      · rw [ite_eq_left hC] at hx; exact absurd rfl hx
      · rw [Int.one_mul]; exact Int.not_lt.mp hC
    · have hB := i_lt_of_le_ne (Int.not_lt.mp hA) hy; rw [ite_eq_right hA, ite_eq_left hB] at hx ⊢
      by_cases hD : x < 0
      · rw [ite_eq_right (Int.not_lt.mpr (Int.le_of_lt hD)), ite_eq_left hD] at hx
        exact absurd rfl hx
      · rw [Int.neg_mul, Int.one_mul]; exact Int.neg_nonpos_of_nonneg (Int.not_lt.mp hD)
  have hno_sep : ∀ u v : Point64,
      0 < ((triSign (cross2 c0 c1 c2) : Int) : Rat) *
        crossQ u.toPointQ v.toPointQ (engLerpPtQ pa.toPointQ pb.toPointQ s) →
      ¬ ((crossProductSign64 u v pa != crossProductSign64 c0 c1 c2 &&
          crossProductSign64 u v pb != crossProductSign64 c0 c1 c2) = true) := by
    intro u v hpos hsep
    have hlin : crossQ u.toPointQ v.toPointQ (engLerpPtQ pa.toPointQ pb.toPointQ s) =
        (1 - s) * (cross2 u v pa : Rat) + s * (cross2 u v pb : Rat) := by
      unfold crossQ engLerpPtQ Point64.toPointQ cross2
      simp only [Rat.intCast_sub, Rat.intCast_mul]; exact crossQ_lerp_alg _ _ _ _ _ _ _ _ _
    rw [hlin] at hpos; have p := Bool.and_eq_true _ _ |>.mp hsep
    have h1 : triSign (cross2 u v pa) ≠ triSign (cross2 c0 c1 c2) := by
      rw [← crossProductSign64_exact, ← crossProductSign64_exact]; exact bne_iff_ne.mp p.1
    have h2 : triSign (cross2 u v pb) ≠ triSign (cross2 c0 c1 c2) := by
      rw [← crossProductSign64_exact, ← crossProductSign64_exact]; exact bne_iff_ne.mp p.2
    have hm1 :=
      rat_mul_le_mul_of_nonneg_left (hle_side _ _ hnd h1) ((Rat.le_iff_sub_nonneg _ _).mp hs1)
    have hm2 := rat_mul_le_mul_of_nonneg_left (hle_side _ _ hnd h2) hs0
    rw [Rat.mul_zero] at hm1 hm2; have hcomb := rat_add_le_add hm1 hm2; rw [Rat.add_zero] at hcomb
    have hdist : ∀ t a b : Rat, (1 - s) * (t * a) + s * (t * b) = t * ((1 - s) * a + s * b) :=
      fun t a b => by rw [Rat.mul_add, ← Rat.mul_assoc, Rat.mul_comm (1 - s), Rat.mul_assoc,
        ← Rat.mul_assoc s, Rat.mul_comm s, Rat.mul_assoc]
    rw [hdist] at hcomb; exact Rat.not_lt.mpr hcomb hpos
  simp only [Bool.eq_false_iff.mpr (hno_sep c0 c1 hc0), Bool.eq_false_iff.mpr (hno_sep c1 c2 hc1),
    Bool.eq_false_iff.mpr (hno_sep c2 c0 hc2), Bool.or_self, Bool.false_eq_true,
    ↓reduceIte] at hfalse
  rw [crossProductSign64_exact, crossProductSign64_exact, crossProductSign64_exact] at hfalse
  have hnot0 : ¬ (cross2 pa pb c0 = 0 ∧ cross2 pa pb c1 = 0 ∧ cross2 pa pb c2 = 0) := fun hz => by
    have cd := collinear3_id pa.x pa.y pb.x pb.y c0.x c0.y c1.x c1.y c2.x c2.y
    have cx := cd.1; have cy := cd.2; dsimp only at cx cy; unfold cross2 at hz
    rw [hz.1, hz.2.1, hz.2.2, Int.sub_self, Int.mul_zero, Int.mul_zero, Int.sub_self] at cx cy
    have hx := (i_eq_of_sub_zero ((Int.mul_eq_zero.mp cx.symm).resolve_right hnd)).symm
    have hy := (i_eq_of_sub_zero ((Int.mul_eq_zero.mp cy.symm).resolve_right hnd)).symm
    rw [(eq2D_iff pa pb).mpr ⟨hx, hy⟩] at hpa_ne; cases hpa_ne
  have hb0 : crossQ c1.toPointQ c2.toPointQ (engLerpPtQ pa.toPointQ pb.toPointQ s) *
        (cross2 pa pb c0 : Rat) +
      crossQ c2.toPointQ c0.toPointQ (engLerpPtQ pa.toPointQ pb.toPointQ s) *
        (cross2 pa pb c1 : Rat) +
      crossQ c0.toPointQ c1.toPointQ (engLerpPtQ pa.toPointQ pb.toPointQ s) *
        (cross2 pa pb c2 : Rat) = 0 := by
    unfold crossQ engLerpPtQ Point64.toPointQ cross2
    simp only [Rat.intCast_sub, Rat.intCast_mul]; exact cross_bary_alg _ _ _ _ _ _ _ _ _ _ _
  have hbar : ((triSign (cross2 c0 c1 c2) : Int) : Rat) *
        crossQ c1.toPointQ c2.toPointQ (engLerpPtQ pa.toPointQ pb.toPointQ s) *
          (cross2 pa pb c0 : Rat) +
      ((triSign (cross2 c0 c1 c2) : Int) : Rat) *
        crossQ c2.toPointQ c0.toPointQ (engLerpPtQ pa.toPointQ pb.toPointQ s) *
          (cross2 pa pb c1 : Rat) +
      ((triSign (cross2 c0 c1 c2) : Int) : Rat) *
        crossQ c0.toPointQ c1.toPointQ (engLerpPtQ pa.toPointQ pb.toPointQ s) *
          (cross2 pa pb c2 : Rat) = 0 := by
    simp only [Rat.mul_assoc]; rw [← Rat.mul_add, ← Rat.mul_add, hb0, Rat.mul_zero]
  have hsg : ∀ x : Int, ((triSign x < 0) ↔ x < 0) ∧ ((triSign x > 0) ↔ x > 0) := fun x => by
    unfold triSign; by_cases hp : x > 0
    · rw [ite_eq_left hp]; exact ⟨⟨fun h => absurd h (by decide),
        fun h => absurd h (Int.not_lt.mpr (Int.le_of_lt hp))⟩, ⟨fun _ => hp, fun _ => by decide⟩⟩
    · rw [ite_eq_right hp]; by_cases hn : x < 0
      · rw [ite_eq_left hn]; exact ⟨⟨fun _ => hn, fun _ => by decide⟩,
          ⟨fun h => absurd h (by decide), fun h => absurd h hp⟩⟩
      · rw [ite_eq_right hn]; exact ⟨⟨fun h => absurd h (by decide), fun h => absurd h hn⟩,
          ⟨fun h => absurd h (by decide), fun h => absurd h hp⟩⟩
  by_cases hA : cross2 pa pb c0 < 0 ∨ cross2 pa pb c1 < 0 ∨ cross2 pa pb c2 < 0
  · by_cases hB : cross2 pa pb c0 > 0 ∨ cross2 pa pb c1 > 0 ∨ cross2 pa pb c2 > 0
    · have h1 : (decide (triSign (cross2 pa pb c0) < 0) || decide (triSign (cross2 pa pb c1) < 0) ||
          decide (triSign (cross2 pa pb c2) < 0)) = true := by
        simp only [Bool.or_eq_true, Bool.or_assoc, decide_eq_true_eq, (hsg _).1]; exact hA
      have h2 : (decide (triSign (cross2 pa pb c0) > 0) || decide (triSign (cross2 pa pb c1) > 0) ||
          decide (triSign (cross2 pa pb c2) > 0)) = true := by
        simp only [Bool.or_eq_true, Bool.or_assoc, decide_eq_true_eq, (hsg _).2]; exact hB
      rw [h1, h2] at hfalse; cases hfalse
    · have hn : ∀ z : Int, ¬(z > 0) → (0 : Rat) ≤ -(z : Rat) := fun z hz => by
        rw [← Rat.intCast_neg]; exact rat_intCast_le (Int.neg_nonneg_of_nonpos (Int.not_lt.mp hz))
      have hp : ∀ z : Int, z < 0 → (0 : Rat) < -(z : Rat) := fun z hz => by
        rw [← Rat.intCast_neg]; exact Rat.intCast_pos.mpr (Int.neg_pos.mpr hz)
      have hpos :=
        rat_pos_comb3 hc1 hc2 hc0 (hn _ fun h => hB (Or.inl h)) (hn _ fun h => hB (Or.inr (Or.inl
        h))) (hn _ fun h => hB (Or.inr (Or.inr h))) (hA.elim (Or.inl ∘ hp _) fun h => Or.inr (h.elim
        (Or.inl ∘ hp _) (Or.inr ∘ hp _)))
      rw [Rat.mul_neg, Rat.mul_neg, Rat.mul_neg, ← Rat.neg_add, ← Rat.neg_add, hbar] at hpos
      exact Rat.lt_irrefl hpos
  · have g0 := Int.not_lt.mp fun h => hA (Or.inl h)
    have g1 := Int.not_lt.mp fun h => hA (Or.inr (Or.inl h))
    have g2 := Int.not_lt.mp fun h => hA (Or.inr (Or.inr h))
    have hor : 0 < cross2 pa pb c0 ∨ 0 < cross2 pa pb c1 ∨
      0 < cross2 pa pb c2 :=
      Classical.byContradiction fun hn => hnot0 ⟨Int.le_antisymm (Int.not_lt.mp fun h => hn (Or.inl
      h)) g0, Int.le_antisymm (Int.not_lt.mp fun h => hn (Or.inr (Or.inl h))) g1,
      Int.le_antisymm (Int.not_lt.mp fun h => hn (Or.inr (Or.inr h))) g2⟩
    have hpos :=
      rat_pos_comb3 hc1 hc2 hc0 (rat_intCast_le g0) (rat_intCast_le g1) (rat_intCast_le g2)
      (hor.elim (Or.inl ∘ Rat.intCast_pos.mpr) fun h => Or.inr (h.elim (Or.inl ∘
      Rat.intCast_pos.mpr) (Or.inr ∘ Rat.intCast_pos.mpr)))
    rw [hbar] at hpos; exact Rat.lt_irrefl hpos

end
end LeanQbe.T.Examples.Clipper2.Proofs
