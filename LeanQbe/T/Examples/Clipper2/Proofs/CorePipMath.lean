/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.CorePipMath: Machine-checked `PointInPolygon` correctness
  proofs for `LeanQbe.T.Examples.Clipper2.Ref.Core` (complementing
  `LeanQbe.T.Examples.Clipper2.Proofs.CoreMath`).
  Pure Lean 4 (`Init` only), zero `sorry`s, zero extra axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Pure `Nat`/`Int`/`Bool` Micro-Kit -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem d_false {p : Prop} [Decidable p] (h : decide p = false) : ¬p := of_decide_eq_false h
private theorem n_lt_of_sub_succ {a b k : Nat} (h : b - a = k + 1) : a < b :=
  Nat.sub_pos_iff_lt.mp (h ▸ Nat.succ_pos k)
private theorem n_eq_of_le_sub_zero {a b : Nat} (hle : a ≤ b) (h : b - a = 0) : a = b :=
  Nat.le_antisymm hle (Nat.sub_eq_zero_iff_le.mp h)
private theorem n_sub_succ_eq {a b k : Nat} (h : b - a = k + 1) : b - (a + 1) = k := by
  rw [Nat.sub_add_eq, h]; rfl
private theorem n_sub_succ_add1 {m r : Nat} (h : r + 1 ≤ m) : m - r = m - (r + 1) + 1 := by
  rw [Nat.sub_add_eq]
  exact (Nat.sub_add_cancel (Nat.le_sub_of_add_le' (Nat.add_comm r 1 ▸ h))).symm
private theorem n_add1_comm (a b : Nat) : a + (b + 1) = a + 1 + b := by
  rw [Nat.add_comm b 1, Nat.add_assoc]
private theorem n_mod_add1 (first k n : Nat) :
    ((first + k) % n + 1) % n = (first + 1 + k) % n := by
  rw [Nat.add_mod ((first + k) % n) 1 n, Nat.mod_mod, ← Nat.add_mod (first + k) 1 n,
    Nat.add_assoc first k 1, n_add1_comm]
private theorem n_add_mod_shift_eq {first i n : Nat} (hn : 0 < n) (hi : i < n) :
    (first + (i + n - first % n) % n) % n = i := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hle : first % n ≤ n := Nat.le_of_lt (Nat.mod_lt first hn)
  have hdm : first = n * (first / n) + first % n := (Nat.div_add_mod first n).symm
  have hmul : (first / n + 1) * n = n * (first / n) + n := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  have h1 : first + (i + n - first % n) = (first / n + 1) * n + i := by
    rw [hmul, Nat.add_sub_assoc hle, ← Nat.add_assoc, Nat.add_comm first i, Nat.add_assoc i first,
      Nat.add_comm i]
    congr 1; conv => lhs; arg 1; rw [hdm]
    rw [Nat.add_assoc, Nat.add_comm (first % n) (n - first % n), Nat.sub_add_cancel hle]
  rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
private theorem n_last_idx {first n : Nat} (hn : 1 ≤ n) (hf : first < n) :
    (first + 1 + (n - 1)) % n = first := by
  have h : first + 1 + (n - 1) = n + first := by
    rw [Nat.add_assoc, Nat.add_comm 1 (n - 1), Nat.sub_add_cancel hn, Nat.add_comm]
  rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt hf]
private theorem i_lt_of_le_ne {a b : Int} (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  (Int.lt_or_eq_of_le h1).elim id (fun e => absurd e h2)
private theorem i_sub_neg {a b : Int} (h : a < b) : a - b < 0 := by
  rw [← Int.neg_sub b a]; exact Int.neg_neg_of_pos (Int.sub_pos.mpr h)
private theorem i_sub_nonpos {a b : Int} (h : a ≤ b) : a - b ≤ 0 := by
  rw [← Int.neg_sub b a]; exact Int.neg_nonpos_of_nonneg (Int.sub_nonneg.mpr h)
private theorem i_min_le_l (a b : Int) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact Int.le_refl _
  · rw [ite_eq_right h]; exact Int.le_of_lt (Int.not_le.mp h)
private theorem i_min_le_r (a b : Int) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact Int.le_refl _
private theorem i_le_max_l (a b : Int) : a ≤ max a b := by
  change a ≤ (if a ≤ b then b else a)
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact Int.le_refl _
private theorem i_le_max_r (a b : Int) : b ≤ max a b := by
  change b ≤ (if a ≤ b then b else a)
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact Int.le_refl _
  · rw [ite_eq_right h]; exact Int.le_of_lt (Int.not_le.mp h)
private theorem i_not_min_le {a b x : Int} (ha : x < a) (hb : x < b) : ¬(min a b ≤ x) := by
  change ¬((if a ≤ b then a else b) ≤ x)
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact Int.not_le.mpr ha
  · rw [ite_eq_right h]; exact Int.not_le.mpr hb
private theorem i_not_le_max {a b x : Int} (ha : a < x) (hb : b < x) : ¬(x ≤ max a b) := by
  change ¬(x ≤ (if a ≤ b then b else a))
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact Int.not_le.mpr hb
  · rw [ite_eq_right h]; exact Int.not_le.mpr ha
private theorem i_min_le_of_le {a b x : Int} (h : a ≤ x ∨ b ≤ x) : min a b ≤ x :=
  h.elim (Int.le_trans (i_min_le_l a b)) (Int.le_trans (i_min_le_r a b))
private theorem i_le_max_of_le {a b x : Int} (h : x ≤ a ∨ x ≤ b) : x ≤ max a b :=
  h.elim (fun h => Int.le_trans h (i_le_max_l a b)) (fun h => Int.le_trans h (i_le_max_r a b))
private theorem i_not_box_sides {a b x : Int} (h : ¬(min a b ≤ x ∧ x ≤ max a b)) :
    (x < a ∧ x < b) ∨ (x > a ∧ x > b) := by
  by_cases h1 : x < a
  · by_cases h2 : x < b
    · exact Or.inl ⟨h1, h2⟩
    · exact absurd ⟨i_min_le_of_le (Or.inr (Int.not_lt.mp h2)),
        i_le_max_of_le (Or.inl (Int.le_of_lt h1))⟩ h
  · by_cases h2 : x > b
    · by_cases h3 : x > a
      · exact Or.inr ⟨h3, h2⟩
      · exact absurd ⟨i_min_le_of_le (Or.inl (Int.not_lt.mp h1)),
          i_le_max_of_le (Or.inl (Int.not_lt.mp h3))⟩ h
    · exact absurd ⟨i_min_le_of_le (Or.inl (Int.not_lt.mp h1)),
        i_le_max_of_le (Or.inr (Int.not_lt.mp h2))⟩ h
private theorem i_and_lt_false {a b c : Int} (h : ¬(a < b ∧ a < c)) :
    (decide (a < b) && decide (a < c)) = false := by
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Classical.byContradiction fun hn => h ⟨Classical.byContradiction fun h1 => hn (Or.inl h1),
    Classical.byContradiction fun h2 => hn (Or.inr h2)⟩
private theorem i_and_gt_false {a b c : Int} (h : ¬(a > b ∧ a > c)) :
    (decide (a > b) && decide (a > c)) = false := by
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Classical.byContradiction fun hn => h ⟨Classical.byContradiction fun h1 => hn (Or.inl h1),
    Classical.byContradiction fun h2 => hn (Or.inr h2)⟩
private theorem i_add_pos_nn {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h1 : 0 + b < a + b ∨ 0 + b = a + b :=
    (Int.lt_or_eq_of_le ha).elim (fun h => Or.inl (Int.add_lt_add_right h b))
      (fun e => Or.inr (congrArg (· + b) e))
  rw [Int.zero_add] at h1; exact h1.elim (Int.lt_trans hb) (fun e => e ▸ hb)
private theorem triSign_eq_zero {z : Int} (h : triSign z = 0) : z = 0 := by
  unfold triSign at h
  by_cases hp : z > 0
  · rw [ite_eq_left hp] at h; exact absurd h (d_false rfl)
  · rw [ite_eq_right hp] at h
    by_cases hn : z < 0
    · rw [ite_eq_left hn] at h; exact absurd h (d_false rfl)
    · exact Int.le_antisymm (Int.not_lt.mp hp) (Int.not_lt.mp hn)
private theorem i_neg_add_self (c : Int) : -c + c = 0 := by
  rw [Int.add_comm, ← Int.sub_eq_add_neg, Int.sub_self]
private theorem i_sub_sub_cancel (a b c : Int) : (a - c) - (b - c) = a - b := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
    Int.add_assoc a (-c), Int.add_left_comm (-c) (-b) c, i_neg_add_self, Int.add_zero,
    ← Int.sub_eq_add_neg]
private theorem i_sub_add_sub (a b c : Int) : (a - c) + (c - b) = a - b := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, ← Int.add_assoc (-c) c (-b),
    i_neg_add_self, Int.zero_add, ← Int.sub_eq_add_neg]
private theorem cross2_decomp_pos (prev curr pt : Point64) :
    cross2 prev curr pt =
    (curr.x - pt.x) * (pt.y - prev.y) + (prev.x - pt.x) * (curr.y - pt.y) := by
  unfold cross2
  have h1 : curr.x - prev.x = (curr.x - pt.x) - (prev.x - pt.x) := (i_sub_sub_cancel _ _ _).symm
  have h2 : curr.y - prev.y = (curr.y - pt.y) + (pt.y - prev.y) := (i_sub_add_sub _ _ _).symm
  have h3 : pt.y - curr.y = -(curr.y - pt.y) := (Int.neg_sub curr.y pt.y).symm
  have h4 : pt.x - curr.x = -(curr.x - pt.x) := (Int.neg_sub curr.x pt.x).symm
  rw [h1, h2, h3, h4, Int.sub_mul, Int.mul_neg, Int.mul_neg, Int.sub_neg,
    Int.mul_neg, Int.sub_neg, Int.add_mul, Int.mul_comm (curr.y - pt.y),
    Int.mul_comm (pt.y - prev.y), Int.add_comm (-(_)) _, Int.add_assoc,
    ← Int.add_assoc (-(_)) _, i_neg_add_self, Int.zero_add, Int.add_comm]
private theorem cross2_decomp_neg (prev curr pt : Point64) :
    cross2 prev curr pt =
    -((curr.x - pt.x) * (prev.y - pt.y) + (prev.x - pt.x) * (pt.y - curr.y)) := by
  rw [cross2_decomp_pos, ← Int.neg_sub pt.y prev.y, ← Int.neg_sub curr.y pt.y,
    Int.mul_neg, Int.mul_neg, ← Int.neg_add, Int.neg_neg]
private theorem cross2_decomp_rneg (prev curr pt : Point64) :
    cross2 prev curr pt =
    -((pt.x - curr.x) * (pt.y - prev.y) + (pt.x - prev.x) * (curr.y - pt.y)) := by
  rw [cross2_decomp_pos, ← Int.neg_sub curr.x pt.x, ← Int.neg_sub prev.x pt.x,
    Int.neg_mul, Int.neg_mul, ← Int.neg_add, Int.neg_neg]
private theorem cross2_decomp_rpos (prev curr pt : Point64) :
    cross2 prev curr pt =
    (pt.x - curr.x) * (prev.y - pt.y) + (pt.x - prev.x) * (pt.y - curr.y) := by
  rw [cross2_decomp_pos, ← Int.neg_sub curr.x pt.x, ← Int.neg_sub prev.x pt.x,
    ← Int.neg_sub pt.y prev.y, ← Int.neg_sub curr.y pt.y, Int.neg_mul_neg, Int.neg_mul_neg]
private theorem cross2_eq_y_prev {prev curr pt : Point64} (h : prev.y = pt.y) :
    cross2 prev curr pt = (pt.y - curr.y) * (pt.x - prev.x) := by
  rw [cross2_decomp_rpos, h, Int.sub_self, Int.mul_zero, Int.zero_add, Int.mul_comm]
private theorem cross2_eq_y_curr {prev curr pt : Point64} (h : curr.y = pt.y) :
    cross2 prev curr pt = (curr.y - prev.y) * (curr.x - pt.x) := by
  rw [cross2_decomp_pos, h, Int.sub_self, Int.mul_zero, Int.add_zero, Int.mul_comm]

private theorem pip_left_sign {pt prev curr : Point64} {isAbove : Bool}
    (hprev : if isAbove then prev.y ≤ pt.y else prev.y ≥ pt.y)
    (hcurr : if isAbove then curr.y > pt.y else curr.y < pt.y)
    (h1 : pt.x < curr.x) (h2 : pt.x < prev.x) :
    (isAbove = true → cross2 prev curr pt > 0) ∧
    (isAbove = false → cross2 prev curr pt < 0) := by
  constructor
  · intro ht; subst ht; simp only [↓reduceIte] at hprev hcurr
    rw [cross2_decomp_pos]
    exact i_add_pos_nn
      (Int.mul_nonneg (Int.le_of_lt (Int.sub_pos.mpr h1)) (Int.sub_nonneg.mpr hprev))
      (Int.mul_pos (Int.sub_pos.mpr h2) (Int.sub_pos.mpr hcurr))
  · intro hf; subst hf; simp only [Bool.false_eq_true, ↓reduceIte] at hprev hcurr
    rw [cross2_decomp_neg]
    exact Int.neg_neg_of_pos (i_add_pos_nn
      (Int.mul_nonneg (Int.le_of_lt (Int.sub_pos.mpr h1)) (Int.sub_nonneg.mpr hprev))
      (Int.mul_pos (Int.sub_pos.mpr h2) (Int.sub_pos.mpr hcurr)))

private theorem pip_right_sign {pt prev curr : Point64} {isAbove : Bool}
    (hprev : if isAbove then prev.y ≤ pt.y else prev.y ≥ pt.y)
    (hcurr : if isAbove then curr.y > pt.y else curr.y < pt.y)
    (h1 : pt.x > prev.x) (h2 : pt.x > curr.x) :
    (isAbove = true → cross2 prev curr pt < 0) ∧
    (isAbove = false → cross2 prev curr pt > 0) := by
  constructor
  · intro ht; subst ht; simp only [↓reduceIte] at hprev hcurr
    rw [cross2_decomp_rneg]
    exact Int.neg_neg_of_pos (i_add_pos_nn
      (Int.mul_nonneg (Int.le_of_lt (Int.sub_pos.mpr h2)) (Int.sub_nonneg.mpr hprev))
      (Int.mul_pos (Int.sub_pos.mpr h1) (Int.sub_pos.mpr hcurr)))
  · intro hf; subst hf; simp only [Bool.false_eq_true, ↓reduceIte] at hprev hcurr
    rw [cross2_decomp_rpos]
    exact i_add_pos_nn
      (Int.mul_nonneg (Int.le_of_lt (Int.sub_pos.mpr h2)) (Int.sub_nonneg.mpr hprev))
      (Int.mul_pos (Int.sub_pos.mpr h1) (Int.sub_pos.mpr hcurr))

private theorem pip_cross_zero_box_x {pt prev curr : Point64} {isAbove : Bool}
    (hprev : if isAbove then prev.y ≤ pt.y else prev.y ≥ pt.y)
    (hcurr : if isAbove then curr.y > pt.y else curr.y < pt.y)
    (hc0 : cross2 prev curr pt = 0) :
    min prev.x curr.x ≤ pt.x ∧ pt.x ≤ max prev.x curr.x :=
  Classical.byContradiction fun hnot => by
    rcases i_not_box_sides hnot with ⟨a, b⟩ | ⟨a, b⟩
    · have hl := pip_left_sign hprev hcurr b a
      cases isAbove
      · exact Int.lt_irrefl 0 (hc0 ▸ hl.2 rfl)
      · exact Int.lt_irrefl 0 (hc0 ▸ hl.1 rfl)
    · have hr := pip_right_sign hprev hcurr a b
      cases isAbove
      · exact Int.lt_irrefl 0 (hc0 ▸ hr.2 rfl)
      · exact Int.lt_irrefl 0 (hc0 ▸ hr.1 rfl)

private theorem pip_toggle_eq {pt prev curr : Point64} {isAbove : Bool}
    (hprev : if isAbove then prev.y ≤ pt.y else prev.y ≥ pt.y)
    (hcurr : if isAbove then curr.y > pt.y else curr.y < pt.y)
    (hc_ne : cross2 prev curr pt ≠ 0) :
    (if pt.x < curr.x && pt.x < prev.x then false
     else if pt.x > prev.x && pt.x > curr.x then true
     else decide (crossProductSign64 prev curr pt < 0) == isAbove) =
    (if isAbove then decide (cross2 prev curr pt < 0)
     else decide (cross2 prev curr pt > 0)) := by
  rw [crossProductSign64_exact]; unfold triSign
  by_cases hl : pt.x < curr.x ∧ pt.x < prev.x
  · have hlb : (pt.x < curr.x && pt.x < prev.x) = true := by simp [hl.1, hl.2]
    simp only [hlb, ↓reduceIte]
    have hls := pip_left_sign hprev hcurr hl.1 hl.2
    cases isAbove
    · simp [Int.not_lt.mpr (Int.le_of_lt (hls.2 rfl))]
    · simp [Int.not_lt.mpr (Int.le_of_lt (hls.1 rfl))]
  · simp only [i_and_lt_false hl, Bool.false_eq_true, ↓reduceIte]
    by_cases hr : pt.x > prev.x ∧ pt.x > curr.x
    · have hrb : (pt.x > prev.x && pt.x > curr.x) = true := by simp [hr.1, hr.2]
      simp only [hrb, ↓reduceIte]
      have hrs := pip_right_sign hprev hcurr hr.1 hr.2
      cases isAbove
      · simp [hrs.2 rfl]
      · simp [hrs.1 rfl]
    · simp only [i_and_gt_false hr, Bool.false_eq_true, ↓reduceIte]
      rcases Int.lt_trichotomy (cross2 prev curr pt) 0 with hlt | heq | hgt
      · have hng : ¬(cross2 prev curr pt > 0) := Int.not_lt.mpr (Int.le_of_lt hlt)
        cases isAbove <;> simp [hng, hlt]
      · exact absurd heq hc_ne
      · have hnl : ¬(cross2 prev curr pt < 0) := Int.not_lt.mpr (Int.le_of_lt hgt)
        cases isAbove <;> simp [hgt, hnl]

public section

/-! ## 1. Exact rational PointInPolygon reproducer (Issue #1071) -/

/-- Exact verification of Issue #1071 reproducer using non-truncating `pointInPolygonQ`. -/
theorem issue1071_pointInPolygonQ_isInside :
    let pt : PointQ := ⟨0, 0, 0⟩
    let poly : PathQ := #[
      ⟨mkRat (-713626) 1000000, mkRat 198312 1000000, 0⟩,
      ⟨mkRat 819861 1000000, mkRat 218003 1000000, 0⟩,
      ⟨mkRat 745958 1000000, mkRat (-592124) 1000000, 0⟩,
      ⟨mkRat (-704388) 1000000, mkRat (-479606) 1000000, 0⟩
    ]
    pointInPolygonQ pt poly = .isInside := by
  dsimp only
  let pt : PointQ := ⟨0, 0, 0⟩
  let a : PointQ := ⟨mkRat (-713626) 1000000, mkRat 198312 1000000, 0⟩
  let b : PointQ := ⟨mkRat 819861 1000000, mkRat 218003 1000000, 0⟩
  let c : PointQ := ⟨mkRat 745958 1000000, mkRat (-592124) 1000000, 0⟩
  let d : PointQ := ⟨mkRat (-704388) 1000000, mkRat (-479606) 1000000, 0⟩
  let poly : PathQ := #[a, b, c, d]
  have h0 : findFirstNotYQ pt poly 0 = 0 := by
    rw [findFirstNotYQ]; simp [poly, pt, a]; decide
  have hs : poly.size = 4 := rfl
  have g0 : poly[0]! = a := rfl
  have g1 : poly[1]! = b := rfl
  have g2 : poly[2]! = c := rfl
  have g3 : poly[3]! = d := rfl
  show pointInPolygonQ pt poly = .isInside
  unfold pointInPolygonQ; dsimp only; rw [h0]
  simp only [hs, g0, show ¬(4 < 3) from d_false rfl, ↓reduceIte,
    show (0 == 4) = false by decide,
    Bool.false_eq_true, show decide (a.y < pt.y) = false by decide]
  have hscan : pipScanQ pt poly 0 3 false false = (none, true, false) := by
    unfold pipScanQ; simp only [hs, g1, show (0 + 1 + (4 - 1 - 3)) % 4 = 1 by decide,
      show decide (b.y > pt.y) = true by decide,
      Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or, ↓reduceIte]
    unfold pipScanQ; simp only [hs, g1, g2,
      show (0 + 1 + (4 - 1 - 2)) % 4 = 2 by decide,
      show (0 + (4 - 1 - 2)) % 4 = 1 by decide,
      show decide (c.y > pt.y) = false by decide,
      show (c.y == pt.y) = false by decide,
      show decide (pt.x < c.x) = true by decide,
      show decide (pt.x < b.x) = true by decide,
      Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte]
    unfold pipScanQ; simp only [hs, g3, show (0 + 1 + (4 - 1 - 1)) % 4 = 3 by decide,
      show decide (d.y < pt.y) = true by decide,
      Bool.true_and, Bool.true_or, ↓reduceIte]
    rfl
  have hcps : crossProductSignQ d a pt = -1 := by
    unfold crossProductSignQ; dsimp only [a, d, pt]
    have hab :
        (mkRat (-713626) 1000000 - mkRat (-704388) 1000000) *
          (0 - mkRat 198312 1000000) =
        ((1832006256 : Int) : Rat) / ((1000000000000 : Int) : Rat) := by
      simp only [Rat.mkRat_eq_div]; grind
    have hcd :
        (mkRat 198312 1000000 - mkRat (-479606) 1000000) *
          (0 - mkRat (-713626) 1000000) =
        ((483779910668 : Int) : Rat) / ((1000000000000 : Int) : Rat) := by
      simp only [Rat.mkRat_eq_div]; grind
    rw [hab, hcd]
    have hlt : (((1832006256 : Int) : Rat) / ((1000000000000 : Int) : Rat)) <
        (((483779910668 : Int) : Rat) / ((1000000000000 : Int) : Rat)) := by
      rw [Rat.lt_iff_sub_pos]
      have hsub : (((483779910668 : Int) : Rat) / ((1000000000000 : Int) : Rat)) -
          (((1832006256 : Int) : Rat) / ((1000000000000 : Int) : Rat)) =
          ((481947904412 : Int) : Rat) * ((1000000000000 : Int) : Rat)⁻¹ := by
        rw [Rat.div_def, Rat.div_def]; grind
      rw [hsub]
      exact Rat.mul_pos (Rat.intCast_pos.mpr (d_true rfl))
        (Rat.inv_pos.mpr (Rat.intCast_pos.mpr (d_true rfl)))
    have hng : ¬ (((1832006256 : Int) : Rat) / ((1000000000000 : Int) : Rat)) >
        (((483779910668 : Int) : Rat) / ((1000000000000 : Int) : Rat)) :=
      Rat.not_lt.mpr (Rat.le_of_lt hlt)
    simp only [hng, hlt, ↓reduceIte]
  rw [hscan]
  simp only [show (0 + 4 - 1) % 4 = 3 by decide, g3,
    show (true != false) = true by decide, ↓reduceIte, hcps]
  rfl

/-! ## 2. Exact PointInPolygon correctness proof (Clipper2 wraparound state machine) -/

/-- Exact predicate: point `pt` lies on closed line segment `[u, v]`. -/
def pointOnSeg (pt u v : Point64) : Bool :=
  cross2 u v pt == 0 &&
  min u.x v.x ≤ pt.x && pt.x ≤ max u.x v.x &&
  min u.y v.y ≤ pt.y && pt.y ≤ max u.y v.y

/-- Reference boundary predicate: `pt` lies on some edge `(v_k, v_{k+1})` of `polygon`. -/
def onPolygonBoundary (pt : Point64) (polygon : Path64) : Bool :=
  let n := polygon.size
  (List.range n).any fun i =>
    pointOnSeg pt polygon[i]! polygon[(i + 1) % n]!

/--
  Exact half-open left-ray crossing predicate for perturbed horizontal ray
  `(-∞, pt.x) × {pt.y - ε}`:
  edge `(u, v)` crosses iff one endpoint has `y < pt.y` and the other has `y ≥ pt.y`,
  and the intersection with `y = pt.y - ε` lies strictly to the left of `pt.x`.
-/
def edgeCrossesLeftRay (pt u v : Point64) : Bool :=
  if u.y < pt.y && !(v.y < pt.y) then
    decide (cross2 u v pt < 0)
  else if !(u.y < pt.y) && v.y < pt.y then
    decide (cross2 u v pt > 0)
  else
    false

/-- Reference even-odd ray-crossing parity over cyclic edges starting at `first`. -/
private def rayCrossingParityFrom (pt : Point64) (polygon : Path64)
    (first m : Nat) : Bool :=
  let n := polygon.size
  (List.range m).foldl (fun acc step =>
    let u := polygon[(first + step) % n]!
    let v := polygon[(first + 1 + step) % n]!
    acc ^^ edgeCrossesLeftRay pt u v) false

private def onAnyEdgeFrom (pt : Point64) (polygon : Path64) (first m : Nat) : Bool :=
  let n := polygon.size
  (List.range m).any fun step =>
    let u := polygon[(first + step) % n]!
    let v := polygon[(first + 1 + step) % n]!
    pointOnSeg pt u v

private def effParity (pt v : Point64) (isAbove : Bool) : Bool :=
  if isAbove && v.y == pt.y then decide (v.x < pt.x) else false

private theorem findFirstNotY64_spec (pt : Point64) (polygon : Path64) :
    ∀ i, i ≤ polygon.size →
      let f := findFirstNotY64 pt polygon i
      (f ≤ polygon.size) ∧
      (∀ j, i ≤ j → j < f → polygon[j]!.y = pt.y) ∧
      (f < polygon.size → polygon[f]!.y ≠ pt.y) := by
  intro i
  induction hlen : polygon.size - i generalizing i with
  | zero =>
    intro hle
    have hi : i = polygon.size := n_eq_of_le_sub_zero hle hlen
    subst hi
    unfold findFirstNotY64
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨Nat.le_refl _, fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _),
      fun h => False.elim h⟩
  | succ k ih =>
    intro hle
    have hlt : i < polygon.size := n_lt_of_sub_succ hlen
    unfold findFirstNotY64
    simp only [hlt, ↓reduceDIte]
    by_cases hy : polygon[i].y = pt.y
    · simp only [hy, beq_self_eq_true, ↓reduceIte]
      have ⟨h1, h2, h3⟩ := ih (i + 1) (n_sub_succ_eq hlen) (Nat.succ_le_of_lt hlt)
      refine ⟨h1, ?_, h3⟩
      intro j hji hjf
      by_cases hjeq : j = i
      · subst hjeq; rw [getElem!_pos (c := polygon) (i := j) hlt]; exact hy
      · exact h2 j (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hji (Ne.symm hjeq))) hjf
    · have hne : (polygon[i].y == pt.y) = false := beq_false_of_ne hy
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Nat.le_of_lt hlt,
        fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _), ?_⟩
      intro _
      rw [getElem!_pos (c := polygon) (i := i) hlt]; exact hy

private theorem pip_crossing_branch_spec (pt prev curr : Point64) (isAbove : Bool)
    (hprev : if isAbove then prev.y ≤ pt.y else prev.y ≥ pt.y)
    (hcurr : if isAbove then curr.y > pt.y else curr.y < pt.y)
    (_hprev_ne_pt : prev.y = pt.y → prev.x ≠ pt.x) :
    (pointOnSeg pt prev curr = true ↔
      !(pt.x < curr.x && pt.x < prev.x) ∧
      !(pt.x > prev.x && pt.x > curr.x) ∧
      cross2 prev curr pt = 0) ∧
    (pointOnSeg pt prev curr = false →
      let toggle : Bool :=
        if pt.x < curr.x && pt.x < prev.x then false
        else if pt.x > prev.x && pt.x > curr.x then true
        else decide (crossProductSign64 prev curr pt < 0) == isAbove
      (toggle ^^ effParity pt prev isAbove) = edgeCrossesLeftRay pt prev curr) := by
  have hy_box : min prev.y curr.y ≤ pt.y ∧ pt.y ≤ max prev.y curr.y := by
    cases isAbove <;> simp only [↓reduceIte, Bool.false_eq_true] at hprev hcurr
    · exact ⟨i_min_le_of_le (Or.inr (Int.le_of_lt hcurr)), i_le_max_of_le (Or.inl hprev)⟩
    · exact ⟨i_min_le_of_le (Or.inl hprev), i_le_max_of_le (Or.inr (Int.le_of_lt hcurr))⟩
  constructor
  · unfold pointOnSeg
    constructor
    · intro h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have ⟨⟨⟨⟨hc0, hx1⟩, hx2⟩, _⟩, _⟩ := h
      refine ⟨?_, ?_, hc0⟩
      · rw [i_and_lt_false fun ⟨hb, ha⟩ => i_not_min_le ha hb hx1]; rfl
      · rw [i_and_gt_false fun ⟨ha, hb⟩ => i_not_le_max ha hb hx2]; rfl
    · intro ⟨_, _, hc0⟩
      have hbox_x := pip_cross_zero_box_x hprev hcurr hc0
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨⟨⟨hc0, hbox_x.1⟩, hbox_x.2⟩, hy_box.1⟩, hy_box.2⟩
  · intro hnotOn
    have hc_ne : cross2 prev curr pt ≠ 0 := by
      intro hc0
      have hbox_x := pip_cross_zero_box_x hprev hcurr hc0
      have hon : pointOnSeg pt prev curr = true := by
        unfold pointOnSeg
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hc0, hbox_x.1⟩, hbox_x.2⟩, hy_box.1⟩, hy_box.2⟩
      rw [hon] at hnotOn; contradiction
    dsimp only
    rw [pip_toggle_eq hprev hcurr hc_ne]
    unfold effParity edgeCrossesLeftRay
    cases isAbove
    · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte,
                 Bool.xor_false] at hprev hcurr ⊢
      simp [Int.not_lt.mpr hprev, hcurr]
    · simp only [↓reduceIte, Bool.true_and] at hprev hcurr ⊢
      have h2 : ¬ curr.y < pt.y := Int.not_lt.mpr (Int.le_of_lt hcurr)
      by_cases hpEq : prev.y = pt.y
      · have h1 : ¬ prev.y < pt.y := hpEq ▸ Int.lt_irrefl pt.y
        simp only [hpEq, beq_self_eq_true, ↓reduceIte, h2, decide_false]
        have hc := cross2_eq_y_prev (curr := curr) hpEq
        have hiff : cross2 prev curr pt < 0 ↔ prev.x < pt.x := by
          rw [hc]
          have hneg : pt.y - curr.y < 0 := i_sub_neg hcurr
          constructor
          · intro hlt
            exact Classical.byContradiction fun hge =>
              Int.not_le.mpr hlt (Int.mul_nonneg_of_nonpos_of_nonpos
                (Int.le_of_lt hneg) (i_sub_nonpos (Int.not_lt.mp hge)))
          · intro hlt
            exact Int.mul_neg_of_neg_of_pos hneg (Int.sub_pos.mpr hlt)
        have hdec : decide (cross2 prev curr pt < 0) = decide (prev.x < pt.x) :=
          Bool.eq_iff_iff.mpr (by simpa using hiff)
        rw [hdec]; simp
      · have h1 : prev.y < pt.y := i_lt_of_le_ne hprev hpEq
        have hneB : (prev.y == pt.y) = false := beq_false_of_ne hpEq
        simp [hneB, h1, h2]

private theorem pip_on_y_step (pt prev curr : Point64) (isAbove : Bool)
    (hprev : if isAbove then prev.y ≤ pt.y else prev.y ≥ pt.y)
    (hcurr : curr.y = pt.y)
    (hprev_ne_pt : prev.y = pt.y → prev.x ≠ pt.x) :
    (pointOnSeg pt prev curr = true ↔
      (curr.x = pt.x ∨ (curr.y = prev.y ∧ ((pt.x < prev.x) ≠ (pt.x < curr.x))))) ∧
    (pointOnSeg pt prev curr = false →
      (effParity pt prev isAbove ^^ effParity pt curr isAbove) =
        edgeCrossesLeftRay pt prev curr) := by
  have hcross := cross2_eq_y_curr (prev := prev) hcurr
  have hy_box : min prev.y curr.y ≤ pt.y ∧ pt.y ≤ max prev.y curr.y :=
    ⟨i_min_le_of_le (Or.inr (Int.le_of_eq hcurr)),
     i_le_max_of_le (Or.inr (Int.le_of_eq hcurr.symm))⟩
  have hcx_on : curr.x = pt.x → pointOnSeg pt prev curr = true := fun hcx => by
    unfold pointOnSeg; rw [hcross, hcx, Int.sub_self, Int.mul_zero]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨trivial, i_min_le_of_le (Or.inr (Int.le_refl _))⟩,
      i_le_max_of_le (Or.inr (Int.le_refl _))⟩, hy_box.1⟩, hy_box.2⟩
  constructor
  · unfold pointOnSeg
    constructor
    · intro h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have ⟨⟨⟨⟨hc0, hx1⟩, hx2⟩, _⟩, _⟩ := h
      rw [hcross] at hc0
      rcases Int.mul_eq_zero.mp hc0 with hy0 | hx0
      · have hpeq : curr.y = prev.y := Int.sub_eq_zero.mp hy0
        by_cases hcx : curr.x = pt.x
        · exact Or.inl hcx
        · have hpx : prev.x ≠ pt.x := hprev_ne_pt (hpeq.symm.trans hcurr)
          refine Or.inr ⟨hpeq, fun heq => ?_⟩
          by_cases h1 : pt.x < prev.x
          · exact i_not_min_le h1 (heq.mp h1) hx1
          · have h2 : ¬ pt.x < curr.x := fun h => h1 (heq.mpr h)
            exact i_not_le_max (i_lt_of_le_ne (Int.not_lt.mp h1) hpx)
              (i_lt_of_le_ne (Int.not_lt.mp h2) hcx) hx2
      · exact Or.inl (Int.sub_eq_zero.mp hx0)
    · intro h
      rcases h with hcx | ⟨hpeq, hbet⟩
      · exact hcx_on hcx
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        rw [hcross, hpeq, Int.sub_self, Int.zero_mul]
        by_cases ha : pt.x < prev.x <;> by_cases hb : pt.x < curr.x
        · exact absurd (propext (iff_of_true ha hb)) hbet
        · exact ⟨⟨⟨⟨rfl, i_min_le_of_le (Or.inr (Int.not_lt.mp hb))⟩,
            i_le_max_of_le (Or.inl (Int.le_of_lt ha))⟩,
            i_min_le_of_le (Or.inl (Int.le_of_eq (hpeq.symm.trans hcurr)))⟩,
            i_le_max_of_le (Or.inl (Int.le_of_eq (hcurr.symm.trans hpeq)))⟩
        · exact ⟨⟨⟨⟨rfl, i_min_le_of_le (Or.inl (Int.not_lt.mp ha))⟩,
            i_le_max_of_le (Or.inr (Int.le_of_lt hb))⟩,
            i_min_le_of_le (Or.inl (Int.le_of_eq (hpeq.symm.trans hcurr)))⟩,
            i_le_max_of_le (Or.inl (Int.le_of_eq (hcurr.symm.trans hpeq)))⟩
        · exact absurd (propext (iff_of_false ha hb)) hbet
  · intro hnotOn
    have hcx_ne : curr.x ≠ pt.x := fun hcx => by rw [hcx_on hcx] at hnotOn; contradiction
    have h2 : ¬ curr.y < pt.y := hcurr ▸ Int.lt_irrefl pt.y
    unfold effParity edgeCrossesLeftRay
    cases isAbove
    · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, Bool.xor_false] at hprev ⊢
      simp [Int.not_lt.mpr hprev, h2]
    · simp only [↓reduceIte, Bool.true_and, hcurr, beq_self_eq_true] at hprev ⊢
      by_cases hpEq : prev.y = pt.y
      · simp only [hpEq, beq_self_eq_true, ↓reduceIte]
        have hpx_ne := hprev_ne_pt hpEq
        have hsame : (prev.x < pt.x) ↔ (curr.x < pt.x) :=
          Classical.byContradiction fun hdiff => by
            have hbox_x : min prev.x curr.x ≤ pt.x ∧ pt.x ≤ max prev.x curr.x := by
              by_cases ha : prev.x < pt.x <;> by_cases hb : curr.x < pt.x
              · exact absurd (iff_of_true ha hb) hdiff
              · exact ⟨i_min_le_of_le (Or.inl (Int.le_of_lt ha)),
                  i_le_max_of_le (Or.inr (Int.not_lt.mp hb))⟩
              · exact ⟨i_min_le_of_le (Or.inr (Int.le_of_lt hb)),
                  i_le_max_of_le (Or.inl (Int.not_lt.mp ha))⟩
              · exact absurd (iff_of_false ha hb) hdiff
            have hon : pointOnSeg pt prev curr = true := by
              unfold pointOnSeg; rw [hcross, hpEq, hcurr, Int.sub_self, Int.zero_mul]
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              exact ⟨⟨⟨⟨trivial, hbox_x.1⟩, hbox_x.2⟩,
                i_min_le_of_le (Or.inl (Int.le_refl _))⟩,
                i_le_max_of_le (Or.inl (Int.le_refl _))⟩
            rw [hon] at hnotOn; contradiction
        have hdec : decide (prev.x < pt.x) = decide (curr.x < pt.x) :=
          Bool.eq_iff_iff.mpr (by simpa using hsame)
        rw [hdec]; simp
      · have h1 : prev.y < pt.y := i_lt_of_le_ne hprev hpEq
        have hneB : (prev.y == pt.y) = false := beq_false_of_ne hpEq
        simp only [hneB, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, h1, decide_true]
        have hiff : cross2 prev curr pt < 0 ↔ curr.x < pt.x := by
          rw [hcross, hcurr]
          have hpos : pt.y - prev.y > 0 := Int.sub_pos.mpr h1
          constructor
          · intro hlt
            by_cases hcx : curr.x < pt.x
            · exact hcx
            · exact absurd hlt (Int.not_lt.mpr (Int.mul_nonneg
                (Int.le_of_lt hpos) (Int.sub_nonneg.mpr (Int.not_lt.mp hcx))))
          · intro hlt
            exact Int.mul_neg_of_pos_of_neg hpos (i_sub_neg hlt)
        exact Bool.eq_iff_iff.mpr (by simpa using hiff.symm)

private theorem pip_same_side_step (pt prev curr : Point64) (isAbove : Bool)
    (hprev : if isAbove then prev.y ≤ pt.y else prev.y ≥ pt.y)
    (hcurr : if isAbove then curr.y < pt.y else curr.y > pt.y)
    (hprev_ne_pt : prev.y = pt.y → prev.x ≠ pt.x) :
    pointOnSeg pt prev curr = false ∧
    (effParity pt prev isAbove ^^ effParity pt curr isAbove) =
      edgeCrossesLeftRay pt prev curr := by
  have hcross_ne_of_hp : prev.y = pt.y → curr.y ≠ pt.y → cross2 prev curr pt ≠ 0 := by
    intro hp hcy hz
    rw [cross2_eq_y_prev hp] at hz
    rcases Int.mul_eq_zero.mp hz with h1 | h2
    · exact hcy (Int.sub_eq_zero.mp h1).symm
    · exact hprev_ne_pt hp (Int.sub_eq_zero.mp h2).symm
  constructor
  · unfold pointOnSeg
    cases isAbove <;> simp only [↓reduceIte, Bool.false_eq_true] at hprev hcurr
    · by_cases hp : prev.y = pt.y
      · simp [beq_false_of_ne (hcross_ne_of_hp hp (Int.ne_of_gt hcurr))]
      · simp [i_not_min_le (i_lt_of_le_ne hprev (Ne.symm hp)) hcurr]
    · by_cases hp : prev.y = pt.y
      · simp [beq_false_of_ne (hcross_ne_of_hp hp (Int.ne_of_lt hcurr))]
      · simp [i_not_le_max (i_lt_of_le_ne hprev hp) hcurr]
  · unfold effParity edgeCrossesLeftRay
    cases isAbove <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_and,
                 Bool.false_and] at hprev hcurr ⊢
    · simp [Int.not_lt.mpr hprev, Int.not_lt.mpr (Int.le_of_lt hcurr)]
    · have hcne : (curr.y == pt.y) = false := beq_false_of_ne (Int.ne_of_lt hcurr)
      simp only [hcne, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
      by_cases hp : prev.y = pt.y
      · simp only [hp, beq_self_eq_true, ↓reduceIte, hcurr, decide_true, Bool.and_true]
        have hc := cross2_eq_y_prev (curr := curr) hp
        have hiff : cross2 prev curr pt > 0 ↔ prev.x < pt.x := by
          rw [hc]
          have hpos : pt.y - curr.y > 0 := Int.sub_pos.mpr hcurr
          constructor
          · intro hgt
            by_cases hpx : prev.x < pt.x
            · exact hpx
            · exact absurd hgt (Int.not_lt.mpr (Int.mul_nonpos_of_nonneg_of_nonpos
                (Int.le_of_lt hpos) (i_sub_nonpos (Int.not_lt.mp hpx))))
          · intro hlt; exact Int.mul_pos hpos (Int.sub_pos.mpr hlt)
        exact Bool.eq_iff_iff.mpr (by simpa using hiff.symm)
      · have h1 : prev.y < pt.y := i_lt_of_le_ne hprev hp
        have hpne : (prev.y == pt.y) = false := beq_false_of_ne hp
        simp [hpne, h1, hcurr]

private theorem bool_xor_step_same (val p q e r1 r2 : Bool)
    (hxor : (p ^^ q) = e) :
    (val ^^ q ^^ (r1 ^^ (r2 ^^ e))) = (val ^^ p ^^ (r1 ^^ r2)) := by
  rw [← hxor, ← Bool.xor_assoc r1 r2, Bool.xor_comm (r1 ^^ r2) (p ^^ q),
      ← Bool.xor_assoc, Bool.xor_assoc val q, Bool.xor_comm q (p ^^ q),
      Bool.xor_assoc p q q, Bool.xor_self, Bool.xor_false]

private theorem bool_xor_step_cross (val tog p e r1 r2 : Bool)
    (hxor : (tog ^^ p) = e) :
    ((val ^^ tog) ^^ false ^^ (r1 ^^ (r2 ^^ e))) = (val ^^ p ^^ (r1 ^^ r2)) := by
  rw [← hxor, Bool.xor_false, ← Bool.xor_assoc r1 r2, Bool.xor_comm (r1 ^^ r2) (tog ^^ p),
      ← Bool.xor_assoc, Bool.xor_assoc val tog, ← Bool.xor_assoc tog tog p,
      Bool.xor_self, Bool.false_xor]

private theorem bool_xor_close_cross (valEnd tog p r1 e : Bool)
    (h1 : (valEnd ^^ p) = r1) (h2 : (tog ^^ p) = e) :
    (if tog then !valEnd else valEnd) = (r1 ^^ e) := by
  have hif : (if tog then !valEnd else valEnd) = (valEnd ^^ tog) := by
    cases tog <;> cases valEnd <;> rfl
  rw [hif, ← h1, ← h2, Bool.xor_comm tog p, ← Bool.xor_assoc,
      Bool.xor_assoc valEnd p p, Bool.xor_self, Bool.xor_false]

private theorem bool_xor_close_same (valEnd p r1 e : Bool)
    (h1 : (valEnd ^^ p) = r1) (h2 : p = e) :
    valEnd = (r1 ^^ e) := by
  rw [← h1, ← h2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private def PipScanInv (pt : Point64) (polygon : Path64) (first rem : Nat)
    (isAbove val : Bool) (res : Option PointInPolygonResult × Bool × Bool) : Prop :=
  match res with
  | (some r, _, _) =>
    r = .isOn ∧
    ∃ k, (polygon.size - 1) - rem ≤ k ∧ k < polygon.size - 1 ∧
      pointOnSeg pt polygon[(first + k) % polygon.size]!
        polygon[(first + 1 + k) % polygon.size]! = true
  | (none, isAboveEnd, valEnd) =>
    (∀ k, (polygon.size - 1) - rem ≤ k → k < polygon.size - 1 →
      pointOnSeg pt polygon[(first + k) % polygon.size]!
        polygon[(first + 1 + k) % polygon.size]! = false) ∧
    (if isAboveEnd then
       polygon[(first + (polygon.size - 1)) % polygon.size]!.y ≤ pt.y
     else
       polygon[(first + (polygon.size - 1)) % polygon.size]!.y ≥ pt.y) ∧
    (polygon[(first + (polygon.size - 1)) % polygon.size]!.y = pt.y →
     polygon[(first + (polygon.size - 1)) % polygon.size]!.x ≠ pt.x) ∧
    (valEnd ^^
      effParity pt polygon[(first + (polygon.size - 1)) % polygon.size]! isAboveEnd) =
      (val ^^
       effParity pt
         polygon[(first + ((polygon.size - 1) - rem)) % polygon.size]! isAbove ^^
       (rayCrossingParityFrom pt polygon first (polygon.size - 1) ^^
        rayCrossingParityFrom pt polygon first ((polygon.size - 1) - rem)))

private theorem pipScan64_step_combine {pt : Point64} {polygon : Path64} {first r : Nat}
    {isAbove isAbove' val val' : Bool}
    {res : Option PointInPolygonResult × Bool × Bool}
    (hle : r + 1 ≤ polygon.size - 1)
    (hnotOn : pointOnSeg pt
      polygon[(first + (polygon.size - 1 - (r + 1))) % polygon.size]!
      polygon[(first + 1 + (polygon.size - 1 - (r + 1))) % polygon.size]! = false)
    (hval_step : ∀ valEnd isAboveEnd,
      (valEnd ^^ effParity pt polygon[(first + (polygon.size - 1)) % polygon.size]! isAboveEnd) =
        (val' ^^ effParity pt
          polygon[(first + 1 + (polygon.size - 1 - (r + 1))) % polygon.size]! isAbove' ^^
          (rayCrossingParityFrom pt polygon first (polygon.size - 1) ^^
           rayCrossingParityFrom pt polygon first ((polygon.size - 1 - (r + 1)) + 1))) →
      (valEnd ^^ effParity pt polygon[(first + (polygon.size - 1)) % polygon.size]! isAboveEnd) =
        (val ^^ effParity pt
          polygon[(first + (polygon.size - 1 - (r + 1))) % polygon.size]! isAbove ^^
          (rayCrossingParityFrom pt polygon first (polygon.size - 1) ^^
           rayCrossingParityFrom pt polygon first (polygon.size - 1 - (r + 1)))))
    (hrec : PipScanInv pt polygon first r isAbove' val' res) :
    PipScanInv pt polygon first (r + 1) isAbove val res := by
  have hdone_succ : polygon.size - 1 - r = (polygon.size - 1 - (r + 1)) + 1 :=
    n_sub_succ_add1 hle
  have hcurr_eq :
      polygon[(first + ((polygon.size - 1 - (r + 1)) + 1)) % polygon.size]! =
      polygon[(first + 1 + (polygon.size - 1 - (r + 1))) % polygon.size]! := by
    rw [n_add1_comm]
  rcases res with ⟨o, isAboveEnd, valEnd⟩
  cases o with
  | some res0 =>
    rcases hrec with ⟨hr, k, hk1, hk2, hkon⟩
    exact ⟨hr, k, Nat.le_trans (Nat.sub_le_sub_left (Nat.le_succ r) _) hk1, hk2, hkon⟩
  | none =>
    rcases hrec with ⟨hall, hlast, hlastNe, hvalEq⟩
    refine ⟨fun k hk1 hk2 => ?_, hlast, hlastNe, ?_⟩
    · by_cases hkd : k = polygon.size - 1 - (r + 1)
      · subst hkd; exact hnotOn
      · exact hall k (by
          rw [hdone_succ]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk1 (Ne.symm hkd))) hk2
    · rw [hdone_succ, hcurr_eq] at hvalEq
      exact hval_step valEnd isAboveEnd hvalEq

private theorem pipScan64_inv (pt : Point64) (polygon : Path64) (first : Nat)
    (_hn : 3 ≤ polygon.size) :
    ∀ rem isAbove val, rem ≤ polygon.size - 1 →
      (if isAbove then
         polygon[(first + ((polygon.size - 1) - rem)) % polygon.size]!.y ≤ pt.y
       else
         polygon[(first + ((polygon.size - 1) - rem)) % polygon.size]!.y ≥ pt.y) →
      (polygon[(first + ((polygon.size - 1) - rem)) % polygon.size]!.y = pt.y →
       polygon[(first + ((polygon.size - 1) - rem)) % polygon.size]!.x ≠ pt.x) →
      PipScanInv pt polygon first rem isAbove val
        (pipScan64 pt polygon first rem isAbove val) := by
  intro rem
  induction rem with
  | zero =>
    intro isAbove val _ hprev hne
    unfold PipScanInv pipScan64
    simp only [Nat.sub_zero]
    refine ⟨fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _), hprev, hne, ?_⟩
    rw [Bool.xor_self, Bool.xor_false]
  | succ r ih =>
    intro isAbove val hle hprev hne
    let n := polygon.size
    let done := (n - 1) - (r + 1)
    let prev := polygon[(first + done) % n]!
    let curr := polygon[(first + 1 + done) % n]!
    have hdone_succ : (n - 1) - r = done + 1 := n_sub_succ_add1 hle
    have hdone_lt : done < n - 1 := Nat.sub_lt_of_pos_le (Nat.succ_pos r) hle
    have hle_r : r ≤ n - 1 := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hle)
    have hcurr_eq : polygon[(first + (done + 1)) % n]! = curr := by
      dsimp only [curr]; rw [n_add1_comm]
    have hpar_succ : rayCrossingParityFrom pt polygon first (done + 1) =
        (rayCrossingParityFrom pt polygon first done ^^
          edgeCrossesLeftRay pt prev curr) := by
      unfold rayCrossingParityFrom
      rw [List.range_succ, List.foldl_append]
      rfl
    unfold pipScan64
    dsimp only
    by_cases hsame : (isAbove && curr.y < pt.y) || (!isAbove && curr.y > pt.y)
    · simp only [show ((isAbove &&
          decide (polygon[(first + 1 + (polygon.size - 1 - (r + 1))) %
                  polygon.size]!.y < pt.y)) ||
          (!isAbove &&
          decide (polygon[(first + 1 + (polygon.size - 1 - (r + 1))) %
                  polygon.size]!.y > pt.y))) = true
          from hsame, ↓reduceIte]
      have hcurr_cond : if isAbove then curr.y < pt.y else curr.y > pt.y := by
        cases isAbove <;> simp at hsame ⊢ <;> exact hsame
      have ⟨hnotOn, hxor⟩ := pip_same_side_step pt prev curr isAbove hprev hcurr_cond hne
      have hprev' : if isAbove then curr.y ≤ pt.y else curr.y ≥ pt.y := by
        cases isAbove <;> simp at hcurr_cond ⊢ <;> exact Int.le_of_lt hcurr_cond
      have hne' : curr.y = pt.y → curr.x ≠ pt.x := fun h => by
        cases isAbove <;> simp at hcurr_cond
        · exact absurd h (Int.ne_of_gt hcurr_cond)
        · exact absurd h (Int.ne_of_lt hcurr_cond)
      exact pipScan64_step_combine hle hnotOn
        (fun _ _ hvalEq => by rw [hvalEq, hpar_succ]; exact bool_xor_step_same val _ _ _ _ _ hxor)
        (ih isAbove val hle_r (by rw [hdone_succ, hcurr_eq]; exact hprev')
          (by rw [hdone_succ, hcurr_eq]; exact hne'))
    · simp only [show ((isAbove &&
          decide (polygon[(first + 1 + (polygon.size - 1 - (r + 1))) %
                  polygon.size]!.y < pt.y)) ||
          (!isAbove &&
          decide (polygon[(first + 1 + (polygon.size - 1 - (r + 1))) %
                  polygon.size]!.y > pt.y))) = false
          from Bool.eq_false_iff.mpr hsame, Bool.false_eq_true, ↓reduceIte]
      by_cases hyEq : curr.y = pt.y
      · simp only [show (polygon[(first + 1 + (polygon.size - 1 - (r + 1))) %
            polygon.size]!.y == pt.y) = true
            from beq_iff_eq.mpr hyEq, ↓reduceIte]
        have ⟨honIff, hxor⟩ := pip_on_y_step pt prev curr isAbove hprev hyEq hne
        by_cases honB :
            curr.x == pt.x || (curr.y == prev.y && ((pt.x < prev.x) != (pt.x < curr.x)))
        · simp only [show (polygon[(first + 1 + (polygon.size - 1 - (r + 1))) %
                polygon.size]!.x == pt.x ||
              (polygon[(first + 1 + (polygon.size - 1 - (r + 1))) % polygon.size]!.y ==
               polygon[(first + (polygon.size - 1 - (r + 1))) % polygon.size]!.y &&
               (decide (pt.x < polygon[(first + (polygon.size - 1 - (r + 1))) %
                        polygon.size]!.x) !=
                decide (pt.x < polygon[(first + 1 + (polygon.size - 1 - (r + 1))) %
                        polygon.size]!.x)))) = true
              from honB, ↓reduceIte]
          refine ⟨rfl, done, Nat.le_refl _, hdone_lt, ?_⟩
          apply honIff.mpr
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at honB
          rcases honB with h1 | ⟨h2, h3⟩
          · exact Or.inl h1
          · refine Or.inr ⟨h2, fun h => h3 ?_⟩
            have hiff : (pt.x < prev.x) ↔ (pt.x < curr.x) := by rw [h]
            exact Bool.eq_iff_iff.mpr (by simpa using hiff)
        · simp only [show (polygon[(first + 1 + (polygon.size - 1 - (r + 1))) %
                polygon.size]!.x == pt.x ||
              (polygon[(first + 1 + (polygon.size - 1 - (r + 1))) % polygon.size]!.y ==
               polygon[(first + (polygon.size - 1 - (r + 1))) % polygon.size]!.y &&
               (decide (pt.x < polygon[(first + (polygon.size - 1 - (r + 1))) %
                        polygon.size]!.x) !=
                decide (pt.x < polygon[(first + 1 + (polygon.size - 1 - (r + 1))) %
                        polygon.size]!.x)))) = false
              from Bool.eq_false_iff.mpr honB, Bool.false_eq_true, ↓reduceIte]
          have hnotOn : pointOnSeg pt prev curr = false := by
            rw [Bool.eq_false_iff]; intro hon
            have hdisj := honIff.mp hon
            have : (curr.x == pt.x ||
                (curr.y == prev.y && ((pt.x < prev.x) != (pt.x < curr.x)))) = true := by
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
              rcases hdisj with h1 | ⟨h2, h3⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h2, fun h => h3 (by simpa using Bool.eq_iff_iff.mp h)⟩
            exact honB this
          have hxor' := hxor hnotOn
          have hcx_ne : curr.x ≠ pt.x := fun hcx => honB (by simp [hcx])
          have hprev' : if isAbove then curr.y ≤ pt.y else curr.y ≥ pt.y := by
            cases isAbove <;> simp [hyEq]
          exact pipScan64_step_combine hle hnotOn
            (fun _ _ hvalEq => by
              rw [hvalEq, hpar_succ]; exact bool_xor_step_same val _ _ _ _ _ hxor')
            (ih isAbove val hle_r (by rw [hdone_succ, hcurr_eq]; exact hprev')
              (by rw [hdone_succ, hcurr_eq]; intro _; exact hcx_ne))
      · have hyB : (curr.y == pt.y) = false := beq_false_of_ne hyEq
        simp only [show (polygon[(first + 1 + (polygon.size - 1 - (r + 1))) %
            polygon.size]!.y == pt.y) = false
            from hyB, Bool.false_eq_true, ↓reduceIte]
        have hcurr_opp : if isAbove then curr.y > pt.y else curr.y < pt.y := by
          cases isAbove <;> simp at hsame ⊢
          · exact i_lt_of_le_ne hsame hyEq
          · exact i_lt_of_le_ne hsame (Ne.symm hyEq)
        have ⟨honIff, hxor⟩ :=
          pip_crossing_branch_spec pt prev curr isAbove hprev hcurr_opp hne
        have hprev' : if (!isAbove) then curr.y ≤ pt.y else curr.y ≥ pt.y := by
          cases isAbove <;> simp at hcurr_opp ⊢ <;> exact Int.le_of_lt hcurr_opp
        have hne' : curr.y = pt.y → curr.x ≠ pt.x := fun h => absurd h hyEq
        have heff_curr : effParity pt curr (!isAbove) = false := by
          unfold effParity; simp [hyB]
        by_cases hl : pt.x < curr.x && pt.x < prev.x
        · simp only [show (decide (pt.x < polygon[(first + 1 + (polygon.size - 1 - (r + 1))) %
              polygon.size]!.x) &&
            decide (pt.x < polygon[(first + (polygon.size - 1 - (r + 1))) %
              polygon.size]!.x)) = true from hl, ↓reduceIte]
          have hnotOn : pointOnSeg pt prev curr = false := by
            rw [Bool.eq_false_iff]; intro hon
            have ⟨hnl, _, _⟩ := honIff.mp hon
            rw [hl] at hnl; contradiction
          have hxor' := hxor hnotOn
          simp only [hl, ↓reduceIte] at hxor'
          exact pipScan64_step_combine hle hnotOn
            (fun _ _ hvalEq => by
              rw [hvalEq, hpar_succ, heff_curr]
              have hvalF : val = (val ^^ false) := (Bool.xor_false val).symm
              conv => lhs; rw [hvalF]
              exact bool_xor_step_cross val false _ _ _ _ hxor')
            (ih (!isAbove) val hle_r (by rw [hdone_succ, hcurr_eq]; exact hprev')
              (by rw [hdone_succ, hcurr_eq]; exact hne'))
        · simp only [show (decide (pt.x < polygon[(first + 1 + (polygon.size - 1 - (r + 1))) %
              polygon.size]!.x) &&
            decide (pt.x < polygon[(first + (polygon.size - 1 - (r + 1))) %
              polygon.size]!.x)) = false
            from Bool.eq_false_iff.mpr hl, Bool.false_eq_true, ↓reduceIte]
          by_cases hr : pt.x > prev.x && pt.x > curr.x
          · simp only [show (decide (pt.x > polygon[(first + (polygon.size - 1 - (r + 1))) %
                polygon.size]!.x) &&
              decide (pt.x > polygon[(first + 1 + (polygon.size - 1 - (r + 1))) %
                polygon.size]!.x)) = true from hr, ↓reduceIte]
            have hnotOn : pointOnSeg pt prev curr = false := by
              rw [Bool.eq_false_iff]; intro hon
              have ⟨_, hnr, _⟩ := honIff.mp hon
              rw [hr] at hnr; contradiction
            have hxor' := hxor hnotOn
            simp only [Bool.eq_false_iff.mpr hl, hr, Bool.false_eq_true, ↓reduceIte] at hxor'
            exact pipScan64_step_combine hle hnotOn
              (fun _ _ hvalEq => by
                rw [hvalEq, hpar_succ, heff_curr]
                have hvalT : (!val) = (val ^^ true) := by cases val <;> rfl
                rw [hvalT]; exact bool_xor_step_cross val true _ _ _ _ hxor')
              (ih (!isAbove) (!val) hle_r (by rw [hdone_succ, hcurr_eq]; exact hprev')
                (by rw [hdone_succ, hcurr_eq]; exact hne'))
          · simp only [show (decide (pt.x > polygon[(first + (polygon.size - 1 - (r + 1))) %
                polygon.size]!.x) &&
              decide (pt.x > polygon[(first + 1 + (polygon.size - 1 - (r + 1))) %
                polygon.size]!.x)) = false
              from Bool.eq_false_iff.mpr hr, Bool.false_eq_true, ↓reduceIte]
            by_cases hd0 : crossProductSign64 prev curr pt = 0
            · simp only [show (crossProductSign64
                  polygon[(first + (polygon.size - 1 - (r + 1))) % polygon.size]!
                  polygon[(first + 1 + (polygon.size - 1 - (r + 1))) % polygon.size]!
                  pt == 0) = true from beq_iff_eq.mpr hd0, ↓reduceIte]
              have hc0 : cross2 prev curr pt = 0 :=
                triSign_eq_zero (crossProductSign64_exact prev curr pt ▸ hd0)
              refine ⟨rfl, done, Nat.le_refl _, hdone_lt, ?_⟩
              exact honIff.mpr
                ⟨by simp [Bool.eq_false_iff.mpr hl],
                 by simp [Bool.eq_false_iff.mpr hr], hc0⟩
            · have hdB : (crossProductSign64 prev curr pt == 0) = false :=
                beq_false_of_ne hd0
              simp only [show (crossProductSign64
                    polygon[(first + (polygon.size - 1 - (r + 1))) % polygon.size]!
                    polygon[(first + 1 + (polygon.size - 1 - (r + 1))) % polygon.size]!
                    pt == 0) = false from hdB, Bool.false_eq_true, ↓reduceIte]
              have hcNe : cross2 prev curr pt ≠ 0 := by
                intro hc0; rw [crossProductSign64_exact, hc0] at hd0; exact hd0 rfl
              have hnotOn : pointOnSeg pt prev curr = false := by
                rw [Bool.eq_false_iff]; intro hon
                exact hcNe (honIff.mp hon).2.2
              have hxor' := hxor hnotOn
              simp only [Bool.eq_false_iff.mpr hl, Bool.eq_false_iff.mpr hr,
                         Bool.false_eq_true, ↓reduceIte] at hxor'
              let tog := (decide (crossProductSign64 prev curr pt < 0) == isAbove)
              have hval' : (if tog then !val else val) = (val ^^ tog) := by
                cases tog <;> cases val <;> rfl
              exact pipScan64_step_combine hle hnotOn
                (fun _ _ hvalEq => by
                  rw [hval'] at hvalEq
                  rw [hvalEq, hpar_succ, heff_curr]
                  exact bool_xor_step_cross val tog _ _ _ _ hxor')
                (ih (!isAbove) (if tog then !val else val) hle_r
                  (by rw [hdone_succ, hcurr_eq]; exact hprev')
                  (by rw [hdone_succ, hcurr_eq]; exact hne'))

private theorem onAnyEdgeFrom_eq_onPolygonBoundary (pt : Point64) (polygon : Path64)
    (first : Nat) (hn : 0 < polygon.size) :
    onAnyEdgeFrom pt polygon first polygon.size = onPolygonBoundary pt polygon := by
  unfold onAnyEdgeFrom onPolygonBoundary
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  let n := polygon.size
  constructor
  · intro ⟨k, hk, h⟩
    refine ⟨(first + k) % n, Nat.mod_lt _ hn, ?_⟩
    rw [n_mod_add1]; exact h
  · intro ⟨i, hi, h⟩
    let k := (i + n - first % n) % n
    refine ⟨k, Nat.mod_lt _ hn, ?_⟩
    have hk1 : (first + k) % n = i := n_add_mod_shift_eq hn hi
    have hk2 : (first + 1 + k) % n = (i + 1) % n := by rw [← n_mod_add1, hk1]
    rw [hk1, hk2]; exact h

private theorem list_range_split {n a b : Nat} (hab : a + b = n) :
    List.range n = List.range a ++ (List.range b).map (· + a) := by
  apply List.ext_getElem
  · simp [hab]
  · intro i h1 h2
    simp only [List.getElem_range]
    by_cases hia : i < a
    · rw [List.getElem_append_left (by simp [hia])]; simp
    · rw [List.getElem_append_right (by simp [Nat.not_lt.mp hia])]
      simp [Nat.sub_add_cancel (Nat.not_lt.mp hia)]

private theorem foldl_xor_shift (f : Nat → Bool) (n first : Nat) (hn : 0 < n) :
    (List.range n).foldl (fun acc k => acc ^^ f ((first + k) % n)) false =
    (List.range n).foldl (fun acc i => acc ^^ f i) false := by
  have hfold_xor : ∀ (l : List Nat) (init : Bool) (g : Nat → Bool),
      l.foldl (fun acc x => acc ^^ g x) init =
        (init ^^ l.foldl (fun acc x => acc ^^ g x) false) := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons a t ih =>
      intro init g
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (init ^^ g a), ih (g a), Bool.xor_assoc]
  let r := first % n
  have hr : r < n := Nat.mod_lt _ hn
  let s := n - r
  have hsr : s + r = n := Nat.sub_add_cancel (Nat.le_of_lt hr)
  have hrs : r + s = n := Nat.add_comm s r ▸ hsr
  have hsplit1 : List.range n = List.range s ++ (List.range r).map (· + s) := list_range_split hsr
  have hsplit2 : List.range n = List.range r ++ (List.range s).map (· + r) := list_range_split hrs
  have hpart1 :
      (List.range s).foldl (fun acc k => acc ^^ f ((first + k) % n)) false =
      ((List.range s).map (· + r)).foldl (fun acc i => acc ^^ f i) false := by
    rw [List.foldl_map]
    suffices ∀ m, m ≤ s →
        (List.range m).foldl (fun acc k => acc ^^ f ((first + k) % n)) false =
        (List.range m).foldl (fun acc k => acc ^^ f (k + r)) false
        from this s (Nat.le_refl _)
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih (Nat.le_of_succ_le hm)]
      have hks : k < s := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm
      have hkr : k + r < n := hsr ▸ Nat.add_lt_add_right hks r
      have hkn : k < n := Nat.lt_of_le_of_lt (Nat.le_add_right k r) hkr
      have hmod : (first + k) % n = k + r := by
        rw [Nat.add_mod]; change (r + k % n) % n = k + r
        rw [Nat.mod_eq_of_lt hkn, Nat.add_comm r k, Nat.mod_eq_of_lt hkr]
      rw [hmod]
  have hpart2 :
      ((List.range r).map (· + s)).foldl (fun acc k => acc ^^ f ((first + k) % n)) false =
      (List.range r).foldl (fun acc i => acc ^^ f i) false := by
    rw [List.foldl_map]
    suffices ∀ m, m ≤ r →
        (List.range m).foldl (fun acc k => acc ^^ f ((first + (k + s)) % n)) false =
        (List.range m).foldl (fun acc k => acc ^^ f k) false
        from this r (Nat.le_refl _)
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih (Nat.le_of_succ_le hm)]
      have hkr : k < r := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm
      have hmod : (first + (k + s)) % n = k := by
        have hdm : first = n * (first / n) + first % n := (Nat.div_add_mod first n).symm
        have hmul : (first / n + 1) * n = n * (first / n) + n := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        have h1 : first + (k + s) = (first / n + 1) * n + k := by
          rw [hmul, Nat.add_comm k s, ← Nat.add_assoc]
          congr 1
          conv => lhs; arg 1; rw [hdm]
          rw [Nat.add_assoc, hrs]
        rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_trans hkr hr)]
      rw [hmod]
  have hlhs :
      (List.range n).foldl (fun acc k => acc ^^ f ((first + k) % n)) false =
      (((List.range s).map (· + r)).foldl (fun acc i => acc ^^ f i) false ^^
       (List.range r).foldl (fun acc i => acc ^^ f i) false) := by
    rw [hsplit1, List.foldl_append,
        hfold_xor ((List.range r).map (· + s)) _ (fun k => f ((first + k) % n)),
        hpart1, hpart2]
  have hrhs : (List.range n).foldl (fun acc i => acc ^^ f i) false =
      ((List.range r).foldl (fun acc i => acc ^^ f i) false ^^
       ((List.range s).map (· + r)).foldl (fun acc i => acc ^^ f i) false) := by
    rw [hsplit2, List.foldl_append, hfold_xor ((List.range s).map (· + r)) _ f]
  rw [hlhs, hrhs, Bool.xor_comm]

/-- Reference even-odd ray-crossing parity independent of starting vertex. -/
def rayCrossingParity (pt : Point64) (polygon : Path64) : Bool :=
  let n := polygon.size
  (List.range n).foldl (fun acc i =>
    acc ^^ edgeCrossesLeftRay pt polygon[i]! polygon[(i + 1) % n]!) false

private theorem rayCrossingParityFrom_eq (pt : Point64) (polygon : Path64) (first : Nat)
    (hn : 0 < polygon.size) :
    rayCrossingParityFrom pt polygon first polygon.size = rayCrossingParity pt polygon := by
  unfold rayCrossingParityFrom rayCrossingParity
  have hcongr : ∀ (l : List Nat),
      l.foldl (fun acc step =>
        acc ^^ edgeCrossesLeftRay pt polygon[(first + step) % polygon.size]!
          polygon[(first + 1 + step) % polygon.size]!) false =
      l.foldl (fun acc step =>
        acc ^^ (fun i =>
          edgeCrossesLeftRay pt polygon[i]! polygon[(i + 1) % polygon.size]!)
          ((first + step) % polygon.size)) false := by
    intro l
    suffices ∀ init,
        l.foldl (fun acc step =>
          acc ^^ edgeCrossesLeftRay pt polygon[(first + step) % polygon.size]!
            polygon[(first + 1 + step) % polygon.size]!) init =
        l.foldl (fun acc step =>
          acc ^^ (fun i =>
            edgeCrossesLeftRay pt polygon[i]! polygon[(i + 1) % polygon.size]!)
            ((first + step) % polygon.size)) init from this false
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons]
      rw [n_mod_add1]; exact ih _
  rw [hcongr]
  exact foldl_xor_shift
    (fun i => edgeCrossesLeftRay pt polygon[i]! polygon[(i + 1) % polygon.size]!)
    polygon.size first hn

/--
  MAIN THEOREM FOR `PointInPolygon` (Clipper2.Core):
  For ANY polygon of ≥ 3 vertices having at least one vertex with `y ≠ pt.y`:
  - returns `.isOn` iff `pt` lies on the polygon boundary;
  - returns `.isInside` iff `pt` is not on the boundary and exact ray-crossing parity is odd;
  - returns `.isOutside` iff `pt` is not on the boundary and exact ray-crossing parity is even.
-/
theorem pointInPolygon64_correct (pt : Point64) (polygon : Path64)
    (hn : 3 ≤ polygon.size)
    (hproper : ∃ i, i < polygon.size ∧ polygon[i]!.y ≠ pt.y) :
    pointInPolygon64 pt polygon =
      if onPolygonBoundary pt polygon then .isOn
      else if rayCrossingParity pt polygon then .isInside
      else .isOutside := by
  unfold pointInPolygon64
  have hn_pos : 0 < polygon.size := Nat.lt_of_lt_of_le (d_true rfl) hn
  have hn_ge1 : 1 ≤ polygon.size := hn_pos
  have hn_not_lt : ¬ (polygon.size < 3) := Nat.not_lt.mpr hn
  simp only [hn_not_lt, ↓reduceIte]
  let n := polygon.size
  let first := findFirstNotY64 pt polygon 0
  have ⟨hf_le, hf_eq, hf_ne⟩ := findFirstNotY64_spec pt polygon 0 (Nat.zero_le _)
  have hf_lt : first < n := by
    rcases hproper with ⟨i, hi, hne⟩
    exact Classical.byContradiction fun hge =>
      hne (hf_eq i (Nat.zero_le _) (Nat.le_antisymm hf_le (Nat.not_lt.mp hge) ▸ hi))
  have hf_ne_n : (first == n) = false := beq_false_of_ne (Nat.ne_of_lt hf_lt)
  simp only [show (findFirstNotY64 pt polygon 0 == polygon.size) = false from hf_ne_n,
             Bool.false_eq_true, ↓reduceIte]
  have hfirst_y : polygon[first]!.y ≠ pt.y := hf_ne hf_lt
  let startingAbove : Bool := decide (polygon[first]!.y < pt.y)
  have hinit_prev : if startingAbove then polygon[(first + 0) % n]!.y ≤ pt.y
                    else polygon[(first + 0) % n]!.y ≥ pt.y := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hf_lt]
    dsimp only [startingAbove]
    by_cases hlt : polygon[first]!.y < pt.y
    · simp [hlt]; exact Int.le_of_lt hlt
    · simp [hlt]; exact Int.not_lt.mp hlt
  have hinit_ne :
      polygon[(first + 0) % n]!.y = pt.y → polygon[(first + 0) % n]!.x ≠ pt.x := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hf_lt]; intro h; exact absurd h hfirst_y
  have hinv := pipScan64_inv pt polygon first hn (n - 1) startingAbove false (Nat.le_refl _)
    (by rw [Nat.sub_self]; exact hinit_prev)
    (by rw [Nat.sub_self]; exact hinit_ne)
  have hsub0 : polygon.size - 1 - (polygon.size - 1) = 0 := Nat.sub_self _
  have hmod0 : (first + 0) % polygon.size = first := by
    rw [Nat.add_zero]; exact Nat.mod_eq_of_lt hf_lt
  unfold PipScanInv at hinv
  rw [hsub0, hmod0] at hinv
  have heff_start : effParity pt polygon[first]! startingAbove = false := by
    unfold effParity; simp [beq_false_of_ne hfirst_y]
  have hpar0 : rayCrossingParityFrom pt polygon first 0 = false := rfl
  have hfull_on : onPolygonBoundary pt polygon = onAnyEdgeFrom pt polygon first n :=
    (onAnyEdgeFrom_eq_onPolygonBoundary pt polygon first hn_pos).symm
  have hfull_par : rayCrossingParity pt polygon = rayCrossingParityFrom pt polygon first n :=
    (rayCrossingParityFrom_eq pt polygon first hn_pos).symm
  have hlast_idx : (first + 1 + (n - 1)) % n = first := n_last_idx hn_ge1 hf_lt
  have hpar_full : rayCrossingParityFrom pt polygon first n =
      (rayCrossingParityFrom pt polygon first (n - 1) ^^
       edgeCrossesLeftRay pt polygon[(first + (n - 1)) % n]! polygon[first]!) := by
    unfold rayCrossingParityFrom
    have hrange : List.range n = List.range (n - 1) ++ [n - 1] := by
      have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_ge1).symm
      conv => lhs; rw [hn1, List.range_succ]
    rw [hrange, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    dsimp only [n] at hlast_idx
    rw [hlast_idx]
  cases hscan : pipScan64 pt polygon first (n - 1) startingAbove false with
  | mk o rest =>
    cases rest with
    | mk isAboveEnd valEnd =>
      rw [hscan] at hinv
      change (match o with | some r => r | none => _) = _
      cases o with
      | some res =>
        rcases hinv with ⟨hres, k, _, hk, hkon⟩
        rw [hres, hfull_on]
        have hon : onAnyEdgeFrom pt polygon first n = true := by
          unfold onAnyEdgeFrom
          simp only [List.any_eq_true, List.mem_range]
          exact ⟨k, Nat.lt_of_lt_of_le hk (Nat.sub_le n 1), hkon⟩
        simp [hon]
      | none =>
        rcases hinv with ⟨hall, hlast, hlastNe, hvalEq⟩
        rw [heff_start, hpar0, Bool.false_xor, Bool.false_xor, Bool.xor_false] at hvalEq
        let lastPt := polygon[(first + (n - 1)) % n]!
        let firstPt := polygon[first]!
        change (if isAboveEnd = true then lastPt.y ≤ pt.y else lastPt.y ≥ pt.y) at hlast
        change (lastPt.y = pt.y → lastPt.x ≠ pt.x) at hlastNe
        have hprev_eq : polygon[(first + n - 1) % n]! = lastPt := by
          dsimp only [lastPt]; rw [Nat.add_sub_assoc hn_ge1]
        have hon_last : onPolygonBoundary pt polygon = pointOnSeg pt lastPt firstPt := by
          rw [hfull_on]
          unfold onAnyEdgeFrom
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_range]
          constructor
          · intro ⟨k, hk, h⟩
            by_cases hke : k < n - 1
            · rw [hall k (Nat.zero_le _) hke] at h; contradiction
            · have hk' : k = n - 1 :=
                Nat.le_antisymm (Nat.le_sub_one_of_lt hk) (Nat.not_lt.mp hke)
              subst hk'
              rw [hlast_idx] at h; exact h
          · intro h
            exact ⟨n - 1, Nat.sub_lt hn_pos (d_true rfl), by rw [hlast_idx]; exact h⟩
        rw [hon_last, hfull_par, hpar_full, hprev_eq]
        change (if (isAboveEnd != startingAbove) = true then
                  if (crossProductSign64 lastPt firstPt pt == 0) = true then
                    PointInPolygonResult.isOn
                  else
                    if (if (decide (crossProductSign64 lastPt firstPt pt < 0) ==
                            isAboveEnd) = true
                        then !valEnd else valEnd) = true
                    then PointInPolygonResult.isInside
                    else PointInPolygonResult.isOutside
                else if valEnd = true then PointInPolygonResult.isInside
                else PointInPolygonResult.isOutside) =
               (if pointOnSeg pt lastPt firstPt = true then PointInPolygonResult.isOn
                else if (rayCrossingParityFrom pt polygon first (n - 1) ^^
                         edgeCrossesLeftRay pt lastPt firstPt) = true then
                  PointInPolygonResult.isInside
                else PointInPolygonResult.isOutside)
        by_cases hdiff : isAboveEnd != startingAbove
        · simp only [hdiff, ↓reduceIte]
          have hfirst_opp : if isAboveEnd then firstPt.y > pt.y else firstPt.y < pt.y := by
            dsimp only [startingAbove, firstPt] at hdiff ⊢
            cases isAboveEnd <;> simp at hdiff ⊢
            · exact hdiff
            · exact i_lt_of_le_ne hdiff (Ne.symm hfirst_y)
          have ⟨honIff, hxor⟩ :=
            pip_crossing_branch_spec pt lastPt firstPt isAboveEnd hlast hfirst_opp hlastNe
          have hcross_eq :
              crossProductSign64 lastPt firstPt pt = triSign (cross2 lastPt firstPt pt) :=
            crossProductSign64_exact lastPt firstPt pt
          by_cases hd0 : crossProductSign64 lastPt firstPt pt = 0
          · simp only [hd0, beq_self_eq_true, ↓reduceIte]
            have hc0 : cross2 lastPt firstPt pt = 0 := triSign_eq_zero (hcross_eq ▸ hd0)
            have hbox_x := pip_cross_zero_box_x hlast hfirst_opp hc0
            have hon : pointOnSeg pt lastPt firstPt = true := by
              unfold pointOnSeg
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              cases isAboveEnd <;>
                simp only [↓reduceIte, Bool.false_eq_true] at hlast hfirst_opp
              · exact ⟨⟨⟨⟨hc0, hbox_x.1⟩, hbox_x.2⟩,
                  i_min_le_of_le (Or.inr (Int.le_of_lt hfirst_opp))⟩,
                  i_le_max_of_le (Or.inl hlast)⟩
              · exact ⟨⟨⟨⟨hc0, hbox_x.1⟩, hbox_x.2⟩,
                  i_min_le_of_le (Or.inl hlast)⟩,
                  i_le_max_of_le (Or.inr (Int.le_of_lt hfirst_opp))⟩
            simp [hon]
          · have hdB : (crossProductSign64 lastPt firstPt pt == 0) = false :=
              beq_false_of_ne hd0
            simp only [hdB, Bool.false_eq_true, ↓reduceIte]
            have hcNe : cross2 lastPt firstPt pt ≠ 0 := by
              intro hc0; rw [hcross_eq, hc0] at hd0; exact hd0 rfl
            have hnotOn : pointOnSeg pt lastPt firstPt = false := by
              rw [Bool.eq_false_iff]; intro hon; exact hcNe (honIff.mp hon).2.2
            simp only [hnotOn, Bool.false_eq_true, ↓reduceIte]
            have hxor' := hxor hnotOn
            have hsame_tog :
                (decide (crossProductSign64 lastPt firstPt pt < 0) == isAboveEnd) =
                (if pt.x < firstPt.x && pt.x < lastPt.x then false
                 else if pt.x > lastPt.x && pt.x > firstPt.x then true
                 else decide (crossProductSign64 lastPt firstPt pt < 0) == isAboveEnd) := by
              rw [pip_toggle_eq hlast hfirst_opp hcNe, hcross_eq]; unfold triSign
              rcases Int.lt_trichotomy (cross2 lastPt firstPt pt) 0 with hlt | heq | hgt
              · have hng : ¬(cross2 lastPt firstPt pt > 0) := Int.not_lt.mpr (Int.le_of_lt hlt)
                cases isAboveEnd <;> simp [hng, hlt]
              · exact absurd heq hcNe
              · have hnl : ¬(cross2 lastPt firstPt pt < 0) := Int.not_lt.mpr (Int.le_of_lt hgt)
                cases isAboveEnd <;> simp [hgt, hnl]
            rw [← hsame_tog] at hxor'
            have hvalFinal := bool_xor_close_cross valEnd _ _ _ _ hvalEq hxor'
            rw [hvalFinal]
        · simp only [Bool.eq_false_iff.mpr hdiff, Bool.false_eq_true, ↓reduceIte]
          have hfirst_same : if isAboveEnd then firstPt.y < pt.y else firstPt.y > pt.y := by
            dsimp only [startingAbove, firstPt] at hdiff ⊢
            cases isAboveEnd <;> simp at hdiff ⊢
            · exact i_lt_of_le_ne hdiff (Ne.symm hfirst_y)
            · exact hdiff
          have ⟨hnotOn, hxor⟩ :=
            pip_same_side_step pt lastPt firstPt isAboveEnd hlast hfirst_same hlastNe
          have heff_first : effParity pt firstPt isAboveEnd = false := by
            unfold effParity
            simp [show (firstPt.y == pt.y) = false from beq_false_of_ne hfirst_y]
          rw [heff_first, Bool.xor_false] at hxor
          simp only [hnotOn, Bool.false_eq_true, ↓reduceIte]
          have hvalFinal := bool_xor_close_same valEnd _ _ _ hvalEq hxor
          rw [hvalFinal]

end

end LeanQbe.T.Examples.Clipper2.Proofs
