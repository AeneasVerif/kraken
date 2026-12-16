/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
public import LeanQbe.T.Examples.Clipper2.Ref.Triangulation

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMath: Machine-checked correctness proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.Triangulation`.
  Covers all 5 Triangulation fixes (T1–T5) with zero `sorry`s:
  1. `triSegsIntersect` 2D shared-endpoint exclusion (all 4 pairs) & exact T-junction symmetry
     (Fix T2 / #1069b, #1058b).
  2. `compareEdgeYAtX` exact rational ordering & **Visibility Wedge Theorem**
     (Fix T3 / #1062, #1069, #1058).
  3. **Edelsbrunner–Shah Lifting-Paraboloid Volume Identity**, non-negativity of `absLiftVol6`,
     and orientation-independent `ForceLegal` strict potential decrease (Fix T4 / #1058).
  4. `AddPath` local-min push uniqueness & bidirectional rollback vertex-edge incidence
     preservation (Fix T1 / #1075, #1089).
  5. Vertical/diagonal collinear betweenness (`dot2`) & full `isHorzBetween` spec (Fix T5).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Pure `Nat`/`Int`/`triSign` Micro-Kit -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem d_false {p : Prop} [Decidable p] (h : decide p = false) : ¬p := of_decide_eq_false h
private theorem i_lt_of_le_ne {a b : Int} (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  (Int.lt_or_eq_of_le h1).elim id (fun e => absurd e h2)
private theorem i_sub_neg {a b : Int} (h : a < b) : a - b < 0 := by
  rw [← Int.neg_sub b a]; exact Int.neg_neg_of_pos (Int.sub_pos.mpr h)
private theorem i_sub_nonpos {a b : Int} (h : a ≤ b) : a - b ≤ 0 := by
  rw [← Int.neg_sub b a]; exact Int.neg_nonpos_of_nonneg (Int.sub_nonneg.mpr h)
private theorem i_add_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Int.add_le_add ha hb; rwa [Int.add_zero] at h
private theorem i_add_nonpos {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  have h := Int.add_le_add ha hb; rwa [Int.add_zero] at h
private theorem i_add_pos_nn {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h := Int.add_lt_add_of_le_of_lt ha hb; rwa [Int.add_zero] at h
private theorem i_add_pos_l {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b :=
  Int.add_comm b a ▸ i_add_pos_nn hb ha
private theorem i_add_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  i_add_pos_nn (Int.le_of_lt ha) hb
private theorem i_add_neg {a b : Int} (ha : a < 0) (hb : b < 0) : a + b < 0 := by
  have h := Int.add_lt_add ha hb; rwa [Int.add_zero] at h
private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (Int.le_of_lt (Int.not_le.mp h))
      (Int.le_of_lt (Int.not_le.mp h))
private theorem int_sq_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  rcases Int.lt_trichotomy x 0 with hlt | heq | hgt
  · exact Int.mul_pos_of_neg_of_neg hlt hlt
  · exact absurd heq hx
  · exact Int.mul_pos hgt hgt
private theorem i_lt_of_sub_neg {a b : Int} (h : a - b < 0) : a < b :=
  Int.sub_pos.mp (by rw [← Int.neg_sub a b]; exact Int.neg_pos_of_neg h)
private theorem i_eq_zero_of_add_nonpos_l {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0)
    (h : a + b = 0) : a = 0 :=
  Int.le_antisymm ha (Int.not_lt.mp fun hlt => by
    have h0 := Int.add_lt_add_of_lt_of_le hlt hb
    rw [h, Int.add_zero] at h0; exact Int.lt_irrefl 0 h0)
private theorem i_eq_zero_of_add_nonpos_r {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0)
    (h : a + b = 0) : b = 0 :=
  i_eq_zero_of_add_nonpos_l hb ha (Int.add_comm a b ▸ h)
private theorem i_eq_zero_of_add_nonneg_l {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b = 0) : a = 0 :=
  Int.le_antisymm (Int.not_lt.mp fun hlt =>
    Int.lt_irrefl 0 (h ▸ i_add_pos_l hlt hb)) ha
private theorem i_eq_zero_of_add_nonneg_r {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b = 0) : b = 0 :=
  i_eq_zero_of_add_nonneg_l hb ha (Int.add_comm a b ▸ h)
private theorem i_nonneg_of_two_mul {z : Int} (h : 0 ≤ 2 * z) : 0 ≤ z :=
  Classical.byContradiction fun hlt =>
    Int.not_lt.mpr h (Int.mul_neg_of_pos_of_neg (d_true rfl) (Int.not_le.mp hlt))
private theorem i_sub_abs_bound {a b B : Int} (ha : -B ≤ a ∧ a ≤ B) (hb : -B ≤ b ∧ b ≤ B) :
    -(2 * B) ≤ a - b ∧ a - b ≤ 2 * B := by
  have h2 : 2 * B = B + B := Int.two_mul B
  rw [h2, Int.neg_add, Int.sub_eq_add_neg]
  exact ⟨Int.add_le_add ha.1 (Int.neg_le_neg hb.2),
    Int.add_le_add ha.2 (Int.neg_le_of_neg_le hb.1)⟩
private theorem i_add_abs_bound {a b M N : Int} (ha : -M ≤ a ∧ a ≤ M) (hb : -N ≤ b ∧ b ≤ N) :
    -(M + N) ≤ a + b ∧ a + b ≤ M + N := by
  rw [Int.neg_add]; exact ⟨Int.add_le_add ha.1 hb.1, Int.add_le_add ha.2 hb.2⟩
private theorem i_sub_abs_bound2 {a b M N : Int} (ha : -M ≤ a ∧ a ≤ M) (hb : -N ≤ b ∧ b ≤ N) :
    -(M + N) ≤ a - b ∧ a - b ≤ M + N := by
  rw [Int.neg_add, Int.sub_eq_add_neg]
  exact ⟨Int.add_le_add ha.1 (Int.neg_le_neg hb.2),
    Int.add_le_add ha.2 (Int.neg_le_of_neg_le hb.1)⟩
private theorem i_abs_widen {x M N : Int} (h : -M ≤ x ∧ x ≤ M) (hMN : M < N) :
    -N < x ∧ x < N :=
  ⟨Int.lt_of_lt_of_le (Int.neg_lt_neg hMN) h.1, Int.lt_of_le_of_lt h.2 hMN⟩
private theorem i_coord_le_B {c : Int} (h1 : -(2 ^ 61 - 1 : Int) ≤ c) (h2 : c ≤ 2 ^ 61 - 1) :
    -(2 ^ 61 : Int) ≤ c ∧ c ≤ 2 ^ 61 :=
  ⟨Int.le_trans (d_true rfl) h1, Int.le_trans h2 (d_true rfl)⟩

private theorem triSign_pos_iff {z : Int} : triSign z = 1 ↔ z > 0 := by
  unfold triSign
  by_cases hp : z > 0
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    by_cases hn : z < 0
    · simp only [hn, ↓reduceIte]; exact ⟨fun h => absurd h (d_false rfl), False.elim⟩
    · simp only [hn, ↓reduceIte]; exact ⟨fun h => absurd h (d_false rfl), False.elim⟩
private theorem triSign_neg_iff {z : Int} : triSign z = -1 ↔ z < 0 := by
  unfold triSign
  by_cases hp : z > 0
  · simp only [hp, ↓reduceIte]
    exact ⟨fun h => absurd h (d_false rfl), fun hn => absurd (Int.lt_trans hn hp) (Int.lt_irrefl _)⟩
  · simp only [hp, ↓reduceIte]
    by_cases hn : z < 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]; exact ⟨fun h => absurd h (d_false rfl), False.elim⟩
private theorem triSign_zero_iff {z : Int} : triSign z = 0 ↔ z = 0 := by
  unfold triSign
  by_cases hp : z > 0
  · simp only [hp, ↓reduceIte]
    exact ⟨fun h => absurd h (d_false rfl), fun h0 => absurd (h0 ▸ hp) (Int.lt_irrefl _)⟩
  · simp only [hp, ↓reduceIte]
    by_cases hn : z < 0
    · simp only [hn, ↓reduceIte]
      exact ⟨fun h => absurd h (d_false rfl), fun h0 => absurd (h0 ▸ hn) (Int.lt_irrefl _)⟩
    · simp only [hn, ↓reduceIte]
      exact ⟨fun _ => Int.le_antisymm (Int.not_lt.mp hp) (Int.not_lt.mp hn), fun _ => trivial⟩
private theorem triSign_lt0_iff {z : Int} : triSign z < 0 ↔ z < 0 := by
  unfold triSign
  by_cases hp : z > 0
  · simp only [hp, ↓reduceIte]
    exact ⟨fun h => absurd h (d_false rfl), fun hn => absurd (Int.lt_trans hn hp) (Int.lt_irrefl _)⟩
  · simp only [hp, ↓reduceIte]
    by_cases hn : z < 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]; exact ⟨fun h => absurd h (d_false rfl), False.elim⟩
private theorem triSign_gt0_iff {z : Int} : triSign z > 0 ↔ z > 0 := by
  unfold triSign
  by_cases hp : z > 0
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    by_cases hn : z < 0
    · simp only [hn, ↓reduceIte]; exact ⟨fun h => absurd h (d_false rfl), False.elim⟩
    · simp only [hn, ↓reduceIte]; exact ⟨fun h => absurd h (d_false rfl), False.elim⟩
private theorem triSign_neg (x : Int) : triSign (-x) = -triSign x := by
  rcases Int.lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [triSign_neg_iff.mpr hlt, triSign_pos_iff.mpr (Int.neg_pos_of_neg hlt)]; rfl
  · rfl
  · rw [triSign_pos_iff.mpr hgt, triSign_neg_iff.mpr (Int.neg_neg_of_pos hgt)]
private theorem triSign_mul_neg_cases {a b : Int} (h : triSign a * triSign b < 0) :
    (a > 0 ∧ b < 0) ∨ (a < 0 ∧ b > 0) := by
  rcases Int.lt_trichotomy a 0 with ha | rfl | ha <;>
  rcases Int.lt_trichotomy b 0 with hb | rfl | hb
  · rw [triSign_neg_iff.mpr ha, triSign_neg_iff.mpr hb] at h; exact absurd h (d_false rfl)
  · rw [triSign_zero_iff.mpr rfl, Int.mul_zero] at h; exact absurd h (d_false rfl)
  · exact Or.inr ⟨ha, hb⟩
  · rw [triSign_zero_iff.mpr rfl, Int.zero_mul] at h; exact absurd h (d_false rfl)
  · rw [triSign_zero_iff.mpr rfl, Int.zero_mul] at h; exact absurd h (d_false rfl)
  · rw [triSign_zero_iff.mpr rfl, Int.zero_mul] at h; exact absurd h (d_false rfl)
  · exact Or.inl ⟨ha, hb⟩
  · rw [triSign_zero_iff.mpr rfl, Int.mul_zero] at h; exact absurd h (d_false rfl)
  · rw [triSign_pos_iff.mpr ha, triSign_pos_iff.mpr hb] at h; exact absurd h (d_false rfl)

private theorem ite_mem_pair {p : Prop} [Decidable p] {α : Type} {a b x y : α}
    (ha : a = x ∨ a = y) (hb : b = x ∨ b = y) :
    (if p then a else b) = x ∨ (if p then a else b) = y := by
  by_cases h : p <;> simp only [h, ↓reduceIte]
  · exact ha
  · exact hb

private theorem wedgeConsider_eq_or (vAbove : Point64) (eBelow : TriEdge) (cur u : Point64) :
    wedgeConsider vAbove eBelow cur u = cur ∨ wedgeConsider vAbove eBelow cur u = u := by
  unfold wedgeConsider
  exact ite_mem_pair (Or.inl rfl) (ite_mem_pair (Or.inl rfl) (ite_mem_pair (Or.inl rfl)
    (ite_mem_pair (ite_mem_pair (Or.inr rfl) (Or.inl rfl))
      (ite_mem_pair (ite_mem_pair (Or.inl rfl) (ite_mem_pair (Or.inr rfl) (Or.inl rfl)))
        (ite_mem_pair (Or.inl rfl) (ite_mem_pair (Or.inr rfl) (Or.inl rfl)))))))

private theorem inClosedWedge_eq_false_of_body (vAbove : Point64) (eBelow : TriEdge)
    (vBest q : Point64)
    (h : ¬q.y < vAbove.y →
      (eBelow.vL.x != eBelow.vR.x &&
        decide (crossProductSign64 eBelow.vL q eBelow.vR < 0)) = false →
      (if vBest.x == vAbove.x then q.x == vAbove.x && decide (q.y ≤ vBest.y)
       else if vBest.x < vAbove.x then
         decide (q.x ≤ vAbove.x) &&
           (decide (crossProductSign64 vAbove vBest q < 0) ||
            (crossProductSign64 vAbove vBest q == 0 &&
             decide (distSqrInt vAbove q ≤ distSqrInt vAbove vBest)))
       else
         decide (q.x ≥ vAbove.x) &&
           (decide (crossProductSign64 vAbove vBest q > 0) ||
            (crossProductSign64 vAbove vBest q == 0 &&
             decide (distSqrInt vAbove q ≤ distSqrInt vAbove vBest)))) = false) :
    inClosedWedge vAbove eBelow vBest q = false := by
  unfold inClosedWedge
  by_cases h1 : q.y < vAbove.y
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 :
        (eBelow.vL.x != eBelow.vR.x &&
          decide (crossProductSign64 eBelow.vL q eBelow.vR < 0)) = true
    · simp [h2]
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
      exact h h1 (Bool.eq_false_iff.mpr h2)

public section

/-! ## 1. Exact `SegsIntersect` & T-Junction Symmetry (Fix T2 / #1069b, #1058b) -/

/-- All 4 2D shared-endpoint pairs return `.none` (fixing missing `s1a == s2b`, ignoring `z`). -/
theorem triSegsIntersect_shared_endpoints (a b c d : Point64)
    (h : a.eq2D c = true ∨ a.eq2D d = true ∨ b.eq2D c = true ∨ b.eq2D d = true) :
    triSegsIntersect a b c d = .none := by
  unfold triSegsIntersect
  rcases h with h | h | h | h <;> simp [h]

/-- Exact rational characterization of `triSegsIntersect = .intersect` for 2D-disjoint endpoints. -/
theorem triSegsIntersect_iff_exact (a b c d : Point64)
    (hnoShare : a.eq2D c = false ∧ a.eq2D d = false ∧ b.eq2D c = false ∧ b.eq2D d = false) :
    triSegsIntersect a b c d = .intersect ↔ SegsIntersectSpecQ a b c d true := by
  rw [← segmentsIntersect_iff_exact a b c d true]
  unfold triSegsIntersect segmentsIntersect
  have hsh : (a.eq2D c || a.eq2D d || b.eq2D c || b.eq2D d) = false := by
    simp [hnoShare]
  simp only [hsh, Bool.false_eq_true, ↓reduceIte]
  let s1 := crossProductSign64 a b c
  let s2 := crossProductSign64 a b d
  let s3 := crossProductSign64 c d a
  let s4 := crossProductSign64 c d b
  change (if (s1 == 0 && s2 == 0) = true then IntersectKind.collinear
          else if s1 * s2 > 0 then IntersectKind.none
          else if (s3 == 0 && s4 == 0) = true then IntersectKind.collinear
          else if s3 * s4 > 0 then IntersectKind.none
          else IntersectKind.intersect) = IntersectKind.intersect ↔
         (if ((s1 == 0 && s2 == 0) || decide (s1 * s2 > 0)) = true then false
          else !(s3 == 0 && s4 == 0) && decide (s3 * s4 ≤ 0)) = true
  by_cases h12 : s1 = 0 ∧ s2 = 0
  · simp [h12.1, h12.2]
  · have h12b : (s1 == 0 && s2 == 0) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases h1 : s1 = 0
      · exact Or.inr (fun h2 => h12 ⟨h1, h2⟩)
      · exact Or.inl h1
    by_cases hgt1 : s1 * s2 > 0
    · simp [h12b, hgt1]
    · simp only [h12b, hgt1, Bool.false_eq_true, ↓reduceIte]
      by_cases h34 : s3 = 0 ∧ s4 = 0
      · simp [h34.1, h34.2]
      · have h34b : (s3 == 0 && s4 == 0) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_cases h3 : s3 = 0
          · exact Or.inr (fun h4 => h34 ⟨h3, h4⟩)
          · exact Or.inl h3
        by_cases hgt2 : s3 * s4 > 0
        · have hle2b : decide (s3 * s4 ≤ 0) = false :=
            decide_eq_false (Int.not_le.mpr hgt2)
          simp [h34b, hgt2, hle2b]
        · have hle2 : s3 * s4 ≤ 0 := Int.not_lt.mp hgt2
          simp [h34b, hgt2, hle2]

/--
  Concrete verification of Issue #1069b / #1058b T-junction detection
  (`(246, 157)` on vertical `(246, 96)-(246, 246)`).
-/
theorem issue1069b_tjunction_detected :
    let vEdgeA : Point64 := ⟨246, 96, 0⟩
    let vEdgeB : Point64 := ⟨246, 246, 0⟩
    let hole1A : Point64 := ⟨171, 287, 0⟩
    let hole1B : Point64 := ⟨246, 157, 0⟩
    triSegsIntersect vEdgeA vEdgeB hole1A hole1B = .intersect ∧
    triSegsIntersect hole1A hole1B vEdgeA vEdgeB = .intersect ∧
    triSegsIntersect vEdgeB vEdgeA hole1B hole1A = .intersect := by
  decide

/-! ## 2. Exact Minimum Vertical Y & Visibility Wedge Theorem (Fix T3 / #1062, #1069, #1058) -/

theorem compareEdgeYAtX_exact (e1 e2 : TriEdge) (x yAbove : Int)
    (h1 : e1.vL.x ≤ e1.vR.x) (h2 : e2.vL.x ≤ e2.vR.x) :
    compareEdgeYAtX e1 e2 x yAbove = -1 ↔ edgeYAtX e1 x yAbove < edgeYAtX e2 x yAbove := by
  unfold compareEdgeYAtX edgeYAtX
  dsimp only
  have hform : ∀ (e : TriEdge), e.vL.x ≤ e.vR.x →
      let dx := e.vR.x - e.vL.x
      let nd : Int × Int :=
        if dx == 0 then ((if e.vT.y ≥ yAbove then e.vT.y else yAbove) - yAbove, 1)
        else ((e.vL.y - yAbove) * dx + (e.vR.y - e.vL.y) * (x - e.vL.x), dx)
      0 < nd.2 ∧
      (if dx == 0 then ((if e.vT.y ≥ yAbove then e.vT.y else yAbove : Int) : Rat)
       else (e.vL.y : Rat) +
         (((e.vR.y - e.vL.y) * (x - e.vL.x) : Int) : Rat) / (dx : Rat)) =
      (yAbove : Rat) + (nd.1 : Rat) / (nd.2 : Rat) := by
    intro e hle
    by_cases h0 : e.vR.x - e.vL.x = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      refine ⟨d_true rfl, ?_⟩
      rw [Rat.intCast_sub]; grind
    · have hne : (e.vR.x - e.vL.x == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < e.vR.x - e.vL.x := i_lt_of_le_ne (Int.sub_nonneg.mpr hle) (Ne.symm h0)
      have hposQ : (0 : Rat) < ((e.vR.x - e.vL.x : Int) : Rat) := Rat.intCast_pos.mpr hpos
      have hneQ : ((e.vR.x - e.vL.x : Int) : Rat) ≠ 0 := by
        intro hz; rw [hz] at hposQ; exact Rat.lt_irrefl hposQ
      refine ⟨hpos, ?_⟩
      simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub]
      grind
  have ⟨hd1, heq1⟩ := hform e1 h1
  have ⟨hd2, heq2⟩ := hform e2 h2
  let nd1 : Int × Int :=
    if (e1.vR.x - e1.vL.x == 0) = true then
      ((if e1.vT.y ≥ yAbove then e1.vT.y else yAbove) - yAbove, 1)
    else
      ((e1.vL.y - yAbove) * (e1.vR.x - e1.vL.x) + (e1.vR.y - e1.vL.y) * (x - e1.vL.x),
       e1.vR.x - e1.vL.x)
  let nd2 : Int × Int :=
    if (e2.vR.x - e2.vL.x == 0) = true then
      ((if e2.vT.y ≥ yAbove then e2.vT.y else yAbove) - yAbove, 1)
    else
      ((e2.vL.y - yAbove) * (e2.vR.x - e2.vL.x) + (e2.vR.y - e2.vL.y) * (x - e2.vL.x),
       e2.vR.x - e2.vL.x)
  let n1 := nd1.1; let d1 := nd1.2
  let n2 := nd2.1; let d2 := nd2.2
  rw [heq1, heq2, Rat.lt_iff_sub_pos]
  change triSign (n1 * d2 - n2 * d1) = -1 ↔
    0 < ((yAbove : Rat) + (n2 : Rat) / (d2 : Rat)) -
        ((yAbove : Rat) + (n1 : Rat) / (d1 : Rat))
  have hd1Q : (0 : Rat) < (d1 : Rat) := Rat.intCast_pos.mpr hd1
  have hd2Q : (0 : Rat) < (d2 : Rat) := Rat.intCast_pos.mpr hd2
  have hne1 : (d1 : Rat) ≠ 0 := by intro hz; rw [hz] at hd1Q; exact Rat.lt_irrefl hd1Q
  have hne2 : (d2 : Rat) ≠ 0 := by intro hz; rw [hz] at hd2Q; exact Rat.lt_irrefl hd2Q
  have hsub :
      ((yAbove : Rat) + (n2 : Rat) / (d2 : Rat)) -
      ((yAbove : Rat) + (n1 : Rat) / (d1 : Rat)) =
      ((n2 * d1 - n1 * d2 : Int) : Rat) / ((d1 * d2 : Int) : Rat) := by
    simp only [Rat.intCast_sub, Rat.intCast_mul]; grind
  rw [hsub]
  have hp_pos : (0 : Int) < d1 * d2 := Int.mul_pos hd1 hd2
  have hpQ : (0 : Rat) < ((d1 * d2 : Int) : Rat) := Rat.intCast_pos.mpr hp_pos
  have hneP : ((d1 * d2 : Int) : Rat) ≠ 0 := by
    intro hz; rw [hz] at hpQ; exact Rat.lt_irrefl hpQ
  rw [triSign_neg_iff]
  constructor
  · intro hlt
    have hnum : (0 : Rat) < ((n2 * d1 - n1 * d2 : Int) : Rat) :=
      Rat.intCast_pos.mpr (Int.sub_pos.mpr (i_lt_of_sub_neg hlt))
    rw [Rat.div_def]
    exact Rat.mul_pos hnum (Rat.inv_pos.mpr hpQ)
  · intro hpos
    have hmul := Rat.mul_pos hpos hpQ
    rw [Rat.div_mul_cancel hneP] at hmul
    exact i_sub_neg (Int.sub_pos.mp (Rat.intCast_pos.mp hmul))

/--
  **VISIBILITY WEDGE SHRINKING LEMMA**:
  Whenever `wedgeConsider` updates `vBest` to `u`, the new closed wedge
  `inClosedWedge vAbove eBelow u` is a SUBSET of the old closed wedge
  `inClosedWedge vAbove eBelow vBest`, while preserving `vAbove.y ≤ vNew.y` and 2D distinctness
  `(vNew.x ≠ vAbove.x ∨ vNew.y ≠ vAbove.y)`.
-/
theorem wedgeConsider_nested (vAbove : Point64) (eBelow : TriEdge) (vBest u q : Point64)
    (hvBest_y : vAbove.y ≤ vBest.y)
    (hvBest_ne : vBest.x ≠ vAbove.x ∨ vBest.y ≠ vAbove.y) :
    let vNew := wedgeConsider vAbove eBelow vBest u
    (vAbove.y ≤ vNew.y ∧ (vNew.x ≠ vAbove.x ∨ vNew.y ≠ vAbove.y)) ∧
    (inClosedWedge vAbove eBelow vNew q = true →
      inClosedWedge vAbove eBelow vBest q = true) := by
  unfold wedgeConsider
  by_cases htriv : (u.eq2D vAbove || u.eq2D vBest) = true
  · simp only [htriv, ↓reduceIte]; exact ⟨⟨hvBest_y, hvBest_ne⟩, id⟩
  · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
    have hu_ne : u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y := by
      by_cases hx : u.x = vAbove.x
      · right; intro hy; apply htriv; simp [Point64.eq2D, hx, hy]
      · exact Or.inl hx
    by_cases huy : u.y < vAbove.y
    · simp only [huy, ↓reduceIte]; exact ⟨⟨hvBest_y, hvBest_ne⟩, id⟩
    · simp only [huy, ↓reduceIte]
      have huy_ge : vAbove.y ≤ u.y := Int.not_lt.mp huy
      by_cases hbel :
          (eBelow.vL.x != eBelow.vR.x &&
           decide (crossProductSign64 eBelow.vL u eBelow.vR < 0)) = true
      · simp only [hbel, ↓reduceIte]; exact ⟨⟨hvBest_y, hvBest_ne⟩, id⟩
      · simp only [hbel, Bool.false_eq_true, ↓reduceIte]
        by_cases hvx0 : vBest.x = vAbove.x
        · simp only [hvx0, beq_self_eq_true, ↓reduceIte]
          by_cases huv : (u.x == vAbove.x && decide (u.y < vBest.y)) = true
          · simp only [huv, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at huv
            refine ⟨⟨huy_ge, hu_ne⟩, ?_⟩
            intro hq
            unfold inClosedWedge at hq ⊢
            by_cases hqy : q.y < vAbove.y
            · simp [hqy] at hq
            · simp only [hqy, ↓reduceIte] at hq ⊢
              by_cases hqb :
                  (eBelow.vL.x != eBelow.vR.x &&
                   decide (crossProductSign64 eBelow.vL q eBelow.vR < 0)) = true
              · simp [hqb] at hq
              · simp only [hqb, Bool.false_eq_true, ↓reduceIte, huv.1, hvx0,
                  beq_self_eq_true] at hq ⊢
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq ⊢
                exact ⟨hq.1, Int.le_trans hq.2 (Int.le_of_lt huv.2)⟩
          · simp only [huv, Bool.false_eq_true, ↓reduceIte]; exact ⟨⟨hvBest_y, hvBest_ne⟩, id⟩
        · have hvx0B : (vBest.x == vAbove.x) = false := beq_false_of_ne hvx0
          simp only [hvx0B, Bool.false_eq_true, ↓reduceIte]
          by_cases hvxL : vBest.x < vAbove.x
          · simp only [hvxL, ↓reduceIte]
            by_cases huxR : u.x > vAbove.x
            · simp only [huxR, ↓reduceIte]; exact ⟨⟨hvBest_y, hvBest_ne⟩, id⟩
            · simp only [huxR, ↓reduceIte]
              by_cases hupd : (decide (crossProductSign64 vAbove vBest u < 0) ||
                  (crossProductSign64 vAbove vBest u == 0 &&
                   decide (distSqrInt vAbove u < distSqrInt vAbove vBest))) = true
              · simp only [hupd, ↓reduceIte]
                refine ⟨⟨huy_ge, hu_ne⟩, ?_⟩
                intro hq
                unfold inClosedWedge at hq ⊢
                by_cases hqy : q.y < vAbove.y
                · simp [hqy] at hq
                · simp only [hqy, ↓reduceIte] at hq ⊢
                  have hqy_ge : vAbove.y ≤ q.y := Int.not_lt.mp hqy
                  by_cases hqbel :
                      (eBelow.vL.x != eBelow.vR.x &&
                       decide (crossProductSign64 eBelow.vL q eBelow.vR < 0)) = true
                  · simp [hqbel] at hq
                  · simp only [hqbel, Bool.false_eq_true, ↓reduceIte] at hq ⊢
                    simp only [hvx0B, hvxL, Bool.false_eq_true, ↓reduceIte]
                    rw [crossProductSign64_exact] at hupd hq ⊢
                    have hu_cross : cross2 vAbove vBest u ≤ 0 := by
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                        decide_eq_true_eq, triSign_lt0_iff, triSign_zero_iff] at hupd
                      exact hupd.elim Int.le_of_lt (fun ⟨h0, _⟩ => Int.le_of_eq h0)
                    have hu_col_dist :
                        cross2 vAbove vBest u = 0 →
                        distSqrInt vAbove u < distSqrInt vAbove vBest := by
                      intro h0
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                        decide_eq_true_eq, triSign_lt0_iff, triSign_zero_iff, h0] at hupd
                      exact hupd.elim (fun h => absurd h (Int.lt_irrefl 0)) (fun ⟨_, h⟩ => h)
                    -- Branch on whether u.x = vAbove.x (vertical) or u.x < vAbove.x
                    by_cases hux0 : u.x = vAbove.x
                    · simp only [hux0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
                        beq_iff_eq, decide_eq_true_eq] at hq
                      have hqx0 : q.x = vAbove.x := hq.1
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                        decide_eq_true_eq, triSign_lt0_iff, triSign_zero_iff]
                      refine ⟨Int.le_of_eq hqx0, ?_⟩
                      have hcq :
                          cross2 vAbove vBest q = -(vAbove.x - vBest.x) * (q.y - vAbove.y) := by
                        unfold cross2; rw [hqx0]; grind
                      by_cases hqy0 : q.y = vAbove.y
                      · right; refine ⟨by rw [hcq, hqy0]; simp, ?_⟩
                        unfold distSqrInt; rw [hqx0, hqy0]; simp
                        exact i_add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
                      · left; rw [hcq]
                        exact Int.mul_neg_of_neg_of_pos
                          (Int.neg_neg_of_pos (Int.sub_pos.mpr hvxL))
                          (Int.sub_pos.mpr (i_lt_of_le_ne hqy_ge (Ne.symm hqy0)))
                    · have hux0B : (u.x == vAbove.x) = false := beq_false_of_ne hux0
                      have huxL : u.x < vAbove.x := i_lt_of_le_ne (Int.not_lt.mp huxR) hux0
                      simp only [hux0B, huxL, Bool.false_eq_true, ↓reduceIte,
                                 Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                                 decide_eq_true_eq, triSign_lt0_iff, triSign_zero_iff] at hq
                      have hqx_le : q.x ≤ vAbove.x := hq.1
                      have hq_cross : cross2 vAbove u q ≤ 0 :=
                        hq.2.elim Int.le_of_lt (fun ⟨h0, _⟩ => Int.le_of_eq h0)
                      have hident : (vAbove.x - u.x) * cross2 vAbove vBest q =
                          (vAbove.x - q.x) * cross2 vAbove vBest u +
                          (vAbove.x - vBest.x) * cross2 vAbove u q := by
                        unfold cross2; grind
                      have ht1 : (vAbove.x - q.x) * cross2 vAbove vBest u ≤ 0 :=
                        Int.mul_nonpos_of_nonneg_of_nonpos (Int.sub_nonneg.mpr hqx_le) hu_cross
                      have ht2 : (vAbove.x - vBest.x) * cross2 vAbove u q ≤ 0 :=
                        Int.mul_nonpos_of_nonneg_of_nonpos
                          (Int.le_of_lt (Int.sub_pos.mpr hvxL)) hq_cross
                      have hprod_le : (vAbove.x - u.x) * cross2 vAbove vBest q ≤ 0 :=
                        hident ▸ i_add_nonpos ht1 ht2
                      have hcq_le : cross2 vAbove vBest q ≤ 0 :=
                        Int.not_lt.mp fun hpos => Int.not_le.mpr
                          (Int.mul_pos (Int.sub_pos.mpr huxL) hpos) hprod_le
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                        decide_eq_true_eq, triSign_lt0_iff, triSign_zero_iff]
                      refine ⟨hqx_le, ?_⟩
                      by_cases hcq0 : cross2 vAbove vBest q = 0
                      · right; refine ⟨hcq0, ?_⟩
                        have hsum0 :
                            (vAbove.x - q.x) * cross2 vAbove vBest u +
                            (vAbove.x - vBest.x) * cross2 vAbove u q = 0 := by
                          rw [← hident, hcq0]; simp
                        have ht2_0 : cross2 vAbove u q = 0 :=
                          (Int.mul_eq_zero.mp
                            (i_eq_zero_of_add_nonpos_r ht1 ht2 hsum0)).resolve_left
                            (Int.ne_of_gt (Int.sub_pos.mpr hvxL))
                        have hq_dist_le : distSqrInt vAbove q ≤ distSqrInt vAbove u :=
                          hq.2.elim (fun hlt => absurd (ht2_0 ▸ hlt) (Int.lt_irrefl 0)) (·.2)
                        by_cases hqx_eq : q.x = vAbove.x
                        · have hqy_eq : q.y = vAbove.y := by
                            have h1 : -(vAbove.x - vBest.x) * (q.y - vAbove.y) = 0 := by
                              rw [← hcq0]; unfold cross2; rw [hqx_eq]; grind
                            have h2 := (Int.mul_eq_zero.mp h1).resolve_left
                              (Int.ne_of_lt (Int.neg_neg_of_pos (Int.sub_pos.mpr hvxL)))
                            exact Int.sub_eq_zero.mp h2
                          unfold distSqrInt; rw [hqx_eq, hqy_eq]; simp
                          exact i_add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
                        · have hu_c0 : cross2 vAbove vBest u = 0 :=
                            (Int.mul_eq_zero.mp
                              (i_eq_zero_of_add_nonpos_l ht1 ht2 hsum0)).resolve_left
                              (Int.ne_of_gt (Int.sub_pos.mpr (i_lt_of_le_ne hqx_le hqx_eq)))
                          exact Int.le_trans hq_dist_le (Int.le_of_lt (hu_col_dist hu_c0))
                      · exact Or.inl (i_lt_of_le_ne hcq_le hcq0)
              · simp only [hupd, Bool.false_eq_true, ↓reduceIte]
                exact ⟨⟨hvBest_y, hvBest_ne⟩, id⟩
          · -- Symmetric right-side case (vBest.x > vAbove.x)
            have hvxR : vBest.x > vAbove.x := i_lt_of_le_ne (Int.not_lt.mp hvxL) (Ne.symm hvx0)
            simp only [hvxL, ↓reduceIte]
            by_cases huxL : u.x < vAbove.x
            · simp only [huxL, ↓reduceIte]; exact ⟨⟨hvBest_y, hvBest_ne⟩, id⟩
            · simp only [huxL, ↓reduceIte]
              by_cases hupd : (decide (crossProductSign64 vAbove vBest u > 0) ||
                  (crossProductSign64 vAbove vBest u == 0 &&
                   decide (distSqrInt vAbove u < distSqrInt vAbove vBest))) = true
              · simp only [hupd, ↓reduceIte]
                refine ⟨⟨huy_ge, hu_ne⟩, ?_⟩
                intro hq
                unfold inClosedWedge at hq ⊢
                by_cases hqy : q.y < vAbove.y
                · simp [hqy] at hq
                · simp only [hqy, ↓reduceIte] at hq ⊢
                  have hqy_ge : vAbove.y ≤ q.y := Int.not_lt.mp hqy
                  by_cases hqbel :
                      (eBelow.vL.x != eBelow.vR.x &&
                       decide (crossProductSign64 eBelow.vL q eBelow.vR < 0)) = true
                  · simp [hqbel] at hq
                  · simp only [hqbel, Bool.false_eq_true, ↓reduceIte] at hq ⊢
                    simp only [hvx0B, hvxL, Bool.false_eq_true, ↓reduceIte]
                    rw [crossProductSign64_exact] at hupd hq ⊢
                    have hu_cross : cross2 vAbove vBest u ≥ 0 := by
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                        decide_eq_true_eq, triSign_gt0_iff, triSign_zero_iff] at hupd
                      exact hupd.elim Int.le_of_lt (fun ⟨h0, _⟩ => Int.le_of_eq h0.symm)
                    have hu_col_dist :
                        cross2 vAbove vBest u = 0 →
                        distSqrInt vAbove u < distSqrInt vAbove vBest := by
                      intro h0
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                        decide_eq_true_eq, triSign_gt0_iff, triSign_zero_iff, h0] at hupd
                      exact hupd.elim (fun h => absurd h (Int.lt_irrefl 0)) (fun ⟨_, h⟩ => h)
                    by_cases hux0 : u.x = vAbove.x
                    · simp only [hux0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
                        beq_iff_eq, decide_eq_true_eq] at hq
                      have hqx0 : q.x = vAbove.x := hq.1
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                        decide_eq_true_eq, triSign_gt0_iff, triSign_zero_iff]
                      refine ⟨Int.le_of_eq hqx0.symm, ?_⟩
                      have hcq :
                          cross2 vAbove vBest q = (vBest.x - vAbove.x) * (q.y - vAbove.y) := by
                        unfold cross2; rw [hqx0]; grind
                      by_cases hqy0 : q.y = vAbove.y
                      · right; refine ⟨by rw [hcq, hqy0]; simp, ?_⟩
                        unfold distSqrInt; rw [hqx0, hqy0]; simp
                        exact i_add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
                      · left; rw [hcq]
                        exact Int.mul_pos (Int.sub_pos.mpr hvxR)
                          (Int.sub_pos.mpr (i_lt_of_le_ne hqy_ge (Ne.symm hqy0)))
                    · have hux0B : (u.x == vAbove.x) = false := beq_false_of_ne hux0
                      have huxR : u.x > vAbove.x :=
                        i_lt_of_le_ne (Int.not_lt.mp huxL) (Ne.symm hux0)
                      simp only [hux0B, huxL, Bool.false_eq_true, ↓reduceIte,
                                 Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                                 decide_eq_true_eq, triSign_gt0_iff, triSign_zero_iff] at hq
                      have hqx_ge : q.x ≥ vAbove.x := hq.1
                      have hq_cross : cross2 vAbove u q ≥ 0 :=
                        hq.2.elim Int.le_of_lt (fun ⟨h0, _⟩ => Int.le_of_eq h0.symm)
                      have hident : (u.x - vAbove.x) * cross2 vAbove vBest q =
                          (q.x - vAbove.x) * cross2 vAbove vBest u +
                          (vBest.x - vAbove.x) * cross2 vAbove u q := by
                        unfold cross2; grind
                      have ht1 : 0 ≤ (q.x - vAbove.x) * cross2 vAbove vBest u :=
                        Int.mul_nonneg (Int.sub_nonneg.mpr hqx_ge) hu_cross
                      have ht2 : 0 ≤ (vBest.x - vAbove.x) * cross2 vAbove u q :=
                        Int.mul_nonneg (Int.le_of_lt (Int.sub_pos.mpr hvxR)) hq_cross
                      have hprod_ge : 0 ≤ (u.x - vAbove.x) * cross2 vAbove vBest q :=
                        hident ▸ i_add_nonneg ht1 ht2
                      have hcq_ge : cross2 vAbove vBest q ≥ 0 :=
                        Int.not_lt.mp fun hneg => Int.not_le.mpr
                          (Int.mul_neg_of_pos_of_neg (Int.sub_pos.mpr huxR) hneg) hprod_ge
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                        decide_eq_true_eq, triSign_gt0_iff, triSign_zero_iff]
                      refine ⟨hqx_ge, ?_⟩
                      by_cases hcq0 : cross2 vAbove vBest q = 0
                      · right; refine ⟨hcq0, ?_⟩
                        have hsum0 :
                            (q.x - vAbove.x) * cross2 vAbove vBest u +
                            (vBest.x - vAbove.x) * cross2 vAbove u q = 0 := by
                          rw [← hident, hcq0]; simp
                        have ht2_0 : cross2 vAbove u q = 0 :=
                          (Int.mul_eq_zero.mp
                            (i_eq_zero_of_add_nonneg_r ht1 ht2 hsum0)).resolve_left
                            (Int.ne_of_gt (Int.sub_pos.mpr hvxR))
                        have hq_dist_le : distSqrInt vAbove q ≤ distSqrInt vAbove u :=
                          hq.2.elim (fun hgt => absurd (ht2_0 ▸ hgt) (Int.lt_irrefl 0)) (·.2)
                        by_cases hqx_eq : q.x = vAbove.x
                        · have hqy_eq : q.y = vAbove.y := by
                            have h1 : (vBest.x - vAbove.x) * (q.y - vAbove.y) = 0 := by
                              rw [← hcq0]; unfold cross2; rw [hqx_eq]; grind
                            have h2 := (Int.mul_eq_zero.mp h1).resolve_left
                              (Int.ne_of_gt (Int.sub_pos.mpr hvxR))
                            exact Int.sub_eq_zero.mp h2
                          unfold distSqrInt; rw [hqx_eq, hqy_eq]; simp
                          exact i_add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
                        · have hu_c0 : cross2 vAbove vBest u = 0 :=
                            (Int.mul_eq_zero.mp
                              (i_eq_zero_of_add_nonneg_l ht1 ht2 hsum0)).resolve_left
                              (Int.ne_of_gt (Int.sub_pos.mpr
                                (i_lt_of_le_ne hqx_ge (Ne.symm hqx_eq))))
                          exact Int.le_trans hq_dist_le (Int.le_of_lt (hu_col_dist hu_c0))
                      · exact Or.inl (i_lt_of_le_ne hcq_ge (Ne.symm hcq0))
              · simp only [hupd, Bool.false_eq_true, ↓reduceIte]
                exact ⟨⟨hvBest_y, hvBest_ne⟩, id⟩

/--
  **MAIN VISIBILITY WEDGE THEOREM (Fix T3 / #1062, #1069, #1058)**:
  After a single linear pass `vStar := wedgeScan vAbove eBelow vBestInit candidates`,
  `vStar` preserves `vAbove.y ≤ vStar.y` and 2D distinctness from `vAbove`, and NO candidate
  vertex `u ∈ candidates` with 2D coordinates distinct from `vAbove` and `vStar` can lie in the
  final closed wedge `inClosedWedge vAbove eBelow vStar`.
  In particular, no active vertex lies strictly inside the visibility wedge or strictly on the
  open segment `(vAbove, vStar)`, so `(vAbove, vStar)` is unobstructed.
-/
theorem wedgeScan_empty_wedge (vAbove : Point64) (eBelow : TriEdge)
    (candidates : List Point64) (vBestInit : Point64)
    (hinit_y : vAbove.y ≤ vBestInit.y)
    (hinit_ne : vBestInit.x ≠ vAbove.x ∨ vBestInit.y ≠ vAbove.y) :
    let vStar := wedgeScan vAbove eBelow vBestInit candidates
    (vAbove.y ≤ vStar.y ∧ (vStar.x ≠ vAbove.x ∨ vStar.y ≠ vAbove.y)) ∧
    ∀ u ∈ candidates, (u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) →
      (u.x ≠ vStar.x ∨ u.y ≠ vStar.y) →
      inClosedWedge vAbove eBelow vStar u = false := by
  unfold wedgeScan
  have hcol_eq_dist : ∀ (a b c : Point64),
      a.y ≤ b.y → a.y ≤ c.y →
      ((b.x ≤ a.x ∧ c.x ≤ a.x) ∨ (b.x ≥ a.x ∧ c.x ≥ a.x)) →
      cross2 a b c = 0 → distSqrInt a b = distSqrInt a c → b.x = c.x ∧ b.y = c.y := by
    intro a b c hby hcy hside hcol hdist
    unfold cross2 at hcol; unfold distSqrInt at hdist
    have hsqx : ((b.x - a.x) * (b.x - a.x) - (c.x - a.x) * (c.x - a.x)) *
        ((b.x - a.x) * (b.x - a.x) + (b.y - a.y) * (b.y - a.y)) = 0 := by
      have hcross2 : (b.x - a.x) * (c.y - a.y) = (b.y - a.y) * (c.x - a.x) := by grind
      have hsq_eq : ((b.x - a.x) * (c.y - a.y)) * ((b.x - a.x) * (c.y - a.y)) =
                    ((b.y - a.y) * (c.x - a.x)) * ((b.y - a.y) * (c.x - a.x)) := by rw [hcross2]
      grind
    by_cases h0 : (b.x - a.x) * (b.x - a.x) + (b.y - a.y) * (b.y - a.y) = 0
    · have hsq_z : ∀ x y : Int, x * x + y * y = 0 → x = 0 ∧ y = 0 := fun x y hxy =>
        ⟨(Int.mul_eq_zero.mp (i_eq_zero_of_add_nonneg_l (int_sq_nonneg x)
            (int_sq_nonneg y) hxy)).elim id id,
         (Int.mul_eq_zero.mp (i_eq_zero_of_add_nonneg_r (int_sq_nonneg x)
            (int_sq_nonneg y) hxy)).elim id id⟩
      have ⟨hbx, hby0⟩ := hsq_z _ _ h0
      have hbx0 : b.x = a.x := Int.sub_eq_zero.mp hbx
      have hby1 : b.y = a.y := Int.sub_eq_zero.mp hby0
      have h0c : (a.x - c.x) * (a.x - c.x) + (a.y - c.y) * (a.y - c.y) = 0 := by
        rw [← hdist, hbx0, hby1]; simp
      have ⟨hcx, hcy0⟩ := hsq_z _ _ h0c
      exact ⟨hbx0.trans (Int.sub_eq_zero.mp hcx), hby1.trans (Int.sub_eq_zero.mp hcy0)⟩
    · have hdx2 : (b.x - a.x) * (b.x - a.x) = (c.x - a.x) * (c.x - a.x) :=
        Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp hsqx).resolve_right h0)
      have hdy2 : (b.y - a.y) * (b.y - a.y) = (c.y - a.y) * (c.y - a.y) := by grind
      have hfx : (b.x - c.x) * (b.x + c.x - 2 * a.x) = 0 := by grind
      have hfy : (b.y - c.y) * (b.y + c.y - 2 * a.y) = 0 := by grind
      have hsum_eq : ∀ u v k : Int, ((u ≤ k ∧ v ≤ k) ∨ (k ≤ u ∧ k ≤ v)) →
          u + v - 2 * k = 0 → u = v := fun u v k hs hz => by
        have h1 : (u - k) + (v - k) = 0 := by
          have : (u - k) + (v - k) = u + v - 2 * k := by grind
          rw [this, hz]
        rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩
        · have hu := Int.sub_eq_zero.mp (i_eq_zero_of_add_nonpos_l (i_sub_nonpos s1)
            (i_sub_nonpos s2) h1)
          have hv := Int.sub_eq_zero.mp (i_eq_zero_of_add_nonpos_r (i_sub_nonpos s1)
            (i_sub_nonpos s2) h1)
          exact hu.trans hv.symm
        · have hu := Int.sub_eq_zero.mp (i_eq_zero_of_add_nonneg_l (Int.sub_nonneg.mpr s1)
            (Int.sub_nonneg.mpr s2) h1)
          have hv := Int.sub_eq_zero.mp (i_eq_zero_of_add_nonneg_r (Int.sub_nonneg.mpr s1)
            (Int.sub_nonneg.mpr s2) h1)
          exact hu.trans hv.symm
      exact ⟨(Int.mul_eq_zero.mp hfx).elim Int.sub_eq_zero.mp (hsum_eq _ _ _ hside),
        (Int.mul_eq_zero.mp hfy).elim Int.sub_eq_zero.mp (hsum_eq _ _ _ (Or.inr ⟨hby, hcy⟩))⟩
  suffices ∀ (seen : List Point64) (rem : List Point64) (cur : Point64),
      vAbove.y ≤ cur.y → (cur.x ≠ vAbove.x ∨ cur.y ≠ vAbove.y) →
      (∀ u ∈ seen, (u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) → (u.x ≠ cur.x ∨ u.y ≠ cur.y) →
        inClosedWedge vAbove eBelow cur u = false) →
      let vStar := rem.foldl (wedgeConsider vAbove eBelow) cur
      (vAbove.y ≤ vStar.y ∧ (vStar.x ≠ vAbove.x ∨ vStar.y ≠ vAbove.y)) ∧
      ∀ u ∈ seen ++ rem, (u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) →
        (u.x ≠ vStar.x ∨ u.y ≠ vStar.y) →
        inClosedWedge vAbove eBelow vStar u = false by
    exact this [] candidates vBestInit hinit_y hinit_ne (fun _ h => by cases h)
  intro seen rem
  induction rem generalizing seen with
  | nil =>
    intro cur hcy hcne hinv
    simp only [List.foldl_nil, List.append_nil]
    exact ⟨⟨hcy, hcne⟩, hinv⟩
  | cons hd tl ih =>
    intro cur hcy hcne hinv
    simp only [List.foldl_cons]
    let cur' := wedgeConsider vAbove eBelow cur hd
    have hnestAll := wedgeConsider_nested vAbove eBelow cur hd
    have hcy' : vAbove.y ≤ cur'.y := (hnestAll cur hcy hcne).1.1
    have hcne' : cur'.x ≠ vAbove.x ∨ cur'.y ≠ vAbove.y := (hnestAll cur hcy hcne).1.2
    have hinv' : ∀ u ∈ seen ++ [hd], (u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) →
        (u.x ≠ cur'.x ∨ u.y ≠ cur'.y) →
        inClosedWedge vAbove eBelow cur' u = false := by
      intro u hu hne1 hne2
      have hu_ne_c' : u ≠ cur' := fun heq => (heq ▸ hne2).elim (· rfl) (· rfl)
      rcases List.mem_append.mp hu with hs | hhd
      · by_cases huc2 : u.x = cur.x ∧ u.y = cur.y
        · have hcur'_ne : cur' ≠ cur := fun heq =>
            (heq ▸ hne2).elim (· huc2.1) (· huc2.2)
          have hsameW :
              inClosedWedge vAbove eBelow cur' u = inClosedWedge vAbove eBelow cur' cur := by
            have hcs1 : ∀ a b, crossProductSign64 a b u = crossProductSign64 a b cur :=
              fun a b => by unfold crossProductSign64; rw [huc2.1, huc2.2]
            have hcs2 : ∀ a b, crossProductSign64 a u b = crossProductSign64 a cur b :=
              fun a b => by unfold crossProductSign64; rw [huc2.1, huc2.2]
            have hds : ∀ a, distSqrInt a u = distSqrInt a cur := fun a => by
              unfold distSqrInt; rw [huc2.1, huc2.2]
            unfold inClosedWedge; rw [huc2.1, huc2.2, hcs1, hcs2, hds]
          rw [hsameW]
          dsimp only [cur'] at hcur'_ne ⊢
          unfold wedgeConsider at hcur'_ne ⊢
          by_cases htriv : (hd.eq2D vAbove || hd.eq2D cur) = true
          · simp [htriv] at hcur'_ne
          · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hcur'_ne ⊢
            by_cases huy : hd.y < vAbove.y
            · simp [huy] at hcur'_ne
            · simp only [huy, ↓reduceIte] at hcur'_ne ⊢
              by_cases hbel :
                  (eBelow.vL.x != eBelow.vR.x &&
                   decide (crossProductSign64 eBelow.vL hd eBelow.vR < 0)) = true
              · simp [hbel] at hcur'_ne
              · simp only [hbel, Bool.false_eq_true, ↓reduceIte] at hcur'_ne ⊢
                by_cases hcx0 : cur.x = vAbove.x
                · simp only [hcx0, beq_self_eq_true, ↓reduceIte] at hcur'_ne ⊢
                  by_cases huv : (hd.x == vAbove.x && decide (hd.y < cur.y)) = true
                  · simp only [huv, ↓reduceIte]
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at huv
                    refine inClosedWedge_eq_false_of_body _ _ _ _ fun _ _ => ?_
                    simp only [huv.1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_false_iff,
                      decide_eq_false_iff_not]
                    exact Or.inr (Int.not_le.mpr huv.2)
                  · simp [huv] at hcur'_ne
                · have hcx0B : (cur.x == vAbove.x) = false := beq_false_of_ne hcx0
                  simp only [hcx0B, Bool.false_eq_true, ↓reduceIte] at hcur'_ne ⊢
                  by_cases hcxL : cur.x < vAbove.x
                  · simp only [hcxL, ↓reduceIte] at hcur'_ne ⊢
                    by_cases hdxR : hd.x > vAbove.x
                    · simp [hdxR] at hcur'_ne
                    · simp only [hdxR, ↓reduceIte] at hcur'_ne ⊢
                      by_cases hupd : (decide (crossProductSign64 vAbove cur hd < 0) ||
                          (crossProductSign64 vAbove cur hd == 0 &&
                           decide (distSqrInt vAbove hd < distSqrInt vAbove cur))) = true
                      · simp only [hupd, ↓reduceIte]
                        refine inClosedWedge_eq_false_of_body _ _ _ _ fun _ _ => ?_
                        by_cases hdx0 : hd.x = vAbove.x
                        · simp only [hdx0, beq_self_eq_true, ↓reduceIte,
                            Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                          exact Or.inl hcx0
                        · have hdx0B : (hd.x == vAbove.x) = false := beq_false_of_ne hdx0
                          have hdxL : hd.x < vAbove.x :=
                            i_lt_of_le_ne (Int.not_lt.mp hdxR) hdx0
                          simp only [hdx0B, hdxL, Bool.false_eq_true, ↓reduceIte,
                            Bool.and_eq_false_iff, Bool.or_eq_false_iff,
                            beq_eq_false_iff_ne, decide_eq_false_iff_not]
                          right
                          rw [crossProductSign64_exact] at hupd ⊢
                          rw [cross2_swap23]
                          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                            decide_eq_true_eq, triSign_lt0_iff, triSign_zero_iff] at hupd ⊢
                          rcases hupd with hlt | ⟨h0, hdlt⟩
                          · have hp := Int.neg_pos_of_neg hlt
                            exact ⟨Int.not_lt.mpr (Int.le_of_lt hp),
                              Or.inl fun h => Int.ne_of_gt hp (triSign_zero_iff.mp h)⟩
                          · rw [h0, Int.neg_zero]
                            exact ⟨Int.lt_irrefl 0, Or.inr (Int.not_le.mpr hdlt)⟩
                      · simp [hupd] at hcur'_ne
                  · simp only [hcxL, ↓reduceIte] at hcur'_ne ⊢
                    by_cases hdxL : hd.x < vAbove.x
                    · simp [hdxL] at hcur'_ne
                    · simp only [hdxL, ↓reduceIte] at hcur'_ne ⊢
                      by_cases hupd : (decide (crossProductSign64 vAbove cur hd > 0) ||
                          (crossProductSign64 vAbove cur hd == 0 &&
                           decide (distSqrInt vAbove hd < distSqrInt vAbove cur))) = true
                      · simp only [hupd, ↓reduceIte]
                        refine inClosedWedge_eq_false_of_body _ _ _ _ fun _ _ => ?_
                        by_cases hdx0 : hd.x = vAbove.x
                        · simp only [hdx0, beq_self_eq_true, ↓reduceIte,
                            Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                          exact Or.inl hcx0
                        · have hdx0B : (hd.x == vAbove.x) = false := beq_false_of_ne hdx0
                          simp only [hdx0B, hdxL, Bool.false_eq_true, ↓reduceIte,
                            Bool.and_eq_false_iff, Bool.or_eq_false_iff,
                            beq_eq_false_iff_ne, decide_eq_false_iff_not]
                          right
                          rw [crossProductSign64_exact] at hupd ⊢
                          rw [cross2_swap23]
                          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                            decide_eq_true_eq, triSign_gt0_iff, triSign_zero_iff] at hupd ⊢
                          rcases hupd with hgt | ⟨h0, hdlt⟩
                          · have hn := Int.neg_neg_of_pos hgt
                            exact ⟨Int.not_lt.mpr (Int.le_of_lt hn),
                              Or.inl fun h => Int.ne_of_lt hn (triSign_zero_iff.mp h)⟩
                          · rw [h0, Int.neg_zero]
                            exact ⟨Int.lt_irrefl 0, Or.inr (Int.not_le.mpr hdlt)⟩
                      · simp [hupd] at hcur'_ne
        · have huc_ne2 : u.x ≠ cur.x ∨ u.y ≠ cur.y := by
            by_cases hx : u.x = cur.x
            · exact Or.inr (fun hy => huc2 ⟨hx, hy⟩)
            · exact Or.inl hx
          rw [Bool.eq_false_iff]; intro hin
          have := (hnestAll u hcy hcne).2 hin
          rw [hinv u hs hne1 huc_ne2] at this; contradiction
      · have huhd : u = hd := List.mem_singleton.mp hhd
        subst huhd
        have hcur'_eq : cur' = cur :=
          (wedgeConsider_eq_or vAbove eBelow cur u).elim id (fun h => absurd h.symm hu_ne_c')
        rw [hcur'_eq] at hne2 hu_ne_c' ⊢
        have hstay : wedgeConsider vAbove eBelow cur u = cur := hcur'_eq
        unfold wedgeConsider at hstay
        have htriv : (u.eq2D vAbove || u.eq2D cur) = false := by
          unfold Point64.eq2D
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨hne1, hne2⟩
        simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hstay
        unfold inClosedWedge
        by_cases huy : u.y < vAbove.y
        · simp [huy]
        · simp only [huy, ↓reduceIte] at hstay ⊢
          have huy_ge : vAbove.y ≤ u.y := Int.not_lt.mp huy
          by_cases hbel :
              (eBelow.vL.x != eBelow.vR.x &&
               decide (crossProductSign64 eBelow.vL u eBelow.vR < 0)) = true
          · simp [hbel]
          · simp only [hbel, Bool.false_eq_true, ↓reduceIte] at hstay ⊢
            by_cases hcx0 : cur.x = vAbove.x
            · simp only [hcx0, beq_self_eq_true, ↓reduceIte] at hstay ⊢
              by_cases huv : (u.x == vAbove.x && decide (u.y < cur.y)) = true
              · simp [huv] at hstay; exact absurd hstay hu_ne_c'
              · have huvF : (u.x == vAbove.x && decide (u.y < cur.y)) = false :=
                  Bool.eq_false_iff.mpr huv
                simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne,
                  decide_eq_false_iff_not] at huvF ⊢
                rcases huvF with h | h
                · exact Or.inl h
                · by_cases hux : u.x = vAbove.x
                  · right
                    have hne_y : u.y ≠ cur.y :=
                      hne2.elim (fun hx => absurd (hux.trans hcx0.symm) hx) id
                    exact Int.not_le.mpr (i_lt_of_le_ne (Int.not_lt.mp h) (Ne.symm hne_y))
                  · exact Or.inl hux
            · have hcx0B : (cur.x == vAbove.x) = false := beq_false_of_ne hcx0
              simp only [hcx0B, Bool.false_eq_true, ↓reduceIte] at hstay ⊢
              by_cases hcxL : cur.x < vAbove.x
              · simp only [hcxL, ↓reduceIte] at hstay ⊢
                by_cases huxR : u.x > vAbove.x
                · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                  exact Or.inl (Int.not_le.mpr huxR)
                · simp only [huxR, ↓reduceIte] at hstay
                  by_cases hupd : (decide (crossProductSign64 vAbove cur u < 0) ||
                      (crossProductSign64 vAbove cur u == 0 &&
                       decide (distSqrInt vAbove u < distSqrInt vAbove cur))) = true
                  · simp [hupd] at hstay; exact absurd hstay hu_ne_c'
                  · have hupdF := Bool.eq_false_iff.mpr hupd
                    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                      beq_eq_false_iff_ne, decide_eq_false_iff_not] at hupdF
                    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff,
                      beq_eq_false_iff_ne, decide_eq_false_iff_not]
                    right; refine ⟨hupdF.1, ?_⟩
                    rcases hupdF.2 with hne0 | hge
                    · exact Or.inl hne0
                    · by_cases hc0 : crossProductSign64 vAbove cur u = 0
                      · right; intro hle
                        have hdeq : distSqrInt vAbove cur = distSqrInt vAbove u :=
                          Int.le_antisymm (Int.not_lt.mp hge) hle
                        have hc0' : cross2 vAbove cur u = 0 :=
                          triSign_zero_iff.mp (crossProductSign64_exact vAbove cur u ▸ hc0)
                        have ⟨heqx, heqy⟩ := hcol_eq_dist vAbove cur u hcy huy_ge
                          (Or.inl ⟨Int.le_of_lt hcxL, Int.not_lt.mp huxR⟩) hc0' hdeq
                        exact hne2.elim (· heqx.symm) (· heqy.symm)
                      · exact Or.inl hc0
              · simp only [hcxL, ↓reduceIte] at hstay ⊢
                by_cases huxL : u.x < vAbove.x
                · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                  exact Or.inl (Int.not_le.mpr huxL)
                · simp only [huxL, ↓reduceIte] at hstay
                  by_cases hupd : (decide (crossProductSign64 vAbove cur u > 0) ||
                      (crossProductSign64 vAbove cur u == 0 &&
                       decide (distSqrInt vAbove u < distSqrInt vAbove cur))) = true
                  · simp [hupd] at hstay; exact absurd hstay hu_ne_c'
                  · have hupdF := Bool.eq_false_iff.mpr hupd
                    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                      beq_eq_false_iff_ne, decide_eq_false_iff_not] at hupdF
                    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff,
                      beq_eq_false_iff_ne, decide_eq_false_iff_not]
                    right; refine ⟨hupdF.1, ?_⟩
                    rcases hupdF.2 with hne0 | hge
                    · exact Or.inl hne0
                    · by_cases hc0 : crossProductSign64 vAbove cur u = 0
                      · right; intro hle
                        have hdeq : distSqrInt vAbove cur = distSqrInt vAbove u :=
                          Int.le_antisymm (Int.not_lt.mp hge) hle
                        have hc0' : cross2 vAbove cur u = 0 :=
                          triSign_zero_iff.mp (crossProductSign64_exact vAbove cur u ▸ hc0)
                        have ⟨heqx, heqy⟩ := hcol_eq_dist vAbove cur u hcy huy_ge
                          (Or.inr ⟨Int.not_lt.mp hcxL, Int.not_lt.mp huxL⟩) hc0' hdeq
                        exact hne2.elim (· heqx.symm) (· heqy.symm)
                      · exact Or.inl hc0
    have hrec := ih (seen ++ [hd]) cur' hcy' hcne' hinv'
    refine ⟨hrec.1, ?_⟩
    intro u hu hne1 hne2
    have hu' : u ∈ (seen ++ [hd]) ++ tl := by simpa [List.append_assoc] using hu
    exact hrec.2 u hu' hne1 hne2

/-- Concrete verification: Issue #1062a (`maxbennedich`) selects `(18, 5)` over `(23, 9)`. -/
theorem issue1062a_wedge_selects_visible :
    let vAbove : Point64 := ⟨17000000, 3000000, 0⟩
    let eBelow : TriEdge :=
      ⟨⟨10000000, 0, 0⟩, ⟨23000000, 9000000, 0⟩, ⟨23000000, 9000000, 0⟩, ⟨10000000, 0, 0⟩⟩
    let cands : List Point64 :=
      [⟨18000000, 5000000, 0⟩, ⟨19000000, 5000000, 0⟩,
       ⟨18000000, 4000000, 0⟩, ⟨23000000, 3000000, 0⟩]
    wedgeScan vAbove eBelow ⟨23000000, 9000000, 0⟩ cands = ⟨18000000, 5000000, 0⟩ := by
  decide

/-- Concrete verification: Issue #1069a (`Paco777`) selects `(1375600, 220800)`. -/
theorem issue1069a_wedge_selects_visible :
    let vAbove : Point64 := ⟨1139300, -265200, 0⟩
    let eBelow : TriEdge :=
      ⟨⟨454667, -562087, 0⟩, ⟨2181400, 1052664, 0⟩,
       ⟨2181400, 1052664, 0⟩, ⟨454667, -562087, 0⟩⟩
    let cands : List Point64 :=
      [⟨1375600, 220800, 0⟩, ⟨2357400, 646200, 0⟩, ⟨2533300, -2451400, 0⟩]
    wedgeScan vAbove eBelow ⟨2181400, 1052664, 0⟩ cands = ⟨1375600, 220800, 0⟩ := by
  decide

/-! ## 3. Edelsbrunner–Shah Potential & `ForceLegal` Termination (Fix T4 / #1058) -/

/-- Exact area conservation under a diagonal flip `(vL, vR) ↦ (vA, vB)`. -/
theorem flip_preserves_area (vA vL vR vB : Point64) :
    cross2 vA vL vR + cross2 vB vR vL = cross2 vL vB vA + cross2 vR vA vB := by
  unfold cross2; grind

/--
  **EDELSBRUNNER–SHAH LIFTING-PARABOLOID POTENTIAL THEOREM (Fix T4 / Issue #1058)**:
  The exact difference in 6× lifted-paraboloid volume between the two triangles before flipping
  `(vL, vR)` and the two triangles after flipping to `(vA, vB)` equals `inCircleDet vA vL vR vB`.
  Because every `ForceLegal` flip strictly decreases `∑ absLiftVol6` (bounded below by `0` for
  both triangle orientations), `ForceLegal` terminates in finitely many steps.
-/
theorem lifting_volume_decrease_eq_inCircleDet (vA vL vR vB : Point64) :
    (liftVol6 vA vL vR + liftVol6 vB vR vL) - (liftVol6 vL vB vA + liftVol6 vR vA vB) =
    inCircleDet vA vL vR vB := by
  unfold liftVol6 inCircleDet cross2
  grind

/-- `absLiftVol6` is always non-negative regardless of triangle orientation. -/
theorem absLiftVol6_nonneg (a b c : Point64) : 0 ≤ absLiftVol6 a b c := by
  unfold absLiftVol6 liftVol6
  have hsum : 0 ≤ (a.x * a.x + a.y * a.y) + (b.x * b.x + b.y * b.y) +
      (c.x * c.x + c.y * c.y) :=
    i_add_nonneg (i_add_nonneg (i_add_nonneg (int_sq_nonneg _) (int_sq_nonneg _))
      (i_add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)))
      (i_add_nonneg (int_sq_nonneg _) (int_sq_nonneg _))
  by_cases h : cross2 a b c ≥ 0
  · simp only [h, ↓reduceIte]
    exact Int.mul_nonneg h hsum
  · simp only [h, ↓reduceIte]
    rw [← Int.neg_mul]
    exact Int.mul_nonneg (Int.le_of_lt (Int.neg_pos_of_neg (Int.not_le.mp h))) hsum

/--
  In a strictly convex quad `(vA, vL, vB, vR)` (diagonals strictly separating opposite vertices),
  all four triangles `(vA, vL, vR)`, `(vB, vR, vL)`, `(vL, vB, vA)`, `(vR, vA, vB)` share the
  same strict orientation sign.
-/
private theorem convex_quad_orient_signs (vA vL vR vB : Point64)
    (h12 : triSign (cross2 vA vL vR) * triSign (cross2 vB vL vR) < 0)
    (h34 : triSign (cross2 vA vB vL) * triSign (cross2 vA vB vR) < 0) :
    (cross2 vA vL vR > 0 →
      cross2 vB vR vL > 0 ∧ cross2 vL vB vA > 0 ∧ cross2 vR vA vB > 0) ∧
    (cross2 vA vL vR < 0 →
      cross2 vB vR vL < 0 ∧ cross2 vL vB vA < 0 ∧ cross2 vR vA vB < 0) := by
  have h1 : cross2 vL vB vA + cross2 vR vA vB = cross2 vA vL vR + cross2 vB vR vL :=
    (flip_preserves_area vA vL vR vB).symm
  have hswap1 : cross2 vB vR vL = -cross2 vB vL vR := cross2_swap23 _ _ _
  have hswap2 : cross2 vL vB vA = -cross2 vA vB vL := by unfold cross2; grind
  have hswap3 : cross2 vR vA vB = cross2 vA vB vR := by unfold cross2; grind
  have hc12 := triSign_mul_neg_cases h12
  have hc34 := triSign_mul_neg_cases h34
  constructor
  · intro hp
    have hb : cross2 vB vL vR < 0 :=
      hc12.elim (·.2) (fun ⟨hn, _⟩ => absurd (Int.lt_trans hn hp) (Int.lt_irrefl _))
    have hbr : cross2 vB vR vL > 0 := hswap1 ▸ Int.neg_pos_of_neg hb
    have hsum_pos : cross2 vL vB vA + cross2 vR vA vB > 0 := h1 ▸ i_add_pos hp hbr
    rcases hc34 with ⟨hlp, hrn⟩ | ⟨hln, hrp⟩
    · have hl_neg : cross2 vL vB vA < 0 := hswap2 ▸ Int.neg_neg_of_pos hlp
      have hr_neg : cross2 vR vA vB < 0 := hswap3 ▸ hrn
      exact absurd (Int.lt_trans (i_add_neg hl_neg hr_neg) hsum_pos) (Int.lt_irrefl _)
    · exact ⟨hbr, hswap2 ▸ Int.neg_pos_of_neg hln, hswap3 ▸ hrp⟩
  · intro hn
    have hb : cross2 vB vL vR > 0 :=
      hc12.elim (fun ⟨hp, _⟩ => absurd (Int.lt_trans hn hp) (Int.lt_irrefl _)) (·.2)
    have hbr : cross2 vB vR vL < 0 := hswap1 ▸ Int.neg_neg_of_pos hb
    have hsum_neg : cross2 vL vB vA + cross2 vR vA vB < 0 := h1 ▸ i_add_neg hn hbr
    rcases hc34 with ⟨hlp, hrn⟩ | ⟨hln, hrp⟩
    · exact ⟨hbr, hswap2 ▸ Int.neg_neg_of_pos hlp, hswap3 ▸ hrn⟩
    · have hl_pos : cross2 vL vB vA > 0 := hswap2 ▸ Int.neg_pos_of_neg hln
      have hr_pos : cross2 vR vA vB > 0 := hswap3 ▸ hrp
      exact absurd (Int.lt_trans hsum_neg (i_add_pos hl_pos hr_pos)) (Int.lt_irrefl _)

/--
  Exact flip antisymmetry: once `shouldFlipEdge vA vL vR vB = true`, the flipped edge CANNOT
  immediately flip back.
-/
theorem shouldFlipEdge_no_2cycle (vA vL vR vB : Point64)
    (hflip : shouldFlipEdge vA vL vR vB = true) :
    shouldFlipEdge vL vB vA vR = false := by
  unfold shouldFlipEdge at hflip ⊢
  rw [crossProductSign64_exact, crossProductSign64_exact,
      crossProductSign64_exact, crossProductSign64_exact] at hflip ⊢
  have hdet_flip : inCircleDet vL vB vA vR = -inCircleDet vA vL vR vB := by
    unfold inCircleDet; grind
  unfold inCircleSign at hflip ⊢
  rw [hdet_flip]
  by_cases hcond1 :
      (triSign (cross2 vA vL vR) == 0 ||
       decide (triSign (cross2 vA vL vR) * triSign (cross2 vB vL vR) ≥ 0)) = true
  · simp [hcond1] at hflip
  · simp only [Bool.eq_false_iff.mpr hcond1, Bool.false_eq_true, ↓reduceIte] at hflip
    by_cases hcond2 : triSign (cross2 vA vB vL) * triSign (cross2 vA vB vR) ≥ 0
    · simp [hcond2] at hflip
    · simp only [hcond2, ↓reduceIte] at hflip
      have hF := Bool.eq_false_iff.mpr hcond1
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hF
      have horients := convex_quad_orient_signs vA vL vR vB
        (Int.not_le.mp hF.2) (Int.not_le.mp hcond2)
      have hneA : cross2 vA vL vR ≠ 0 := fun h0 => hF.1 (triSign_zero_iff.mpr h0)
      by_cases hc1' :
          (triSign (cross2 vL vB vA) == 0 ||
           decide (triSign (cross2 vL vB vA) * triSign (cross2 vR vB vA) ≥ 0)) = true
      · simp [hc1']
      · simp only [Bool.eq_false_iff.mpr hc1', Bool.false_eq_true, ↓reduceIte]
        by_cases hc2' : triSign (cross2 vL vR vB) * triSign (cross2 vL vR vA) ≥ 0
        · simp [hc2']
        · simp only [hc2', ↓reduceIte, triSign_neg]
          simp only [Bool.and_eq_true, bne_iff_ne] at hflip
          simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]
          right
          have hiff : cross2 vA vL vR > 0 ↔ cross2 vL vB vA > 0 := by
            constructor
            · exact fun hp => (horients.1 hp).2.1
            · intro hlp
              by_cases hp : cross2 vA vL vR > 0
              · exact hp
              · have hln := (horients.2 (i_lt_of_le_ne (Int.not_lt.mp hp) hneA)).2.1
                exact absurd (Int.lt_trans hln hlp) (Int.lt_irrefl _)
          have ho :
              decide (triSign (cross2 vL vB vA) > 0) =
              decide (triSign (cross2 vA vL vR) > 0) :=
            Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, triSign_gt0_iff]; exact hiff.symm)
          rw [ho]
          have hne0 : inCircleDet vA vL vR vB ≠ 0 :=
            fun h0 => hflip.1 (triSign_zero_iff.mpr h0)
          rcases Int.lt_trichotomy (inCircleDet vA vL vR vB) 0 with hneg' | heq | hpos
          · rw [triSign_neg_iff.mpr hneg'] at hflip ⊢; simp at hflip ⊢; exact hflip
          · exact absurd heq hne0
          · rw [triSign_pos_iff.mpr hpos] at hflip ⊢; simp at hflip ⊢; exact hflip

/--
  **Orientation-Independent Strict Potential Decrease (Fix T4 / Issue #1058)**:
  Whenever `shouldFlipEdge vA vL vR vB = true` (for EITHER `orientA > 0` OR `orientA < 0`),
  the non-negative lifted paraboloid potential `absLiftVol6` strictly decreases across the flip.
-/
theorem shouldFlipEdge_strictly_decreases_liftVol (vA vL vR vB : Point64)
    (hflip : shouldFlipEdge vA vL vR vB = true) :
    absLiftVol6 vL vB vA + absLiftVol6 vR vA vB <
      absLiftVol6 vA vL vR + absLiftVol6 vB vR vL := by
  have hvol := lifting_volume_decrease_eq_inCircleDet vA vL vR vB
  unfold shouldFlipEdge inCircleSign at hflip
  rw [crossProductSign64_exact, crossProductSign64_exact,
      crossProductSign64_exact, crossProductSign64_exact] at hflip
  by_cases hcond1 :
      (triSign (cross2 vA vL vR) == 0 ||
       decide (triSign (cross2 vA vL vR) * triSign (cross2 vB vL vR) ≥ 0)) = true
  · simp [hcond1] at hflip
  · simp only [Bool.eq_false_iff.mpr hcond1, Bool.false_eq_true, ↓reduceIte] at hflip
    by_cases hcond2 : triSign (cross2 vA vB vL) * triSign (cross2 vA vB vR) ≥ 0
    · simp [hcond2] at hflip
    · simp only [hcond2, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hflip
      have hF := Bool.eq_false_iff.mpr hcond1
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hF
      have horients := convex_quad_orient_signs vA vL vR vB
        (Int.not_le.mp hF.2) (Int.not_le.mp hcond2)
      have hneA : cross2 vA vL vR ≠ 0 := fun h0 => hF.1 (triSign_zero_iff.mpr h0)
      by_cases hposA : cross2 vA vL vR > 0
      · have ⟨hposB, hposL, hposR⟩ := horients.1 hposA
        rw [triSign_pos_iff.mpr hposA] at hflip
        have hdet_pos : inCircleDet vA vL vR vB > 0 := by
          rcases Int.lt_trichotomy (inCircleDet vA vL vR vB) 0 with hn | h0 | hp
          · rw [triSign_neg_iff.mpr hn] at hflip; simp at hflip
          · rw [triSign_zero_iff.mpr h0] at hflip; exact absurd rfl hflip.1
          · exact hp
        unfold absLiftVol6
        simp only [Int.le_of_lt hposL, Int.le_of_lt hposR, Int.le_of_lt hposA, Int.le_of_lt hposB,
          ↓reduceIte]
        exact Int.sub_pos.mp (hvol.symm ▸ hdet_pos)
      · have hnegA : cross2 vA vL vR < 0 := i_lt_of_le_ne (Int.not_lt.mp hposA) hneA
        have ⟨hnegB, hnegL, hnegR⟩ := horients.2 hnegA
        rw [triSign_neg_iff.mpr hnegA] at hflip
        have hdet_neg : inCircleDet vA vL vR vB < 0 := by
          rcases Int.lt_trichotomy (inCircleDet vA vL vR vB) 0 with hn | h0 | hp
          · exact hn
          · rw [triSign_zero_iff.mpr h0] at hflip; exact absurd rfl hflip.1
          · rw [triSign_pos_iff.mpr hp] at hflip; simp at hflip
        unfold absLiftVol6
        simp only [Int.not_le.mpr hnegL, Int.not_le.mpr hnegR, Int.not_le.mpr hnegA,
          Int.not_le.mpr hnegB, ↓reduceIte]
        rw [← Int.neg_add, ← Int.neg_add]
        exact Int.neg_lt_neg (i_lt_of_sub_neg (hvol.symm ▸ hdet_neg))

/-! ## 4. `AddPath` Local-Min Uniqueness & Degenerate Rollback Invariant (Fix T1 / #1075, #1089) -/

/-- Skipping collinear vertices before pushing guarantees at most 1 push per local min (#1075). -/
theorem pushLocMinOnce_count_le_one (vPrev : Nat) (steps : List Bool) (stack : List Nat) :
    let (_, stack') :=
      steps.foldl (fun (p, st) isCol => pushLocMinOnce vPrev p isCol st) (false, stack)
    stack'.count vPrev ≤ stack.count vPrev + 1 := by
  suffices ∀ (b : Bool) (st : List Nat),
      (steps.foldl (fun (p, s) isCol => pushLocMinOnce vPrev p isCol s) (b, st)).2.count vPrev ≤
      st.count vPrev + (if b then 0 else 1) by
    exact this false stack
  induction steps with
  | nil => intro b st; cases b <;> simp
  | cons hd tl ih =>
    intro b st
    simp only [List.foldl_cons]
    unfold pushLocMinOnce
    by_cases hhd : hd = true
    · simp only [hhd, ↓reduceIte]; exact ih b st
    · simp only [hhd, Bool.false_eq_true, ↓reduceIte]
      cases b
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih true (vPrev :: st)
        simp only [↓reduceIte, Nat.add_zero, List.count_cons_self] at hrec
        exact hrec
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ih true st

/--
  MAIN THEOREM FOR ISSUE #1089 (`AddPath` degenerate rollback):
  Rolling back both `allEdges` and `allVertices` to `(prevVertCnt, prevEdgeCnt)` when ignoring
  a degenerate/tiny path preserves the full bidirectional `TriGraph.incidenceValid` invariant
  (zero zombie edges in `edges`, and zero dangling edge indices in surviving vertices'
  `vertEdges`, provided the rolled-back component did not attach new edges to prior vertices).
-/
theorem rollbackPath_preserves_incidence (g : TriGraph) (prevV prevE : Nat)
    (hvalid : g.incidenceValid)
    (hVle : prevV ≤ g.vertCount) (hEle : prevE ≤ g.edges.size)
    (hclosed : ∀ ei : Nat, ei < prevE → (g.edges[ei]!).1 < prevV ∧ (g.edges[ei]!).2 < prevV)
    (hvertClosed : ∀ v : Nat, v < prevV → ∀ ei ∈ g.vertEdges[v]!, ei < prevE) :
    (rollbackPath g prevV prevE).incidenceValid := by
  rcases hvalid with ⟨hsz, hinc, _⟩
  unfold rollbackPath TriGraph.incidenceValid
  have hVsz : (g.vertEdges.extract 0 prevV).size = prevV := by
    rw [Array.size_extract, Nat.sub_zero, hsz, Nat.min_eq_left hVle]
  have hEsz : (g.edges.extract 0 prevE).size = prevE := by
    rw [Array.size_extract, Nat.sub_zero, Nat.min_eq_left hEle]
  have hvE_get : ∀ v, v < prevV → (g.vertEdges.extract 0 prevV)[v]! = g.vertEdges[v]! := by
    intro v hv
    rw [getElem!_pos (c := g.vertEdges.extract 0 prevV) (i := v) (by rw [hVsz]; exact hv),
      Array.getElem_extract]
    simp only [Nat.zero_add]
    exact (getElem!_pos (c := g.vertEdges) (i := v) (hsz ▸ Nat.lt_of_lt_of_le hv hVle)).symm
  refine ⟨hVsz, ?_, ?_⟩
  · intro ei hei
    have hei' : ei < prevE := hEsz ▸ hei
    have hlt_orig : ei < g.edges.size := Nat.lt_of_lt_of_le hei' hEle
    have hedge : (g.edges.extract 0 prevE)[ei]! = g.edges[ei]! := by
      rw [getElem!_pos (c := g.edges.extract 0 prevE) (i := ei) hei, Array.getElem_extract]
      simp only [Nat.zero_add]
      exact (getElem!_pos (c := g.edges) (i := ei) hlt_orig).symm
    rw [hedge]
    have ⟨hu_lt, hv_lt⟩ := hclosed ei hei'
    have ⟨_, _, hu_in, hv_in⟩ := hinc ei hlt_orig
    dsimp only
    rw [hvE_get _ hu_lt, hvE_get _ hv_lt]
    exact ⟨hu_lt, hv_lt, hu_in, hv_in⟩
  · intro v hv ei hmem
    rw [hvE_get v hv] at hmem
    rw [hEsz]; exact hvertClosed v hv ei hmem

/-! ## 5. Collinear Betweenness (`dot2`) & `HorizontalBetween` Fix (Fix T5) -/

/--
  For ANY collinear triplet `v, pivot, vX` (`cross2 v pivot vX = 0`, including vertical),
  `dot2 v pivot vX > 0` holds IF AND ONLY IF `pivot` lies strictly between `v` and `vX`.
-/
theorem dot2_pos_iff_strictly_between (v pivot vX : Point64)
    (hcol : cross2 v pivot vX = 0) :
    dot2 v pivot vX > 0 ↔
      ((v.x < pivot.x ∧ pivot.x < vX.x) ∨ (vX.x < pivot.x ∧ pivot.x < v.x) ∨
       (v.x = pivot.x ∧ pivot.x = vX.x ∧
        ((v.y < pivot.y ∧ pivot.y < vX.y) ∨ (vX.y < pivot.y ∧ pivot.y < v.y)))) := by
  unfold dot2 cross2 at *
  have hident :
      (pivot.x - v.x) *
        ((pivot.x - v.x) * (vX.x - pivot.x) + (pivot.y - v.y) * (vX.y - pivot.y)) =
      ((pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y)) *
        (vX.x - pivot.x) := by grind
  constructor
  · intro hpos
    by_cases hx : v.x = pivot.x
    · by_cases hy : v.y = pivot.y
      · rw [hx, hy] at hpos; simp at hpos
      · have hx2 : vX.x = pivot.x := by
          rw [hx, Int.sub_self, Int.zero_mul, Int.zero_sub] at hcol
          have h1 : (pivot.y - v.y) * (vX.x - pivot.x) = 0 := Int.neg_eq_zero.mp hcol
          exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp h1).resolve_left
            (fun hz => hy (Int.sub_eq_zero.mp hz).symm))
        right; right; refine ⟨hx, hx2.symm, ?_⟩
        rw [hx, hx2] at hpos; simp at hpos
        by_cases h1 : v.y < pivot.y
        · left; refine ⟨h1, ?_⟩
          exact Int.not_le.mp fun hle => Int.not_le.mpr hpos
            (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt (Int.sub_pos.mpr h1))
              (i_sub_nonpos hle))
        · have h1gt : pivot.y < v.y := i_lt_of_le_ne (Int.not_lt.mp h1) (Ne.symm hy)
          right; refine ⟨?_, h1gt⟩
          exact Int.not_le.mp fun hle => Int.not_le.mpr hpos
            (Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt (i_sub_neg h1gt))
              (Int.sub_nonneg.mpr hle))
    · have hsq_pos :
          0 < (pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y) :=
        i_add_pos_l (int_sq_pos fun hz => hx (Int.sub_eq_zero.mp hz).symm) (int_sq_nonneg _)
      by_cases hlt : v.x < pivot.x
      · left; refine ⟨hlt, ?_⟩
        have hprod_pos :
            0 < ((pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y)) *
                (vX.x - pivot.x) := by
          rw [← hident]; exact Int.mul_pos (Int.sub_pos.mpr hlt) hpos
        exact Int.not_le.mp fun hle => Int.not_le.mpr hprod_pos
          (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hsq_pos) (i_sub_nonpos hle))
      · have hgt : pivot.x < v.x := i_lt_of_le_ne (Int.not_lt.mp hlt) (Ne.symm hx)
        right; left; refine ⟨?_, hgt⟩
        have hprod_neg :
            ((pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y)) *
            (vX.x - pivot.x) < 0 := by
          rw [← hident]; exact Int.mul_neg_of_neg_of_pos (i_sub_neg hgt) hpos
        exact Int.not_le.mp fun hle => Int.not_le.mpr hprod_neg
          (Int.mul_nonneg (Int.le_of_lt hsq_pos) (Int.sub_nonneg.mpr hle))
  · intro hbet
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hx1, hx2, hy⟩
    · have hsq : 0 < (pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y) :=
        i_add_pos_l (Int.mul_pos (Int.sub_pos.mpr h1) (Int.sub_pos.mpr h1)) (int_sq_nonneg _)
      have hrhs :
          0 < (pivot.x - v.x) *
              ((pivot.x - v.x) * (vX.x - pivot.x) + (pivot.y - v.y) * (vX.y - pivot.y)) := by
        rw [hident]; exact Int.mul_pos hsq (Int.sub_pos.mpr h2)
      exact Int.not_le.mp fun hle => Int.not_le.mpr hrhs
        (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt (Int.sub_pos.mpr h1)) hle)
    · have hsq : 0 < (pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y) :=
        i_add_pos_l (Int.mul_pos_of_neg_of_neg (i_sub_neg h2) (i_sub_neg h2)) (int_sq_nonneg _)
      have hrhs :
          (pivot.x - v.x) *
            ((pivot.x - v.x) * (vX.x - pivot.x) + (pivot.y - v.y) * (vX.y - pivot.y)) < 0 := by
        rw [hident]; exact Int.mul_neg_of_pos_of_neg hsq (i_sub_neg h1)
      exact Int.not_le.mp fun hle => Int.not_le.mpr hrhs
        (Int.mul_nonneg_of_nonpos_of_nonpos (Int.le_of_lt (i_sub_neg h2)) hle)
    · rw [hx1, ← hx2]; simp
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Int.mul_pos (Int.sub_pos.mpr h1) (Int.sub_pos.mpr h2)
      · exact Int.mul_pos_of_neg_of_neg (i_sub_neg h2) (i_sub_neg h1)

/--
  Full specification of `isHorzBetween` (Fix T5): `res` is accepted iff both endpoints lie on
  horizontal line `y` inside `[l, r]` with strictly smaller span `res.vR.x - res.vL.x < r - l`
  (in particular rejecting the exact edge `(l, y)-(r, y)` and guaranteeing strict length drop).
-/
theorem isHorzBetween_iff (res : TriEdge) (y l r : Int) :
    isHorzBetween res y l r = true ↔
      res.vL.y = y ∧ res.vR.y = y ∧ l ≤ res.vL.x ∧ res.vR.x ≤ r ∧
      res.vR.x - res.vL.x < r - l := by
  unfold isHorzBetween
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    rcases h5 with hne | hne
    · exact Int.add_lt_add_of_le_of_lt h4 (Int.neg_lt_neg (i_lt_of_le_ne h3 (Ne.symm hne)))
    · exact Int.add_lt_add_of_lt_of_le (i_lt_of_le_ne h4 hne) (Int.neg_le_neg h3)
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩
    by_cases hxl : res.vL.x = l
    · exact Or.inr fun hxr => by rw [hxl, hxr] at h5; exact Int.lt_irrefl _ h5
    · exact Or.inl hxl

/-! ## 6. Algebraic Degree & Bit-Width Bounds for T3 (`compareEdgeYAtX`) and T4 (`inCircleDet`) -/

private theorem int_mul_abs_bound {a b M N : Int}
    (ha1 : -M ≤ a) (ha2 : a ≤ M) (hb1 : -N ≤ b) (hb2 : b ≤ N) :
    -(M * N) ≤ a * b ∧ a * b ≤ M * N := by
  have h1 : 0 ≤ (M - a) * (N - b) :=
    Int.mul_nonneg (Int.sub_nonneg.mpr ha2) (Int.sub_nonneg.mpr hb2)
  have h2 : 0 ≤ (M + a) * (N + b) :=
    Int.mul_nonneg (Int.sub_nonneg.mpr ha1 |> fun h => by rwa [Int.sub_neg, Int.add_comm] at h)
      (Int.sub_nonneg.mpr hb1 |> fun h => by rwa [Int.sub_neg, Int.add_comm] at h)
  have h3 : 0 ≤ (M - a) * (N + b) :=
    Int.mul_nonneg (Int.sub_nonneg.mpr ha2)
      (Int.sub_nonneg.mpr hb1 |> fun h => by rwa [Int.sub_neg, Int.add_comm] at h)
  have h4 : 0 ≤ (M + a) * (N - b) :=
    Int.mul_nonneg (Int.sub_nonneg.mpr ha1 |> fun h => by rwa [Int.sub_neg, Int.add_comm] at h)
      (Int.sub_nonneg.mpr hb2)
  constructor
  · have hsum : 2 * (M * N + a * b) = (M + a) * (N + b) + (M - a) * (N - b) := by grind
    have hnn := i_nonneg_of_two_mul (hsum ▸ i_add_nonneg h2 h1)
    have hle := Int.sub_nonneg.mp (by rw [Int.sub_neg, Int.add_comm]; exact hnn)
    exact hle
  · have hsum : 2 * (M * N - a * b) = (M - a) * (N + b) + (M + a) * (N - b) := by grind
    exact Int.sub_nonneg.mp (i_nonneg_of_two_mul (hsum ▸ i_add_nonneg h3 h4))

/--
  Algebraic degree-3 bit-width bound for `compareEdgeYAtX` (Fix T3):
  For coordinates bounded by `|c| ≤ B` (`B ≥ 0`), the non-vertical `compareEdgeYAtX` numerator
  `n1 * dx2 - n2 * dx1` cancels `yAbove`, identically equals
  `((a1.y - a2.y) * dx1 + (x - a1.x) * dy1) * dx2 - (x - a2.x) * dy2 * dx1`, and has absolute
  value at most `3 * (2 * B) ^ 3 = 24 * B ^ 3`.
-/
theorem compareEdgeYAtX_bitwidth_bound (e1 e2 : TriEdge) (x yAbove B : Int)
    (hB : 0 ≤ B)
    (ha1x : -B ≤ e1.vL.x ∧ e1.vL.x ≤ B) (ha1y : -B ≤ e1.vL.y ∧ e1.vL.y ≤ B)
    (hb1x : -B ≤ e1.vR.x ∧ e1.vR.x ≤ B) (hb1y : -B ≤ e1.vR.y ∧ e1.vR.y ≤ B)
    (ha2x : -B ≤ e2.vL.x ∧ e2.vL.x ≤ B) (ha2y : -B ≤ e2.vL.y ∧ e2.vL.y ≤ B)
    (hb2x : -B ≤ e2.vR.x ∧ e2.vR.x ≤ B) (hb2y : -B ≤ e2.vR.y ∧ e2.vR.y ≤ B)
    (hx : -B ≤ x ∧ x ≤ B) :
    let a1 := e1.vL; let b1 := e1.vR
    let a2 := e2.vL; let b2 := e2.vR
    let dx1 := b1.x - a1.x; let dy1 := b1.y - a1.y
    let dx2 := b2.x - a2.x; let dy2 := b2.y - a2.y
    let n1 := (a1.y - yAbove) * dx1 + dy1 * (x - a1.x)
    let n2 := (a2.y - yAbove) * dx2 + dy2 * (x - a2.x)
    let num := ((a1.y - a2.y) * dx1 + (x - a1.x) * dy1) * dx2 - (x - a2.x) * dy2 * dx1
    n1 * dx2 - n2 * dx1 = num ∧
    -(24 * B ^ 3) ≤ num ∧ num ≤ 24 * B ^ 3 := by
  have _ := hB
  dsimp only
  refine ⟨by grind, ?_⟩
  let D : Int := 2 * B
  have hdx1 := i_sub_abs_bound hb1x ha1x
  have hdy1 := i_sub_abs_bound hb1y ha1y
  have hdx2 := i_sub_abs_bound hb2x ha2x
  have hdy2 := i_sub_abs_bound hb2y ha2y
  have hya := i_sub_abs_bound ha1y ha2y
  have hxa1 := i_sub_abs_bound hx ha1x
  have hxa2 := i_sub_abs_bound hx ha2x
  have h12 := int_mul_abs_bound hya.1 hya.2 hdx1.1 hdx1.2
  have ht1 := int_mul_abs_bound h12.1 h12.2 hdx2.1 hdx2.2
  have h34 := int_mul_abs_bound hxa1.1 hxa1.2 hdy1.1 hdy1.2
  have ht2 := int_mul_abs_bound h34.1 h34.2 hdx2.1 hdx2.2
  have h56 := int_mul_abs_bound hxa2.1 hxa2.2 hdy2.1 hdy2.2
  have ht3 := int_mul_abs_bound h56.1 h56.2 hdx1.1 hdx1.2
  have hsum := i_sub_abs_bound2 (i_add_abs_bound ht1 ht2) ht3
  have hpow : D * D * D + D * D * D + D * D * D = 24 * B ^ 3 := by
    dsimp only [D]
    have hB3 : B ^ 3 = B * B * B := by simp only [Int.pow_succ, Int.pow_zero]; grind
    rw [hB3]; grind
  have hexp :
      ((e1.vL.y - e2.vL.y) * (e1.vR.x - e1.vL.x) +
       (x - e1.vL.x) * (e1.vR.y - e1.vL.y)) * (e2.vR.x - e2.vL.x) -
      (x - e2.vL.x) * (e2.vR.y - e2.vL.y) * (e1.vR.x - e1.vL.x) =
      (e1.vL.y - e2.vL.y) * (e1.vR.x - e1.vL.x) * (e2.vR.x - e2.vL.x) +
      (x - e1.vL.x) * (e1.vR.y - e1.vL.y) * (e2.vR.x - e2.vL.x) -
      (x - e2.vL.x) * (e2.vR.y - e2.vL.y) * (e1.vR.x - e1.vL.x) := by
    grind
  rw [hexp, ← hpow]; exact hsum

/--
  Specialization of `compareEdgeYAtX_bitwidth_bound` to `B = 2^61` (`MAX_COORD`):
  `24 * (2^61)^3 < 2^188` (requires > 128 bits, fits cleanly in signed 192-bit `[-2^191, 2^191-1]`).
-/
theorem compareEdgeYAtX_bitwidth_maxCoord (e1 e2 : TriEdge) (x : Int)
    (h1L : inCoordRange e1.vL = true) (h1R : inCoordRange e1.vR = true)
    (h2L : inCoordRange e2.vL = true) (h2R : inCoordRange e2.vR = true)
    (hx : MIN_COORD ≤ x ∧ x ≤ MAX_COORD) :
    let dx1 := e1.vR.x - e1.vL.x; let dy1 := e1.vR.y - e1.vL.y
    let dx2 := e2.vR.x - e2.vL.x; let dy2 := e2.vR.y - e2.vL.y
    let num := ((e1.vL.y - e2.vL.y) * dx1 + (x - e1.vL.x) * dy1) * dx2 -
               (x - e2.vL.x) * dy2 * dx1;
    -(2 ^ 188 : Int) < num ∧ num < (2 ^ 188 : Int) := by
  unfold inCoordRange at h1L h1R h2L h2R
  unfold MIN_COORD MAX_COORD at h1L h1R h2L h2R hx
  simp only [decide_eq_true_eq] at h1L h1R h2L h2R
  have h := compareEdgeYAtX_bitwidth_bound e1 e2 x 0 (2 ^ 61) (d_true rfl)
    (i_coord_le_B h1L.1 h1L.2.1) (i_coord_le_B h1L.2.2.1 h1L.2.2.2)
    (i_coord_le_B h1R.1 h1R.2.1) (i_coord_le_B h1R.2.2.1 h1R.2.2.2)
    (i_coord_le_B h2L.1 h2L.2.1) (i_coord_le_B h2L.2.2.1 h2L.2.2.2)
    (i_coord_le_B h2R.1 h2R.2.1) (i_coord_le_B h2R.2.2.1 h2R.2.2.2)
    (i_coord_le_B hx.1 hx.2)
  exact i_abs_widen h.2 (d_true rfl)

/--
  Specialization of `compareEdgeYAtX_bitwidth_bound` to `B = 2^40`:
  `24 * (2^40)^3 < 2^125 < 2^127` (fits cleanly in signed 128-bit `[-2^127, 2^127 - 1]`).
-/
theorem compareEdgeYAtX_bitwidth_int128 (e1 e2 : TriEdge) (x : Int)
    (ha1x : -(2 ^ 40 : Int) ≤ e1.vL.x ∧ e1.vL.x ≤ 2 ^ 40)
    (ha1y : -(2 ^ 40 : Int) ≤ e1.vL.y ∧ e1.vL.y ≤ 2 ^ 40)
    (hb1x : -(2 ^ 40 : Int) ≤ e1.vR.x ∧ e1.vR.x ≤ 2 ^ 40)
    (hb1y : -(2 ^ 40 : Int) ≤ e1.vR.y ∧ e1.vR.y ≤ 2 ^ 40)
    (ha2x : -(2 ^ 40 : Int) ≤ e2.vL.x ∧ e2.vL.x ≤ 2 ^ 40)
    (ha2y : -(2 ^ 40 : Int) ≤ e2.vL.y ∧ e2.vL.y ≤ 2 ^ 40)
    (hb2x : -(2 ^ 40 : Int) ≤ e2.vR.x ∧ e2.vR.x ≤ 2 ^ 40)
    (hb2y : -(2 ^ 40 : Int) ≤ e2.vR.y ∧ e2.vR.y ≤ 2 ^ 40)
    (hx : -(2 ^ 40 : Int) ≤ x ∧ x ≤ 2 ^ 40) :
    let dx1 := e1.vR.x - e1.vL.x; let dy1 := e1.vR.y - e1.vL.y
    let dx2 := e2.vR.x - e2.vL.x; let dy2 := e2.vR.y - e2.vL.y
    let num := ((e1.vL.y - e2.vL.y) * dx1 + (x - e1.vL.x) * dy1) * dx2 -
               (x - e2.vL.x) * dy2 * dx1;
    -(2 ^ 125 : Int) < num ∧ num < (2 ^ 125 : Int) ∧
    -(2 ^ 127 : Int) < num ∧ num < (2 ^ 127 : Int) := by
  have h := compareEdgeYAtX_bitwidth_bound e1 e2 x 0 (2 ^ 40) (d_true rfl)
    ha1x ha1y hb1x hb1y ha2x ha2y hb2x hb2y hx
  have h1 := i_abs_widen h.2 (d_true (p := (24 * (2 ^ 40 : Int) ^ 3) < (2 ^ 125 : Int)) rfl)
  have h2 := i_abs_widen h.2 (d_true (p := (24 * (2 ^ 40 : Int) ^ 3) < (2 ^ 127 : Int)) rfl)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/--
  Algebraic degree-4 bit-width bound for `inCircleDet` (Fix T4):
  Whenever the coordinate differences `|ax - dx|, |ay - dy|, ..., |cy - dy|` are bounded by
  `2 * B` (`B ≥ 0`), each lifted column entry satisfies `0 ≤ m_i2 ≤ 8 * B ^ 2`, and the exact
  3×3 determinant `inCircleDet ptA ptB ptC ptD` satisfies
  `|inCircleDet| ≤ 6 * (2 * B) * (2 * B) * (8 * B ^ 2) = 192 * B ^ 4`.
-/
theorem inCircleDet_bitwidth_bound (ptA ptB ptC ptD : Point64) (B : Int) (hB : 0 ≤ B)
    (hAx : -(2 * B) ≤ ptA.x - ptD.x ∧ ptA.x - ptD.x ≤ 2 * B)
    (hAy : -(2 * B) ≤ ptA.y - ptD.y ∧ ptA.y - ptD.y ≤ 2 * B)
    (hBx : -(2 * B) ≤ ptB.x - ptD.x ∧ ptB.x - ptD.x ≤ 2 * B)
    (hBy : -(2 * B) ≤ ptB.y - ptD.y ∧ ptB.y - ptD.y ≤ 2 * B)
    (hCx : -(2 * B) ≤ ptC.x - ptD.x ∧ ptC.x - ptD.x ≤ 2 * B)
    (hCy : -(2 * B) ≤ ptC.y - ptD.y ∧ ptC.y - ptD.y ≤ 2 * B) :
    -(192 * B ^ 4) ≤ inCircleDet ptA ptB ptC ptD ∧
    inCircleDet ptA ptB ptC ptD ≤ 192 * B ^ 4 := by
  have _ := hB
  unfold inCircleDet
  dsimp only
  let D : Int := 2 * B
  let m00 := ptA.x - ptD.x; let m01 := ptA.y - ptD.y; let m02 := m00 * m00 + m01 * m01
  let m10 := ptB.x - ptD.x; let m11 := ptB.y - ptD.y; let m12 := m10 * m10 + m11 * m11
  let m20 := ptC.x - ptD.x; let m21 := ptC.y - ptD.y; let m22 := m20 * m20 + m21 * m21
  have hsq2 : ∀ u v : Int, -D ≤ u ∧ u ≤ D → -D ≤ v ∧ v ≤ D →
      -(2 * (D * D)) ≤ u * u + v * v ∧ u * u + v * v ≤ 2 * (D * D) := fun u v hu hv => by
    have h1 := int_mul_abs_bound hu.1 hu.2 hu.1 hu.2
    have h2 := int_mul_abs_bound hv.1 hv.2 hv.1 hv.2
    rw [Int.two_mul]; exact i_add_abs_bound h1 h2
  have hm02 := hsq2 m00 m01 hAx hAy
  have hm12 := hsq2 m10 m11 hBx hBy
  have hm22 := hsq2 m20 m21 hCx hCy
  have hterm : ∀ u v w : Int,
      -D ≤ u → u ≤ D → -D ≤ v → v ≤ D → -(2 * (D * D)) ≤ w → w ≤ 2 * (D * D) →
      -(D * D * (2 * (D * D))) ≤ u * v * w ∧ u * v * w ≤ D * D * (2 * (D * D)) :=
    fun u v w hu1 hu2 hv1 hv2 hw1 hw2 =>
      let huv := int_mul_abs_bound hu1 hu2 hv1 hv2
      int_mul_abs_bound huv.1 huv.2 hw1 hw2
  have ht1 := hterm m00 m11 m22 hAx.1 hAx.2 hBy.1 hBy.2 hm22.1 hm22.2
  have ht2 := hterm m00 m21 m12 hAx.1 hAx.2 hCy.1 hCy.2 hm12.1 hm12.2
  have ht3 := hterm m10 m01 m22 hBx.1 hBx.2 hAy.1 hAy.2 hm22.1 hm22.2
  have ht4 := hterm m10 m21 m02 hBx.1 hBx.2 hCy.1 hCy.2 hm02.1 hm02.2
  have ht5 := hterm m20 m01 m12 hCx.1 hCx.2 hAy.1 hAy.2 hm12.1 hm12.2
  have ht6 := hterm m20 m11 m02 hCx.1 hCx.2 hBy.1 hBy.2 hm02.1 hm02.2
  have hsum := i_sub_abs_bound2 (i_add_abs_bound (i_add_abs_bound
    (i_sub_abs_bound2 (i_sub_abs_bound2 ht1 ht2) ht3) ht4) ht5) ht6
  have hexp :
      m00 * (m11 * m22 - m21 * m12) -
      m10 * (m01 * m22 - m21 * m02) +
      m20 * (m01 * m12 - m11 * m02) =
      m00 * m11 * m22 - m00 * m21 * m12 -
      m10 * m01 * m22 + m10 * m21 * m02 +
      m20 * m01 * m12 - m20 * m11 * m02 := by
    grind
  let T := D * D * (2 * (D * D))
  have hpow : T + T + T + T + T + T = 192 * B ^ 4 := by
    dsimp only [T, D]
    have hB4 : B ^ 4 = B * B * B * B := by simp only [Int.pow_succ, Int.pow_zero]; grind
    rw [hB4]; grind
  change -(192 * B ^ 4) ≤ m00 * (m11 * m22 - m21 * m12) -
      m10 * (m01 * m22 - m21 * m02) + m20 * (m01 * m12 - m11 * m02) ∧
      m00 * (m11 * m22 - m21 * m12) - m10 * (m01 * m22 - m21 * m02) +
      m20 * (m01 * m12 - m11 * m02) ≤ 192 * B ^ 4
  rw [hexp, ← hpow]; exact hsum

/--
  Specialization of `inCircleDet_bitwidth_bound` to `B = 2^61` (`MAX_COORD`):
  `|inCircleDet| ≤ 192 * (2^61)^4 < 2^252` (mathematically requires > 128 and > 192 bits;
  fits in signed 256-bit `[-2^255, 2^255 - 1]`, or Shewchuk adaptive `double` expansion).
-/
theorem inCircleDet_bitwidth_maxCoord (ptA ptB ptC ptD : Point64)
    (hA : inCoordRange ptA = true) (hB : inCoordRange ptB = true)
    (hC : inCoordRange ptC = true) (hD : inCoordRange ptD = true) :
    -(2 ^ 252 : Int) < inCircleDet ptA ptB ptC ptD ∧
    inCircleDet ptA ptB ptC ptD < (2 ^ 252 : Int) := by
  unfold inCoordRange MIN_COORD MAX_COORD at hA hB hC hD
  simp only [decide_eq_true_eq] at hA hB hC hD
  have hDx := i_coord_le_B hD.1 hD.2.1; have hDy := i_coord_le_B hD.2.2.1 hD.2.2.2
  have h := inCircleDet_bitwidth_bound ptA ptB ptC ptD (2 ^ 61) (d_true rfl)
    (i_sub_abs_bound (i_coord_le_B hA.1 hA.2.1) hDx)
    (i_sub_abs_bound (i_coord_le_B hA.2.2.1 hA.2.2.2) hDy)
    (i_sub_abs_bound (i_coord_le_B hB.1 hB.2.1) hDx)
    (i_sub_abs_bound (i_coord_le_B hB.2.2.1 hB.2.2.2) hDy)
    (i_sub_abs_bound (i_coord_le_B hC.1 hC.2.1) hDx)
    (i_sub_abs_bound (i_coord_le_B hC.2.2.1 hC.2.2.2) hDy)
  exact i_abs_widen h (d_true rfl)

/--
  Specialization of `inCircleDet_bitwidth_bound` to `B = 2^29`:
  `|inCircleDet| ≤ 192 * (2^29)^4 < 2^124 < 2^127` (fits in signed 128-bit `[-2^127, 2^127 - 1]`).
-/
theorem inCircleDet_bitwidth_int128 (ptA ptB ptC ptD : Point64)
    (hAx : -(2 ^ 29 : Int) ≤ ptA.x ∧ ptA.x ≤ 2 ^ 29)
    (hAy : -(2 ^ 29 : Int) ≤ ptA.y ∧ ptA.y ≤ 2 ^ 29)
    (hBx : -(2 ^ 29 : Int) ≤ ptB.x ∧ ptB.x ≤ 2 ^ 29)
    (hBy : -(2 ^ 29 : Int) ≤ ptB.y ∧ ptB.y ≤ 2 ^ 29)
    (hCx : -(2 ^ 29 : Int) ≤ ptC.x ∧ ptC.x ≤ 2 ^ 29)
    (hCy : -(2 ^ 29 : Int) ≤ ptC.y ∧ ptC.y ≤ 2 ^ 29)
    (hDx : -(2 ^ 29 : Int) ≤ ptD.x ∧ ptD.x ≤ 2 ^ 29)
    (hDy : -(2 ^ 29 : Int) ≤ ptD.y ∧ ptD.y ≤ 2 ^ 29) :
    -(2 ^ 124 : Int) < inCircleDet ptA ptB ptC ptD ∧
    inCircleDet ptA ptB ptC ptD < (2 ^ 124 : Int) ∧
    -(2 ^ 127 : Int) < inCircleDet ptA ptB ptC ptD ∧
    inCircleDet ptA ptB ptC ptD < (2 ^ 127 : Int) := by
  have h := inCircleDet_bitwidth_bound ptA ptB ptC ptD (2 ^ 29) (d_true rfl)
    (i_sub_abs_bound hAx hDx) (i_sub_abs_bound hAy hDy)
    (i_sub_abs_bound hBx hDx) (i_sub_abs_bound hBy hDy)
    (i_sub_abs_bound hCx hDx) (i_sub_abs_bound hCy hDy)
  have h1 := i_abs_widen h (d_true (p := (192 * (2 ^ 29 : Int) ^ 4) < (2 ^ 124 : Int)) rfl)
  have h2 := i_abs_widen h (d_true (p := (192 * (2 ^ 29 : Int) ^ 4) < (2 ^ 127 : Int)) rfl)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/--
  Concrete witness (Fix T4 / Issue #1058): even on modest coordinates `|c| ≤ 2^14 = 16384`,
  `(2^14)^4 = 2^56 > 2^53` (IEEE-754 `double` mantissa) and `inCircleDet` reaches `2^58 > 2^53`,
  demonstrating why unguarded `double` arithmetic fails even on small integer grids.
-/
theorem inCircleDet_exceeds_double_small_coords :
    let B : Int := 2 ^ 14
    let ptA : Point64 := ⟨B, 0, 0⟩
    let ptB : Point64 := ⟨0, B, 0⟩
    let ptC : Point64 := ⟨-B, -B, 0⟩
    let ptD : Point64 := ⟨0, 0, 0⟩
    B = 16384 ∧
    B ^ 4 = (2 ^ 56 : Int) ∧
    (2 ^ 53 : Int) < B ^ 4 ∧
    inCircleDet ptA ptB ptC ptD = 4 * B ^ 4 ∧
    (2 ^ 53 : Int) < inCircleDet ptA ptB ptC ptD := by
  unfold inCircleDet
  decide

end

end LeanQbe.T.Examples.Clipper2.Proofs
