/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
public import LeanQbe.T.Examples.Clipper2.Ref.Triangulation
import Init.Omega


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

public section

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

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
  · by_cases hgt1 : s1 * s2 > 0
    · have h12b : (s1 == 0 && s2 == 0) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases h1 : s1 = 0
        · exact Or.inr (fun h2 => h12 ⟨h1, h2⟩)
        · exact Or.inl h1
      simp [h12b, hgt1]
    · have h12b : (s1 == 0 && s2 == 0) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases h1 : s1 = 0
        · exact Or.inr (fun h2 => h12 ⟨h1, h2⟩)
        · exact Or.inl h1
      simp only [h12b, hgt1, Bool.false_eq_true, ↓reduceIte]
      by_cases h34 : s3 = 0 ∧ s4 = 0
      · simp [h34.1, h34.2]
      · by_cases hgt2 : s3 * s4 > 0
        · have h34b : (s3 == 0 && s4 == 0) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            by_cases h3 : s3 = 0
            · exact Or.inr (fun h4 => h34 ⟨h3, h4⟩)
            · exact Or.inl h3
          have hle2b : decide (s3 * s4 ≤ 0) = false := by simp; omega
          simp [h34b, hgt2, hle2b]
        · have h34b : (s3 == 0 && s4 == 0) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            by_cases h3 : s3 = 0
            · exact Or.inr (fun h4 => h34 ⟨h3, h4⟩)
            · exact Or.inl h3
          have hle2 : s3 * s4 ≤ 0 := by omega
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
  -- Helper: edgeYAtX e x yAbove = yAbove + n / d with d > 0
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
      refine ⟨by omega, ?_⟩
      rw [Rat.intCast_sub]; grind
    · have hne : (e.vR.x - e.vL.x == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < e.vR.x - e.vL.x := by omega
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
  have htri : triSign (n1 * d2 - n2 * d1) = -1 ↔ n1 * d2 < n2 * d1 := by
    unfold triSign
    by_cases hgt : n1 * d2 - n2 * d1 > 0 <;>
    by_cases hlt : n1 * d2 - n2 * d1 < 0 <;> simp [hlt] <;> omega
  rw [htri]
  constructor
  · intro hlt
    have hnum : (0 : Rat) < ((n2 * d1 - n1 * d2 : Int) : Rat) :=
      Rat.intCast_pos.mpr (by omega)
    rw [Rat.div_def]
    exact Rat.mul_pos hnum (Rat.inv_pos.mpr hpQ)
  · intro hpos
    have hmul := Rat.mul_pos hpos hpQ
    rw [Rat.div_mul_cancel hneP] at hmul
    have := Rat.intCast_pos.mp hmul
    omega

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
            refine ⟨⟨by omega, hu_ne⟩, ?_⟩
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
                exact ⟨hq.1, by omega⟩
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
                refine ⟨⟨by omega, hu_ne⟩, ?_⟩
                intro hq
                -- Transitivity of angular cone in quadrant {x ≤ vAbove.x, y ≥ vAbove.y}
                unfold inClosedWedge at hq ⊢
                by_cases hqy : q.y < vAbove.y
                · simp [hqy] at hq
                · simp only [hqy, ↓reduceIte] at hq ⊢
                  by_cases hqbel :
                      (eBelow.vL.x != eBelow.vR.x &&
                       decide (crossProductSign64 eBelow.vL q eBelow.vR < 0)) = true
                  · simp [hqbel] at hq
                  · simp only [hqbel, Bool.false_eq_true, ↓reduceIte] at hq ⊢
                    simp only [hvx0B, hvxL, Bool.false_eq_true, ↓reduceIte]
                    -- Both u and q lie in {x ≤ vAbove.x, y ≥ vAbove.y}
                    -- Define dx_b = vAbove.x - vBest.x > 0, dy_b = vBest.y - vAbove.y ≥ 0
                    -- cross2 vAbove vBest u = dy_b * dx_u - dx_b * dy_u ≤ 0
                    -- (smaller angle from downward vertical)
                    rw [crossProductSign64_exact] at hupd hq ⊢
                    have hu_cross : cross2 vAbove vBest u ≤ 0 := by
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                        decide_eq_true_eq] at hupd
                      unfold triSign at hupd
                      rcases hupd with hlt | ⟨heq, _⟩
                      · by_cases hp : cross2 vAbove vBest u > 0
                        · simp [hp] at hlt
                        · by_cases hn : cross2 vAbove vBest u < 0 <;>
                            simp [hp, hn] at hlt <;> omega
                      · by_cases hp : cross2 vAbove vBest u > 0
                        · simp [hp] at heq
                        · by_cases hn : cross2 vAbove vBest u < 0 <;>
                            simp [hp, hn] at heq <;> omega
                    have hu_col_dist :
                        cross2 vAbove vBest u = 0 →
                        distSqrInt vAbove u < distSqrInt vAbove vBest := by
                      intro h0
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                        decide_eq_true_eq] at hupd
                      rw [h0] at hupd; unfold triSign at hupd; simp at hupd; exact hupd
                    -- Case split on whether u.x = vAbove.x (vertical) or u.x < vAbove.x
                    by_cases hux0 : u.x = vAbove.x
                    · simp only [hux0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
                        beq_iff_eq, decide_eq_true_eq] at hq
                      have hqx0 : q.x = vAbove.x := hq.1
                      have hqy_le : q.y ≤ u.y := hq.2
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                        decide_eq_true_eq]
                      refine ⟨by omega, ?_⟩
                      have hcq :
                          cross2 vAbove vBest q = -(vAbove.x - vBest.x) * (q.y - vAbove.y) := by
                        unfold cross2; rw [hqx0]; grind
                      by_cases hqy0 : q.y = vAbove.y
                      · right; refine ⟨by unfold triSign; rw [hcq, hqy0]; simp, ?_⟩
                        unfold distSqrInt; rw [hqx0, hqy0]; simp
                        have : 0 ≤ (vAbove.x - vBest.x) * (vAbove.x - vBest.x) := int_sq_nonneg _
                        have : 0 ≤ (vAbove.y - vBest.y) * (vAbove.y - vBest.y) := int_sq_nonneg _
                        omega
                      · left
                        have hlt : cross2 vAbove vBest q < 0 := by
                          rw [hcq]; exact Int.mul_neg_of_neg_of_pos (by omega) (by omega)
                        unfold triSign; have hng : ¬ cross2 vAbove vBest q > 0 := by omega
                        simp [hng, hlt]
                    · have hux0B : (u.x == vAbove.x) = false := beq_false_of_ne hux0
                      have huxL : u.x < vAbove.x := by omega
                      simp only [hux0B, huxL, Bool.false_eq_true, ↓reduceIte,
                                 Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                                 decide_eq_true_eq] at hq
                      have hqx_le : q.x ≤ vAbove.x := hq.1
                      have hq_cross : cross2 vAbove u q ≤ 0 := by
                        unfold triSign at hq
                        rcases hq.2 with hlt | ⟨heq, _⟩
                        · by_cases hp : cross2 vAbove u q > 0
                          · simp [hp] at hlt
                          · by_cases hn : cross2 vAbove u q < 0
                            · omega
                            · simp [hp, hn] at hlt
                        · by_cases hp : cross2 vAbove u q > 0
                          · simp [hp] at heq
                          · by_cases hn : cross2 vAbove u q < 0
                            · omega
                            · omega
                      -- Angular transitivity in {dx ≥ 0, dy ≥ 0}:
                      -- dx_u * cross2(A, B, q) =
                      --   dx_q * cross2(A, B, u) + dx_b * cross2(A, u, q) ≤ 0
                      have hident : (vAbove.x - u.x) * cross2 vAbove vBest q =
                          (vAbove.x - q.x) * cross2 vAbove vBest u +
                          (vAbove.x - vBest.x) * cross2 vAbove u q := by
                        unfold cross2; grind
                      have ht1 : (vAbove.x - q.x) * cross2 vAbove vBest u ≤ 0 :=
                        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hu_cross
                      have ht2 : (vAbove.x - vBest.x) * cross2 vAbove u q ≤ 0 :=
                        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hq_cross
                      have hprod_le : (vAbove.x - u.x) * cross2 vAbove vBest q ≤ 0 := by omega
                      have hcq_le : cross2 vAbove vBest q ≤ 0 := by
                        by_cases hpos : cross2 vAbove vBest q > 0
                        · have : 0 < (vAbove.x - u.x) * cross2 vAbove vBest q :=
                            Int.mul_pos (by omega) hpos
                          omega
                        · omega
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                        decide_eq_true_eq]
                      refine ⟨hqx_le, ?_⟩
                      by_cases hcq0 : cross2 vAbove vBest q = 0
                      · right
                        refine ⟨by unfold triSign; simp [hcq0], ?_⟩
                        -- If cross2(A, B, q) = 0, then both non-positive terms ht1, ht2 vanish.
                        have hsum0 :
                            (vAbove.x - q.x) * cross2 vAbove vBest u +
                            (vAbove.x - vBest.x) * cross2 vAbove u q = 0 := by
                          rw [← hident, hcq0]; simp
                        have ht2_0 : cross2 vAbove u q = 0 := by
                          have : (vAbove.x - vBest.x) * cross2 vAbove u q = 0 := by omega
                          exact (Int.mul_eq_zero.mp this).resolve_left (by omega)
                        have hq_dist_le : distSqrInt vAbove q ≤ distSqrInt vAbove u := by
                          rcases hq.2 with hlt | ⟨_, hdl⟩
                          · rw [ht2_0] at hlt; unfold triSign at hlt; simp at hlt
                          · exact hdl
                        by_cases hqx_eq : q.x = vAbove.x
                        · -- cross2(A, B, q) = -(xA - xB)*(yQ - yA) = 0 implies yQ = yA
                          have hqy_eq : q.y = vAbove.y := by
                            have h1 : -(vAbove.x - vBest.x) * (q.y - vAbove.y) = 0 := by
                              rw [← hcq0]; unfold cross2; rw [hqx_eq]; grind
                            have h2 := (Int.mul_eq_zero.mp h1).resolve_left (by omega)
                            omega
                          unfold distSqrInt; rw [hqx_eq, hqy_eq]; simp
                          have : 0 ≤ (vAbove.x - vBest.x) * (vAbove.x - vBest.x) := int_sq_nonneg _
                          have : 0 ≤ (vAbove.y - vBest.y) * (vAbove.y - vBest.y) := int_sq_nonneg _
                          omega
                        · have hu_c0 : cross2 vAbove vBest u = 0 := by
                            have : (vAbove.x - q.x) * cross2 vAbove vBest u = 0 := by omega
                            exact (Int.mul_eq_zero.mp this).resolve_left (by omega)
                          have hu_dist_lt := hu_col_dist hu_c0
                          omega
                      · left
                        unfold triSign
                        have hlt : cross2 vAbove vBest q < 0 := by omega
                        have hng : ¬ cross2 vAbove vBest q > 0 := by omega
                        simp [hng, hlt]
              · simp only [hupd, Bool.false_eq_true, ↓reduceIte]
                exact ⟨⟨hvBest_y, hvBest_ne⟩, id⟩
          · -- Symmetric right-side case (vBest.x > vAbove.x)
            have hvxR : vBest.x > vAbove.x := by omega
            simp only [hvxL, ↓reduceIte]
            by_cases huxL : u.x < vAbove.x
            · simp only [huxL, ↓reduceIte]; exact ⟨⟨hvBest_y, hvBest_ne⟩, id⟩
            · simp only [huxL, ↓reduceIte]
              by_cases hupd : (decide (crossProductSign64 vAbove vBest u > 0) ||
                  (crossProductSign64 vAbove vBest u == 0 &&
                   decide (distSqrInt vAbove u < distSqrInt vAbove vBest))) = true
              · simp only [hupd, ↓reduceIte]
                refine ⟨⟨by omega, hu_ne⟩, ?_⟩
                intro hq
                unfold inClosedWedge at hq ⊢
                by_cases hqy : q.y < vAbove.y
                · simp [hqy] at hq
                · simp only [hqy, ↓reduceIte] at hq ⊢
                  by_cases hqbel :
                      (eBelow.vL.x != eBelow.vR.x &&
                       decide (crossProductSign64 eBelow.vL q eBelow.vR < 0)) = true
                  · simp [hqbel] at hq
                  · simp only [hqbel, Bool.false_eq_true, ↓reduceIte] at hq ⊢
                    simp only [hvx0B, hvxL, Bool.false_eq_true, ↓reduceIte]
                    rw [crossProductSign64_exact] at hupd hq ⊢
                    have hu_cross : cross2 vAbove vBest u ≥ 0 := by
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                        decide_eq_true_eq] at hupd
                      unfold triSign at hupd
                      rcases hupd with hgt | ⟨heq, _⟩
                      · by_cases hp : cross2 vAbove vBest u > 0
                        · omega
                        · by_cases hn : cross2 vAbove vBest u < 0 <;> simp [hp, hn] at hgt
                      · by_cases hp : cross2 vAbove vBest u > 0
                        · omega
                        · by_cases hn : cross2 vAbove vBest u < 0
                          · simp [hp, hn] at heq
                          · omega
                    have hu_col_dist :
                        cross2 vAbove vBest u = 0 →
                        distSqrInt vAbove u < distSqrInt vAbove vBest := by
                      intro h0
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                        decide_eq_true_eq] at hupd
                      rw [h0] at hupd; unfold triSign at hupd; simp at hupd; exact hupd
                    by_cases hux0 : u.x = vAbove.x
                    · simp only [hux0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
                        beq_iff_eq, decide_eq_true_eq] at hq
                      have hqx0 : q.x = vAbove.x := hq.1
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                        decide_eq_true_eq]
                      refine ⟨by omega, ?_⟩
                      have hcq :
                          cross2 vAbove vBest q = (vBest.x - vAbove.x) * (q.y - vAbove.y) := by
                        unfold cross2; rw [hqx0]; grind
                      by_cases hqy0 : q.y = vAbove.y
                      · right; refine ⟨by unfold triSign; rw [hcq, hqy0]; simp, ?_⟩
                        unfold distSqrInt; rw [hqx0, hqy0]; simp
                        have : 0 ≤ (vAbove.x - vBest.x) * (vAbove.x - vBest.x) := int_sq_nonneg _
                        have : 0 ≤ (vAbove.y - vBest.y) * (vAbove.y - vBest.y) := int_sq_nonneg _
                        omega
                      · left
                        have hgt : cross2 vAbove vBest q > 0 := by
                          rw [hcq]; exact Int.mul_pos (by omega) (by omega)
                        unfold triSign; simp [hgt]
                    · have hux0B : (u.x == vAbove.x) = false := beq_false_of_ne hux0
                      have huxR : u.x > vAbove.x := by omega
                      have huxNotL : ¬ u.x < vAbove.x := by omega
                      simp only [hux0B, huxNotL, Bool.false_eq_true, ↓reduceIte,
                                 Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                                 decide_eq_true_eq] at hq
                      have hqx_ge : q.x ≥ vAbove.x := hq.1
                      have hq_cross : cross2 vAbove u q ≥ 0 := by
                        unfold triSign at hq
                        rcases hq.2 with hgt | ⟨heq, _⟩
                        · by_cases hp : cross2 vAbove u q > 0
                          · omega
                          · by_cases hn : cross2 vAbove u q < 0 <;> simp [hp, hn] at hgt
                        · by_cases hp : cross2 vAbove u q > 0
                          · omega
                          · by_cases hn : cross2 vAbove u q < 0
                            · simp [hp, hn] at heq
                            · omega
                      have hident : (u.x - vAbove.x) * cross2 vAbove vBest q =
                          (q.x - vAbove.x) * cross2 vAbove vBest u +
                          (vBest.x - vAbove.x) * cross2 vAbove u q := by
                        unfold cross2; grind
                      have ht1 : 0 ≤ (q.x - vAbove.x) * cross2 vAbove vBest u :=
                        Int.mul_nonneg (by omega) hu_cross
                      have ht2 : 0 ≤ (vBest.x - vAbove.x) * cross2 vAbove u q :=
                        Int.mul_nonneg (by omega) hq_cross
                      have hprod_ge : 0 ≤ (u.x - vAbove.x) * cross2 vAbove vBest q := by omega
                      have hcq_ge : cross2 vAbove vBest q ≥ 0 := by
                        by_cases hneg : cross2 vAbove vBest q < 0
                        · have : (u.x - vAbove.x) * cross2 vAbove vBest q < 0 :=
                            Int.mul_neg_of_pos_of_neg (by omega) hneg
                          omega
                        · omega
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                        decide_eq_true_eq]
                      refine ⟨hqx_ge, ?_⟩
                      by_cases hcq0 : cross2 vAbove vBest q = 0
                      · right
                        refine ⟨by unfold triSign; simp [hcq0], ?_⟩
                        have hsum0 :
                            (q.x - vAbove.x) * cross2 vAbove vBest u +
                            (vBest.x - vAbove.x) * cross2 vAbove u q = 0 := by
                          rw [← hident, hcq0]; simp
                        have ht2_0 : cross2 vAbove u q = 0 := by
                          have : (vBest.x - vAbove.x) * cross2 vAbove u q = 0 := by omega
                          exact (Int.mul_eq_zero.mp this).resolve_left (by omega)
                        have hq_dist_le : distSqrInt vAbove q ≤ distSqrInt vAbove u := by
                          rcases hq.2 with hgt | ⟨_, hdl⟩
                          · rw [ht2_0] at hgt; unfold triSign at hgt; simp at hgt
                          · exact hdl
                        by_cases hqx_eq : q.x = vAbove.x
                        · have hqy_eq : q.y = vAbove.y := by
                            have h1 : (vBest.x - vAbove.x) * (q.y - vAbove.y) = 0 := by
                              rw [← hcq0]; unfold cross2; rw [hqx_eq]; grind
                            have h2 := (Int.mul_eq_zero.mp h1).resolve_left (by omega)
                            omega
                          unfold distSqrInt; rw [hqx_eq, hqy_eq]; simp
                          have : 0 ≤ (vAbove.x - vBest.x) * (vAbove.x - vBest.x) := int_sq_nonneg _
                          have : 0 ≤ (vAbove.y - vBest.y) * (vAbove.y - vBest.y) := int_sq_nonneg _
                          omega
                        · have hu_c0 : cross2 vAbove vBest u = 0 := by
                            have : (q.x - vAbove.x) * cross2 vAbove vBest u = 0 := by omega
                            exact (Int.mul_eq_zero.mp this).resolve_left (by omega)
                          have hu_dist_lt := hu_col_dist hu_c0
                          omega
                      · left
                        unfold triSign
                        have hgt : cross2 vAbove vBest q > 0 := by omega
                        simp [hgt]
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
  -- Helper: collinear points on the same quadrant ray with equal distSqr have equal 2D coords.
  have hcol_eq_dist : ∀ (a b c : Point64),
      a.y ≤ b.y → a.y ≤ c.y →
      ((b.x ≤ a.x ∧ c.x ≤ a.x) ∨ (b.x ≥ a.x ∧ c.x ≥ a.x)) →
      cross2 a b c = 0 → distSqrInt a b = distSqrInt a c → b.x = c.x ∧ b.y = c.y := by
    intro a b c hby hcy hside hcol hdist
    unfold cross2 at hcol; unfold distSqrInt at hdist
    -- Collinearity gives `dx_b * dy_c = dy_b * dx_c`, hence `dx_b^2 * dy_c^2 = dy_b^2 * dx_c^2`.
    have hsqx : ((b.x - a.x) * (b.x - a.x) - (c.x - a.x) * (c.x - a.x)) *
        ((b.x - a.x) * (b.x - a.x) + (b.y - a.y) * (b.y - a.y)) = 0 := by
      have hcross2 : (b.x - a.x) * (c.y - a.y) = (b.y - a.y) * (c.x - a.x) := by grind
      have hsq_eq : ((b.x - a.x) * (c.y - a.y)) * ((b.x - a.x) * (c.y - a.y)) =
                    ((b.y - a.y) * (c.x - a.x)) * ((b.y - a.y) * (c.x - a.x)) := by rw [hcross2]
      grind
    by_cases h0 : (b.x - a.x) * (b.x - a.x) + (b.y - a.y) * (b.y - a.y) = 0
    · have hbx0 : b.x = a.x := by
        by_cases h : b.x = a.x; exact h
        have h1 : 0 < (b.x - a.x) * (b.x - a.x) := by
          by_cases hp : b.x - a.x > 0
          · exact Int.mul_pos hp hp
          · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
        have h2 : 0 ≤ (b.y - a.y) * (b.y - a.y) := int_sq_nonneg _
        omega
      have hby0 : b.y = a.y := by
        rw [hbx0] at h0; simp at h0
        have := Int.mul_eq_zero.mp h0; omega
      have hcx0 : c.x = a.x := by
        have h0c : (a.x - c.x) * (a.x - c.x) + (a.y - c.y) * (a.y - c.y) = 0 := by
          rw [← hdist, hbx0, hby0]; simp
        by_cases h : c.x = a.x; exact h
        have h1 : 0 < (a.x - c.x) * (a.x - c.x) := by
          by_cases hp : a.x - c.x > 0
          · exact Int.mul_pos hp hp
          · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
        have h2 : 0 ≤ (a.y - c.y) * (a.y - c.y) := int_sq_nonneg _
        omega
      have hcy0 : c.y = a.y := by
        have h0c : (a.x - c.x) * (a.x - c.x) + (a.y - c.y) * (a.y - c.y) = 0 := by
          rw [← hdist, hbx0, hby0]; simp
        rw [hcx0] at h0c; simp at h0c
        have := Int.mul_eq_zero.mp h0c; omega
      omega
    · have hdx2 : (b.x - a.x) * (b.x - a.x) = (c.x - a.x) * (c.x - a.x) := by
        have := (Int.mul_eq_zero.mp hsqx).resolve_right h0; omega
      have hdy2 : (b.y - a.y) * (b.y - a.y) = (c.y - a.y) * (c.y - a.y) := by grind
      have hfx : (b.x - c.x) * (b.x + c.x - 2 * a.x) = 0 := by grind
      have hfy : (b.y - c.y) * (b.y + c.y - 2 * a.y) = 0 := by grind
      have hxe : b.x = c.x := by
        rcases Int.mul_eq_zero.mp hfx with h1 | h2
        · omega
        · rcases hside with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> omega
      have hye : b.y = c.y := by
        rcases Int.mul_eq_zero.mp hfy with h1 | h2 <;> omega
      exact ⟨hxe, hye⟩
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
      have hu_ne_c' : u ≠ cur' := by intro heq; rw [heq] at hne2; omega
      rcases List.mem_append.mp hu with hs | hhd
      · by_cases huc2 : u.x = cur.x ∧ u.y = cur.y
        · -- u has same 2D coords as cur, and differs from cur', so cur' = hd shrank the wedge.
          have hcur'_ne : cur' ≠ cur := by intro heq; rw [heq] at hne2; omega
          -- Since inClosedWedge only depends on (x, y), replace u with cur.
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
                    unfold inClosedWedge
                    simp only [huv.1, beq_self_eq_true, ↓reduceIte]
                    split
                    · rfl
                    · split
                      · rfl
                      · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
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
                        unfold inClosedWedge
                        split
                        · rfl
                        · split
                          · rfl
                          · by_cases hdx0 : hd.x = vAbove.x
                            · simp only [hdx0, beq_self_eq_true, ↓reduceIte,
                                Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                              exact Or.inl hcx0
                            · have hdx0B : (hd.x == vAbove.x) = false := beq_false_of_ne hdx0
                              have hdxL : hd.x < vAbove.x := by omega
                              simp only [hdx0B, hdxL, Bool.false_eq_true, ↓reduceIte]
                              simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff,
                                         beq_eq_false_iff_ne, decide_eq_false_iff_not]
                              right
                              rw [crossProductSign64_exact] at hupd ⊢
                              have hswap : cross2 vAbove hd cur = -cross2 vAbove cur hd :=
                                cross2_swap23 _ _ _
                              rw [hswap]
                              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                                decide_eq_true_eq] at hupd
                              unfold triSign at hupd ⊢
                              rcases hupd with hlt | ⟨heq, hdlt⟩
                              · by_cases hp : cross2 vAbove cur hd > 0
                                · simp [hp] at hlt
                                · by_cases hn : cross2 vAbove cur hd < 0
                                  · simp; exact ⟨by omega, Or.inl (by omega)⟩
                                  · simp [hp, hn] at hlt
                              · by_cases hp : cross2 vAbove cur hd > 0
                                · simp [hp] at heq
                                · by_cases hn : cross2 vAbove cur hd < 0
                                  · simp [hp, hn] at heq
                                  · have h0 : cross2 vAbove cur hd = 0 := by omega
                                    simp [h0]; omega
                      · simp [hupd] at hcur'_ne
                  · simp only [hcxL, ↓reduceIte] at hcur'_ne ⊢
                    by_cases hdxL : hd.x < vAbove.x
                    · simp [hdxL] at hcur'_ne
                    · simp only [hdxL, ↓reduceIte] at hcur'_ne ⊢
                      by_cases hupd : (decide (crossProductSign64 vAbove cur hd > 0) ||
                          (crossProductSign64 vAbove cur hd == 0 &&
                           decide (distSqrInt vAbove hd < distSqrInt vAbove cur))) = true
                      · simp only [hupd, ↓reduceIte]
                        unfold inClosedWedge
                        split
                        · rfl
                        · split
                          · rfl
                          · by_cases hdx0 : hd.x = vAbove.x
                            · simp only [hdx0, beq_self_eq_true, ↓reduceIte,
                                Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                              exact Or.inl hcx0
                            · have hdx0B : (hd.x == vAbove.x) = false := beq_false_of_ne hdx0
                              simp only [hdx0B, Bool.false_eq_true, ↓reduceIte]
                              simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff,
                                         beq_eq_false_iff_ne, decide_eq_false_iff_not]
                              right
                              rw [crossProductSign64_exact] at hupd ⊢
                              have hswap : cross2 vAbove hd cur = -cross2 vAbove cur hd :=
                                cross2_swap23 _ _ _
                              rw [hswap]
                              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                                decide_eq_true_eq] at hupd
                              unfold triSign at hupd ⊢
                              rcases hupd with hgt | ⟨heq, hdlt⟩
                              · by_cases hp : cross2 vAbove cur hd > 0
                                · simp; exact ⟨by omega, Or.inl (by omega)⟩
                                · by_cases hn : cross2 vAbove cur hd < 0 <;> simp [hp, hn] at hgt
                              · by_cases hp : cross2 vAbove cur hd > 0
                                · simp [hp] at heq
                                · by_cases hn : cross2 vAbove cur hd < 0
                                  · simp [hp, hn] at heq
                                  · have h0 : cross2 vAbove cur hd = 0 := by omega
                                    simp [h0]; omega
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
        have hcur'_eq : cur' = cur := by
          have hmem_or : cur' = cur ∨ cur' = u := by
            dsimp only [cur']
            unfold wedgeConsider
            repeat (first | exact Or.inl rfl | exact Or.inr rfl | split | dsimp only)
          rcases hmem_or with h | h
          · exact h
          · exact absurd h.symm hu_ne_c'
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
                  · right; omega
                  · exact Or.inl hux
            · have hcx0B : (cur.x == vAbove.x) = false := beq_false_of_ne hcx0
              simp only [hcx0B, Bool.false_eq_true, ↓reduceIte] at hstay ⊢
              by_cases hcxL : cur.x < vAbove.x
              · simp only [hcxL, ↓reduceIte] at hstay ⊢
                by_cases huxR : u.x > vAbove.x
                · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                  exact Or.inl (by omega)
                · simp only [huxR, ↓reduceIte] at hstay
                  by_cases hupd : (decide (crossProductSign64 vAbove cur u < 0) ||
                      (crossProductSign64 vAbove cur u == 0 &&
                       decide (distSqrInt vAbove u < distSqrInt vAbove cur))) = true
                  · simp [hupd] at hstay; exact absurd hstay hu_ne_c'
                  · have hupdF : (decide (crossProductSign64 vAbove cur u < 0) ||
                        (crossProductSign64 vAbove cur u == 0 &&
                         decide (distSqrInt vAbove u < distSqrInt vAbove cur))) = false :=
                      Bool.eq_false_iff.mpr hupd
                    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                      beq_eq_false_iff_ne, decide_eq_false_iff_not] at hupdF
                    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff,
                      beq_eq_false_iff_ne, decide_eq_false_iff_not]
                    right; refine ⟨hupdF.1, ?_⟩
                    rcases hupdF.2 with hne0 | hge
                    · exact Or.inl hne0
                    · by_cases hc0 : crossProductSign64 vAbove cur u = 0
                      · right
                        intro hle
                        have hdeq : distSqrInt vAbove cur = distSqrInt vAbove u := by omega
                        have hc0' : cross2 vAbove cur u = 0 := by
                          rw [crossProductSign64_exact] at hc0; unfold triSign at hc0
                          by_cases hp : cross2 vAbove cur u > 0
                          · simp [hp] at hc0
                          · by_cases hn : cross2 vAbove cur u < 0
                            · simp [hp, hn] at hc0
                            · omega
                        have ⟨heqx, heqy⟩ := hcol_eq_dist vAbove cur u hcy (by omega)
                          (Or.inl ⟨by omega, by omega⟩) hc0' hdeq
                        omega
                      · exact Or.inl hc0
              · simp only [hcxL, ↓reduceIte] at hstay ⊢
                by_cases huxL : u.x < vAbove.x
                · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                  exact Or.inl (by omega)
                · simp only [huxL, ↓reduceIte] at hstay
                  by_cases hupd : (decide (crossProductSign64 vAbove cur u > 0) ||
                      (crossProductSign64 vAbove cur u == 0 &&
                       decide (distSqrInt vAbove u < distSqrInt vAbove cur))) = true
                  · simp [hupd] at hstay; exact absurd hstay hu_ne_c'
                  · have hupdF : (decide (crossProductSign64 vAbove cur u > 0) ||
                        (crossProductSign64 vAbove cur u == 0 &&
                         decide (distSqrInt vAbove u < distSqrInt vAbove cur))) = false :=
                      Bool.eq_false_iff.mpr hupd
                    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                      beq_eq_false_iff_ne, decide_eq_false_iff_not] at hupdF
                    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff,
                      beq_eq_false_iff_ne, decide_eq_false_iff_not]
                    right; refine ⟨hupdF.1, ?_⟩
                    rcases hupdF.2 with hne0 | hge
                    · exact Or.inl hne0
                    · by_cases hc0 : crossProductSign64 vAbove cur u = 0
                      · right
                        intro hle
                        have hdeq : distSqrInt vAbove cur = distSqrInt vAbove u := by omega
                        have hc0' : cross2 vAbove cur u = 0 := by
                          rw [crossProductSign64_exact] at hc0; unfold triSign at hc0
                          by_cases hp : cross2 vAbove cur u > 0
                          · simp [hp] at hc0
                          · by_cases hn : cross2 vAbove cur u < 0
                            · simp [hp, hn] at hc0
                            · omega
                        have ⟨heqx, heqy⟩ := hcol_eq_dist vAbove cur u hcy (by omega)
                          (Or.inr ⟨by omega, by omega⟩) hc0' hdeq
                        omega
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
      (c.x * c.x + c.y * c.y) := by
    have := int_sq_nonneg a.x; have := int_sq_nonneg a.y
    have := int_sq_nonneg b.x; have := int_sq_nonneg b.y
    have := int_sq_nonneg c.x; have := int_sq_nonneg c.y
    omega
  by_cases h : cross2 a b c ≥ 0
  · simp only [h, ↓reduceIte]
    exact Int.mul_nonneg h hsum
  · simp only [h, ↓reduceIte]
    have hneg : 0 ≤ -cross2 a b c := by omega
    have hmul := Int.mul_nonneg hneg hsum
    have heq : (-cross2 a b c) *
        ((a.x * a.x + a.y * a.y) + (b.x * b.x + b.y * b.y) + (c.x * c.x + c.y * c.y)) =
        -(cross2 a b c *
          ((a.x * a.x + a.y * a.y) + (b.x * b.x + b.y * b.y) + (c.x * c.x + c.y * c.y))) := by
      grind
    omega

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
  unfold triSign at h12 h34
  constructor
  · intro hp
    have hb : cross2 vB vL vR < 0 := by
      by_cases hbp : cross2 vB vL vR > 0 <;> by_cases hbn : cross2 vB vL vR < 0 <;>
        simp [hp, hbp, hbn] at h12 <;> omega
    have hsum_pos : cross2 vL vB vA + cross2 vR vA vB > 0 := by omega
    by_cases hlp : cross2 vA vB vL > 0 <;> by_cases hln : cross2 vA vB vL < 0 <;>
    by_cases hrp : cross2 vA vB vR > 0 <;> by_cases hrn : cross2 vA vB vR < 0 <;>
      simp [hlp, hln, hrp, hrn] at h34 <;> omega
  · intro hn
    have hnp : ¬ cross2 vA vL vR > 0 := by omega
    have hb : cross2 vB vL vR > 0 := by
      by_cases hbp : cross2 vB vL vR > 0 <;> by_cases hbn : cross2 vB vL vR < 0 <;>
        simp [hnp, hn, hbp, hbn] at h12 <;> omega
    have hsum_neg : cross2 vL vB vA + cross2 vR vA vB < 0 := by omega
    by_cases hlp : cross2 vA vB vL > 0 <;> by_cases hln : cross2 vA vB vL < 0 <;>
    by_cases hrp : cross2 vA vB vR > 0 <;> by_cases hrn : cross2 vA vB vR < 0 <;>
      simp [hlp, hln, hrp, hrn] at h34 <;> omega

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
  have hneg : ∀ x : Int, triSign (-x) = -triSign x := by
    intro x; unfold triSign
    by_cases hp : x > 0 <;> by_cases hn : x < 0 <;> simp [hp, hn] <;> omega
  -- In a convex quad, flipping preserves triangle orientation while negating `inCircleDet`.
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
      have h12 : triSign (cross2 vA vL vR) * triSign (cross2 vB vL vR) < 0 := by omega
      have h34 : triSign (cross2 vA vB vL) * triSign (cross2 vA vB vR) < 0 := by omega
      have horients := convex_quad_orient_signs vA vL vR vB h12 h34
      have hneA : cross2 vA vL vR ≠ 0 := by
        intro h0; apply hF.1; rw [h0]; rfl
      by_cases hc1' :
          (triSign (cross2 vL vB vA) == 0 ||
           decide (triSign (cross2 vL vB vA) * triSign (cross2 vR vB vA) ≥ 0)) = true
      · simp [hc1']
      · simp only [Bool.eq_false_iff.mpr hc1', Bool.false_eq_true, ↓reduceIte]
        by_cases hc2' : triSign (cross2 vL vR vB) * triSign (cross2 vL vR vA) ≥ 0
        · simp [hc2']
        · simp only [hc2', ↓reduceIte, hneg]
          simp only [Bool.and_eq_true, bne_iff_ne] at hflip
          simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]
          right
          have hiff : cross2 vA vL vR > 0 ↔ cross2 vL vB vA > 0 := by
            constructor
            · intro hp; exact (horients.1 hp).2.1
            · intro hlp
              by_cases hp : cross2 vA vL vR > 0
              · exact hp
              · have := (horients.2 (by omega)).2.1; omega
          have ho :
              decide (triSign (cross2 vL vB vA) > 0) =
              decide (triSign (cross2 vA vL vR) > 0) := by
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            unfold triSign
            by_cases ha : cross2 vA vL vR > 0 <;> by_cases ha' : cross2 vA vL vR < 0 <;>
            by_cases hl : cross2 vL vB vA > 0 <;> by_cases hl' : cross2 vL vB vA < 0 <;>
              simp [ha, ha', hl, hl'] <;> omega
          rw [ho]
          have hne0 : triSign (inCircleDet vA vL vR vB) ≠ 0 := hflip.1
          have htri_vals :
              triSign (inCircleDet vA vL vR vB) = 1 ∨
              triSign (inCircleDet vA vL vR vB) = -1 := by
            unfold triSign at hne0 ⊢
            by_cases hp : inCircleDet vA vL vR vB > 0 <;>
            by_cases hn : inCircleDet vA vL vR vB < 0 <;>
              simp [hp, hn] at hne0 ⊢
          rcases htri_vals with hpos | hneg'
          · rw [hpos] at hflip ⊢; simp at hflip ⊢; exact hflip
          · rw [hneg'] at hflip ⊢; simp at hflip ⊢; exact hflip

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
      have h12 : triSign (cross2 vA vL vR) * triSign (cross2 vB vL vR) < 0 := by omega
      have h34 : triSign (cross2 vA vB vL) * triSign (cross2 vA vB vR) < 0 := by omega
      have horients := convex_quad_orient_signs vA vL vR vB h12 h34
      have hneA : cross2 vA vL vR ≠ 0 := by
        intro h0; apply hF.1; rw [h0]; rfl
      by_cases hposA : cross2 vA vL vR > 0
      · have ⟨hposB, hposL, hposR⟩ := horients.1 hposA
        have horA : triSign (cross2 vA vL vR) = 1 := by unfold triSign; simp [hposA]
        rw [horA] at hflip
        have hdet_pos : inCircleDet vA vL vR vB > 0 := by
          unfold triSign at hflip
          by_cases hp : inCircleDet vA vL vR vB > 0
          · exact hp
          · by_cases hn : inCircleDet vA vL vR vB < 0 <;> simp [hp, hn] at hflip
        unfold absLiftVol6
        have h1 : cross2 vL vB vA ≥ 0 := by omega
        have h2 : cross2 vR vA vB ≥ 0 := by omega
        have h3 : cross2 vA vL vR ≥ 0 := by omega
        have h4 : cross2 vB vR vL ≥ 0 := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
        omega
      · have hnegA : cross2 vA vL vR < 0 := by omega
        have ⟨hnegB, hnegL, hnegR⟩ := horients.2 hnegA
        have horA : triSign (cross2 vA vL vR) = -1 := by
          unfold triSign; simp [hposA, hnegA]
        rw [horA] at hflip
        have hdet_neg : inCircleDet vA vL vR vB < 0 := by
          unfold triSign at hflip
          by_cases hp : inCircleDet vA vL vR vB > 0
          · simp [hp] at hflip
          · by_cases hn : inCircleDet vA vL vR vB < 0
            · exact hn
            · simp [hp, hn] at hflip
        unfold absLiftVol6
        have h1 : ¬ cross2 vL vB vA ≥ 0 := by omega
        have h2 : ¬ cross2 vR vA vB ≥ 0 := by omega
        have h3 : ¬ cross2 vA vL vR ≥ 0 := by omega
        have h4 : ¬ cross2 vB vR vL ≥ 0 := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
        omega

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
  have hvE_get : ∀ v, v < prevV → (g.vertEdges.extract 0 prevV)[v]! = g.vertEdges[v]! := by
    intro v hv
    have h1 : v < (g.vertEdges.extract 0 prevV).size := by
      simp [Array.size_extract, hsz]; omega
    rw [getElem!_pos (c := g.vertEdges.extract 0 prevV) (i := v) h1, Array.getElem_extract]
    simp only [Nat.zero_add]
    exact (getElem!_pos (c := g.vertEdges) (i := v) (by omega)).symm
  refine ⟨?_, ?_, ?_⟩
  · simp [Array.size_extract]; omega
  · intro ei hei
    simp only [Array.size_extract] at hei
    have hei' : ei < prevE := by omega
    have hlt_orig : ei < g.edges.size := by omega
    have hedge : (g.edges.extract 0 prevE)[ei]! = g.edges[ei]! := by
      have h1 : ei < (g.edges.extract 0 prevE).size := by simp [Array.size_extract]; omega
      rw [getElem!_pos (c := g.edges.extract 0 prevE) (i := ei) h1, Array.getElem_extract]
      simp only [Nat.zero_add]
      exact (getElem!_pos (c := g.edges) (i := ei) hlt_orig).symm
    rw [hedge]
    have ⟨hu_lt, hv_lt⟩ := hclosed ei hei'
    have ⟨_, _, hu_in, hv_in⟩ := hinc ei hlt_orig
    have hu_eq := hvE_get _ hu_lt
    have hv_eq := hvE_get _ hv_lt
    dsimp only
    rw [hu_eq, hv_eq]
    exact ⟨hu_lt, hv_lt, hu_in, hv_in⟩
  · intro v hv ei hmem
    simp only [Array.size_extract]
    rw [hvE_get v hv] at hmem
    have hlt := hvertClosed v hv ei hmem
    omega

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
  constructor
  · intro hpos
    by_cases hx : v.x = pivot.x
    · -- Either pivot.x = vX.x (vertical) or v = pivot (impossible since dot2 > 0)
      by_cases hy : v.y = pivot.y
      · rw [hx, hy] at hpos; simp at hpos
      · have hx2 : vX.x = pivot.x := by
          rw [hx] at hcol
          have h1 : (pivot.y - v.y) * (vX.x - pivot.x) = 0 := by omega
          have h2 := (Int.mul_eq_zero.mp h1).resolve_left (by omega)
          omega
        right; right; refine ⟨hx, hx2.symm, ?_⟩
        rw [hx, hx2] at hpos; simp at hpos
        by_cases h1 : v.y < pivot.y
        · left; refine ⟨h1, ?_⟩
          by_cases h2 : pivot.y < vX.y
          · exact h2
          · have : (pivot.y - v.y) * (vX.y - pivot.y) ≤ 0 :=
              Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
            omega
        · right; refine ⟨?_, by omega⟩
          by_cases h2 : vX.y < pivot.y
          · exact h2
          · have : (pivot.y - v.y) * (vX.y - pivot.y) ≤ 0 :=
              Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
            omega
    · -- Non-vertical: multiply dot2 by (pivot.x - v.x)
      have hident :
          (pivot.x - v.x) *
            ((pivot.x - v.x) * (vX.x - pivot.x) + (pivot.y - v.y) * (vX.y - pivot.y)) =
          ((pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y)) *
            (vX.x - pivot.x) := by
        grind
      have hsq_pos :
          0 < (pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y) := by
        have h1 : 0 < (pivot.x - v.x) * (pivot.x - v.x) := by
          by_cases hlt : pivot.x - v.x > 0
          · exact Int.mul_pos hlt hlt
          · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
        have h2 : 0 ≤ (pivot.y - v.y) * (pivot.y - v.y) := int_sq_nonneg _
        omega
      by_cases hlt : v.x < pivot.x
      · left; refine ⟨hlt, ?_⟩
        have hprod_pos :
            0 < ((pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y)) *
                (vX.x - pivot.x) := by
          rw [← hident]; exact Int.mul_pos (by omega) hpos
        by_cases h2 : pivot.x < vX.x
        · exact h2
        · have : ((pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y)) *
              (vX.x - pivot.x) ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          omega
      · right; left; refine ⟨?_, by omega⟩
        have hprod_neg :
            ((pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y)) *
            (vX.x - pivot.x) < 0 := by
          rw [← hident]; exact Int.mul_neg_of_neg_of_pos (by omega) hpos
        by_cases h2 : vX.x < pivot.x
        · exact h2
        · have : 0 ≤ ((pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y)) *
              (vX.x - pivot.x) :=
            Int.mul_nonneg (by omega) (by omega)
          omega
  · intro hbet
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hx1, hx2, hy⟩
    · have hident :
          (pivot.x - v.x) *
            ((pivot.x - v.x) * (vX.x - pivot.x) + (pivot.y - v.y) * (vX.y - pivot.y)) =
          ((pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y)) *
            (vX.x - pivot.x) := by grind
      have hsq :
          0 < (pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y) := by
        have a : 0 < (pivot.x - v.x) * (pivot.x - v.x) := Int.mul_pos (by omega) (by omega)
        have b : 0 ≤ (pivot.y - v.y) * (pivot.y - v.y) := int_sq_nonneg _
        omega
      have hrhs :
          0 < (pivot.x - v.x) *
              ((pivot.x - v.x) * (vX.x - pivot.x) + (pivot.y - v.y) * (vX.y - pivot.y)) := by
        rw [hident]; exact Int.mul_pos hsq (by omega)
      by_cases hpos :
          (pivot.x - v.x) * (vX.x - pivot.x) + (pivot.y - v.y) * (vX.y - pivot.y) > 0
      · exact hpos
      · have : (pivot.x - v.x) *
            ((pivot.x - v.x) * (vX.x - pivot.x) + (pivot.y - v.y) * (vX.y - pivot.y)) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
    · have hident :
          (pivot.x - v.x) *
            ((pivot.x - v.x) * (vX.x - pivot.x) + (pivot.y - v.y) * (vX.y - pivot.y)) =
          ((pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y)) *
            (vX.x - pivot.x) := by grind
      have hsq :
          0 < (pivot.x - v.x) * (pivot.x - v.x) + (pivot.y - v.y) * (pivot.y - v.y) := by
        have a : 0 < (pivot.x - v.x) * (pivot.x - v.x) :=
          Int.mul_pos_of_neg_of_neg (by omega) (by omega)
        have b : 0 ≤ (pivot.y - v.y) * (pivot.y - v.y) := int_sq_nonneg _
        omega
      have hrhs :
          (pivot.x - v.x) *
            ((pivot.x - v.x) * (vX.x - pivot.x) + (pivot.y - v.y) * (vX.y - pivot.y)) < 0 := by
        rw [hident]; exact Int.mul_neg_of_pos_of_neg hsq (by omega)
      by_cases hpos :
          (pivot.x - v.x) * (vX.x - pivot.x) + (pivot.y - v.y) * (vX.y - pivot.y) > 0
      · exact hpos
      · have : 0 ≤ (pivot.x - v.x) *
            ((pivot.x - v.x) * (vX.x - pivot.x) + (pivot.y - v.y) * (vX.y - pivot.y)) :=
          Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        omega
    · rw [hx1, ← hx2]; simp
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Int.mul_pos (by omega) (by omega)
      · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)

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
    rcases h5 with hne | hne <;> omega
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩
    by_cases hxl : res.vL.x = l
    · exact Or.inr (by omega)
    · exact Or.inl hxl

/-! ## 6. Algebraic Degree & Bit-Width Bounds for T3 (`compareEdgeYAtX`) and T4 (`inCircleDet`) -/

private theorem int_mul_abs_bound {a b M N : Int}
    (ha1 : -M ≤ a) (ha2 : a ≤ M) (hb1 : -N ≤ b) (hb2 : b ≤ N) :
    -(M * N) ≤ a * b ∧ a * b ≤ M * N := by
  have h1 : 0 ≤ (M - a) * (N - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (M + a) * (N + b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (M - a) * (N + b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (M + a) * (N - b) := Int.mul_nonneg (by omega) (by omega)
  constructor
  · have : 2 * (M * N + a * b) = (M + a) * (N + b) + (M - a) * (N - b) := by grind
    omega
  · have : 2 * (M * N - a * b) = (M - a) * (N + b) + (M + a) * (N - b) := by grind
    omega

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
  have h12 : -(D * D) ≤ (e1.vL.y - e2.vL.y) * (e1.vR.x - e1.vL.x) ∧
      (e1.vL.y - e2.vL.y) * (e1.vR.x - e1.vL.x) ≤ D * D :=
    int_mul_abs_bound (by omega) (by omega) (by omega) (by omega)
  have ht1 : -(D * D * D) ≤ (e1.vL.y - e2.vL.y) * (e1.vR.x - e1.vL.x) * (e2.vR.x - e2.vL.x) ∧
      (e1.vL.y - e2.vL.y) * (e1.vR.x - e1.vL.x) * (e2.vR.x - e2.vL.x) ≤ D * D * D :=
    int_mul_abs_bound h12.1 h12.2 (by omega) (by omega)
  have h34 : -(D * D) ≤ (x - e1.vL.x) * (e1.vR.y - e1.vL.y) ∧
      (x - e1.vL.x) * (e1.vR.y - e1.vL.y) ≤ D * D :=
    int_mul_abs_bound (by omega) (by omega) (by omega) (by omega)
  have ht2 : -(D * D * D) ≤ (x - e1.vL.x) * (e1.vR.y - e1.vL.y) * (e2.vR.x - e2.vL.x) ∧
      (x - e1.vL.x) * (e1.vR.y - e1.vL.y) * (e2.vR.x - e2.vL.x) ≤ D * D * D :=
    int_mul_abs_bound h34.1 h34.2 (by omega) (by omega)
  have h56 : -(D * D) ≤ (x - e2.vL.x) * (e2.vR.y - e2.vL.y) ∧
      (x - e2.vL.x) * (e2.vR.y - e2.vL.y) ≤ D * D :=
    int_mul_abs_bound (by omega) (by omega) (by omega) (by omega)
  have ht3 : -(D * D * D) ≤ (x - e2.vL.x) * (e2.vR.y - e2.vL.y) * (e1.vR.x - e1.vL.x) ∧
      (x - e2.vL.x) * (e2.vR.y - e2.vL.y) * (e1.vR.x - e1.vL.x) ≤ D * D * D :=
    int_mul_abs_bound h56.1 h56.2 (by omega) (by omega)
  have hpow : 3 * (D * D * D) = 24 * B ^ 3 := by
    dsimp only [D]
    have hB3 : B ^ 3 = B * B * B := by
      simp only [Int.pow_succ, Int.pow_zero]; grind
    rw [hB3]; grind
  have hexp :
      ((e1.vL.y - e2.vL.y) * (e1.vR.x - e1.vL.x) +
       (x - e1.vL.x) * (e1.vR.y - e1.vL.y)) * (e2.vR.x - e2.vL.x) -
      (x - e2.vL.x) * (e2.vR.y - e2.vL.y) * (e1.vR.x - e1.vL.x) =
      (e1.vL.y - e2.vL.y) * (e1.vR.x - e1.vL.x) * (e2.vR.x - e2.vL.x) +
      (x - e1.vL.x) * (e1.vR.y - e1.vL.y) * (e2.vR.x - e2.vL.x) -
      (x - e2.vL.x) * (e2.vR.y - e2.vL.y) * (e1.vR.x - e1.vL.x) := by
    grind
  rw [hexp]; omega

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
  have h := compareEdgeYAtX_bitwidth_bound e1 e2 x 0 (2 ^ 61) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlt : (24 * (2 ^ 61 : Int) ^ 3) < (2 ^ 188 : Int) := by decide
  dsimp only at h ⊢
  omega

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
  have h := compareEdgeYAtX_bitwidth_bound e1 e2 x 0 (2 ^ 40) (by decide)
    ha1x ha1y hb1x hb1y ha2x ha2y hb2x hb2y hx
  have hlt1 : (24 * (2 ^ 40 : Int) ^ 3) < (2 ^ 125 : Int) := by decide
  have hlt2 : (2 ^ 125 : Int) < (2 ^ 127 : Int) := by decide
  dsimp only at h ⊢
  omega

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
  have hsq : ∀ u : Int, -D ≤ u → u ≤ D → 0 ≤ u * u ∧ u * u ≤ D * D :=
    fun u h1 h2 => ⟨int_sq_nonneg u, (int_mul_abs_bound h1 h2 h1 h2).2⟩
  have h00_sq := hsq m00 hAx.1 hAx.2
  have h01_sq := hsq m01 hAy.1 hAy.2
  have h10_sq := hsq m10 hBx.1 hBx.2
  have h11_sq := hsq m11 hBy.1 hBy.2
  have h20_sq := hsq m20 hCx.1 hCx.2
  have h21_sq := hsq m21 hCy.1 hCy.2
  have hm02 : -(2 * (D * D)) ≤ m02 ∧ m02 ≤ 2 * (D * D) := by dsimp only [m02]; omega
  have hm12 : -(2 * (D * D)) ≤ m12 ∧ m12 ≤ 2 * (D * D) := by dsimp only [m12]; omega
  have hm22 : -(2 * (D * D)) ≤ m22 ∧ m22 ≤ 2 * (D * D) := by dsimp only [m22]; omega
  have hterm : ∀ u v w : Int,
      -D ≤ u → u ≤ D → -D ≤ v → v ≤ D → -(2 * (D * D)) ≤ w → w ≤ 2 * (D * D) →
      -(D * D * (2 * (D * D))) ≤ u * v * w ∧ u * v * w ≤ D * D * (2 * (D * D)) := by
    intro u v w hu1 hu2 hv1 hv2 hw1 hw2
    have huv := int_mul_abs_bound hu1 hu2 hv1 hv2
    exact int_mul_abs_bound huv.1 huv.2 hw1 hw2
  have ht1 := hterm m00 m11 m22 hAx.1 hAx.2 hBy.1 hBy.2 hm22.1 hm22.2
  have ht2 := hterm m00 m21 m12 hAx.1 hAx.2 hCy.1 hCy.2 hm12.1 hm12.2
  have ht3 := hterm m10 m01 m22 hBx.1 hBx.2 hAy.1 hAy.2 hm22.1 hm22.2
  have ht4 := hterm m10 m21 m02 hBx.1 hBx.2 hCy.1 hCy.2 hm02.1 hm02.2
  have ht5 := hterm m20 m01 m12 hCx.1 hCx.2 hAy.1 hAy.2 hm12.1 hm12.2
  have ht6 := hterm m20 m11 m02 hCx.1 hCx.2 hBy.1 hBy.2 hm02.1 hm02.2
  have hexp :
      m00 * (m11 * m22 - m21 * m12) -
      m10 * (m01 * m22 - m21 * m02) +
      m20 * (m01 * m12 - m11 * m02) =
      m00 * m11 * m22 - m00 * m21 * m12 -
      m10 * m01 * m22 + m10 * m21 * m02 +
      m20 * m01 * m12 - m20 * m11 * m02 := by
    grind
  have hpow : 6 * (D * D * (2 * (D * D))) = 192 * B ^ 4 := by
    dsimp only [D]
    have hB4 : B ^ 4 = B * B * B * B := by
      simp only [Int.pow_succ, Int.pow_zero]; grind
    rw [hB4]; grind
  change -(192 * B ^ 4) ≤ m00 * (m11 * m22 - m21 * m12) -
      m10 * (m01 * m22 - m21 * m02) + m20 * (m01 * m12 - m11 * m02) ∧
      m00 * (m11 * m22 - m21 * m12) - m10 * (m01 * m22 - m21 * m02) +
      m20 * (m01 * m12 - m11 * m02) ≤ 192 * B ^ 4
  rw [hexp]; omega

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
  have h := inCircleDet_bitwidth_bound ptA ptB ptC ptD (2 ^ 61) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlt : (192 * (2 ^ 61 : Int) ^ 4) < (2 ^ 252 : Int) := by decide
  omega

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
  have h := inCircleDet_bitwidth_bound ptA ptB ptC ptD (2 ^ 29) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlt1 : (192 * (2 ^ 29 : Int) ^ 4) < (2 ^ 124 : Int) := by decide
  have hlt2 : (2 ^ 124 : Int) < (2 ^ 127 : Int) := by decide
  omega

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
