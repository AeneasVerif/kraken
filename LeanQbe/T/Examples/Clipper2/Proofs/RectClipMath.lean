/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.RectClip
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import Init.Omega


/-!
  LeanQbe.T.Examples.Clipper2.Proofs.RectClipMath: Machine-checked correctness proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.RectClip`.
  Proves:
  1. `getLocation_sound`: exact classification of boundary, strictly inside, and strictly
     outside points.
  2. `getSegmentIntersection_on_axis_edge`: EVERY intersection returned by
     `getSegmentIntersection` against an axis-aligned rectangle edge lies EXACTLY on that
     closed edge (Fix R1 / #1095, #1084).
  3. `getSegmentIntersection_complete_axis_edge`: non-vacuous completeness — whenever a
     segment strictly crosses a non-degenerate axis-aligned edge, `getSegmentIntersection`
     returns `some ip` lying on that edge.
  4. `getRectIntersection_on_boundary`: EVERY intersection returned by `getRectIntersection`
     lies EXACTLY on the returned side of `r` AND inside `r`.
  5. `issue1095_rectclip_exact_boundary`: concrete verification on Issue #1095's rotated
     rectangle giving exact boundary point `(24669914, -385976860)` with zero sliver.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

public section

private theorem clampInt_bounds (v lo hi : Int) (h : lo ≤ hi) :
    lo ≤ clampInt v lo hi ∧ clampInt v lo hi ≤ hi := by
  unfold clampInt
  by_cases h1 : v < lo
  · simp [h1]; omega
  · by_cases h2 : v > hi
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

theorem getLocation_sound (r : Rect64) (hvalid : r.left < r.right ∧ r.top < r.bottom)
    (pt : Point64) :
    ((getLocation r pt).1 = false → r.containsPtClosed pt = true ∧
      ((getLocation r pt).2 = .left ∧ pt.x = r.left ∨
       (getLocation r pt).2 = .right ∧ pt.x = r.right ∨
       (getLocation r pt).2 = .top ∧ pt.y = r.top ∨
       (getLocation r pt).2 = .bottom ∧ pt.y = r.bottom)) ∧
    ((getLocation r pt).1 = true ∧ (getLocation r pt).2 = .inside →
      r.containsPt pt = true) ∧
    ((getLocation r pt).1 = true ∧ (getLocation r pt).2 ≠ .inside →
      r.containsPtClosed pt = false) := by
  suffices ∀ res : Bool × RectLocation, getLocation r pt = res →
      (res.1 = false → r.containsPtClosed pt = true ∧
        (res.2 = .left ∧ pt.x = r.left ∨
         res.2 = .right ∧ pt.x = r.right ∨
         res.2 = .top ∧ pt.y = r.top ∨
         res.2 = .bottom ∧ pt.y = r.bottom)) ∧
      (res.1 = true ∧ res.2 = .inside → r.containsPt pt = true) ∧
      (res.1 = true ∧ res.2 ≠ .inside → r.containsPtClosed pt = false) by
    exact this (getLocation r pt) rfl
  intro res h
  unfold getLocation at h
  unfold Rect64.containsPtClosed Rect64.containsPt
  split at h
  · next hL =>
    subst h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
    refine ⟨fun _ => ⟨by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega,
      Or.inl ⟨rfl, hL.1.1⟩⟩, (fun h1 => by cases h1.1), (fun h1 => by cases h1.1)⟩
  · next hL =>
    split at h
    · next hR =>
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hR
      refine ⟨fun _ => ⟨by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega,
        Or.inr (Or.inl ⟨rfl, hR.1.1⟩)⟩, (fun h1 => by cases h1.1), (fun h1 => by cases h1.1)⟩
    · next hR =>
      split at h
      · next hT =>
        subst h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hT
        refine ⟨fun _ => ⟨by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega,
          Or.inr (Or.inr (Or.inl ⟨rfl, hT.1.1⟩))⟩,
          (fun h1 => by cases h1.1), (fun h1 => by cases h1.1)⟩
      · next hT =>
        split at h
        · next hB =>
          subst h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hB
          refine ⟨fun _ => ⟨by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega,
            Or.inr (Or.inr (Or.inr ⟨rfl, hB.1.1⟩))⟩,
            (fun h1 => by cases h1.1), (fun h1 => by cases h1.1)⟩
        · next hB =>
          split at h
          · next hxL =>
            subst h
            refine ⟨(fun h1 => by cases h1), (fun h1 => by cases h1.2), fun _ => ?_⟩
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          · next hxL =>
            split at h
            · next hxR =>
              subst h
              refine ⟨(fun h1 => by cases h1), (fun h1 => by cases h1.2), fun _ => ?_⟩
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            · next hxR =>
              split at h
              · next hyT =>
                subst h
                refine ⟨(fun h1 => by cases h1), (fun h1 => by cases h1.2), fun _ => ?_⟩
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
              · next hyT =>
                split at h
                · next hyB =>
                  subst h
                  refine ⟨(fun h1 => by cases h1), (fun h1 => by cases h1.2), fun _ => ?_⟩
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                · next hyB =>
                  subst h
                  refine ⟨(fun h1 => by cases h1), fun _ => ?_, fun h1 => absurd rfl h1.2⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  have hLF := Bool.eq_false_iff.mpr hL
                  have hRF := Bool.eq_false_iff.mpr hR
                  have hTF := Bool.eq_false_iff.mpr hT
                  have hBF := Bool.eq_false_iff.mpr hB
                  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne,
                    decide_eq_false_iff_not] at hLF hRF hTF hBF
                  omega

/--
  MAIN THEOREM FOR FIX R1 (Issues #1095 & #1084):
  Whenever `p3, p4` is a non-degenerate axis-aligned segment (`(p3.x = p4.x ∧ p3.y ≠ p4.y)` or
  `(p3.y = p4.y ∧ p3.x ≠ p4.x)`) and `getSegmentIntersection p1 p2 p3 p4 = some ip`,
  `ip` lies **EXACTLY** on the closed axis-aligned segment `[p3, p4]`.
-/
theorem getSegmentIntersection_on_axis_edge (p1 p2 p3 p4 ip : Point64)
    (haxis : (p3.x = p4.x ∧ p3.y ≠ p4.y) ∨ (p3.y = p4.y ∧ p3.x ≠ p4.x))
    (hres : getSegmentIntersection p1 p2 p3 p4 = some ip) :
    onAxisAlignedEdge ip p3 p4 := by
  have hcol_pt : ∀ (p : Point64),
      crossProductSign64 p p3 p4 = 0 →
      (if p3.y = p4.y then (p.x > p3.x ↔ p.x < p4.x)
       else (p.y > p3.y ↔ p.y < p4.y)) →
      onAxisAlignedEdge p p3 p4 := by
    intro p hc hbet
    rw [crossProductSign64_exact] at hc
    have hc0 : cross2 p p3 p4 = 0 := by
      unfold triSign at hc
      by_cases hp : cross2 p p3 p4 > 0
      · simp [hp] at hc
      · by_cases hn : cross2 p p3 p4 < 0
        · simp [hp, hn] at hc
        · omega
    unfold cross2 at hc0
    unfold onAxisAlignedEdge
    rcases haxis with ⟨hx, hny⟩ | ⟨hy, hnx⟩
    · left
      have hpx : p.x = p3.x := by
        have h1 : (p3.x - p.x) * (p4.y - p3.y) = 0 := by rw [hx] at hc0; grind
        have h2 := (Int.mul_eq_zero.mp h1).resolve_right (by omega)
        omega
      refine ⟨hx, hpx, ?_⟩
      simp only [hny, ↓reduceIte] at hbet
      by_cases h1 : p.y > p3.y
      · have h2 := hbet.mp h1; omega
      · have h2 : ¬ p.y < p4.y := fun h => h1 (hbet.mpr h); omega
    · right
      have hpy : p.y = p3.y := by
        have h1 : (p3.y - p.y) * (p4.x - p3.x) = 0 := by rw [hy] at hc0; grind
        have h2 := (Int.mul_eq_zero.mp h1).resolve_right (by omega)
        omega
      refine ⟨hy, hpy, ?_⟩
      simp only [hy, ↓reduceIte] at hbet
      by_cases h1 : p.x > p3.x
      · have h2 := hbet.mp h1; omega
      · have h2 : ¬ p.x < p4.x := fun h => h1 (hbet.mpr h); omega
  have hend_on : ∀ q : Point64,
      (q.x = p3.x ∧ q.y = p3.y) ∨ (q.x = p4.x ∧ q.y = p4.y) →
      onAxisAlignedEdge q p3 p4 := by
    intro q hq; unfold onAxisAlignedEdge
    rcases haxis with ⟨hx, _⟩ | ⟨hy, _⟩
    · left; rcases hq with ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩ <;> omega
    · right; rcases hq with ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩ <;> omega
  have hdec_iff : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (decide P == decide Q) = true → (P ↔ Q) := by
    intro P Q _ _ h
    simp only [beq_iff_eq] at h
    exact by simpa using Bool.eq_iff_iff.mp h
  unfold getSegmentIntersection at hres
  dsimp only at hres
  by_cases hr1 : crossProductSign64 p1 p3 p4 = 0
  · simp only [hr1, beq_self_eq_true, ↓reduceIte] at hres
    by_cases hr2 : crossProductSign64 p2 p3 p4 = 0
    · simp [hr2] at hres
    · simp only [beq_false_of_ne hr2, Bool.false_eq_true, ↓reduceIte] at hres
      by_cases he : (p1.eq2D p3 || p1.eq2D p4) = true
      · simp only [he, ↓reduceIte, Option.some.injEq] at hres; subst hres
        simp only [Point64.eq2D, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
        exact hend_on p1 he
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hh : p3.y = p4.y
        · simp only [hh, beq_self_eq_true, ↓reduceIte] at hres
          split at hres
          · next hbet =>
            simp only [Option.some.injEq] at hres; subst hres
            exact hcol_pt p1 hr1 (by simp [hh]; exact hdec_iff _ _ hbet)
          · cases hres
        · simp only [beq_false_of_ne hh, Bool.false_eq_true, ↓reduceIte] at hres
          split at hres
          · next hbet =>
            simp only [Option.some.injEq] at hres; subst hres
            exact hcol_pt p1 hr1 (by simp [hh]; exact hdec_iff _ _ hbet)
          · cases hres
  · simp only [beq_false_of_ne hr1, Bool.false_eq_true, ↓reduceIte] at hres
    by_cases hr2 : crossProductSign64 p2 p3 p4 = 0
    · simp only [hr2, beq_self_eq_true, ↓reduceIte] at hres
      by_cases he : (p2.eq2D p3 || p2.eq2D p4) = true
      · simp only [he, ↓reduceIte, Option.some.injEq] at hres; subst hres
        simp only [Point64.eq2D, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
        exact hend_on p2 he
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hh : p3.y = p4.y
        · simp only [hh, beq_self_eq_true, ↓reduceIte] at hres
          split at hres
          · next hbet =>
            simp only [Option.some.injEq] at hres; subst hres
            exact hcol_pt p2 hr2 (by simp [hh]; exact hdec_iff _ _ hbet)
          · cases hres
        · simp only [beq_false_of_ne hh, Bool.false_eq_true, ↓reduceIte] at hres
          split at hres
          · next hbet =>
            simp only [Option.some.injEq] at hres; subst hres
            exact hcol_pt p2 hr2 (by simp [hh]; exact hdec_iff _ _ hbet)
          · cases hres
    · simp only [beq_false_of_ne hr2, Bool.false_eq_true, ↓reduceIte] at hres
      by_cases hsame1 :
          (decide (crossProductSign64 p1 p3 p4 > 0) ==
           decide (crossProductSign64 p2 p3 p4 > 0)) = true
      · simp [hsame1] at hres
      · simp only [Bool.eq_false_iff.mpr hsame1, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hr3 : crossProductSign64 p3 p1 p2 = 0
        · simp only [hr3, beq_self_eq_true, ↓reduceIte] at hres
          have hip : ip = p3 := by
            repeat (first
              | (simp only [Option.some.injEq] at hres; exact hres.symm)
              | cases hres
              | split at hres)
          rw [hip]; exact hend_on p3 (Or.inl ⟨rfl, rfl⟩)
        · simp only [beq_false_of_ne hr3, Bool.false_eq_true, ↓reduceIte] at hres
          by_cases hr4 : crossProductSign64 p4 p1 p2 = 0
          · simp only [hr4, beq_self_eq_true, ↓reduceIte] at hres
            have hip : ip = p4 := by
              repeat (first
                | (simp only [Option.some.injEq] at hres; exact hres.symm)
                | cases hres
                | split at hres)
            rw [hip]; exact hend_on p4 (Or.inr ⟨rfl, rfl⟩)
          · simp only [beq_false_of_ne hr4, Bool.false_eq_true, ↓reduceIte] at hres
            by_cases hsame2 :
                (decide (crossProductSign64 p3 p1 p2 > 0) ==
                 decide (crossProductSign64 p4 p1 p2 > 0)) = true
            · simp [hsame2] at hres
            · simp only [Bool.eq_false_iff.mpr hsame2, Bool.false_eq_true, ↓reduceIte] at hres
              cases hli : getLineIntersectPt64 p1 p2 p3 p4 with
              | none => rw [hli] at hres; cases hres
              | some rawIp =>
                rw [hli] at hres
                dsimp only at hres
                unfold onAxisAlignedEdge
                rcases haxis with ⟨hx, _⟩ | ⟨hy, hnx⟩
                · simp only [hx, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hres
                  subst hres
                  left
                  have ⟨hb1, hb2⟩ :=
                    clampInt_bounds rawIp.y (min p3.y p4.y) (max p3.y p4.y) (by omega)
                  exact ⟨hx, hx.symm, hb1, hb2⟩
                · have hneX : (p3.x == p4.x) = false := beq_false_of_ne hnx
                  simp only [hneX, Bool.false_eq_true, hy, beq_self_eq_true, ↓reduceIte,
                    Option.some.injEq] at hres
                  subst hres
                  right
                  have ⟨hb1, hb2⟩ :=
                    clampInt_bounds rawIp.x (min p3.x p4.x) (max p3.x p4.x) (by omega)
                  exact ⟨hy, hy.symm, hb1, hb2⟩

/--
  NON-VACUOUS COMPLETENESS FOR FIX R1:
  Whenever segment `[p1, p2]` strictly crosses a non-degenerate axis-aligned segment `[p3, p4]`,
  `getSegmentIntersection p1 p2 p3 p4` ALWAYS returns `some ip` lying on `[p3, p4]`.
-/
theorem getSegmentIntersection_complete_axis_edge (p1 p2 p3 p4 : Point64)
    (haxis : (p3.x = p4.x ∧ p3.y ≠ p4.y) ∨ (p3.y = p4.y ∧ p3.x ≠ p4.x))
    (hcross : cross2 p1 p3 p4 * cross2 p2 p3 p4 < 0 ∧
      cross2 p3 p1 p2 * cross2 p4 p1 p2 < 0) :
    ∃ ip, getSegmentIntersection p1 p2 p3 p4 = some ip ∧
      onAxisAlignedEdge ip p3 p4 := by
  have hopp : ∀ a b : Int, a * b < 0 → (a > 0 ∧ b < 0) ∨ (a < 0 ∧ b > 0) := by
    intro a b hab
    by_cases ha : a > 0
    · by_cases hb : b < 0
      · exact Or.inl ⟨ha, hb⟩
      · have : 0 ≤ a * b := Int.mul_nonneg (by omega) (by omega)
        omega
    · by_cases ha0 : a < 0
      · by_cases hb : b > 0
        · exact Or.inr ⟨ha0, hb⟩
        · have hnn : 0 ≤ (-a) * (-b) := Int.mul_nonneg (by omega) (by omega)
          have heq : (-a) * (-b) = a * b := by grind
          omega
      · have : a = 0 := by omega
        subst this; simp at hab
  have hc12 := hopp _ _ hcross.1
  have hc34 := hopp _ _ hcross.2
  have hsgn : ∀ p q r : Point64,
      (cross2 p q r > 0 → crossProductSign64 p q r = 1) ∧
      (cross2 p q r < 0 → crossProductSign64 p q r = -1) := by
    intro p q r
    rw [crossProductSign64_exact]
    unfold triSign
    constructor
    · intro h; simp [h]
    · intro h
      have hng : ¬ cross2 p q r > 0 := by omega
      simp [hng, h]
  have hdet :
      (p2.y - p1.y) * (p4.x - p3.x) - (p4.y - p3.y) * (p2.x - p1.x) ≠ 0 := by
    have hid :
        (p2.y - p1.y) * (p4.x - p3.x) - (p4.y - p3.y) * (p2.x - p1.x) =
        cross2 p2 p3 p4 - cross2 p1 p3 p4 := by
      unfold cross2; grind
    rw [hid]
    rcases hc12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hres_ne : ∀ r1 r2 : Int,
      (r1 = 1 ∧ r2 = -1) ∨ (r1 = -1 ∧ r2 = 1) →
      (r1 == 0) = false ∧ (r2 == 0) = false ∧
      (decide (r1 > 0) == decide (r2 > 0)) = false := by
    intro r1 r2 h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hr12 :
      (crossProductSign64 p1 p3 p4 = 1 ∧ crossProductSign64 p2 p3 p4 = -1) ∨
      (crossProductSign64 p1 p3 p4 = -1 ∧ crossProductSign64 p2 p3 p4 = 1) := by
    rcases hc12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(hsgn p1 p3 p4).1 h1, (hsgn p2 p3 p4).2 h2⟩
    · exact Or.inr ⟨(hsgn p1 p3 p4).2 h1, (hsgn p2 p3 p4).1 h2⟩
  have hr34 :
      (crossProductSign64 p3 p1 p2 = 1 ∧ crossProductSign64 p4 p1 p2 = -1) ∨
      (crossProductSign64 p3 p1 p2 = -1 ∧ crossProductSign64 p4 p1 p2 = 1) := by
    rcases hc34 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨(hsgn p3 p1 p2).1 h3, (hsgn p4 p1 p2).2 h4⟩
    · exact Or.inr ⟨(hsgn p3 p1 p2).2 h3, (hsgn p4 p1 p2).1 h4⟩
  have ⟨h1z, h2z, h12opp⟩ := hres_ne _ _ hr12
  have ⟨h3z, h4z, h34opp⟩ := hres_ne _ _ hr34
  have hli_some : ∃ rawIp, getLineIntersectPt64 p1 p2 p3 p4 = some rawIp := by
    cases hli : getLineIntersectPt64 p1 p2 p3 p4 with
    | some rawIp => exact ⟨rawIp, rfl⟩
    | none =>
      exfalso
      unfold getLineIntersectPt64 at hli
      dsimp only at hli
      simp only [beq_false_of_ne hdet, Bool.false_eq_true, ↓reduceIte] at hli
      split at hli
      · cases hli
      · split at hli <;> cases hli
  rcases hli_some with ⟨rawIp, hli⟩
  have hseg :
      getSegmentIntersection p1 p2 p3 p4 =
        if p3.x == p4.x then
          some { rawIp with
            x := p3.x, y := clampInt rawIp.y (min p3.y p4.y) (max p3.y p4.y) }
        else if p3.y == p4.y then
          some { rawIp with
            y := p3.y, x := clampInt rawIp.x (min p3.x p4.x) (max p3.x p4.x) }
        else
          some rawIp := by
    unfold getSegmentIntersection
    dsimp only
    simp only [h1z, h2z, h12opp, h3z, h4z, h34opp, hli, Bool.false_eq_true, ↓reduceIte]
  rcases haxis with ⟨hx, hny⟩ | ⟨hy, hnx⟩
  · let ip : Point64 :=
      { rawIp with x := p3.x, y := clampInt rawIp.y (min p3.y p4.y) (max p3.y p4.y) }
    have hres : getSegmentIntersection p1 p2 p3 p4 = some ip := by
      rw [hseg]
      simp only [beq_iff_eq.mpr hx, ↓reduceIte]; rfl
    exact ⟨ip, hres, getSegmentIntersection_on_axis_edge p1 p2 p3 p4 ip (Or.inl ⟨hx, hny⟩) hres⟩
  · let ip : Point64 :=
      { rawIp with y := p3.y, x := clampInt rawIp.x (min p3.x p4.x) (max p3.x p4.x) }
    have hres : getSegmentIntersection p1 p2 p3 p4 = some ip := by
      rw [hseg]
      simp only [beq_false_of_ne hnx, Bool.false_eq_true, beq_iff_eq.mpr hy, ↓reduceIte]; rfl
    exact ⟨ip, hres, getSegmentIntersection_on_axis_edge p1 p2 p3 p4 ip (Or.inr ⟨hy, hnx⟩) hres⟩

/--
  **GLOBAL RECTANGLE CONTAINMENT & EXACT BOUNDARY THEOREM (Fix R1 / #1095, #1084)**:
  For ANY non-empty rectangle `r` (`left < right ∧ top < bottom`), whenever
  `getRectIntersection r p p2 loc = some (outLoc, ip)`:
  1. `ip` lies **EXACTLY** on the closed rectangle edge corresponding to `outLoc`.
  2. `r.containsPtClosed ip = true` (NEVER outside `r`, NEVER 1 unit off the boundary).
-/
theorem getRectIntersection_on_boundary (r : Rect64)
    (hvalid : r.left < r.right ∧ r.top < r.bottom)
    (p p2 : Point64) (loc outLoc : RectLocation) (ip : Point64)
    (hres : getRectIntersection r p p2 loc = some (outLoc, ip)) :
    let (eA, eB) := rectEdgeEndpoints r outLoc
    onAxisAlignedEdge ip eA eB ∧ r.containsPtClosed ip = true := by
  have hL : ∀ q,
      getSegmentIntersection p p2 ⟨r.left, r.top, 0⟩ ⟨r.left, r.bottom, 0⟩ = some q →
      onAxisAlignedEdge q ⟨r.left, r.top, 0⟩ ⟨r.left, r.bottom, 0⟩ ∧
        r.containsPtClosed q = true := by
    intro q hq
    have hon :=
      getSegmentIntersection_on_axis_edge p p2 ⟨r.left, r.top, 0⟩ ⟨r.left, r.bottom, 0⟩ q
        (Or.inl ⟨rfl, by dsimp only; omega⟩) hq
    refine ⟨hon, ?_⟩
    unfold onAxisAlignedEdge at hon; unfold Rect64.containsPtClosed
    rcases hon with ⟨_, hx, hy1, hy2⟩ | ⟨heq, _, _, _⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]; dsimp only at hx hy1 hy2; omega
    · dsimp only at heq; omega
  have hR : ∀ q,
      getSegmentIntersection p p2 ⟨r.right, r.top, 0⟩ ⟨r.right, r.bottom, 0⟩ = some q →
      onAxisAlignedEdge q ⟨r.right, r.top, 0⟩ ⟨r.right, r.bottom, 0⟩ ∧
        r.containsPtClosed q = true := by
    intro q hq
    have hon :=
      getSegmentIntersection_on_axis_edge p p2 ⟨r.right, r.top, 0⟩ ⟨r.right, r.bottom, 0⟩ q
        (Or.inl ⟨rfl, by dsimp only; omega⟩) hq
    refine ⟨hon, ?_⟩
    unfold onAxisAlignedEdge at hon; unfold Rect64.containsPtClosed
    rcases hon with ⟨_, hx, hy1, hy2⟩ | ⟨heq, _, _, _⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]; dsimp only at hx hy1 hy2; omega
    · dsimp only at heq; omega
  have hT : ∀ q,
      getSegmentIntersection p p2 ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩ = some q →
      onAxisAlignedEdge q ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩ ∧
        r.containsPtClosed q = true := by
    intro q hq
    have hon :=
      getSegmentIntersection_on_axis_edge p p2 ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩ q
        (Or.inr ⟨rfl, by dsimp only; omega⟩) hq
    refine ⟨hon, ?_⟩
    unfold onAxisAlignedEdge at hon; unfold Rect64.containsPtClosed
    rcases hon with ⟨heq, _, _, _⟩ | ⟨_, hy, hx1, hx2⟩
    · dsimp only at heq; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq]; dsimp only at hy hx1 hx2; omega
  have hB : ∀ q,
      getSegmentIntersection p p2 ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩ = some q →
      onAxisAlignedEdge q ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩ ∧
        r.containsPtClosed q = true := by
    intro q hq
    have hon :=
      getSegmentIntersection_on_axis_edge p p2 ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩ q
        (Or.inr ⟨rfl, by dsimp only; omega⟩) hq
    refine ⟨hon, ?_⟩
    unfold onAxisAlignedEdge at hon; unfold Rect64.containsPtClosed
    rcases hon with ⟨heq, _, _, _⟩ | ⟨_, hy, hx1, hx2⟩
    · dsimp only at heq; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq]; dsimp only at hy hx1 hx2; omega
  -- Abstract the 4 edge intersections so Lean never unfolds `getSegmentIntersection`.
  unfold getRectIntersection at hres
  dsimp only at hres
  generalize hgiL :
    getSegmentIntersection p p2 ⟨r.left, r.top, 0⟩ ⟨r.left, r.bottom, 0⟩ = oL at hres
  generalize hgiT :
    getSegmentIntersection p p2 ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩ = oT at hres
  generalize hgiR :
    getSegmentIntersection p p2 ⟨r.right, r.top, 0⟩ ⟨r.right, r.bottom, 0⟩ = oR at hres
  generalize hgiB :
    getSegmentIntersection p p2 ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩ = oB at hres
  cases loc
  · -- .left
    cases oL with
    | some q =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩; exact hL q hgiL
    | none =>
      dsimp only at hres; split at hres
      · cases oT with
        | some q =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          rcases hres with ⟨rfl, rfl⟩; exact hT q hgiT
        | none =>
          cases oB with
          | some q =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hres
            rcases hres with ⟨rfl, rfl⟩; exact hB q hgiB
          | none => cases hres
      · cases oB with
        | some q =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          rcases hres with ⟨rfl, rfl⟩; exact hB q hgiB
        | none => cases hres
  · -- .top
    cases oT with
    | some q =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩; exact hT q hgiT
    | none =>
      dsimp only at hres; split at hres
      · cases oL with
        | some q =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          rcases hres with ⟨rfl, rfl⟩; exact hL q hgiL
        | none =>
          cases oR with
          | some q =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hres
            rcases hres with ⟨rfl, rfl⟩; exact hR q hgiR
          | none => cases hres
      · cases oR with
        | some q =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          rcases hres with ⟨rfl, rfl⟩; exact hR q hgiR
        | none => cases hres
  · -- .right
    cases oR with
    | some q =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩; exact hR q hgiR
    | none =>
      dsimp only at hres; split at hres
      · cases oT with
        | some q =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          rcases hres with ⟨rfl, rfl⟩; exact hT q hgiT
        | none =>
          cases oB with
          | some q =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hres
            rcases hres with ⟨rfl, rfl⟩; exact hB q hgiB
          | none => cases hres
      · cases oB with
        | some q =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          rcases hres with ⟨rfl, rfl⟩; exact hB q hgiB
        | none => cases hres
  · -- .bottom
    cases oB with
    | some q =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩; exact hB q hgiB
    | none =>
      dsimp only at hres; split at hres
      · cases oL with
        | some q =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          rcases hres with ⟨rfl, rfl⟩; exact hL q hgiL
        | none =>
          cases oR with
          | some q =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hres
            rcases hres with ⟨rfl, rfl⟩; exact hR q hgiR
          | none => cases hres
      · cases oR with
        | some q =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          rcases hres with ⟨rfl, rfl⟩; exact hR q hgiR
        | none => cases hres
  · -- .inside
    cases oL with
    | some q =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩; exact hL q hgiL
    | none =>
      cases oT with
      | some q =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨rfl, rfl⟩; exact hT q hgiT
      | none =>
        cases oR with
        | some q =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          rcases hres with ⟨rfl, rfl⟩; exact hR q hgiR
        | none =>
          cases oB with
          | some q =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hres
            rcases hres with ⟨rfl, rfl⟩; exact hB q hgiB
          | none => cases hres

/-- Concrete verification on Issue #1095: exact intersection on `x = 24669914` (zero sliver). -/
theorem issue1095_rectclip_exact_boundary :
    let r : Rect64 := ⟨19669914, -390330085, 24669914, -385330085⟩
    let p1 : Point64 := ⟨8821540, -379573701, 0⟩
    let p2 : Point64 := ⟨54494616, -398026821, 0⟩
    getRectIntersection r p2 p1 .right = some (.right, ⟨24669914, -385976860, 0⟩) := by
  dsimp only
  let p1 : Point64 := ⟨8821540, -379573701, 0⟩
  let p2 : Point64 := ⟨54494616, -398026821, 0⟩
  let r1 : Point64 := ⟨24669914, -390330085, 0⟩
  let r2 : Point64 := ⟨24669914, -385330085, 0⟩
  have hseg : getSegmentIntersection p2 p1 r1 r2 = some ⟨24669914, -385976860, 0⟩ := by
    unfold getSegmentIntersection
    have hc1 : crossProductSign64 p2 r1 r2 = -1 := by
      rw [crossProductSign64_exact]; unfold triSign cross2; dsimp only [p2, r1, r2]; decide
    have hc2 : crossProductSign64 p1 r1 r2 = 1 := by
      rw [crossProductSign64_exact]; unfold triSign cross2; dsimp only [p1, r1, r2]; decide
    have hc3 : crossProductSign64 r1 p2 p1 = 1 := by
      rw [crossProductSign64_exact]; unfold triSign cross2; dsimp only [p1, p2, r1]; decide
    have hc4 : crossProductSign64 r2 p2 p1 = -1 := by
      rw [crossProductSign64_exact]; unfold triSign cross2; dsimp only [p1, p2, r2]; decide
    simp only [hc1, hc2, hc3, hc4]
    have hspec := getLineIntersectPt64_spec p2 p1 r1 r2
    cases hgi : getLineIntersectPt64 p2 p1 r1 r2 with
    | none =>
      rw [hgi] at hspec; dsimp only [p1, p2, r1, r2] at hspec; omega
    | some ip =>
      rw [hgi] at hspec
      rcases hspec with ⟨_, _, ⟨hy_lo, hy_hi⟩, _, _, _, _⟩
      -- Exact t = (p2.x - r1.x) / (p2.x - p1.x) = 29824702 / 45673076 ∈ (0, 1)
      have hdet_pos :
          (0 : Int) < (p1.y - p2.y) * (r2.x - r1.x) - (r2.y - r1.y) * (p1.x - p2.x) := by
        dsimp only [p1, p2, r1, r2]; omega
      have hnum_pos :
          (0 : Int) < (p2.x - r1.x) * (r2.y - r1.y) - (p2.y - r1.y) * (r2.x - r1.x) := by
        dsimp only [p1, p2, r1, r2]; omega
      have hnum_lt :
          (p2.x - r1.x) * (r2.y - r1.y) - (p2.y - r1.y) * (r2.x - r1.x) <
          (p1.y - p2.y) * (r2.x - r1.x) - (r2.y - r1.y) * (p1.x - p2.x) := by
        dsimp only [p1, p2, r1, r2]; omega
      have hdet_q :
          (0 : Rat) <
          (((p1.y - p2.y) * (r2.x - r1.x) - (r2.y - r1.y) * (p1.x - p2.x) : Int) : Rat) :=
        Rat.intCast_pos.mpr hdet_pos
      have ht0 :
          (0 : Rat) <
          (((p2.x - r1.x) * (r2.y - r1.y) - (p2.y - r1.y) * (r2.x - r1.x) : Int) : Rat) /
          (((p1.y - p2.y) * (r2.x - r1.x) - (r2.y - r1.y) * (p1.x - p2.x) : Int) : Rat) := by
        rw [Rat.div_def]
        exact Rat.mul_pos (Rat.intCast_pos.mpr hnum_pos) (Rat.inv_pos.mpr hdet_q)
      have ht1 :
          (((p2.x - r1.x) * (r2.y - r1.y) - (p2.y - r1.y) * (r2.x - r1.x) : Int) : Rat) /
          (((p1.y - p2.y) * (r2.x - r1.x) - (r2.y - r1.y) * (p1.x - p2.x) : Int) : Rat) < 1 := by
        rw [Rat.lt_iff_sub_pos]
        have hne :
            (((p1.y - p2.y) * (r2.x - r1.x) -
              (r2.y - r1.y) * (p1.x - p2.x) : Int) : Rat) ≠ 0 :=
          fun h => by rw [h] at hdet_q; exact (Rat.not_lt.mpr Rat.le_refl) hdet_q
        have hsub :
            (1 : Rat) -
            (((p2.x - r1.x) * (r2.y - r1.y) - (p2.y - r1.y) * (r2.x - r1.x) : Int) : Rat) /
            (((p1.y - p2.y) * (r2.x - r1.x) - (r2.y - r1.y) * (p1.x - p2.x) : Int) : Rat) =
            ((((p1.y - p2.y) * (r2.x - r1.x) - (r2.y - r1.y) * (p1.x - p2.x)) -
              ((p2.x - r1.x) * (r2.y - r1.y) - (p2.y - r1.y) * (r2.x - r1.x)) : Int) : Rat) *
            (((p1.y - p2.y) * (r2.x - r1.x) -
              (r2.y - r1.y) * (p1.x - p2.x) : Int) : Rat)⁻¹ := by
          rw [Rat.div_def, Rat.intCast_sub]
          have :
              (1 : Rat) =
              (((p1.y - p2.y) * (r2.x - r1.x) - (r2.y - r1.y) * (p1.x - p2.x) : Int) : Rat) *
              (((p1.y - p2.y) * (r2.x - r1.x) -
                (r2.y - r1.y) * (p1.x - p2.x) : Int) : Rat)⁻¹ :=
            (Rat.mul_inv_cancel _ hne).symm
          conv => lhs; rw [this]
          grind
        rw [hsub]
        exact Rat.mul_pos (Rat.intCast_pos.mpr (by omega)) (Rat.inv_pos.mpr hdet_q)
      have hclamp_eq : (if r1.x == r2.x then
          some { ip with x := r1.x, y := clampInt ip.y (min r1.y r2.y) (max r1.y r2.y) }
        else if r1.y == r2.y then
          some { ip with y := r1.y, x := clampInt ip.x (min r1.x r2.x) (max r1.x r2.x) }
        else some ip) = some ⟨24669914, -385976860, 0⟩ := by
        -- Prove ip.y = -385976860 uniquely from |ip.y - y*| <= 1/2 (y* = -385976859.9854...)
        have hiy : ip.y = -385976860 := by
          -- Multiply hy_lo and hy_hi by 2 * det > 0 to obtain pure Int bounds.
          let detI : Int :=
            (p1.y - p2.y) * (r2.x - r1.x) - (r2.y - r1.y) * (p1.x - p2.x)
          let numI : Int :=
            (p2.x - r1.x) * (r2.y - r1.y) - (p2.y - r1.y) * (r2.x - r1.x)
          have hdet_ne : (detI : Rat) ≠ 0 := fun h => by
            have := Rat.intCast_inj.mp (by simpa using h); omega
          have h2det_pos : (0 : Rat) < ((2 * detI : Int) : Rat) :=
            Rat.intCast_pos.mpr (by omega)
          have h2det_nn : (0 : Rat) ≤ ((2 * detI : Int) : Rat) := Rat.le_of_lt h2det_pos
          have hmul_le : ∀ (u v : Rat),
              u ≤ v → u * ((2 * detI : Int) : Rat) ≤ v * ((2 * detI : Int) : Rat) := by
            intro u v huv
            have h1 := (Rat.le_iff_sub_nonneg u v).mp huv
            have h2 := Rat.mul_nonneg h1 h2det_nn
            exact (Rat.le_iff_sub_nonneg _ _).mpr (by grind)
          have hloM := hmul_le _ _ hy_lo
          have hhiM := hmul_le _ _ hy_hi
          have h2q : ((2 : Int) : Rat) = 2 := rfl
          have hLHS_lo :
              (-((1 : Rat) / 2)) * ((2 * detI : Int) : Rat) = ((-detI : Int) : Rat) := by
            rw [Rat.div_def, Rat.intCast_mul, Rat.intCast_neg, h2q]
            have h2ne : (2 : Rat) ≠ 0 := by decide
            have :
                -(1 * (2 : Rat)⁻¹) * (2 * (detI : Rat)) =
                -(((2 : Rat)⁻¹ * 2) * (detI : Rat)) := by grind
            rw [this, Rat.inv_mul_cancel _ h2ne]; grind
          have hRHS_hi :
              ((1 : Rat) / 2) * ((2 * detI : Int) : Rat) = ((detI : Int) : Rat) := by
            rw [Rat.div_def, Rat.intCast_mul, h2q]
            have h2ne : (2 : Rat) ≠ 0 := by decide
            have :
                (1 * (2 : Rat)⁻¹) * (2 * (detI : Rat)) =
                ((2 : Rat)⁻¹ * 2) * (detI : Rat) := by grind
            rw [this, Rat.inv_mul_cancel _ h2ne]; grind
          have hMid : ((ip.y : Rat) - ((p2.y : Rat) +
              (if (numI : Rat) / (detI : Rat) ≤ 0 then 0
               else if (numI : Rat) / (detI : Rat) ≥ 1 then 1
               else (numI : Rat) / (detI : Rat)) *
              ((p1.y - p2.y : Int) : Rat))) * ((2 * detI : Int) : Rat) =
              ((2 * (ip.y - p2.y) * detI - 2 * numI * (p1.y - p2.y) : Int) : Rat) := by
            have hnot0 : ¬ ((numI : Rat) / (detI : Rat) ≤ 0) := Rat.not_le.mpr ht0
            have hnot1 : ¬ ((numI : Rat) / (detI : Rat) ≥ 1) := Rat.not_le.mpr ht1
            simp only [hnot0, hnot1, ↓reduceIte]
            simp only [Rat.div_def, Rat.intCast_sub, Rat.intCast_mul]
            have h2q : ((2 : Int) : Rat) = 2 := rfl
            rw [h2q]
            have hcancel :
                ((numI : Rat) * (detI : Rat)⁻¹ * ((p1.y : Rat) - (p2.y : Rat))) *
                  (2 * (detI : Rat)) =
                2 * (numI : Rat) * ((p1.y : Rat) - (p2.y : Rat)) *
                  ((detI : Rat)⁻¹ * (detI : Rat)) := by grind
            have hsplit :
                ((ip.y : Rat) -
                  ((p2.y : Rat) +
                   (numI : Rat) * (detI : Rat)⁻¹ * ((p1.y : Rat) - (p2.y : Rat)))) *
                  (2 * (detI : Rat)) =
                2 * ((ip.y : Rat) - (p2.y : Rat)) * (detI : Rat) -
                ((numI : Rat) * (detI : Rat)⁻¹ * ((p1.y : Rat) - (p2.y : Rat))) *
                  (2 * (detI : Rat)) := by grind
            rw [hsplit, hcancel, Rat.inv_mul_cancel _ hdet_ne]; grind
          change (-((1 : Rat) / 2)) * ((2 * detI : Int) : Rat) ≤ _ at hloM
          rw [hLHS_lo, hMid] at hloM
          rw [hMid, hRHS_hi] at hhiM
          have hloI := Rat.intCast_le_intCast.mp hloM
          have hhiI := Rat.intCast_le_intCast.mp hhiM
          dsimp only [detI, numI, p1, p2, r1, r2] at hloI hhiI
          omega
        have hiz : ip.z = 0 := by
          unfold getLineIntersectPt64 at hgi
          dsimp only [p1, p2, r1, r2] at hgi
          have hdetB :
              (((-379573701 : Int) - -398026821) * (24669914 - 24669914) -
               (-385330085 - -390330085) * (8821540 - 54494616) == 0) = false := by
            decide
          have hnot0 :
              ¬ (((54494616 - 24669914) * (-385330085 - -390330085) -
                  (-398026821 - -390330085) * (24669914 - 24669914) : Int) : Rat) /
                (((-379573701 - -398026821) * (24669914 - 24669914) -
                  (-385330085 - -390330085) * (8821540 - 54494616) : Int) : Rat) ≤ 0 :=
            Rat.not_le.mpr ht0
          have hnot1 :
              ¬ (((54494616 - 24669914) * (-385330085 - -390330085) -
                  (-398026821 - -390330085) * (24669914 - 24669914) : Int) : Rat) /
                (((-379573701 - -398026821) * (24669914 - 24669914) -
                  (-385330085 - -390330085) * (8821540 - 54494616) : Int) : Rat) ≥ 1 :=
            Rat.not_le.mpr ht1
          simp only [hdetB, Bool.false_eq_true, hnot0, hnot1, ↓reduceIte,
            Option.some.injEq] at hgi
          rw [← hgi]
        have hrx : (r1.x == r2.x) = true := rfl
        simp only [hrx, ↓reduceIte, Option.some.injEq]
        cases ip with
        | mk ix iy iz =>
          dsimp only at hiy hiz
          subst hiy; subst hiz
          rfl
      simp only [show (-1 == 0) = false by decide,
        show (decide ((-1 : Int) > 0) == decide ((1 : Int) > 0)) = false by decide,
        show (decide ((1 : Int) > 0) == decide ((-1 : Int) > 0)) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      exact hclamp_eq
  unfold getRectIntersection
  dsimp only
  change (match getSegmentIntersection p2 p1 r1 r2 with
    | some ip => some (RectLocation.right, ip) | none => _) = _
  rw [hseg]

end

end LeanQbe.T.Examples.Clipper2.Proofs
