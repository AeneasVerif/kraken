/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreRobust
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
public import LeanQbe.T.Examples.Clipper2.Ref.EnginePolyTree
public import LeanQbe.T.Examples.Clipper2.Ref.EngineBoundary
import LeanQbe.T.Examples.Clipper2.Proofs.EngineBoundaryMath
import LeanQbe.T.Examples.Clipper2.Proofs.EnginePolyTreeMath
import LeanQbe.T.Examples.Clipper2.Proofs.EngineSweepBaseMath
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.EngineBoundaryPolyMath: Companion boundary-integrity
  proof module for `LeanQbe.T.Examples.Clipper2.Ref.EngineBoundary`:
  1. `boolOpExactQ_set_algebra`: exact Boolean algebra laws on `boolOpExactQ` winding.
  2. `hotPixel_no_inversion`: Hershberger–Hobby snap-rounding tube containment, homotopy
     non-crossing, strict side sign preservation, and `hotPixelSplitEdge` soundness.
  3. `polyTree_paths_winding_equiv`: exact `PolyTree` ↔ `Paths64` winding equivalence,
     nonzero-area guarantee, alternating outer/hole parity, and signed area conservation.

  Pure Lean 4 (`Init` only), `0 omega`, `0 grind`, `0 sorry`, `0 native_decide`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Zero-`omega`, Zero-`grind` Private Micro-Helpers -/

private theorem fillPred_zero (fr : FillRule) : fillPred fr 0 = false := by cases fr <;> rfl

private theorem rat_min_le_l (a b : Rat) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  exact if h : a ≤ b then ite_eq_left h ▸ Rat.le_refl
    else ite_eq_right h ▸ Rat.le_of_lt (Rat.not_le.mp h)

private theorem rat_min_le_r (a b : Rat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  exact if h : a ≤ b then ite_eq_left h ▸ h else ite_eq_right h ▸ Rat.le_refl

private theorem rat_le_max_l (a b : Rat) : a ≤ max a b := by
  change a ≤ (if a ≤ b then b else a)
  exact if h : a ≤ b then ite_eq_left h ▸ h else ite_eq_right h ▸ Rat.le_refl

private theorem rat_le_max_r (a b : Rat) : b ≤ max a b := by
  change b ≤ (if a ≤ b then b else a)
  exact if h : a ≤ b then ite_eq_left h ▸ Rat.le_refl
    else ite_eq_right h ▸ Rat.le_of_lt (Rat.not_le.mp h)

private theorem rat_neg_lt_neg {a b : Rat} (h : a < b) : -b < -a := by
  rw [Rat.lt_iff_sub_pos, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
  exact (Rat.lt_iff_sub_pos a b).mp h

private theorem rat_lt_of_sq_lt {a b : Rat} (hb : 0 ≤ b) (h : a * a < b * b) : a < b :=
  if hlt : a < b then hlt else absurd h (Rat.not_lt.mpr (rat_sq_le_sq hb (Rat.not_lt.mp hlt)))

private theorem rat_add_neg_self (a : Rat) : a + -a = 0 := by
  rw [Rat.add_comm]; exact rat_neg_add_self a

private theorem rat_zero_le_one : (0 : Rat) ≤ 1 := rat_intCast_le (by decide : (0 : Int) ≤ 1)

private theorem rat_zero_le_half : (0 : Rat) ≤ (1 : Rat) / 2 :=
  rat_div_nonneg (by decide : (0 : Int) ≤ 1) (by decide : (0 : Int) < 2)

/-! ## 1. Exact Set-Theoretic Boolean Algebra Laws (`boolOpExactQ_set_algebra`) -/

private theorem boolSlabSweepQ_union_nil (fr : FillRule)
    (upS dnS : List DirectedEdgeQ) (yLo yHi yMid : Rat) :
    ∀ (wPrev : Int) (xs : List Rat),
      boolSlabSweepQ .union fr upS dnS [] [] yLo yHi yMid wPrev 0 xs =
        slabSweepQ fr upS dnS yLo yHi yMid wPrev xs := by
  intro wPrev xs
  induction xs generalizing wPrev with
  | nil => rfl
  | cons xm rest ih =>
    change (match (upS ++ dnS ++ [] ++ []).find? fun (e : DirectedEdgeQ) =>
        decide (xAtYQ e.a e.b yMid = xm) with
      | none => []
      | some e =>
        let inL := boolOp .union (fillPred fr wPrev) (fillPred fr 0)
        let inR := boolOp .union (fillPred fr (slabStepW upS dnS yMid xm wPrev))
                                 (fillPred fr (0 + (0 : Nat) - (0 : Nat)))
        let pLo : PtQ := ⟨xAtYQ e.a e.b yLo, yLo⟩
        let pHi : PtQ := ⟨xAtYQ e.a e.b yHi, yHi⟩
        if !inL && inR then [{ a := pLo, b := pHi }]
        else if inL && !inR then [{ a := pHi, b := pLo }]
        else []) ++
      boolSlabSweepQ .union fr upS dnS [] [] yLo yHi yMid
        (slabStepW upS dnS yMid xm wPrev) (0 + (0 : Nat) - (0 : Nat)) rest =
      (match (upS ++ dnS).find? fun (e : DirectedEdgeQ) => decide (xAtYQ e.a e.b yMid = xm) with
      | none => []
      | some e =>
        let inL := fillPred fr wPrev
        let inR := fillPred fr (slabStepW upS dnS yMid xm wPrev)
        let pLo : PtQ := ⟨xAtYQ e.a e.b yLo, yLo⟩
        let pHi : PtQ := ⟨xAtYQ e.a e.b yHi, yHi⟩
        if !inL && inR then [{ a := pLo, b := pHi }]
        else if inL && !inR then [{ a := pHi, b := pLo }]
        else []) ++
      slabSweepQ fr upS dnS yLo yHi yMid (slabStepW upS dnS yMid xm wPrev) rest
    have h0 : (0 : Int) + (0 : Nat) - (0 : Nat) = 0 := rfl
    rw [h0, ih (slabStepW upS dnS yMid xm wPrev)]
    simp only [List.append_nil, fillPred_zero, boolOp, Bool.or_false]

private theorem boolEdgesExactQ_union_nil (fr : FillRule) (es : List DirectedEdgeQ) :
    boolEdgesExactQ .union fr es [] = unionEdgesExactQ fr es := by
  unfold boolEdgesExactQ unionEdgesExactQ; dsimp only
  rw [List.append_nil]; congr 1
  have hfn : (fun s : Rat × Rat => match s with
      | (yLo, yHi) => boolSlabEmitQ .union fr es [] yLo yHi) =
      (fun s : Rat × Rat => match s with
      | (yLo, yHi) => slabEmitQ fr es yLo yHi) := by
    funext ⟨yLo, yHi⟩; unfold boolSlabEmitQ slabEmitQ
    simp only [List.filter_nil, List.append_nil]
    exact boolSlabSweepQ_union_nil fr _ _ _ _ _ 0 _
  rw [hfn]

private theorem unionEdgesExactQ_winding_eq_uncond (fr : FillRule) (es : List DirectedEdgeQ)
    (q : PtQ) :
    totalWindingEdgesQ (unionEdgesExactQ fr es) q =
      if fillPred fr (totalWindingEdgesQ es q) then 1 else 0 := by
  rw [← boolEdgesExactQ_union_nil fr es, boolEdgesExactQ_winding_eq .union fr es [] q]
  change (if boolOp .union (fillPred fr (totalWindingEdgesQ es q)) (fillPred fr 0)
    then 1 else 0) = _
  rw [fillPred_zero]; cases fillPred fr (totalWindingEdgesQ es q) <;> rfl

/--
  `boolOpExactQ_set_algebra`:
  Exact Boolean algebra laws on winding numbers for `boolOpExactQ` (for every `FillRule`,
  `subj`, `clip`, and `q : PtQ`):
  - `Intersection` is commutative and idempotent;
  - `Difference(S, S)` and `Xor(S, S)` have winding `0` everywhere;
  - `Union(Intersection(S, C), Difference(S, C))` has identical winding to `Union(S)`;
  - `Union` and `Xor` are commutative.
-/
public theorem boolOpExactQ_set_algebra (fr : FillRule) (subj clip : Array PathQ) (q : PtQ) :
    totalWindingEdgesQ (boolOpExactQ .intersection fr subj clip) q =
      totalWindingEdgesQ (boolOpExactQ .intersection fr clip subj) q ∧
    totalWindingEdgesQ (boolOpExactQ .intersection fr subj subj) q =
      totalWindingEdgesQ (unionExactQ fr subj) q ∧
    totalWindingEdgesQ
      (boolEdgesExactQ .intersection .nonZero
        (boolOpExactQ .intersection fr subj clip)
        (boolOpExactQ .intersection fr subj clip)) q =
      totalWindingEdgesQ (boolOpExactQ .intersection fr subj clip) q ∧
    totalWindingEdgesQ (boolOpExactQ .difference fr subj subj) q = 0 ∧
    totalWindingEdgesQ (boolOpExactQ .xor fr subj subj) q = 0 ∧
    totalWindingEdgesQ
      (boolEdgesExactQ .union .nonZero
        (boolOpExactQ .intersection fr subj clip)
        (boolOpExactQ .difference fr subj clip)) q =
      totalWindingEdgesQ (unionExactQ fr subj) q ∧
    totalWindingEdgesQ
      (unionEdgesExactQ .nonZero
        (boolOpExactQ .intersection fr subj clip ++ boolOpExactQ .difference fr subj clip)) q =
      totalWindingEdgesQ (unionExactQ fr subj) q ∧
    totalWindingEdgesQ (boolOpExactQ .union fr subj clip) q =
      totalWindingEdgesQ (boolOpExactQ .union fr clip subj) q ∧
    totalWindingEdgesQ (boolOpExactQ .xor fr subj clip) q =
      totalWindingEdgesQ (boolOpExactQ .xor fr clip subj) q := by
  unfold boolOpExactQ unionExactQ
  simp only [boolEdgesExactQ_winding_eq, unionEdgesExactQ_winding_eq_uncond,
    totalWindingEdgesQ_append]
  cases fillPred fr (totalWindingEdgesQ (pathsQToEdges subj) q) <;>
  cases fillPred fr (totalWindingEdgesQ (pathsQToEdges clip) q) <;>
  decide

/-! ## 2. Snap-Rounding Hot-Pixel Splitting & Non-Inversion (`hotPixel_no_inversion`) -/

private theorem lerp_coord_eq (a b t : Rat) : (1 - t) * a + t * b = a + t * (b - a) := by
  rw [rat_sub_mul, Rat.one_mul, rat_mul_sub, Rat.sub_eq_add_neg a, Rat.sub_eq_add_neg (t * b),
      Rat.add_assoc a, Rat.add_comm (-(t * a)), Rat.mul_comm t a]

private theorem rat_sub_bounds_of_shift {p a v δ : Rat}
    (hLo : p - δ - a ≤ v) (hHi : v ≤ p + δ - a) : ratAbs (p - (a + v)) ≤ δ := by
  apply ratAbs_le_iff.mpr; constructor
  · have h1 := (Rat.le_iff_sub_nonneg _ _).mp hHi
    have h2 : p + δ - a - v = p - (a + v) - -δ := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_assoc]
      rw [Rat.add_comm δ, Rat.add_assoc (-a), Rat.add_comm (-v) δ]
    exact (Rat.le_iff_sub_nonneg _ _).mpr (h2 ▸ h1)
  · have h1 := (Rat.le_iff_sub_nonneg _ _).mp hLo
    have h2 : v - (p - δ - a) = δ - (p - (a + v)) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_assoc]
      rw [Rat.add_comm δ a, ← Rat.add_assoc (-p) a δ, Rat.add_comm (-p + a) δ,
          ← Rat.add_assoc v δ, Rat.add_comm v δ, Rat.add_assoc δ, Rat.add_comm v (-p + a),
          Rat.add_assoc (-p) a v]
    exact (Rat.le_iff_sub_nonneg _ _).mpr (h2 ▸ h1)

private theorem axisTubeIntervalQ_sound (a b p δ tLo tHi : Rat)
    (h : axisTubeIntervalQ a b p δ = some (tLo, tHi)) (t : Rat) (h0 : tLo ≤ t) (h1 : t ≤ tHi) :
    ratAbs (p - ((1 - t) * a + t * b)) ≤ δ := by
  rw [lerp_coord_eq]; unfold axisTubeIntervalQ at h; dsimp only at h
  by_cases hd0 : (b - a == 0) = true
  · rw [ite_eq_left hd0] at h
    have hba : b - a = 0 := beq_iff_eq.mp hd0
    by_cases habs : ratAbs (p - a) ≤ δ
    · rw [hba, Rat.mul_zero, Rat.add_zero]; exact habs
    · rw [ite_eq_right habs] at h; cases h
  · rw [ite_eq_right hd0] at h
    have hne : b - a ≠ 0 := fun hz => hd0 (beq_iff_eq.mpr hz)
    by_cases hpos : b - a > 0
    · rw [ite_eq_left hpos] at h
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      exact rat_sub_bounds_of_shift ((rat_div_le_iff hpos).mp h0) ((rat_le_div_iff hpos).mp h1)
    · rw [ite_eq_right hpos] at h
      have hneg : b - a < 0 := if hlt : b - a < 0 then hlt
        else absurd (Rat.le_antisymm (Rat.not_lt.mp hpos) (Rat.not_lt.mp hlt)) hne
      have hd' : 0 < a - b := by rw [← r_neg_sub a b]; exact rat_neg_pos_of_neg hneg
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      have hLo' : -(p + δ - a) ≤ t * (a - b) := by
        rw [← r_neg_sub b a, ← rat_div_neg_neg (p + δ - a) (-(a - b)), Rat.neg_neg] at h0
        exact (rat_div_le_iff hd').mp h0
      have hHi' : t * (a - b) ≤ -(p - δ - a) := by
        rw [← r_neg_sub b a, ← rat_div_neg_neg (p - δ - a) (-(a - b)), Rat.neg_neg] at h1
        exact (rat_le_div_iff hd').mp h1
      have hneg_t : -(t * (a - b)) = t * (b - a) := by rw [← Rat.mul_neg, r_neg_sub]
      have hLo : p - δ - a ≤ t * (b - a) := by
        have h' := rat_neg_le_neg hHi'; rwa [Rat.neg_neg, hneg_t] at h'
      have hHi : t * (b - a) ≤ p + δ - a := by
        have h' := rat_neg_le_neg hLo'; rwa [Rat.neg_neg, hneg_t] at h'
      exact rat_sub_bounds_of_shift hLo hHi

private theorem inLInfTubeQ_sound (a b p : PtQ) (δ : Rat)
    (h : inLInfTubeQ a b p δ = true) : InLInfTubePropQ a b p δ := by
  unfold inLInfTubeQ tubeParamQ at h
  cases hx : axisTubeIntervalQ a.x b.x p.x δ with
  | none => rw [hx] at h; cases h
  | some px =>
    cases hy : axisTubeIntervalQ a.y b.y p.y δ with
    | none => rw [hx, hy] at h; cases h
    | some py =>
      rw [hx, hy] at h; dsimp only at h
      by_cases hle : max 0 (max px.1 py.1) ≤ min 1 (min px.2 py.2)
      · refine ⟨max 0 (max px.1 py.1), rat_le_max_l _ _,
          Rat.le_trans hle (rat_min_le_l _ _), ?_⟩
        unfold lInfDistQ bndLerpPtQ; dsimp only
        exact rat_max_le
          (axisTubeIntervalQ_sound a.x b.x p.x δ px.1 px.2 hx _
            (Rat.le_trans (rat_le_max_l _ _) (rat_le_max_r _ _))
            (Rat.le_trans hle (Rat.le_trans (rat_min_le_r _ _) (rat_min_le_l _ _))))
          (axisTubeIntervalQ_sound a.y b.y p.y δ py.1 py.2 hy _
            (Rat.le_trans (rat_le_max_r _ _) (rat_le_max_r _ _))
            (Rat.le_trans hle (Rat.le_trans (rat_min_le_r _ _) (rat_min_le_r _ _))))
      · rw [ite_eq_right hle] at h; cases h

private theorem distSq_le_two_sq_of_lInf (p q : PtQ) (δ : Rat)
    (h : lInfDistQ p q ≤ δ) : distSqPtQ p q ≤ 2 * δ * δ := by
  unfold lInfDistQ at h
  have hx2 : (q.x - p.x) * (q.x - p.x) ≤ δ * δ := by
    rw [← ratAbs_sq, ← r_neg_sub q.x p.x, ratAbs_neg]
    exact rat_sq_le_sq (ratAbs_nonneg _) (Rat.le_trans (rat_le_max_l _ _) h)
  have hy2 : (q.y - p.y) * (q.y - p.y) ≤ δ * δ := by
    rw [← ratAbs_sq, ← r_neg_sub q.y p.y, ratAbs_neg]
    exact rat_sq_le_sq (ratAbs_nonneg _) (Rat.le_trans (rat_le_max_r _ _) h)
  unfold distSqPtQ
  have h2 : δ * δ + δ * δ = 2 * δ * δ := by rw [← rat_two_mul, Rat.mul_assoc]
  exact h2 ▸ rat_add_le_add hx2 hy2

private theorem inLInfTube_convex (a b u v : PtQ) (δ : Rat)
    (hu : InLInfTubePropQ a b u δ) (hv : InLInfTubePropQ a b v δ)
    (s : Rat) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    InLInfTubePropQ a b (bndLerpPtQ u v s) δ := by
  rcases hu with ⟨tu, htu0, htu1, hdu⟩; rcases hv with ⟨tv, htv0, htv1, hdv⟩
  have h1s : 0 ≤ 1 - s := (Rat.le_iff_sub_nonneg s 1).mp hs1
  let t := (1 - s) * tu + s * tv
  have ht0 : 0 ≤ t := rat_add_nonneg (Rat.mul_nonneg h1s htu0) (Rat.mul_nonneg hs0 htv0)
  have ht1 : t ≤ 1 := by
    have hsum : (1 - s) * 1 + s * 1 = 1 := by rw [Rat.mul_one, Rat.mul_one, rat_sub_add_cancel]
    exact hsum ▸ rat_add_le_add (rat_mul_le_mul_of_nonneg_left htu1 h1s)
                                (rat_mul_le_mul_of_nonneg_left htv1 hs0)
  have hcoord : ∀ (ax bx ux vx : Rat),
      ratAbs (ux - ((1 - tu) * ax + tu * bx)) ≤ δ →
      ratAbs (vx - ((1 - tv) * ax + tv * bx)) ≤ δ →
      ratAbs (((1 - s) * ux + s * vx) - ((1 - t) * ax + t * bx)) ≤ δ := by
    intro ax bx ux vx hux hvx
    have hid : ((1 - s) * ux + s * vx) - ((1 - t) * ax + t * bx) =
        (1 - s) * (ux - ((1 - tu) * ax + tu * bx)) +
        s * (vx - ((1 - tv) * ax + tv * bx)) := by
      have h1t : 1 - t = (1 - s) * (1 - tu) + s * (1 - tv) := by
        symm; dsimp only [t]
        rw [rat_mul_sub, rat_mul_sub, Rat.mul_one, Rat.mul_one,
            Rat.sub_eq_add_neg (1 - s), Rat.sub_eq_add_neg s,
            rat_add4 (1 - s) _ s _, rat_sub_add_cancel, ← Rat.neg_add, ← Rat.sub_eq_add_neg]
      rw [h1t, Rat.add_mul, Rat.add_mul,
          rat_mul_sub (1 - s) ux, rat_mul_sub s vx,
          Rat.mul_add (1 - s), Rat.mul_add s,
          ← Rat.mul_assoc (1 - s), ← Rat.mul_assoc (1 - s),
          ← Rat.mul_assoc s, ← Rat.mul_assoc s]
      rw [Rat.sub_eq_add_neg ((1 - s) * ux), Rat.sub_eq_add_neg (s * vx),
          rat_add4 ((1 - s) * ux) _ (s * vx) _, ← Rat.neg_add, ← Rat.sub_eq_add_neg]
      congr 1; exact rat_add4 _ _ _ _
    rw [hid]
    have htri := ratAbs_add_le
      ((1 - s) * (ux - ((1 - tu) * ax + tu * bx)))
      (s * (vx - ((1 - tv) * ax + tv * bx)))
    rw [ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg h1s, ratAbs_of_nonneg hs0] at htri
    have hsum : (1 - s) * δ + s * δ = δ := by rw [← Rat.add_mul, rat_sub_add_cancel, Rat.one_mul]
    exact Rat.le_trans htri (hsum ▸ rat_add_le_add
      (rat_mul_le_mul_of_nonneg_left hux h1s) (rat_mul_le_mul_of_nonneg_left hvx hs0))
  unfold lInfDistQ bndLerpPtQ at hdu hdv
  refine ⟨t, ht0, ht1, ?_⟩
  unfold lInfDistQ bndLerpPtQ; dsimp only
  exact rat_max_le
    (hcoord a.x b.x u.x v.x (Rat.le_trans (rat_le_max_l _ _) hdu)
      (Rat.le_trans (rat_le_max_l _ _) hdv))
    (hcoord a.y b.y u.y v.y (Rat.le_trans (rat_le_max_r _ _) hdu)
      (Rat.le_trans (rat_le_max_r _ _) hdv))

private theorem inLInfTube_of_lInf_at0 (a b p : PtQ) (δ : Rat)
    (h : lInfDistQ p a ≤ δ) : InLInfTubePropQ a b p δ := by
  refine ⟨0, Rat.le_refl, rat_zero_le_one, ?_⟩
  have heq : bndLerpPtQ a b 0 = a := by
    unfold bndLerpPtQ; cases a; simp [rat_sub_zero, Rat.add_zero]
  rwa [heq]

private theorem inLInfTube_of_lInf_at1 (a b p : PtQ) (δ : Rat)
    (h : lInfDistQ p b ≤ δ) : InLInfTubePropQ a b p δ := by
  refine ⟨1, rat_zero_le_one, Rat.le_refl, ?_⟩
  have heq : bndLerpPtQ a b 1 = b := by
    unfold bndLerpPtQ; cases b; simp [Rat.sub_self, Rat.zero_add]
  rwa [heq]

private theorem inLInfTube_ends (a b : PtQ) (δ : Rat) (hδ : 0 ≤ δ) :
    InLInfTubePropQ a b a δ ∧ InLInfTubePropQ a b b δ := by
  have hz : ∀ p : PtQ, lInfDistQ p p ≤ δ := fun p => by
    unfold lInfDistQ; rw [Rat.sub_self, Rat.sub_self, ratAbs_of_nonneg Rat.le_refl]
    exact rat_max_le hδ hδ
  exact ⟨inLInfTube_of_lInf_at0 a b a δ (hz a), inLInfTube_of_lInf_at1 a b b δ (hz b)⟩

private theorem lInfDist_lerp_le (a a' : PtQ) (δ : Rat)
    (h : lInfDistQ a' a ≤ δ) (u : Rat) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    lInfDistQ (bndLerpPtQ a a' u) a ≤ δ := by
  have hc : ∀ x x' : Rat, ratAbs (x' - x) ≤ δ → ratAbs (((1 - u) * x + u * x') - x) ≤ δ := by
    intro x x' hxx
    rw [lerp_coord_eq, Rat.add_comm x, r_add_sub_cancel, ratAbs_mul, ratAbs_of_nonneg hu0]
    have hδ0 : 0 ≤ δ := Rat.le_trans (ratAbs_nonneg _) hxx
    exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left hxx hu0)
      (by simpa [Rat.one_mul] using rat_mul_le_mul_of_nonneg_right hu1 hδ0)
  unfold lInfDistQ at h; unfold lInfDistQ bndLerpPtQ; dsimp only
  exact rat_max_le (hc a.x a'.x (Rat.le_trans (rat_le_max_l _ _) h))
                   (hc a.y a'.y (Rat.le_trans (rat_le_max_r _ _) h))

private theorem ne_of_tube_and_far (a b p w : PtQ) (δ : Rat)
    (hp : InLInfTubePropQ a b p δ)
    (hfar : ∀ t : Rat, 0 ≤ t → t ≤ 1 → 2 * δ * δ < distSqPtQ w (bndLerpPtQ a b t)) : p ≠ w := by
  intro heq; subst heq; rcases hp with ⟨t, ht0, ht1, hd⟩
  exact Rat.not_lt.mpr (distSq_le_two_sq_of_lInf p (bndLerpPtQ a b t) δ hd) (hfar t ht0 ht1)

private theorem rat_cauchy_schwarz_cross (ux uy vx vy : Rat) :
    (ux * vy - uy * vx) * (ux * vy - uy * vx) ≤ (ux * ux + uy * uy) * (vx * vx + vy * vy) := by
  rw [Rat.le_iff_sub_nonneg]
  have h1 : (ux * ux + uy * uy) * (vx * vx + vy * vy) =
      (ux * vx) * (ux * vx) + (ux * vy) * (ux * vy) +
      ((uy * vx) * (uy * vx) + (uy * vy) * (uy * vy)) := by
    rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, rat_mul4 ux ux vx vx, rat_mul4 ux ux vy vy,
        rat_mul4 uy uy vx vx, rat_mul4 uy uy vy vy]
  have hcross : (ux * vy) * (uy * vx) = (ux * vx) * (uy * vy) := by
    rw [rat_mul4 ux vy uy vx, Rat.mul_comm vy vx, ← rat_mul4 ux vx uy vy]
  have h2 : (ux * vy - uy * vx) * (ux * vy - uy * vx) =
      (ux * vy) * (ux * vy) - 2 * ((ux * vx) * (uy * vy)) + (uy * vx) * (uy * vx) := by
    rw [rat_sq_sub_expand, hcross]
  have h3 : (ux * vx + uy * vy) * (ux * vx + uy * vy) =
      (ux * vx) * (ux * vx) + 2 * ((ux * vx) * (uy * vy)) + (uy * vy) * (uy * vy) := by
    rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm (uy * vy) (ux * vx), rat_two_mul]
    simp only [Rat.add_assoc]
  have hid : (ux * ux + uy * uy) * (vx * vx + vy * vy) -
      (ux * vy - uy * vx) * (ux * vy - uy * vx) =
      (ux * vx + uy * vy) * (ux * vx + uy * vy) := by
    rw [h1, h2, h3]
    have hcan : ∀ a b c d e : Rat, ((a + b) + (c + d)) - (b - e + c) = a + e + d := by
      intro a b c d e
      have hsum : (a + e + d) + (b - e + c) = (a + b) + (c + d) := by
        rw [Rat.sub_eq_add_neg b e, rat_add4 (a + e) d (b + -e) c,
            rat_add4 a e b (-e), rat_add_neg_self, Rat.add_zero, Rat.add_comm d c]
      rw [← hsum, r_add_sub_cancel]
    exact hcan ..
  rw [hid]; exact rat_sq_nonneg _

private theorem triSignRat_eq_of_abs_diff_lt {c c' : Rat}
    (h : ratAbs (c' - c) < ratAbs c) : triSignRat c' = triSignRat c := by
  unfold triSignRat
  by_cases hp : c > 0
  · rw [ratAbs_of_nonneg (Rat.le_of_lt hp)] at h
    have hlo : -c < c' - c :=
      rat_lt_of_lt_of_le (rat_neg_lt_neg h)
        (ratAbs_le_iff.mp (Rat.le_refl (a := ratAbs (c' - c)))).1
    have hp' : c' > 0 := by
      have h1 := Rat.add_lt_add_right (c := c).mpr hlo
      rwa [rat_neg_add_self, rat_sub_add_cancel] at h1
    rw [ite_eq_left hp', ite_eq_left hp]
  · rw [ite_eq_right hp]
    by_cases hn : c < 0
    · rw [ratAbs_of_neg hn] at h
      have hhi : c' - c < -c :=
        rat_lt_of_le_of_lt (ratAbs_le_iff.mp (Rat.le_refl (a := ratAbs (c' - c)))).2 h
      have hn' : c' < 0 := by
        have h1 := Rat.add_lt_add_right (c := c).mpr hhi
        rwa [rat_sub_add_cancel, rat_neg_add_self] at h1
      rw [ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt hn')), ite_eq_left hn', ite_eq_left hn]
    · exfalso; have hz : c = 0 := Rat.le_antisymm (Rat.not_lt.mp hp) (Rat.not_lt.mp hn)
      rw [hz, ratAbs_of_nonneg Rat.le_refl] at h; exact Rat.not_lt.mpr (ratAbs_nonneg _) h

private theorem crossPtQ_as_w_origin (a b w : PtQ) :
    crossPtQ a b w = (a.x - w.x) * (b.y - w.y) - (a.y - w.y) * (b.x - w.x) := by
  have h1 : b.x - a.x = (b.x - w.x) - (a.x - w.x) := (rat_sub_sub_cancel b.x a.x w.x).symm
  have h2 : b.y - a.y = (b.y - w.y) - (a.y - w.y) := (rat_sub_sub_cancel b.y a.y w.y).symm
  have h3 : w.y - a.y = -(a.y - w.y) := (r_neg_sub w.y a.y).symm
  have h4 : w.x - a.x = -(a.x - w.x) := (r_neg_sub w.x a.x).symm
  unfold crossPtQ; rw [h1, h2, h3, h4]
  generalize b.x - w.x = u1; generalize a.x - w.x = u2
  generalize b.y - w.y = v1; generalize a.y - w.y = v2
  rw [rat_sub_mul, rat_sub_mul, Rat.mul_neg, Rat.mul_neg, Rat.mul_neg, Rat.mul_neg,
    Rat.mul_comm v2 u2, rat_sub_sub_cancel,
    Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg,
    Rat.mul_comm v1 u2, Rat.mul_comm u1 v2]

private theorem crossPtQ_parallel_diff (a b a' b' w : PtQ)
    (hx : b'.x - b.x = a'.x - a.x) (hy : b'.y - b.y = a'.y - a.y) :
    crossPtQ a' b' w - crossPtQ a b w =
      (b.y - a.y) * (a'.x - a.x) - (b.x - a.x) * (a'.y - a.y) := by
  have hdx : b'.x - a'.x = b.x - a.x := by
    have h1 : b'.x = b.x + (a'.x - a.x) := by rw [← hx, rat_add_sub_cancel_left]
    rw [h1, Rat.sub_eq_add_neg a'.x a.x, Rat.add_comm a'.x (-a.x),
        ← Rat.add_assoc, r_add_sub_cancel, ← Rat.sub_eq_add_neg]
  have hdy : b'.y - a'.y = b.y - a.y := by
    have h1 : b'.y = b.y + (a'.y - a.y) := by rw [← hy, rat_add_sub_cancel_left]
    rw [h1, Rat.sub_eq_add_neg a'.y a.y, Rat.add_comm a'.y (-a.y),
        ← Rat.add_assoc, r_add_sub_cancel, ← Rat.sub_eq_add_neg]
  unfold crossPtQ; rw [hdx, hdy]
  have hwy : (w.y - a'.y) - (w.y - a.y) = -(a'.y - a.y) := by
    rw [Rat.sub_eq_add_neg w.y a'.y, Rat.sub_eq_add_neg w.y a.y, rat_add_sub_add_left,
        Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg, r_neg_sub]
  have hwx : (w.x - a'.x) - (w.x - a.x) = -(a'.x - a.x) := by
    rw [Rat.sub_eq_add_neg w.x a'.x, Rat.sub_eq_add_neg w.x a.x, rat_add_sub_add_left,
        Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg, r_neg_sub]
  have hsub : ∀ p q r s : Rat, (p - q) - (r - s) = (p - r) - (q - s) := fun p q r s => by
    have hsum : ((p - r) - (q - s)) + (r - s) = p - q := by
      rw [Rat.sub_eq_add_neg (p - r), Rat.sub_eq_add_neg r s,
          rat_add4 (p - r) (-(q - s)) r (-s), rat_sub_add_cancel,
          Rat.sub_eq_add_neg q s, Rat.neg_add, Rat.neg_neg, Rat.add_assoc (-q),
          rat_add_neg_self, Rat.add_zero, ← Rat.sub_eq_add_neg]
    rw [← hsum, r_add_sub_cancel]
  rw [hsub, ← rat_mul_sub, ← rat_mul_sub, hwy, hwx, Rat.mul_neg, Rat.mul_neg]
  simp only [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm]

private theorem crossPtQ_general_diff (a b a' b' w : PtQ) :
    crossPtQ a' b' w - crossPtQ a b w =
      ((a.x - w.x) * (b'.y - b.y) - (a.y - w.y) * (b'.x - b.x)) +
      ((a'.x - a.x) * (b.y - w.y) - (a'.y - a.y) * (b.x - w.x)) +
      ((a'.x - a.x) * (b'.y - b.y) - (a'.y - a.y) * (b'.x - b.x)) := by
  rw [crossPtQ_as_w_origin a' b' w, crossPtQ_as_w_origin a b w]
  have hax : a'.x - w.x = (a.x - w.x) + (a'.x - a.x) := by
    rw [Rat.add_comm (a.x - w.x), rat_sub_add_sub]
  have hay : a'.y - w.y = (a.y - w.y) + (a'.y - a.y) := by
    rw [Rat.add_comm (a.y - w.y), rat_sub_add_sub]
  have hbx : b'.x - w.x = (b.x - w.x) + (b'.x - b.x) := by
    rw [Rat.add_comm (b.x - w.x), rat_sub_add_sub]
  have hby : b'.y - w.y = (b.y - w.y) + (b'.y - b.y) := by
    rw [Rat.add_comm (b.y - w.y), rat_sub_add_sub]
  have halg : ∀ px py qx qy dax day dbx dby : Rat,
      ((px + dax) * (qy + dby) - (py + day) * (qx + dbx)) - (px * qy - py * qx) =
      (px * dby - py * dbx) + (dax * qy - day * qx) + (dax * dby - day * dbx) := by
    intro px py qx qy dax day dbx dby
    have hsub_add : ∀ a b c d : Rat, (a - b) + (c - d) = (a + c) - (b + d) := fun a b c d => by
      rw [Rat.sub_eq_add_neg a b, Rat.sub_eq_add_neg c d, rat_add4 a (-b) c (-d),
          ← Rat.neg_add, ← Rat.sub_eq_add_neg]
    have hsum : ((px * dby - py * dbx) + (dax * qy - day * qx) + (dax * dby - day * dbx)) +
        (px * qy - py * qx) = (px + dax) * (qy + dby) - (py + day) * (qx + dbx) := by
      rw [hsub_add, hsub_add, hsub_add,
          Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.add_mul, Rat.mul_add, Rat.mul_add]
      congr 1
      · rw [Rat.add_assoc (px * dby), Rat.add_comm (px * dby + _), ← Rat.add_assoc]
      · rw [Rat.add_assoc (py * dbx), Rat.add_comm (py * dbx + _), ← Rat.add_assoc]
    rw [← hsum, r_add_sub_cancel]
  rw [hax, hay, hbx, hby]; exact halg ..

private theorem ratAbs_cross2_l1_lInf (ux uy vx vy δ : Rat)
    (hvx : ratAbs vx ≤ δ) (hvy : ratAbs vy ≤ δ) :
    ratAbs (ux * vy - uy * vx) ≤ (ratAbs ux + ratAbs uy) * δ := by
  have h1 := ratAbs_sub_le (ux * vy) (uy * vx)
  rw [ratAbs_mul, ratAbs_mul] at h1
  have h2 := rat_add_le_add
    (rat_mul_le_mul_of_nonneg_left hvy (ratAbs_nonneg ux))
    (rat_mul_le_mul_of_nonneg_left hvx (ratAbs_nonneg uy))
  rw [← Rat.add_mul] at h2; exact Rat.le_trans h1 h2

private theorem crossPtQ_general_diff_bound (a b a' b' w : PtQ) (δ : Rat)
    (ha : lInfDistQ a' a ≤ δ) (hb : lInfDistQ b' b ≤ δ) :
    ratAbs (crossPtQ a' b' w - crossPtQ a b w) ≤ (l1DistQ w a + l1DistQ w b) * δ + 2 * δ * δ := by
  rw [crossPtQ_general_diff]; unfold lInfDistQ at ha hb
  have hax : ratAbs (a'.x - a.x) ≤ δ := Rat.le_trans (rat_le_max_l _ _) ha
  have hay : ratAbs (a'.y - a.y) ≤ δ := Rat.le_trans (rat_le_max_r _ _) ha
  have hbx : ratAbs (b'.x - b.x) ≤ δ := Rat.le_trans (rat_le_max_l _ _) hb
  have hby : ratAbs (b'.y - b.y) ≤ δ := Rat.le_trans (rat_le_max_r _ _) hb
  have hδ0 : 0 ≤ δ := Rat.le_trans (ratAbs_nonneg _) hax
  have hsym : ∀ u v : Rat, ratAbs (u - v) = ratAbs (v - u) := fun u v => by
    rw [← r_neg_sub u v, ratAbs_neg]
  have ht1 : ratAbs ((a.x - w.x) * (b'.y - b.y) - (a.y - w.y) * (b'.x - b.x)) ≤
      l1DistQ w a * δ := by
    have h := ratAbs_cross2_l1_lInf (a.x - w.x) (a.y - w.y) (b'.x - b.x) (b'.y - b.y) δ hbx hby
    unfold l1DistQ; rwa [hsym a.x w.x, hsym a.y w.y] at h
  have ht2 : ratAbs ((a'.x - a.x) * (b.y - w.y) - (a'.y - a.y) * (b.x - w.x)) ≤
      l1DistQ w b * δ := by
    have h := ratAbs_cross2_l1_lInf (b.y - w.y) (b.x - w.x) (a'.y - a.y) (a'.x - a.x) δ hay hax
    rw [Rat.mul_comm (b.y - w.y), Rat.mul_comm (b.x - w.x), Rat.add_comm (ratAbs (b.y - w.y))] at h
    unfold l1DistQ; rwa [hsym b.x w.x, hsym b.y w.y] at h
  have ht3 : ratAbs ((a'.x - a.x) * (b'.y - b.y) - (a'.y - a.y) * (b'.x - b.x)) ≤ 2 * δ * δ := by
    have h := ratAbs_cross2_l1_lInf (a'.x - a.x) (a'.y - a.y) (b'.x - b.x) (b'.y - b.y) δ hbx hby
    have h2d : δ + δ = 2 * δ := (rat_two_mul δ).symm
    exact Rat.le_trans h (h2d ▸ rat_mul_le_mul_of_nonneg_right (rat_add_le_add hax hay) hδ0)
  refine Rat.le_trans (ratAbs_add_le _ _)
    (Rat.le_trans (rat_add_le_add (ratAbs_add_le _ _) (Rat.le_refl (a := ratAbs _))) ?_)
  have hsum := rat_add_le_add (rat_add_le_add ht1 ht2) ht3
  rwa [← Rat.add_mul] at hsum

private theorem chainPtsQ_mem_ends (pts : List PtQ) :
    (∀ se ∈ chainPtsQ pts, se.a ∈ pts ∧ se.b ∈ pts) ∧
    (2 ≤ pts.length → ∀ p ∈ pts, ∃ se ∈ chainPtsQ pts, se.a = p ∨ se.b = p) := by
  induction pts with
  | nil => exact ⟨fun _ h => (nomatch h), fun h => by cases h⟩
  | cons x rest ih =>
    cases rest with
    | nil => exact ⟨fun _ h => (nomatch h), fun h => by cases h with | step h' => cases h'⟩
    | cons y ys =>
      refine ⟨fun se hse => ?_, fun _ p hp => ?_⟩
      · rcases List.mem_cons.mp hse with rfl | htail
        · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
        · have r := ih.1 se htail
          exact ⟨List.mem_cons_of_mem _ r.1, List.mem_cons_of_mem _ r.2⟩
      · rcases List.mem_cons.mp hp with rfl | htail
        · exact ⟨⟨p, y⟩, List.mem_cons_self .., Or.inl rfl⟩
        · rcases List.mem_cons.mp htail with rfl | hys
          · exact ⟨⟨x, p⟩, List.mem_cons_self .., Or.inr rfl⟩
          · have hlen : 2 ≤ (y :: ys).length := by
              cases ys with
              | nil => cases hys
              | cons _ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
            rcases ih.2 hlen p (List.mem_cons_of_mem _ hys) with ⟨se, hse, hor⟩
            exact ⟨se, List.mem_cons_of_mem _ hse, hor⟩

/--
  `hotPixel_no_inversion`:
  Hershberger–Hobby snap-rounding tube containment & non-inversion across the `δ`-band:
  1. Splitting `[a, b]` at any vertex `v` in its `L_∞` `δ`-tube keeps `[a, v]` and `[v, b]`
     inside the `L_∞` `δ`-tube (hence `L_2` `√2·δ`-tube: `distSq ≤ 2·δ²`), so no vertex `w` at
     distance `> √2·δ` from `[a, b]` can lie on `[a, v]` or `[v, b]`.
  2. Endpoint snapping by `≤ δ` in `L_∞` keeps `[a', b']`, `[a', v]`, `[v, b']`, and the full
     linear snap homotopy `[a(u), b(u)]` inside the `L_2` `√2·δ`-tube of `[a, b]`.
  3. Under parallel `δ`-snapping, `(crossPtQ a b w)² > 2·δ²·‖b - a‖²` preserves strict side:
     `triSignRat (crossPtQ a' b' w) = triSignRat (crossPtQ a b w)`.
  4. Under arbitrary independent `δ`-endpoint snapping,
     `|crossPtQ a b w| > (‖w-a‖₁ + ‖w-b‖₁)·δ + 2·δ²` preserves strict side.
  5. For `hotPixelSplitEdge ⟨a, b⟩ H` (`a ≠ b`), every sub-edge stays inside the `1/2`-tube
     of `[a, b]` and every hot pixel `h ∈ H` in the `1/2`-tube appears as a split vertex.
-/
public theorem hotPixel_no_inversion (a b v w a' b' : PtQ) (δ : Rat) (hδ : 0 ≤ δ) :
    (InLInfTubePropQ a b v δ →
      (∀ s : Rat, 0 ≤ s → s ≤ 1 →
        InLInfTubePropQ a b (bndLerpPtQ a v s) δ ∧ InLInfTubePropQ a b (bndLerpPtQ v b s) δ) ∧
      ((∀ t : Rat, 0 ≤ t → t ≤ 1 → 2 * δ * δ < distSqPtQ w (bndLerpPtQ a b t)) →
        ∀ s : Rat, 0 ≤ s → s ≤ 1 → bndLerpPtQ a v s ≠ w ∧ bndLerpPtQ v b s ≠ w)) ∧
    (lInfDistQ a' a ≤ δ → lInfDistQ b' b ≤ δ →
      (∀ s : Rat, 0 ≤ s → s ≤ 1 →
        InLInfTubePropQ a b (bndLerpPtQ a' b' s) δ ∧
        (InLInfTubePropQ a b v δ →
          InLInfTubePropQ a b (bndLerpPtQ a' v s) δ ∧ InLInfTubePropQ a b (bndLerpPtQ v b' s) δ)) ∧
      ((∀ t : Rat, 0 ≤ t → t ≤ 1 → 2 * δ * δ < distSqPtQ w (bndLerpPtQ a b t)) →
        ∀ u s : Rat, 0 ≤ u → u ≤ 1 → 0 ≤ s → s ≤ 1 →
          bndLerpPtQ (bndLerpPtQ a a' u) (bndLerpPtQ b b' u) s ≠ w)) ∧
    (lInfDistQ a' a ≤ δ →
      b'.x - b.x = a'.x - a.x → b'.y - b.y = a'.y - a.y →
      2 * δ * δ * distSqPtQ a b < crossPtQ a b w * crossPtQ a b w →
      triSignRat (crossPtQ a' b' w) = triSignRat (crossPtQ a b w)) ∧
    (lInfDistQ a' a ≤ δ → lInfDistQ b' b ≤ δ →
      (l1DistQ w a + l1DistQ w b) * δ + 2 * δ * δ < ratAbs (crossPtQ a b w) →
      triSignRat (crossPtQ a' b' w) = triSignRat (crossPtQ a b w)) ∧
    (∀ (H : List Point64), a ≠ b →
      (∀ se ∈ hotPixelSplitEdge ⟨a, b⟩ H, ∀ s : Rat, 0 ≤ s → s ≤ 1 →
        InLInfTubePropQ a b (bndLerpPtQ se.a se.b s) ((1 : Rat) / 2)) ∧
      (∀ h ∈ H, inLInfTubeQ a b (point64ToPtQ h) ((1 : Rat) / 2) = true →
        ∃ se ∈ hotPixelSplitEdge ⟨a, b⟩ H, se.a = point64ToPtQ h ∨ se.b = point64ToPtQ h)) := by
  have hends := inLInfTube_ends a b δ hδ
  refine ⟨fun hv => ?_, fun ha hb => ?_, fun ha hx hy hsep => ?_, fun ha hb hsep => ?_,
    fun H hab => ?_⟩
  · have hsub : ∀ s : Rat, 0 ≤ s → s ≤ 1 →
        InLInfTubePropQ a b (bndLerpPtQ a v s) δ ∧ InLInfTubePropQ a b (bndLerpPtQ v b s) δ :=
      fun s hs0 hs1 =>
        ⟨inLInfTube_convex a b a v δ hends.1 hv s hs0 hs1,
         inLInfTube_convex a b v b δ hv hends.2 s hs0 hs1⟩
    exact ⟨hsub, fun hfar s hs0 hs1 =>
      ⟨ne_of_tube_and_far a b _ w δ (hsub s hs0 hs1).1 hfar,
       ne_of_tube_and_far a b _ w δ (hsub s hs0 hs1).2 hfar⟩⟩
  · have haT := inLInfTube_of_lInf_at0 a b a' δ ha
    have hbT := inLInfTube_of_lInf_at1 a b b' δ hb
    refine ⟨fun s hs0 hs1 =>
      ⟨inLInfTube_convex a b a' b' δ haT hbT s hs0 hs1, fun hv =>
        ⟨inLInfTube_convex a b a' v δ haT hv s hs0 hs1,
         inLInfTube_convex a b v b' δ hv hbT s hs0 hs1⟩⟩,
      fun hfar u s hu0 hu1 hs0 hs1 => ?_⟩
    have hau := inLInfTube_of_lInf_at0 a b (bndLerpPtQ a a' u) δ
      (lInfDist_lerp_le a a' δ ha u hu0 hu1)
    have hbu := inLInfTube_of_lInf_at1 a b (bndLerpPtQ b b' u) δ
      (lInfDist_lerp_le b b' δ hb u hu0 hu1)
    exact ne_of_tube_and_far a b _ w δ (inLInfTube_convex a b _ _ δ hau hbu s hs0 hs1) hfar
  · apply triSignRat_eq_of_abs_diff_lt
    apply rat_lt_of_sq_lt (ratAbs_nonneg _)
    rw [ratAbs_sq, ratAbs_sq, crossPtQ_parallel_diff a b a' b' w hx hy]
    have hcs := rat_cauchy_schwarz_cross (b.y - a.y) (b.x - a.x) (a'.y - a.y) (a'.x - a.x)
    have hswap1 : (b.y - a.y) * (b.y - a.y) + (b.x - a.x) * (b.x - a.x) = distSqPtQ a b := by
      unfold distSqPtQ; exact Rat.add_comm _ _
    have hswap2 : (a'.y - a.y) * (a'.y - a.y) + (a'.x - a.x) * (a'.x - a.x) = distSqPtQ a a' := by
      unfold distSqPtQ; exact Rat.add_comm _ _
    rw [hswap1, hswap2] at hcs
    have hda : distSqPtQ a a' ≤ 2 * δ * δ := by
      have hd' := distSq_le_two_sq_of_lInf a' a δ ha
      have hsym : distSqPtQ a a' = distSqPtQ a' a := by
        unfold distSqPtQ
        rw [← r_neg_sub a.x a'.x, ← r_neg_sub a.y a'.y,
            Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      rwa [hsym]
    have hdsnn : 0 ≤ distSqPtQ a b := rat_add_nonneg (rat_sq_nonneg _) (rat_sq_nonneg _)
    have hle : (crossPtQ a' b' w - crossPtQ a b w) * (crossPtQ a' b' w - crossPtQ a b w) ≤
        2 * δ * δ * distSqPtQ a b := by
      rw [crossPtQ_parallel_diff a b a' b' w hx hy]
      exact Rat.le_trans hcs (by
        rw [Rat.mul_comm (2 * δ * δ)]; exact rat_mul_le_mul_of_nonneg_left hda hdsnn)
    rw [← crossPtQ_parallel_diff a b a' b' w hx hy]
    exact rat_lt_of_le_of_lt hle hsep
  · exact triSignRat_eq_of_abs_diff_lt
      (rat_lt_of_le_of_lt (crossPtQ_general_diff_bound a b a' b' w δ ha hb) hsep)
  · unfold hotPixelSplitEdge
    simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte]
    let hPts := H.map point64ToPtQ
    let hits := hPts.filter fun h => h != a && h != b && inLInfTubeQ a b h ((1 : Rat) / 2)
    let ltH (p1 p2 : PtQ) : Bool :=
      let t1 := projParamQ a b p1; let t2 := projParamQ a b p2
      if t1 != t2 then decide (t1 < t2) else ptQLt p1 p2
    let sorted := sortDedup ltH hits; let pts := a :: sorted ++ [b]
    change (∀ se ∈ chainPtsQ pts, ∀ s : Rat, 0 ≤ s → s ≤ 1 →
        InLInfTubePropQ a b (bndLerpPtQ se.a se.b s) ((1 : Rat) / 2)) ∧
      (∀ h ∈ H, inLInfTubeQ a b (point64ToPtQ h) ((1 : Rat) / 2) = true →
        ∃ se ∈ chainPtsQ pts, se.a = point64ToPtQ h ∨ se.b = point64ToPtQ h)
    have hendsH := inLInfTube_ends a b ((1 : Rat) / 2) rat_zero_le_half
    have hpts_in : ∀ p ∈ pts, InLInfTubePropQ a b p ((1 : Rat) / 2) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | htail
      · exact hendsH.1
      · rcases List.mem_append.mp htail with hs | hb'
        · have hf := (List.mem_filter.mp ((sortDedup_mem ltH hits p).mp hs)).2
          simp only [Bool.and_eq_true] at hf; exact inLInfTubeQ_sound a b p ((1 : Rat) / 2) hf.2
        · exact (List.mem_singleton.mp hb') ▸ hendsH.2
    refine ⟨fun se hse s hs0 hs1 => ?_, fun h hh htube => ?_⟩
    · have hm := (chainPtsQ_mem_ends pts).1 se hse
      exact inLInfTube_convex a b se.a se.b ((1 : Rat) / 2)
        (hpts_in se.a hm.1) (hpts_in se.b hm.2) s hs0 hs1
    · have hlen : 2 ≤ pts.length := by
        show 2 ≤ (a :: (sorted ++ [b])).length
        simp only [List.length_cons, List.length_append]
        exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      have hmem : point64ToPtQ h ∈ pts := by
        by_cases hpa : point64ToPtQ h = a
        · exact hpa ▸ List.mem_cons_self ..
        · by_cases hpb : point64ToPtQ h = b
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hpb ▸ List.mem_singleton_self b))
          · refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
            rw [sortDedup_mem]
            exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨h, hh, rfl⟩, by
              simp [bne_iff_ne.mpr hpa, bne_iff_ne.mpr hpb, htube]⟩
      exact (chainPtsQ_mem_ends pts).2 hlen (point64ToPtQ h) hmem

/-! ## 3. `PolyTree` ↔ `Paths64` Winding Semantics (`polyTree_paths_winding_equiv`) -/

private theorem sum_int_perm {l1 l2 : List Int} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons, ← Int.add_assoc, Int.add_comm y x]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sum_wind_filter_nonzero (cs : List ContourNode) (q2 : Point64)
    (hdeg : ∀ c ∈ cs, c.area2 = 0 → ringWind2 c.path.toList q2 = 0) :
    ((cs.filter fun c => c.area2 != 0).map fun c => ringWind2 c.path.toList q2).sum =
      (cs.map fun c => ringWind2 c.path.toList q2).sum := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    have hrest := ih fun x hx => hdeg x (List.mem_cons_of_mem _ hx)
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hz : c.area2 = 0
    · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [hdeg c (List.mem_cons_self ..) hz, Int.zero_add, hrest]
    · rw [ite_eq_left (bne_iff_ne.mpr hz), List.map_cons, List.sum_cons, hrest]

/--
  `polyTree_paths_winding_equiv`:
  For ANY list of contours `cs : List ContourNode`, ANY `contains` predicate, and ANY half-unit
  query `q2 : Point64`, `tree := rebuildPostSpliceTree contains cs` satisfies:
  1. Unconditional exact winding equality with all nonzero-area contours;
  2. Exact `PolyTree` ↔ flat `Paths64` winding equivalence whenever every zero-area contour has
     zero winding (`treeTotalWind2 tree q2 = (cs.map fun c => ringWind2 c.path.toList q2).sum`);
  3. Every node in `tree` has `area2 ≠ 0`;
  4. Every parent edge alternates outer/hole orientation (`isHole child = !isHole parent`);
  5. Total signed area `sumContourArea2` is conserved identically.
-/
public theorem polyTree_paths_winding_equiv (contains : Path64 → Path64 → Bool)
    (cs : List ContourNode) (q2 : Point64) :
    let tree := rebuildPostSpliceTree contains cs
    let nodes := tree.toList.map Prod.fst
    treeTotalWind2 tree q2 =
      ((cs.filter fun c => c.area2 != 0).map fun c => ringWind2 c.path.toList q2).sum ∧
    ((∀ c ∈ cs, c.area2 = 0 → ringWind2 c.path.toList q2 = 0) →
      treeTotalWind2 tree q2 = (cs.map fun c => ringWind2 c.path.toList q2).sum) ∧
    (∀ c ∈ nodes, c.area2 ≠ 0) ∧
    (∀ (i : Nat) (hi : i < tree.size) (j : Nat),
      tree[i].2 = some j →
      ∃ (hj : j < tree.size), tree[i].1.isHole = !tree[j].1.isHole) ∧
    sumContourArea2 nodes = sumContourArea2 cs := by
  dsimp only
  have hpres := rebuildPostSpliceTree_preserves_contours_and_area contains cs
  have hpar := rebuildPostSpliceTree_alternating_parity contains cs
  dsimp only at hpres hpar
  have hwind_nz :
      treeTotalWind2 (rebuildPostSpliceTree contains cs) q2 =
        ((cs.filter fun c => c.area2 != 0).map fun c => ringWind2 c.path.toList q2).sum := by
    unfold treeTotalWind2
    have hmap : ((rebuildPostSpliceTree contains cs).toList.map
        fun entry => ringWind2 entry.1.path.toList q2) =
      (((rebuildPostSpliceTree contains cs).toList.map Prod.fst).map
        fun c => ringWind2 c.path.toList q2) := by rw [List.map_map]; rfl
    rw [hmap]; exact sum_int_perm (hpres.1.map fun c => ringWind2 c.path.toList q2)
  refine ⟨hwind_nz, fun hdeg => hwind_nz.trans (sum_wind_filter_nonzero cs q2 hdeg),
    hpres.2.2.1, hpar.1, hpres.2.1⟩

end LeanQbe.T.Examples.Clipper2.Proofs
