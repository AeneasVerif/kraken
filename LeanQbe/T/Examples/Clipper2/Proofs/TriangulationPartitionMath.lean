/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
public import LeanQbe.T.Examples.Clipper2.Ref.Triangulation
public import LeanQbe.T.Examples.Clipper2.Ref.TriangulationE2E
public import LeanQbe.T.Examples.Clipper2.Ref.TriangulationPartition
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.EngineSweepBaseMath
import LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMeshMath
import LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMeshMathFlip
import LeanQbe.T.Examples.Clipper2.Proofs.TriangulationE2EMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.TriangulationPartitionMath: Machine-checked exact point-set
  partition, zero-overlap disjointness, zero-Steiner-point, and fixed-boundary-edge conformity
  proofs for Constrained Delaunay triangulation (`buildEarTriMesh` -> `forceLegalLoop`).
  Pure Lean 4 (`Init` only), `0` `omega`, `0` `grind`, `0` `sorry`, `0` `native_decide`, `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Compact `Rat`, `crossPtQ`, `triEdgeWindQ`, and `triWindQ` Primitives -/
private theorem tp_mul_neg_of_pos_neg {a b : Rat} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have hp := Rat.mul_pos ha (rat_neg_pos_of_neg hb)
  rw [Rat.mul_neg] at hp; have h := rat_neg_of_pos hp; rwa [Rat.neg_neg] at h
private theorem tp_mul_nonpos_of_nonpos_nn {a b : Rat} (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  have h := Rat.mul_nonneg (by have h0 := rat_neg_le_neg ha; simpa using h0) hb
  rw [Rat.neg_mul] at h; have h1 := rat_neg_le_neg h; simpa using h1
private theorem tp_pos_of_mul_pos_l {a b : Rat} (ha : 0 < a) (hab : 0 < a * b) : 0 < b :=
  if h : 0 < b then h
  else absurd (rat_lt_of_lt_of_le hab (by
    rw [Rat.mul_comm]; exact tp_mul_nonpos_of_nonpos_nn (Rat.not_lt.mp h) (Rat.le_of_lt ha)))
    Rat.lt_irrefl
private theorem tp_nonpos_of_mul_nonpos_r {a b : Rat} (hb : 0 < b) (hab : a * b ≤ 0) : a ≤ 0 :=
  if h : a ≤ 0 then h
  else absurd (rat_lt_of_lt_of_le (Rat.mul_pos (Rat.not_le.mp h) hb) hab) Rat.lt_irrefl
private theorem tp_neg_of_mul_neg_r {a b : Rat} (hb : 0 < b) (hab : a * b < 0) : a < 0 :=
  if h : a < 0 then h
  else absurd (rat_lt_of_le_of_lt (Rat.mul_nonneg (Rat.not_lt.mp h) (Rat.le_of_lt hb)) hab)
    Rat.lt_irrefl
private theorem tp_pos_add_nn {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b :=
  rat_lt_of_lt_of_le ha (by
    have h := rat_add_le_add (Rat.le_refl (a := a)) hb; rwa [Rat.add_zero] at h)
private theorem tp_add_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  tp_pos_add_nn ha (Rat.le_of_lt hb)
private theorem tp_add_nonpos {a b : Rat} (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  have h := rat_add_le_add ha hb; rwa [Rat.add_zero] at h
private theorem tp_neg_add_nonpos {a b : Rat} (ha : a < 0) (hb : b ≤ 0) : a + b < 0 :=
  rat_lt_of_le_of_lt (by
    have h := rat_add_le_add (Rat.le_refl (a := a)) hb; rwa [Rat.add_zero] at h) ha
private theorem tp_crossPtQ_triPtQ (a b c : Point64) :
    crossPtQ (triPtQ a) (triPtQ b) (triPtQ c) = (cross2 a b c : Rat) := by
  unfold crossPtQ triPtQ cross2; dsimp only
  rw [← Rat.intCast_sub, ← Rat.intCast_sub, ← Rat.intCast_sub, ← Rat.intCast_sub,
    ← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_sub]
  congr 1; exact (i_vdet_cross_id a.x a.y b.x b.y c.x c.y).symm
private theorem tp_crossPtQ_cyc (a b c : PtQ) : crossPtQ a b c = crossPtQ b c a := by
  unfold crossPtQ
  rw [← rat_cross_origin_id a.x a.y b.x b.y c.x c.y,
    ← r_neg_sub a.x b.x, ← r_neg_sub a.y b.y, Rat.mul_neg, Rat.mul_neg]
  conv => rhs; rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg,
    Rat.mul_comm (c.y - b.y), Rat.mul_comm (c.x - b.x)]
private theorem tp_crossPtQ_swap (a b c : PtQ) : crossPtQ a b c = -crossPtQ b a c := by
  unfold crossPtQ
  rw [← rat_cross_origin_id a.x a.y b.x b.y c.x c.y,
    ← r_neg_sub a.x b.x, ← r_neg_sub a.y b.y, Rat.neg_mul, Rat.neg_mul]
  conv => rhs; rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.neg_neg,
    ← Rat.sub_eq_add_neg]
private theorem tp_sub3_zero (a b c : Rat) : (a - b) + (b - c) + (c - a) = 0 := by
  rw [rat_sub_add_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc a (-c),
    ← Rat.add_assoc (-c) c (-a), rat_neg_add_self, Rat.zero_add, Rat.add_comm, rat_neg_add_self]
private theorem tp_mul_sub_sub (a b c d : Rat) :
    (a - b) * (c - d) = a * c - a * d - b * c + b * d := by
  rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, Rat.sub_eq_add_neg (a * c - a * d),
    Rat.sub_eq_add_neg (b * c), Rat.neg_add, Rat.neg_neg, ← Rat.add_assoc, ← Rat.sub_eq_add_neg]
private theorem tp_sub_sub_sub (u v w z : Rat) : (u - v) - (w - z) = (u - w) + (z - v) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_assoc u (-v),
    Rat.add_left_comm (-v) (-w), Rat.add_comm (-v) z, ← Rat.add_assoc u (-w)]
private theorem tp_crossPtQ_bary_sum (a b c q : PtQ) :
    crossPtQ b c q + crossPtQ c a q + crossPtQ a b q = crossPtQ a b c := by
  have hd : ∀ u v : PtQ, crossPtQ u v q =
      (u.x - q.x) * (v.y - q.y) - (u.y - q.y) * (v.x - q.x) := fun u v => by
    rw [tp_crossPtQ_cyc, tp_crossPtQ_cyc]; rfl
  have hsub : ∀ ax ay bx by_ cx cy : Rat,
      (bx * cy - by_ * cx) + (cx * ay - cy * ax) + (ax * by_ - ay * bx) =
      (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax) := fun ax ay bx by_ cx cy => by
    rw [tp_mul_sub_sub bx ax cy ay, tp_mul_sub_sub by_ ay cx ax, Rat.mul_comm ay ax,
      rat_add_sub_add_right, tp_sub_sub_sub (bx * cy - bx * ay) (ax * cy) (by_ * cx - by_ * ax),
      tp_sub_sub_sub (bx * cy) (bx * ay) (by_ * cx), Rat.add_assoc (bx * cy - by_ * cx),
      Rat.mul_comm ay cx, Rat.mul_comm ax cy, Rat.mul_comm by_ ax, Rat.mul_comm bx ay]
    conv => rhs; rw [Rat.add_assoc, Rat.add_comm (ax * by_ - ay * bx)]
  rw [hd b c, hd c a, hd a b, hsub]
  unfold crossPtQ; rw [rat_sub_sub_cancel, rat_sub_sub_cancel, rat_sub_sub_cancel,
    rat_sub_sub_cancel]
private theorem tp_crossPtQ_bary_y_zero (a b c q : PtQ) :
    crossPtQ b c q * (a.y - q.y) + crossPtQ c a q * (b.y - q.y) +
    crossPtQ a b q * (c.y - q.y) = 0 := by
  have hsh : ∀ p r : PtQ, crossPtQ p r q =
      (p.x - q.x) * (r.y - q.y) - (p.y - q.y) * (r.x - q.x) := fun p r => by
    rw [tp_crossPtQ_cyc, tp_crossPtQ_cyc]; rfl
  rw [hsh b c, hsh c a, hsh a b]
  generalize a.x - q.x = ax; generalize a.y - q.y = ay
  generalize b.x - q.x = bx; generalize b.y - q.y = by_
  generalize c.x - q.x = cx; generalize c.y - q.y = cy
  have h1 : (bx * cy - by_ * cx) * ay = ay * bx * cy - cx * ay * by_ := by
    rw [rat_sub_mul, Rat.mul_comm (bx * cy), ← Rat.mul_assoc, Rat.mul_comm by_,
      rat_mul_right_comm cx by_ ay]
  have h2 : (cx * ay - cy * ax) * by_ = cx * ay * by_ - ax * by_ * cy := by
    rw [rat_sub_mul, Rat.mul_comm cy ax, rat_mul_right_comm ax cy by_]
  have h3 : (ax * by_ - ay * bx) * cy = ax * by_ * cy - ay * bx * cy := rat_sub_mul _ _ _
  rw [h1, h2, h3]; exact tp_sub3_zero _ _ _
private theorem tp_triEdgeWindQ_cases (a b q : PtQ) :
    (a.y ≤ q.y → q.y < b.y → triEdgeWindQ a b q = if crossPtQ a b q < 0 then -1 else 0) ∧
    (b.y ≤ q.y → q.y < a.y → triEdgeWindQ a b q = if crossPtQ a b q > 0 then 1 else 0) ∧
    ((a.y ≤ q.y ∧ b.y ≤ q.y) ∨ (q.y < a.y ∧ q.y < b.y) → triEdgeWindQ a b q = 0) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · unfold triEdgeWindQ edgeWindQ; dsimp only; rw [ite_eq_left h1]
    by_cases hc : crossPtQ a b q < 0
    · rw [ite_eq_left ⟨h2, hc⟩, ite_eq_left hc]
    · rw [ite_eq_right (fun p => hc p.2), ite_eq_right hc]; rfl
  · unfold triEdgeWindQ edgeWindQ; dsimp only; rw [ite_eq_right (Rat.not_le.mpr h2)]
    by_cases hc : crossPtQ a b q > 0
    · rw [ite_eq_left ⟨h1, hc⟩, ite_eq_left hc]; rfl
    · rw [ite_eq_right (fun p => hc p.2), ite_eq_right hc]; rfl
  · unfold triEdgeWindQ edgeWindQ; dsimp only
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1, ite_eq_right (fun p => Rat.not_lt.mpr h2 p.1)]; rfl
    · rw [ite_eq_right (Rat.not_le.mpr h1), ite_eq_right (fun p => Rat.not_le.mpr h2 p.1)]; rfl
private theorem tp_triEdgeWindQ_rev_cancel (a b q : PtQ) :
    triEdgeWindQ a b q + triEdgeWindQ b a q = 0 := by
  have hs := tp_crossPtQ_swap a b q
  by_cases ha : a.y ≤ q.y <;> by_cases hb : b.y ≤ q.y
  · rw [(tp_triEdgeWindQ_cases a b q).2.2 (Or.inl ⟨ha, hb⟩),
      (tp_triEdgeWindQ_cases b a q).2.2 (Or.inl ⟨hb, ha⟩)]; rfl
  · have hqb := Rat.not_le.mp hb
    rw [(tp_triEdgeWindQ_cases a b q).1 ha hqb, (tp_triEdgeWindQ_cases b a q).2.1 ha hqb, hs]
    by_cases hc : crossPtQ b a q > 0
    · rw [ite_eq_left (rat_neg_of_pos hc), ite_eq_left hc]; rfl
    · rw [ite_eq_right (fun h => hc (by have h' := rat_neg_pos_of_neg h; rwa [Rat.neg_neg] at h')),
        ite_eq_right hc]; rfl
  · have hqa := Rat.not_le.mp ha
    rw [(tp_triEdgeWindQ_cases a b q).2.1 hb hqa, (tp_triEdgeWindQ_cases b a q).1 hb hqa, hs]
    by_cases hc : crossPtQ b a q < 0
    · rw [ite_eq_left (rat_neg_pos_of_neg hc), ite_eq_left hc]; rfl
    · rw [ite_eq_right (fun h => hc (by have h' := rat_neg_of_pos h; rwa [Rat.neg_neg] at h')),
        ite_eq_right hc]; rfl
  · rw [(tp_triEdgeWindQ_cases a b q).2.2 (Or.inr ⟨Rat.not_le.mp ha, Rat.not_le.mp hb⟩),
      (tp_triEdgeWindQ_cases b a q).2.2 (Or.inr ⟨Rat.not_le.mp hb, Rat.not_le.mp ha⟩)]; rfl
private theorem tp_triWindQ_cyc (a b c : Point64) (q : PtQ) :
    triWindQ a b c q = triWindQ b c a q := by
  unfold triWindQ; rw [Int.add_assoc, Int.add_comm (triEdgeWindQ (triPtQ a) (triPtQ b) q)]
private theorem tp_strictInTriQ_cyc (a b c : Point64) (q : PtQ) :
    strictInTriQ a b c q ↔ strictInTriQ b c a q :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ => ⟨h1, h2, h3⟩⟩
private theorem tp_offTriEdges_cyc (a b c : Point64) (q : PtQ) :
    OffTriEdges a b c q ↔ OffTriEdges b c a q :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ => ⟨h1, h2, h3⟩⟩

/-! ## 1. Division-Free Exact Triangle Indicator Theorem (`triWindQ_pos_indicator`) -/
private theorem tp_onSeg_of_cross0_y {A B q : PtQ} (hA : A.y ≤ q.y) (hB : q.y < B.y)
    (hc : crossPtQ A B q = 0) : ptOnClosedSegQ q A B = true := by
  have hAB : A.y < B.y := rat_lt_of_le_of_lt hA hB
  have hnh : A.y ≠ B.y := fun h => Rat.lt_irrefl (h ▸ hAB)
  rw [ptOnClosedSegQ_iff hnh q]
  refine ⟨by rw [rat_min_eq_left (Rat.le_of_lt hAB)]; exact hA,
    by rw [rat_max_eq_right (Rat.le_of_lt hAB)]; exact Rat.le_of_lt hB, ?_⟩
  rw [crossPtQ_eq_xAtYQ hnh q] at hc
  exact (rat_eq_of_sub_zero ((rat_mul_eq_zero hc).resolve_left (r_sub_ne_zero hnh.symm))).symm
private theorem tp_bary_y_eq_sub (A B C q : PtQ) :
    crossPtQ A B q * (C.y - q.y) =
      crossPtQ B C q * (q.y - A.y) + crossPtQ C A q * (q.y - B.y) := by
  have hy := tp_crossPtQ_bary_y_zero A B C q
  rw [← r_neg_sub A.y q.y, ← r_neg_sub B.y q.y, Rat.mul_neg, Rat.mul_neg, ← Rat.neg_add,
    Rat.add_comm, ← Rat.sub_eq_add_neg] at hy
  exact rat_eq_of_sub_zero hy
private theorem tp_ite_wind_pair {P Q : Prop} [Decidable P] [Decidable Q] (hno : ¬(Q ∧ ¬P)) :
    let w : Int := (if P then 1 else 0) + (if Q then -1 else 0)
    (0 ≤ w ∧ w ≤ 1) ∧ (P → ¬Q → w = 1) ∧ (¬P → w = 0) := by
  dsimp only; refine ⟨?_, fun hp hnq => by rw [ite_eq_left hp, ite_eq_right hnq]; rfl,
    fun hnp => by rw [ite_eq_right hnp, ite_eq_right fun hq => hno ⟨hq, hnp⟩]; rfl⟩
  by_cases hp : P
  · rw [ite_eq_left hp]; by_cases hq : Q
    · rw [ite_eq_left hq]; exact ⟨by decide, by decide⟩
    · rw [ite_eq_right hq]; exact ⟨by decide, by decide⟩
  · rw [ite_eq_right hp, ite_eq_right fun hq => hno ⟨hq, hp⟩]; exact ⟨by decide, by decide⟩
private theorem tp_triWind_1U (a b c : Point64) (q : PtQ) (hpos : cross2 a b c > 0)
    (hA : (triPtQ a).y ≤ q.y) (hB : (triPtQ b).y ≤ q.y) (hC : q.y < (triPtQ c).y) :
    (0 ≤ triWindQ a b c q ∧ triWindQ a b c q ≤ 1) ∧
    (strictInTriQ a b c q → triWindQ a b c q = 1) ∧
    (OffTriEdges a b c q → triWindQ a b c q = if strictInTriQ a b c q then 1 else 0) := by
  let A := triPtQ a; let B := triPtQ b; let C := triPtQ c
  have hposQ : crossPtQ A B C > 0 := by rw [tp_crossPtQ_triPtQ]; exact Rat.intCast_pos.mpr hpos
  have hCy : 0 < C.y - q.y := (Rat.lt_iff_sub_pos _ _).mp hC
  have hw : triWindQ a b c q =
      (if crossPtQ C A q > 0 then (1 : Int) else 0) +
      (if crossPtQ B C q < 0 then (-1 : Int) else 0) := by
    unfold triWindQ
    rw [(tp_triEdgeWindQ_cases A B q).2.2 (Or.inl ⟨hA, hB⟩),
      (tp_triEdgeWindQ_cases B C q).1 hB hC, (tp_triEdgeWindQ_cases C A q).2.1 hA hC,
      Int.zero_add, Int.add_comm]
  have hp := tp_ite_wind_pair (P := crossPtQ C A q > 0) (Q := crossPtQ B C q < 0)
    fun ⟨hbc, hca⟩ => by
    have hAB_np : crossPtQ A B q ≤ 0 := tp_nonpos_of_mul_nonpos_r hCy (by
      rw [tp_bary_y_eq_sub A B C q]
      exact tp_add_nonpos
        (tp_mul_nonpos_of_nonpos_nn (Rat.le_of_lt hbc) ((Rat.le_iff_sub_nonneg _ _).mp hA))
        (tp_mul_nonpos_of_nonpos_nn (Rat.not_lt.mp hca) ((Rat.le_iff_sub_nonneg _ _).mp hB)))
    have hsum_neg := tp_neg_add_nonpos (tp_neg_add_nonpos hbc (Rat.not_lt.mp hca)) hAB_np
    rw [tp_crossPtQ_bary_sum] at hsum_neg; exact Rat.lt_irrefl (rat_lt_trans hposQ hsum_neg)
  have hin : strictInTriQ a b c q → triWindQ a b c q = 1 := fun ⟨_, hbc, hca⟩ =>
    hw.trans (hp.2.1 hca (Rat.not_lt.mpr (Rat.le_of_lt hbc)))
  refine ⟨hw ▸ hp.1, hin, fun hoff => ?_⟩
  by_cases hs : strictInTriQ a b c q
  · rw [ite_eq_left hs]; exact hin hs
  · rw [ite_eq_right hs, hw]; by_cases hca : crossPtQ C A q > 0
    · by_cases hbc : crossPtQ B C q < 0
      · rw [ite_eq_left hca, ite_eq_left hbc]; rfl
      · exfalso
        have hbc_ne : crossPtQ B C q ≠ 0 := fun hz => by
          have hm := tp_onSeg_of_cross0_y hB hC hz; rw [hoff.2.1] at hm; cases hm
        have hbc_pos : crossPtQ B C q > 0 :=
          if hp0 : crossPtQ B C q > 0 then hp0
          else absurd (Rat.le_antisymm (Rat.not_lt.mp hp0) (Rat.not_lt.mp hbc)) hbc_ne
        have hy := tp_bary_y_eq_sub A B C q
        by_cases hAy : A.y < q.y
        · exact hs ⟨tp_pos_of_mul_pos_l hCy (by
            rw [Rat.mul_comm, hy]
            exact tp_pos_add_nn (Rat.mul_pos hbc_pos ((Rat.lt_iff_sub_pos _ _).mp hAy))
              (Rat.mul_nonneg (Rat.le_of_lt hca) ((Rat.le_iff_sub_nonneg _ _).mp hB))),
            hbc_pos, hca⟩
        · by_cases hBy : B.y < q.y
          · exact hs ⟨tp_pos_of_mul_pos_l hCy (by
              rw [Rat.mul_comm, hy, Rat.add_comm]
              exact tp_pos_add_nn (Rat.mul_pos hca ((Rat.lt_iff_sub_pos _ _).mp hBy))
                (Rat.mul_nonneg (Rat.le_of_lt hbc_pos) ((Rat.le_iff_sub_nonneg _ _).mp hA))),
              hbc_pos, hca⟩
          · have hAeq := Rat.le_antisymm hA (Rat.not_lt.mp hAy)
            have hBeq := Rat.le_antisymm hB (Rat.not_lt.mp hBy)
            have hAx : A.x < q.x := by
              have h2 : crossPtQ C A q = (C.y - q.y) * (q.x - A.x) := by
                rw [tp_crossPtQ_swap]; unfold crossPtQ
                rw [hAeq, Rat.sub_self, Rat.mul_zero, rat_zero_sub, Rat.neg_neg]
              rw [h2] at hca; exact (Rat.lt_iff_sub_pos A.x q.x).mpr (tp_pos_of_mul_pos_l hCy hca)
            have hBx : q.x < B.x := by
              have h2 : crossPtQ B C q = (C.y - q.y) * (B.x - q.x) := by
                unfold crossPtQ; rw [hBeq, Rat.sub_self, Rat.mul_zero, rat_zero_sub,
                  ← r_neg_sub q.x B.x, Rat.mul_neg, Rat.neg_neg]
              rw [h2] at hbc_pos
              exact (Rat.lt_iff_sub_pos q.x B.x).mpr (tp_pos_of_mul_pos_l hCy hbc_pos)
            have hABx := rat_lt_trans hAx hBx
            have hon : ptOnClosedSegQ q A B = true := by
              unfold ptOnClosedSegQ; apply decide_eq_true
              refine ⟨by unfold crossPtQ; rw [hAeq, hBeq, Rat.sub_self, Rat.mul_zero,
                  Rat.zero_mul, Rat.sub_self],
                by rw [rat_min_eq_left (Rat.le_of_lt hABx)]; exact Rat.le_of_lt hAx,
                by rw [rat_max_eq_right (Rat.le_of_lt hABx)]; exact Rat.le_of_lt hBx,
                by rw [hAeq, hBeq, rat_min_eq_left Rat.le_refl]; exact Rat.le_refl,
                by rw [hAeq, hBeq, rat_max_eq_right Rat.le_refl]; exact Rat.le_refl⟩
            rw [hoff.1] at hon; cases hon
    · exact hp.2.2 hca
private theorem tp_triWind_2U (a b c : Point64) (q : PtQ) (hpos : cross2 a b c > 0)
    (hA : (triPtQ a).y ≤ q.y) (hB : q.y < (triPtQ b).y) (hC : q.y < (triPtQ c).y) :
    (0 ≤ triWindQ a b c q ∧ triWindQ a b c q ≤ 1) ∧
    (strictInTriQ a b c q → triWindQ a b c q = 1) ∧
    (OffTriEdges a b c q → triWindQ a b c q = if strictInTriQ a b c q then 1 else 0) := by
  let A := triPtQ a; let B := triPtQ b; let C := triPtQ c
  have hposQ : crossPtQ A B C > 0 := by rw [tp_crossPtQ_triPtQ]; exact Rat.intCast_pos.mpr hpos
  have hw : triWindQ a b c q =
      (if crossPtQ C A q > 0 then (1 : Int) else 0) +
      (if crossPtQ A B q < 0 then (-1 : Int) else 0) := by
    unfold triWindQ
    rw [(tp_triEdgeWindQ_cases A B q).1 hA hB,
      (tp_triEdgeWindQ_cases B C q).2.2 (Or.inr ⟨hB, hC⟩),
      (tp_triEdgeWindQ_cases C A q).2.1 hA hC, Int.add_zero, Int.add_comm]
  have hy_eq : crossPtQ B C q * (q.y - A.y) =
      crossPtQ C A q * (B.y - q.y) + crossPtQ A B q * (C.y - q.y) := by
    have hy := tp_crossPtQ_bary_y_zero A B C q
    rw [← r_neg_sub A.y q.y, Rat.mul_neg, Rat.add_assoc, Rat.add_comm (-(crossPtQ B C q * _)),
      ← Rat.sub_eq_add_neg] at hy
    exact (rat_eq_of_sub_zero hy).symm
  have hBy := (Rat.lt_iff_sub_pos _ _).mp hB; have hCy := (Rat.lt_iff_sub_pos _ _).mp hC
  by_cases hAy : A.y < q.y
  · have hqA : 0 < q.y - A.y := (Rat.lt_iff_sub_pos _ _).mp hAy
    have hp := tp_ite_wind_pair (P := crossPtQ C A q > 0) (Q := crossPtQ A B q < 0)
      fun ⟨hab, hca⟩ => by
      have hBC_neg : crossPtQ B C q < 0 := tp_neg_of_mul_neg_r hqA (by
        rw [hy_eq, Rat.add_comm]
        have hm := tp_mul_neg_of_pos_neg hCy hab; rw [Rat.mul_comm] at hm
        exact tp_neg_add_nonpos hm
          (tp_mul_nonpos_of_nonpos_nn (Rat.not_lt.mp hca) (Rat.le_of_lt hBy)))
      have hsum := tp_neg_add_nonpos
        (tp_neg_add_nonpos hBC_neg (Rat.not_lt.mp hca)) (Rat.le_of_lt hab)
      rw [tp_crossPtQ_bary_sum] at hsum; exact Rat.lt_irrefl (rat_lt_trans hposQ hsum)
    have hin : strictInTriQ a b c q → triWindQ a b c q = 1 := fun ⟨hab, _, hca⟩ =>
      hw.trans (hp.2.1 hca (Rat.not_lt.mpr (Rat.le_of_lt hab)))
    refine ⟨hw ▸ hp.1, hin, fun hoff => ?_⟩
    by_cases hs : strictInTriQ a b c q
    · rw [ite_eq_left hs]; exact hin hs
    · rw [ite_eq_right hs, hw]; by_cases hca : crossPtQ C A q > 0
      · by_cases hab : crossPtQ A B q < 0
        · rw [ite_eq_left hca, ite_eq_left hab]; rfl
        · exfalso
          have hab_ne : crossPtQ A B q ≠ 0 := fun hz => by
            have hm := tp_onSeg_of_cross0_y hA hB hz; rw [hoff.1] at hm; cases hm
          have hab_pos : crossPtQ A B q > 0 :=
            if hp0 : crossPtQ A B q > 0 then hp0
            else absurd (Rat.le_antisymm (Rat.not_lt.mp hp0) (Rat.not_lt.mp hab)) hab_ne
          exact hs ⟨hab_pos, tp_pos_of_mul_pos_l hqA (by
            rw [Rat.mul_comm, hy_eq]
            exact tp_add_pos (Rat.mul_pos hca hBy) (Rat.mul_pos hab_pos hCy)), hca⟩
      · exact hp.2.2 hca
  · have hAeq := Rat.le_antisymm hA (Rat.not_lt.mp hAy)
    have hca_eq : crossPtQ C A q = (C.y - q.y) * (q.x - A.x) := by
      rw [tp_crossPtQ_swap]; unfold crossPtQ
      rw [hAeq, Rat.sub_self, Rat.mul_zero, rat_zero_sub, Rat.neg_neg]
    have hab_eq : crossPtQ A B q = -((B.y - q.y) * (q.x - A.x)) := by
      unfold crossPtQ; rw [hAeq, Rat.sub_self, Rat.mul_zero, rat_zero_sub]
    have hiff : crossPtQ C A q > 0 ↔ crossPtQ A B q < 0 := by
      rw [hca_eq, hab_eq]
      exact ⟨fun h => rat_neg_of_pos (Rat.mul_pos hBy (tp_pos_of_mul_pos_l hCy h)),
        fun h => Rat.mul_pos hCy (tp_pos_of_mul_pos_l hBy (by
          have h' := rat_neg_pos_of_neg h; rwa [Rat.neg_neg] at h'))⟩
    have hw0 : triWindQ a b c q = 0 := by
      rw [hw]; by_cases hca : crossPtQ C A q > 0
      · rw [ite_eq_left hca, ite_eq_left (hiff.mp hca)]; rfl
      · rw [ite_eq_right hca, ite_eq_right (mt hiff.mpr hca)]; rfl
    have hnotIn : ¬ strictInTriQ a b c q := fun ⟨hab, _, hca⟩ => by
      have hy := tp_crossPtQ_bary_y_zero A B C q
      rw [hAeq, Rat.sub_self, Rat.mul_zero, Rat.zero_add] at hy
      exact Rat.lt_irrefl (hy ▸ tp_add_pos (Rat.mul_pos hca hBy) (Rat.mul_pos hab hCy))
    exact ⟨by rw [hw0]; exact ⟨by decide, by decide⟩, fun h => absurd h hnotIn,
      fun _ => by rw [hw0, ite_eq_right hnotIn]⟩
private theorem tp_triWind_core (a b c : Point64) (q : PtQ) (hpos : cross2 a b c > 0) :
    (0 ≤ triWindQ a b c q ∧ triWindQ a b c q ≤ 1) ∧
    (strictInTriQ a b c q → triWindQ a b c q = 1) ∧
    (OffTriEdges a b c q → triWindQ a b c q = if strictInTriQ a b c q then 1 else 0) := by
  let A := triPtQ a; let B := triPtQ b; let C := triPtQ c
  have hrot : ∀ x y z : Point64,
      ((0 ≤ triWindQ y z x q ∧ triWindQ y z x q ≤ 1) ∧
       (strictInTriQ y z x q → triWindQ y z x q = 1) ∧
       (OffTriEdges y z x q → triWindQ y z x q = if strictInTriQ y z x q then 1 else 0)) →
      (0 ≤ triWindQ x y z q ∧ triWindQ x y z q ≤ 1) ∧
      (strictInTriQ x y z q → triWindQ x y z q = 1) ∧
      (OffTriEdges x y z q → triWindQ x y z q = if strictInTriQ x y z q then 1 else 0) :=
    fun x y z h => by
      rw [tp_triWindQ_cyc x y z q]
      refine ⟨h.1, fun hs => h.2.1 ((tp_strictInTriQ_cyc x y z q).mp hs), fun ho => ?_⟩
      rw [h.2.2 ((tp_offTriEdges_cyc x y z q).mp ho)]
      by_cases hs : strictInTriQ x y z q
      · rw [ite_eq_left hs, ite_eq_left ((tp_strictInTriQ_cyc x y z q).mp hs)]
      · rw [ite_eq_right hs, ite_eq_right (mt (tp_strictInTriQ_cyc x y z q).mpr hs)]
  have hpos_bca : cross2 b c a > 0 := by rw [← cross2_cyc]; exact hpos
  have hpos_cab : cross2 c a b > 0 := by rw [← cross2_cyc]; exact hpos_bca
  by_cases hA : A.y ≤ q.y <;> by_cases hB : B.y ≤ q.y <;> by_cases hC : C.y ≤ q.y
  · have hw0 : triWindQ a b c q = 0 := by
      unfold triWindQ
      rw [(tp_triEdgeWindQ_cases A B q).2.2 (Or.inl ⟨hA, hB⟩),
        (tp_triEdgeWindQ_cases B C q).2.2 (Or.inl ⟨hB, hC⟩),
        (tp_triEdgeWindQ_cases C A q).2.2 (Or.inl ⟨hC, hA⟩)]; rfl
    have hnotIn : ¬ strictInTriQ a b c q := fun ⟨hab, hbc, hca⟩ => by
      have hy := tp_crossPtQ_bary_y_zero A B C q
      have hnp : ∀ u v : Rat, 0 < u → v ≤ q.y → u * (v - q.y) ≤ 0 := fun u v hu hv => by
        rw [Rat.mul_comm]; exact tp_mul_nonpos_of_nonpos_nn
          (by rw [← r_neg_sub v q.y]; have h := rat_neg_le_neg ((Rat.le_iff_sub_nonneg _ _).mp hv)
              simpa using h) (Rat.le_of_lt hu)
      have hn1 := hnp _ _ hbc hA; have hn2 := hnp _ _ hca hB; have hn3 := hnp _ _ hab hC
      have hlt_eq : ∀ u v r : Rat, 0 < u → v ≤ q.y → r ≤ 0 → u * (v - q.y) + r = 0 → v = q.y :=
        fun u v r hu hv hr h0 =>
          if hlt : v < q.y then
            absurd (h0 ▸ tp_neg_add_nonpos (tp_mul_neg_of_pos_neg hu (by
              rw [← r_neg_sub v q.y]; exact rat_neg_of_pos ((Rat.lt_iff_sub_pos _ _).mp hlt))) hr)
              Rat.lt_irrefl
          else Rat.le_antisymm hv (Rat.not_lt.mp hlt)
      have hAeq := hlt_eq _ _ _ hbc hA (tp_add_nonpos hn2 hn3) (by rwa [Rat.add_assoc] at hy)
      have hBeq := hlt_eq _ _ _ hca hB (tp_add_nonpos hn1 hn3)
        (by rwa [Rat.add_comm (crossPtQ B C q * _), Rat.add_assoc] at hy)
      have hCeq := hlt_eq _ _ _ hab hC (tp_add_nonpos hn1 hn2) (by rwa [Rat.add_comm] at hy)
      have hposQ : crossPtQ A B C > 0 := by rw [tp_crossPtQ_triPtQ]; exact Rat.intCast_pos.mpr hpos
      have hcz : crossPtQ A B C = 0 := by
        unfold crossPtQ; rw [hAeq, hBeq, hCeq, Rat.sub_self, Rat.mul_zero, Rat.zero_mul,
          Rat.sub_self]
      exact Rat.lt_irrefl (hcz ▸ hposQ)
    exact ⟨by rw [hw0]; exact ⟨by decide, by decide⟩, fun h => absurd h hnotIn,
      fun _ => by rw [hw0, ite_eq_right hnotIn]⟩
  · exact tp_triWind_1U a b c q hpos hA hB (Rat.not_le.mp hC)
  · exact hrot a b c (hrot b c a (tp_triWind_1U c a b q hpos_cab hC hA (Rat.not_le.mp hB)))
  · exact tp_triWind_2U a b c q hpos hA (Rat.not_le.mp hB) (Rat.not_le.mp hC)
  · exact hrot a b c (tp_triWind_1U b c a q hpos_bca hB hC (Rat.not_le.mp hA))
  · exact hrot a b c (tp_triWind_2U b c a q hpos_bca hB (Rat.not_le.mp hC) (Rat.not_le.mp hA))
  · exact hrot a b c (hrot b c a
      (tp_triWind_2U c a b q hpos_cab hC (Rat.not_le.mp hA) (Rat.not_le.mp hB)))
  · have hqa := Rat.not_le.mp hA; have hqb := Rat.not_le.mp hB; have hqc := Rat.not_le.mp hC
    have hw0 : triWindQ a b c q = 0 := by
      unfold triWindQ
      rw [(tp_triEdgeWindQ_cases A B q).2.2 (Or.inr ⟨hqa, hqb⟩),
        (tp_triEdgeWindQ_cases B C q).2.2 (Or.inr ⟨hqb, hqc⟩),
        (tp_triEdgeWindQ_cases C A q).2.2 (Or.inr ⟨hqc, hqa⟩)]; rfl
    have hnotIn : ¬ strictInTriQ a b c q := fun ⟨hab, hbc, hca⟩ => by
      have hy := tp_crossPtQ_bary_y_zero A B C q
      exact Rat.lt_irrefl (hy ▸ tp_add_pos (tp_add_pos
        (Rat.mul_pos hbc ((Rat.lt_iff_sub_pos _ _).mp hqa))
        (Rat.mul_pos hca ((Rat.lt_iff_sub_pos _ _).mp hqb)))
        (Rat.mul_pos hab ((Rat.lt_iff_sub_pos _ _).mp hqc)))
    exact ⟨by rw [hw0]; exact ⟨by decide, by decide⟩, fun h => absurd h hnotIn,
      fun _ => by rw [hw0, ite_eq_right hnotIn]⟩

/-! ## 2. Polygon Ring Winding Rotation & Ear-Clipping Partition -/
private theorem tp_polyRingWindAux_append_one (pts : Array Point64) (v0 w : Nat) (q : PtQ)
    (l : List Nat) (hne : l ≠ []) :
    polyRingWindAux pts w q (l ++ [v0]) =
      polyRingWindAux pts v0 q l + triEdgeWindQ (triPtQ pts[v0]!) (triPtQ pts[w]!) q := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b bs =>
      change triEdgeWindQ (triPtQ pts[a]!) (triPtQ pts[b]!) q +
          polyRingWindAux pts w q ((b :: bs) ++ [v0]) =
        triEdgeWindQ (triPtQ pts[a]!) (triPtQ pts[b]!) q + polyRingWindAux pts v0 q (b :: bs) + _
      rw [ih (by intro h; cases h), Int.add_assoc]
private theorem tp_polyRingWindQ_rot1 (pts : Array Point64) (a : Nat) (xs : List Nat)
    (q : PtQ) (h1 : 1 ≤ xs.length) :
    polyRingWindQ pts (xs ++ [a]) q = polyRingWindQ pts (a :: xs) q := by
  cases xs with
  | nil => cases h1
  | cons b bs =>
    have hne : bs ++ [a] ≠ [] := fun h => by
      have hl := congrArg List.length h; rw [List.length_append, List.length_singleton] at hl
      cases hl
    cases htail : bs ++ [a] with
    | nil => exact absurd htail hne
    | cons c cs =>
      have hlhs : polyRingWindQ pts ((b :: bs) ++ [a]) q =
          polyRingWindAux pts b q ((b :: bs) ++ [a]) := by
        change polyRingWindQ pts (b :: (bs ++ [a])) q = polyRingWindAux pts b q (b :: (bs ++ [a]))
        rw [htail]; rfl
      have hrhs : polyRingWindQ pts (a :: b :: bs) q =
          triEdgeWindQ (triPtQ pts[a]!) (triPtQ pts[b]!) q + polyRingWindAux pts a q (b :: bs) :=
        rfl
      rw [hlhs, hrhs, tp_polyRingWindAux_append_one pts a b q (b :: bs) (by intro h; cases h),
        Int.add_comm]
private theorem tp_polyRingWindQ_tri3 (pts : Array Point64) (a b c : Nat) (q : PtQ) :
    polyRingWindQ pts [a, b, c] q = triWindQ pts[a]! pts[b]! pts[c]! q := by
  show triEdgeWindQ (triPtQ pts[a]!) (triPtQ pts[b]!) q +
      (triEdgeWindQ (triPtQ pts[b]!) (triPtQ pts[c]!) q +
       triEdgeWindQ (triPtQ pts[c]!) (triPtQ pts[a]!) q) =
    triEdgeWindQ (triPtQ pts[a]!) (triPtQ pts[b]!) q +
      triEdgeWindQ (triPtQ pts[b]!) (triPtQ pts[c]!) q +
      triEdgeWindQ (triPtQ pts[c]!) (triPtQ pts[a]!) q
  rw [Int.add_assoc]
private theorem tp_clip_alg (wab wbc wca wac tail : Int) (hcan : wac + wca = 0) :
    wab + (wbc + tail) = (wac + tail) + (wab + wbc + wca) := by
  rw [Int.add_comm wac tail, Int.add_assoc tail wac,
    Int.add_comm wac (wab + wbc + wca), Int.add_assoc (wab + wbc) wca wac,
    Int.add_comm wca wac, hcan, Int.add_zero, Int.add_comm tail, Int.add_assoc]
private theorem tp_polyRingWindQ_clipFront (pts : Array Point64) (a b c : Nat) (rest : List Nat)
    (q : PtQ) :
    polyRingWindQ pts (a :: b :: c :: rest) q =
      polyRingWindQ pts (a :: c :: rest) q + triWindQ pts[a]! pts[b]! pts[c]! q :=
  tp_clip_alg _ _ _ _ _ (tp_triEdgeWindQ_rev_cancel (triPtQ pts[a]!) (triPtQ pts[c]!) q)
private theorem tp_polyRingWindQ_rot_append (pts : Array Point64) (l1 l2 : List Nat) (q : PtQ) :
    polyRingWindQ pts (l1 ++ l2) q = polyRingWindQ pts (l2 ++ l1) q := by
  induction l1 generalizing l2 with
  | nil => rw [List.nil_append, List.append_nil]
  | cons a tl ih =>
    cases hne : tl ++ l2 with
    | nil =>
      have ht : tl = [] := (List.append_eq_nil_iff.mp hne).1
      have hl : l2 = [] := (List.append_eq_nil_iff.mp hne).2
      subst ht hl; rfl
    | cons b bs =>
      have h1 : 1 ≤ (tl ++ l2).length := by rw [hne]; exact Nat.succ_pos _
      calc polyRingWindQ pts ((a :: tl) ++ l2) q
          = polyRingWindQ pts (a :: (tl ++ l2)) q := rfl
        _ = polyRingWindQ pts ((tl ++ l2) ++ [a]) q := (tp_polyRingWindQ_rot1 pts a _ q h1).symm
        _ = polyRingWindQ pts (tl ++ (l2 ++ [a])) q := by rw [List.append_assoc]
        _ = polyRingWindQ pts ((l2 ++ [a]) ++ tl) q := ih (l2 ++ [a])
        _ = polyRingWindQ pts (l2 ++ (a :: tl)) q := by rw [List.append_assoc]; rfl

/-! ## 3. Flip Winding Conservation, Disjointness & `forceLegalLoop` Preservation -/
private theorem tp_triWindQ_flip_eq (vA u v vB : Point64) (q : PtQ) :
    triWindQ vA u v q + triWindQ vB v u q = triWindQ u vB vA q + triWindQ v vA vB q := by
  unfold triWindQ
  have h1 := tp_triEdgeWindQ_rev_cancel (triPtQ u) (triPtQ v) q
  have h2 := tp_triEdgeWindQ_rev_cancel (triPtQ vA) (triPtQ vB) q
  let eAu := triEdgeWindQ (triPtQ vA) (triPtQ u) q; let euv := triEdgeWindQ (triPtQ u) (triPtQ v) q
  let evA := triEdgeWindQ (triPtQ v) (triPtQ vA) q; let eBv := triEdgeWindQ (triPtQ vB) (triPtQ v) q
  let evu := triEdgeWindQ (triPtQ v) (triPtQ u) q; let euB := triEdgeWindQ (triPtQ u) (triPtQ vB) q
  let eBA := triEdgeWindQ (triPtQ vB) (triPtQ vA) q
  let eAB := triEdgeWindQ (triPtQ vA) (triPtQ vB) q
  change (eAu + euv + evA) + (eBv + evu + euB) = (euB + eBA + eAu) + (evA + eAB + eBv)
  have hlhs : (eAu + euv + evA) + (eBv + evu + euB) = (eAu + evA + (eBv + euB)) + (euv + evu) := by
    rw [Int.add_comm eAu euv, Int.add_assoc euv eAu evA, Int.add_comm eBv evu,
      Int.add_assoc evu eBv euB, i_add4 euv (eAu + evA) evu (eBv + euB), Int.add_comm (euv + evu)]
  have hrhs : (euB + eBA + eAu) + (evA + eAB + eBv) = (eAu + evA + (eBv + euB)) + (eAB + eBA) := by
    rw [Int.add_comm euB eBA, Int.add_assoc eBA euB eAu, Int.add_comm evA eAB,
      Int.add_assoc eAB evA eBv, i_add4 eBA (euB + eAu) eAB (evA + eBv), Int.add_comm eBA eAB,
      Int.add_comm (eAB + eBA), Int.add_comm euB eAu, i_add4 eAu euB evA eBv, Int.add_comm euB eBv]
  rw [hlhs, hrhs, h1, h2]
private theorem tp_strictInTriQ_flip_disjoint (vA u v vB : Point64) (q : PtQ) :
    ¬(strictInTriQ vA u v q ∧ strictInTriQ vB v u q) ∧
    ¬(strictInTriQ u vB vA q ∧ strictInTriQ v vA vB q) :=
  have hcontra : ∀ a b : Point64, ¬(crossPtQ (triPtQ a) (triPtQ b) q > 0 ∧
      crossPtQ (triPtQ b) (triPtQ a) q > 0) := fun a b ⟨hp, hq⟩ => by
    rw [tp_crossPtQ_swap (triPtQ b) (triPtQ a) q] at hq
    exact Rat.lt_irrefl (rat_lt_trans hp (by have h := rat_neg_of_pos hq; rwa [Rat.neg_neg] at h))
  ⟨fun ⟨h1, h2⟩ => hcontra u v ⟨h1.2.1, h2.2.1⟩, fun ⟨h1, h2⟩ => hcontra vB vA ⟨h1.2.1, h2.2.1⟩⟩
private theorem tp_list_foldl_set {α : Type} (l : List α) (f : α → Int) (idx : Nat) (v : α)
    (hidx : idx < l.length) :
    (l.set idx v).foldl (fun acc x => acc + f x) 0 =
      l.foldl (fun acc x => acc + f x) 0 - f l[idx] + f v := by
  induction l generalizing idx with
  | nil => cases hidx
  | cons a tl ih =>
    cases idx with
    | zero =>
      rw [List.set_cons_zero, List.foldl_cons, List.foldl_cons, Int.zero_add, Int.zero_add,
        tmesh_list_foldl_add_shift tl f (f v), tmesh_list_foldl_add_shift tl f (f a),
        List.getElem_cons_zero, Int.sub_eq_add_neg, Int.add_comm (f a),
        Int.add_assoc _ (f a) (-(f a)), i_add_neg_self, Int.add_zero, Int.add_comm]
    | succ j =>
      rw [List.set_cons_succ, List.foldl_cons, List.foldl_cons, Int.zero_add,
        tmesh_list_foldl_add_shift (tl.set j v) f (f a), tmesh_list_foldl_add_shift tl f (f a),
        ih j (Nat.lt_of_succ_lt_succ hidx), List.getElem_cons_succ, Int.sub_eq_add_neg,
        Int.sub_eq_add_neg, ← Int.add_assoc (f a) (_ + _), ← Int.add_assoc (f a)]
private theorem tp_array_foldl_set! {α : Type} [Inhabited α] (a : Array α) (f : α → Int)
    (idx : Nat) (hidx : idx < a.size) (v : α) :
    (a.set! idx v).foldl (fun acc x => acc + f x) 0 =
      a.foldl (fun acc x => acc + f x) 0 - f a[idx]! + f v := by
  rw [Array.set!_eq_setIfInBounds, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_setIfInBounds,
    tp_list_foldl_set a.toList f idx v (by rw [Array.length_toList]; exact hidx),
    getElem!_pos a idx hidx, Array.getElem_toList]
private theorem tp_ite_elim {P : Prop} [Decidable P] {α : Type} {a b : α} {Q : α → Prop}
    (ht : P → Q a) (hf : ¬P → Q b) : Q (if P then a else b) :=
  if h : P then (ite_eq_left h).symm ▸ ht h else (ite_eq_right h).symm ▸ hf h
private theorem tp_orientTri_wind (m : TriMesh) (t : MeshTri) (ei vA u v eAu evA : Nat) (q : PtQ)
    (hor : orientTriForEdge t ei = some (vA, u, v, eAu, evA)) :
    triWindQ m.verts[t.a]! m.verts[t.b]! m.verts[t.c]! q =
      triWindQ m.verts[vA]! m.verts[u]! m.verts[v]! q := by
  unfold orientTriForEdge at hor; revert hor
  refine tp_ite_elim (Q := fun o => o = some (vA, u, v, eAu, evA) → _)
    (fun _ h => by
      have h0 := Option.some.inj h
      rw [show t.a = vA from congrArg Prod.fst h0, show t.b = u from congrArg (·.2.1) h0,
        show t.c = v from congrArg (·.2.2.1) h0])
    (fun _ => tp_ite_elim (Q := fun o => o = some (vA, u, v, eAu, evA) → _)
      (fun _ h => by
        have h0 := Option.some.inj h
        rw [tp_triWindQ_cyc, show t.b = vA from congrArg Prod.fst h0,
          show t.c = u from congrArg (·.2.1) h0, show t.a = v from congrArg (·.2.2.1) h0])
      (fun _ => tp_ite_elim (Q := fun o => o = some (vA, u, v, eAu, evA) → _)
        (fun _ h => by
          have h0 := Option.some.inj h
          rw [tp_triWindQ_cyc, tp_triWindQ_cyc, show t.c = vA from congrArg Prod.fst h0,
            show t.a = u from congrArg (·.2.1) h0, show t.b = v from congrArg (·.2.2.1) h0])
        (fun _ h => by cases h)))
private theorem tp_replaceTri_pres_meta (ed : MeshEdge) (oldT newT : Nat) :
    (ed.replaceTri oldT newT).vL = ed.vL ∧ (ed.replaceTri oldT newT).vR = ed.vR ∧
    (ed.replaceTri oldT newT).kind = ed.kind := by
  let Q : MeshEdge → Prop := fun x => x.vL = ed.vL ∧ x.vR = ed.vR ∧ x.kind = ed.kind
  unfold MeshEdge.replaceTri
  exact tp_ite_elim (Q := Q) (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun _ => tp_ite_elim (Q := Q) (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun _ => tp_ite_elim (Q := Q) (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl⟩)))
private def tp_stepPres (m m' : TriMesh) : Prop :=
  m'.verts = m.verts ∧ m'.edges.size = m.edges.size ∧
  (∀ ej, ej < m.edges.size → triEdgeIsFixed (m.edges[ej]!).kind = true →
    (m'.edges[ej]!).vL = (m.edges[ej]!).vL ∧ (m'.edges[ej]!).vR = (m.edges[ej]!).vR ∧
    (m'.edges[ej]!).kind = (m.edges[ej]!).kind) ∧
  (∀ q : PtQ, meshWindQ m' q = meshWindQ m q)
private theorem tp_stepPres_refl (m : TriMesh) : tp_stepPres m m :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
private theorem tp_stepPres_trans {m1 m2 m3 : TriMesh}
    (h12 : tp_stepPres m1 m2) (h23 : tp_stepPres m2 m3) : tp_stepPres m1 m3 := by
  refine ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, fun ej hej hfix => ?_,
    fun q => (h23.2.2.2 q).trans (h12.2.2.2 q)⟩
  have a := h12.2.2.1 ej hej hfix
  have b := h23.2.2.1 ej (h12.2.1.symm ▸ hej) (a.2.2.symm ▸ hfix)
  exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩
private theorem tp_forceLegalStep_flip_pres (m : TriMesh)
    (ei tA tB vA vB u v eAu evA eBv euB : Nat)
    (hei : ei < m.edges.size) (hkl : m.edges[ei]!.kind = .loose)
    (htA : tA < m.tris.size) (htB : tB < m.tris.size) (hneAB : tA ≠ tB)
    (horA : orientTriForEdge m.tris[tA]! ei = some (vA, u, v, eAu, evA))
    (horB : orientTriForEdge m.tris[tB]! ei = some (vB, v, u, eBv, euB)) :
    let tA' : MeshTri := { a := u, b := vB, c := vA, eAB := euB, eBC := ei, eCA := eAu }
    let tB' : MeshTri := { a := v, b := vA, c := vB, eAB := evA, eBC := ei, eCA := eBv }
    let e' : MeshEdge := { vL := vA, vR := vB, kind := .loose, triA := some tA, triB := some tB }
    let edges3 := ((m.edges.set! ei e').modify euB (·.replaceTri tB tA)).modify evA
      (·.replaceTri tA tB)
    tp_stepPres m
      { verts := m.verts, edges := edges3, tris := (m.tris.set! tA tA').set! tB tB' } := by
  intro tA' tB' e' edges3
  let edges1 := m.edges.set! ei e'; let edges2 := edges1.modify euB (·.replaceTri tB tA)
  have hs1 : edges1.size = m.edges.size := Array.size_set! _ _ _
  have hs2 : edges2.size = m.edges.size := (Array.size_modify).trans hs1
  refine ⟨rfl, (Array.size_modify).trans hs2, fun ej hej hfix => ?_, fun q => ?_⟩
  · have hne : ej ≠ ei := fun h => by rw [h, triEdgeIsFixed, hkl] at hfix; cases hfix
    have hmod : ∀ (arr : Array MeshEdge) (k oT nT : Nat), ej < arr.size →
        ((arr.modify k (·.replaceTri oT nT))[ej]!).vL = (arr[ej]!).vL ∧
        ((arr.modify k (·.replaceTri oT nT))[ej]!).vR = (arr[ej]!).vR ∧
        ((arr.modify k (·.replaceTri oT nT))[ej]!).kind = (arr[ej]!).kind :=
      fun arr k oT nT hlt => by
      rw [arr_getElem!_modify_eq arr k ej _ hlt]
      by_cases hke : k = ej
      · rw [ite_eq_left hke]; exact tp_replaceTri_pres_meta _ _ _
      · rw [ite_eq_right hke]; exact ⟨rfl, rfl, rfl⟩
    have h3 := hmod edges2 evA tA tB (hs2.symm ▸ hej)
    have h2 := hmod edges1 euB tB tA (hs1.symm ▸ hej)
    have h1 : edges1[ej]! = m.edges[ej]! := by
      rw [arr_getElem!_set!_eq m.edges ei ej e' hei hej, ite_eq_right (Ne.symm hne)]
    exact ⟨h3.1.trans (h2.1.trans (congrArg MeshEdge.vL h1)),
      h3.2.1.trans (h2.2.1.trans (congrArg MeshEdge.vR h1)),
      h3.2.2.trans (h2.2.2.trans (congrArg MeshEdge.kind h1))⟩
  · unfold meshWindQ; dsimp only
    let g : MeshTri → Int := fun t => triWindQ m.verts[t.a]! m.verts[t.b]! m.verts[t.c]! q
    change ((m.tris.set! tA tA').set! tB tB').foldl (fun acc t => acc + g t) 0 =
      m.tris.foldl (fun acc t => acc + g t) 0
    have hst1 : (m.tris.set! tA tA').size = m.tris.size := Array.size_set! _ _ _
    rw [tp_array_foldl_set! _ g tB (hst1.symm ▸ htB) tB', tp_array_foldl_set! _ g tA htA tA',
      arr_getElem!_set!_eq _ tA tB tA' htA htB, ite_eq_right hneAB]
    have hgA : g m.tris[tA]! = triWindQ m.verts[vA]! m.verts[u]! m.verts[v]! q :=
      tp_orientTri_wind m m.tris[tA]! ei vA u v eAu evA q horA
    have hgB : g m.tris[tB]! = triWindQ m.verts[vB]! m.verts[v]! m.verts[u]! q :=
      tp_orientTri_wind m m.tris[tB]! ei vB v u eBv euB q horB
    rw [hgA, hgB]
    have hsub2 : ∀ S a1 a2 b1 b2 : Int, S - a1 + b1 - a2 + b2 = S - (a1 + a2) + (b1 + b2) :=
      fun S a1 a2 b1 b2 => by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add,
          Int.add_assoc (S + -a1) b1 (-a2), Int.add_comm b1 (-a2),
          ← Int.add_assoc (S + -a1) (-a2) b1, Int.add_assoc S (-a1) (-a2),
          Int.add_assoc (S + (-a1 + -a2)) b1 b2]
    rw [hsub2, ← tp_triWindQ_flip_eq m.verts[vA]! m.verts[u]! m.verts[v]! m.verts[vB]! q,
      Int.sub_add_cancel]
private theorem tp_forceLegalStep_pres (m : TriMesh) (ei : Nat) (stack : List Nat) :
    tp_stepPres m (forceLegalStep m ei stack).1 := by
  unfold forceLegalStep; dsimp only
  refine tp_ite_elim (Q := fun r : TriMesh × List Nat => tp_stepPres m r.1) ?_ ?_
  · intro _; exact tp_stepPres_refl m
  · intro hei; have hei_lt := Nat.not_le.mp hei
    refine tp_ite_elim (Q := fun r : TriMesh × List Nat => tp_stepPres m r.1) ?_ ?_
    · intro _; exact tp_stepPres_refl m
    · intro hkl
      have hkind_ei : m.edges[ei]!.kind = .loose := by
        cases hk : m.edges[ei]!.kind with
        | loose => rfl
        | ascend => rw [hk] at hkl; exact absurd rfl hkl
        | descend => rw [hk] at hkl; exact absurd rfl hkl
      cases hA : (m.edges[ei]!).triA with
      | none => exact tp_stepPres_refl m
      | some tA =>
        cases hB : (m.edges[ei]!).triB with
        | none => exact tp_stepPres_refl m
        | some tB =>
          dsimp only
          refine tp_ite_elim (Q := fun r : TriMesh × List Nat => tp_stepPres m r.1) ?_ ?_
          · intro _; exact tp_stepPres_refl m
          · intro hbad
            have hneAB : tA ≠ tB := fun h => hbad (by rw [beq_iff_eq.mpr h]; rfl)
            have htA : tA < m.tris.size := Nat.not_le.mp fun h =>
              hbad (by rw [decide_eq_true h, Bool.or_true, Bool.true_or])
            have htB : tB < m.tris.size := Nat.not_le.mp fun h =>
              hbad (by rw [decide_eq_true h, Bool.or_true])
            cases horA : orientTriForEdge m.tris[tA]! ei with
            | none => exact tp_stepPres_refl m
            | some pA =>
              rcases pA with ⟨vA, u, v, eAu, evA⟩
              cases horB : orientTriForEdge m.tris[tB]! ei with
              | none => exact tp_stepPres_refl m
              | some pB =>
                rcases pB with ⟨vB, v', u', eBv, euB⟩; dsimp only
                refine tp_ite_elim (Q := fun r : TriMesh × List Nat => tp_stepPres m r.1) ?_ ?_
                · intro hcond
                  have huv := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
                    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
                      (Bool.and_eq_true_iff.mp hcond).1).1).1).1).1
                  rw [beq_iff_eq.mp huv.1, beq_iff_eq.mp huv.2] at horB
                  exact tp_forceLegalStep_flip_pres m ei tA tB vA vB u v eAu evA eBv euB
                    hei_lt hkind_ei htA htB hneAB horA horB
                · intro _; exact tp_stepPres_refl m
private theorem tp_forceLegalLoopFuel_pres (fuel : Nat) (m : TriMesh) (stack : List Nat) :
    tp_stepPres m (forceLegalLoopFuel fuel m stack).1 := by
  induction fuel generalizing m stack with
  | zero => exact tp_stepPres_refl m
  | succ f ih =>
    unfold forceLegalLoopFuel
    cases stack with
    | nil => exact tp_stepPres_refl m
    | cons ei rest =>
      dsimp only; have hs := tp_forceLegalStep_pres m ei rest
      rcases h1 : forceLegalStep m ei rest with ⟨m1, st1⟩
      rw [h1] at hs; exact tp_stepPres_trans hs (ih m1 st1)

/-! ## 4. Ear-Clipping Mesh Winding Conservation & Fixed Boundary-Edge Conformity -/
private def tp_ringChainHasPair (firstV u v : Nat) : List EarRingNode → Prop
  | [] => False
  | [last] => last.v = u ∧ firstV = v ∧ last.outEdge = none
  | a :: b :: tl =>
    (a.v = u ∧ b.v = v ∧ a.outEdge = none) ∨ tp_ringChainHasPair firstV u v (b :: tl)
private def tp_ringHasPair (u v : Nat) : List EarRingNode → Prop
  | [] => False
  | n0 :: rest => tp_ringChainHasPair n0.v u v (n0 :: rest)
private theorem tp_ringChainHasPair_append_one (n0 : EarRingNode) (firstV u v : Nat)
    (l : List EarRingNode) (hne : l ≠ []) :
    tp_ringChainHasPair firstV u v (l ++ [n0]) ↔
      tp_ringChainHasPair n0.v u v l ∨ (n0.v = u ∧ firstV = v ∧ n0.outEdge = none) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b bs =>
      change ((a.v = u ∧ b.v = v ∧ a.outEdge = none) ∨
          tp_ringChainHasPair firstV u v ((b :: bs) ++ [n0])) ↔
        ((a.v = u ∧ b.v = v ∧ a.outEdge = none) ∨ tp_ringChainHasPair n0.v u v (b :: bs)) ∨
        (n0.v = u ∧ firstV = v ∧ n0.outEdge = none)
      rw [ih (by intro h; cases h), or_assoc]
private theorem tp_ringHasPair_rot1 (n0 : EarRingNode) (tl : List EarRingNode) (u v : Nat)
    (hne : tl ≠ []) :
    tp_ringHasPair u v (tl ++ [n0]) ↔ tp_ringHasPair u v (n0 :: tl) := by
  cases tl with
  | nil => exact absurd rfl hne
  | cons b bs =>
    change tp_ringChainHasPair b.v u v ((b :: bs) ++ [n0]) ↔
      (n0.v = u ∧ b.v = v ∧ n0.outEdge = none) ∨ tp_ringChainHasPair n0.v u v (b :: bs)
    rw [tp_ringChainHasPair_append_one n0 b.v u v (b :: bs) (by intro h; cases h), or_comm]
private def tp_edgesPres (eA eB : Array MeshEdge) : Prop :=
  eA.size ≤ eB.size ∧
  ∀ j, j < eA.size →
    (eB[j]!).vL = (eA[j]!).vL ∧ (eB[j]!).vR = (eA[j]!).vR ∧ (eB[j]!).kind = (eA[j]!).kind
private theorem tp_edgesPres_trans {eA eB eC : Array MeshEdge}
    (h1 : tp_edgesPres eA eB) (h2 : tp_edgesPres eB eC) : tp_edgesPres eA eC :=
  ⟨Nat.le_trans h1.1 h2.1, fun j hj =>
    let p1 := h1.2 j hj; let p2 := h2.2 j (Nat.lt_of_lt_of_le hj h1.1)
    ⟨p2.1.trans p1.1, p2.2.1.trans p1.2.1, p2.2.2.trans p1.2.2⟩⟩
private theorem tp_attachRingEdge_fixed_pres (edges : Array MeshEdge) (u v : Nat)
    (optE : Option Nat) (k : EdgeKind) (newT : Nat) :
    let r := attachRingEdge edges u v optE k newT
    tp_edgesPres edges r.1 ∧
    (optE = none → r.2 < r.1.size ∧ (r.1[r.2]!).vL = u ∧ (r.1[r.2]!).vR = v ∧
      (r.1[r.2]!).kind = k) := by
  cases optE with
  | none =>
    unfold attachRingEdge; dsimp only
    let newEd : MeshEdge := { vL := u, vR := v, kind := k, triA := some newT, triB := none }
    have hlt : edges.size < (edges.push newEd).size := by
      rw [Array.size_push]; exact Nat.lt_succ_self _
    have hget : (edges.push newEd)[edges.size]! = newEd := by
      rw [getElem!_pos (edges.push newEd) edges.size hlt, Array.getElem_push_eq]
    exact ⟨⟨by rw [Array.size_push]; exact Nat.le_succ _,
        fun j hj => by rw [arr_getElem!_push_lt _ _ j hj]; exact ⟨rfl, rfl, rfl⟩⟩,
      fun _ => ⟨hlt, by rw [hget], by rw [hget], by rw [hget]⟩⟩
  | some ej =>
    unfold attachRingEdge; dsimp only
    exact ⟨⟨by rw [Array.size_modify]; exact Nat.le_refl _, fun j hj => by
        rw [arr_getElem!_modify_eq edges ej j _ hj]
        by_cases h : ej = j
        · rw [ite_eq_left h]; exact ⟨rfl, rfl, rfl⟩
        · rw [ite_eq_right h]; exact ⟨rfl, rfl, rfl⟩⟩,
      fun h => by cases h⟩
private def tp_meshHasFixedEdge (m : TriMesh) (u v : Nat) : Prop :=
  ∃ ei, ei < m.edges.size ∧ triEdgeIsFixed (m.edges[ei]!).kind = true ∧
    (m.edges[ei]!).hasEndpoints u v
private theorem tp_edgesHasFixed_of_pres {eA eB : Array MeshEdge} {u v ej : Nat}
    (hp : tp_edgesPres eA eB) (hej : ej < eA.size)
    (hfix : triEdgeIsFixed (eA[ej]!).kind = true) (hep : (eA[ej]!).hasEndpoints u v) :
    ∃ ei, ei < eB.size ∧ triEdgeIsFixed (eB[ei]!).kind = true ∧ (eB[ei]!).hasEndpoints u v := by
  have p := hp.2 ej hej
  exact ⟨ej, Nat.lt_of_lt_of_le hej hp.1, p.2.2.symm ▸ hfix,
    by unfold MeshEdge.hasEndpoints; rw [p.1, p.2.1]; exact hep⟩
private theorem tp_addMeshTri_wind_and_fixed (m : TriMesh) (a b c : Nat)
    (optAB optBC optCA : Option Nat) (kAB kBC kCA : EdgeKind) :
    let m' := (addMeshTri m a b c optAB optBC optCA kAB kBC kCA).1
    m'.verts = m.verts ∧
    (∀ q : PtQ, meshWindQ m' q = meshWindQ m q + triWindQ m.verts[a]! m.verts[b]! m.verts[c]! q) ∧
    (∀ u v, tp_meshHasFixedEdge m u v → tp_meshHasFixedEdge m' u v) ∧
    (optAB = none → triEdgeIsFixed kAB = true → tp_meshHasFixedEdge m' a b) ∧
    (optBC = none → triEdgeIsFixed kBC = true → tp_meshHasFixedEdge m' b c) ∧
    (optCA = none → triEdgeIsFixed kCA = true → tp_meshHasFixedEdge m' c a) := by
  unfold addMeshTri; dsimp only
  have h1 := tp_attachRingEdge_fixed_pres m.edges a b optAB kAB m.tris.size
  generalize he1 : attachRingEdge m.edges a b optAB kAB m.tris.size = p1 at h1 ⊢
  have h2 := tp_attachRingEdge_fixed_pres p1.1 b c optBC kBC m.tris.size
  generalize he2 : attachRingEdge p1.1 b c optBC kBC m.tris.size = p2 at h2 ⊢
  have h3 := tp_attachRingEdge_fixed_pres p2.1 c a optCA kCA m.tris.size
  generalize he3 : attachRingEdge p2.1 c a optCA kCA m.tris.size = p3 at h3 ⊢
  have hp23 := tp_edgesPres_trans h2.1 h3.1
  have hp13 := tp_edgesPres_trans h1.1 hp23
  refine ⟨rfl, fun q => ?_,
    fun u v ⟨ej, hej, hfix, hep⟩ => tp_edgesHasFixed_of_pres hp13 hej hfix hep,
    fun h0 hf => let ha := h1.2 h0
      tp_edgesHasFixed_of_pres hp23 ha.1 (ha.2.2.2.symm ▸ hf) (Or.inl ⟨ha.2.1, ha.2.2.1⟩),
    fun h0 hf => let hb := h2.2 h0
      tp_edgesHasFixed_of_pres h3.1 hb.1 (hb.2.2.2.symm ▸ hf) (Or.inl ⟨hb.2.1, hb.2.2.1⟩),
    fun h0 hf => let hc := h3.2 h0
      ⟨p3.2, hc.1, hc.2.2.2.symm ▸ hf, Or.inl ⟨hc.2.1, hc.2.2.1⟩⟩⟩
  unfold meshWindQ; dsimp only
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append]; rfl
private def tp_earPartInv (pts : Array Point64) (orig : List Nat) (st : EarMeshState) : Prop :=
  let m : TriMesh := { verts := st.verts, edges := st.edges, tris := st.tris }
  st.verts = pts ∧ 3 ≤ st.ring.length ∧
  (∀ q : PtQ, meshWindQ m q + polyRingWindQ pts (st.ring.map EarRingNode.v) q =
    polyRingWindQ pts orig q) ∧
  (∀ i, i < pts.size →
    tp_meshHasFixedEdge m i ((i + 1) % pts.size) ∨
    tp_ringHasPair i ((i + 1) % pts.size) st.ring)
private theorem tp_range_shift (len start : Nat) :
    (List.range (len + 1)).map (fun j => start + j) =
      start :: (List.range len).map (fun j => (start + 1) + j) := by
  rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
  congr 1; apply List.map_congr_left; intro j _
  change start + (j + 1) = start + 1 + j
  rw [Nat.add_comm j 1, Nat.add_assoc]
private theorem tp_ringChainHasPair_range (n len start : Nat) (hsum : start + len = n)
    (h1 : 1 ≤ len) :
    ∀ i, start ≤ i → i < n →
      tp_ringChainHasPair 0 i ((i + 1) % n)
        (((List.range len).map (fun j => start + j)).map
          fun x => ({ v := x, outEdge := none } : EarRingNode)) := by
  induction len generalizing start with
  | zero => cases h1
  | succ m ih =>
    intro i hsi hin
    rw [tp_range_shift m start, List.map_cons]
    cases m with
    | zero =>
      rw [List.range_zero, List.map_nil, List.map_nil]
      have hst : start + 1 = n := hsum
      have hin' : i < start + 1 := hst.symm ▸ hin
      have hi_eq : i = start := Nat.le_antisymm (Nat.le_of_lt_succ hin') hsi
      exact ⟨hi_eq.symm, by rw [hi_eq, hst, Nat.mod_self], rfl⟩
    | succ m' =>
      rw [tp_range_shift m' (start + 1), List.map_cons]
      by_cases his : i = start
      · left
        have hlt : start + 1 < n := by
          rw [← hsum]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (start + 1))
            (Nat.add_le_add_left (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m'))) start)
        exact ⟨his.symm, by rw [his, Nat.mod_eq_of_lt hlt], rfl⟩
      · right
        have hsum' : (start + 1) + (m' + 1) = n := by
          rw [Nat.add_assoc start 1, Nat.add_comm 1 (m' + 1)]; exact hsum
        have hrec := ih (start + 1) hsum' (Nat.succ_pos _) i
          (Nat.lt_of_le_of_ne hsi (Ne.symm his)) hin
        rw [tp_range_shift m' (start + 1), List.map_cons] at hrec; exact hrec
private theorem tp_initEarMeshState_partInv (pts : Array Point64) (h3 : 3 ≤ pts.size) :
    tp_earPartInv pts (List.range pts.size) (initEarMeshRing pts (List.range pts.size)) := by
  unfold tp_earPartInv initEarMeshRing; dsimp only
  have hlen : ((List.range pts.size).map
      fun i => ({ v := i, outEdge := none } : EarRingNode)).length = pts.size := by
    rw [List.length_map, List.length_range]
  have hmapV : ((List.range pts.size).map
      fun i => ({ v := i, outEdge := none } : EarRingNode)).map EarRingNode.v =
      List.range pts.size := by rw [List.map_map]; exact List.map_id _
  refine ⟨rfl, hlen.symm ▸ h3, fun q => by rw [hmapV]; unfold meshWindQ; exact Int.zero_add _,
    fun i hi => Or.inr ?_⟩
  have hpos : 1 ≤ pts.size := Nat.le_trans (d_true rfl) h3
  have hrange : (List.range pts.size).map (fun j => 0 + j) = List.range pts.size := by
    rw [List.map_congr_left (g := id) (fun j _ => Nat.zero_add j)]; exact List.map_id _
  have hc := tp_ringChainHasPair_range pts.size pts.size 0
    (Nat.zero_add _) hpos i (Nat.zero_le i) hi
  rw [hrange] at hc
  cases hn : pts.size with
  | zero => rw [hn] at hpos; cases hpos
  | succ m =>
    rw [hn] at hc; rw [List.range_succ_eq_map, List.map_cons] at hc ⊢; exact hc
private theorem tp_rotateToEar_partInv (pts : Array Point64) (orig : List Nat) (m : TriMesh)
    (k : Nat) (r r' : List EarRingNode) (h4 : 4 ≤ r.length)
    (hinv : tp_earPartInv pts orig
      { verts := m.verts, edges := m.edges, tris := m.tris, ring := r })
    (hok : rotateToEar pts k r = some r') :
    tp_earPartInv pts orig { verts := m.verts, edges := m.edges, tris := m.tris, ring := r' } ∧
    ∃ n0 n1 n2 rest, r' = n0 :: n1 :: n2 :: rest ∧ 1 ≤ rest.length := by
  induction k generalizing r with
  | zero => cases hok
  | succ k' ih =>
    cases r with
    | nil => cases h4
    | cons n0 r1 => cases r1 with
      | nil => cases h4 with | step h => cases h
      | cons n1 r2 => cases r2 with
        | nil => cases h4 with | step h => cases h with | step h => cases h
        | cons n2 r3 => cases r3 with
          | nil =>
            cases h4 with | step h => cases h with | step h => cases h with | step h => cases h
          | cons n3 tl =>
            dsimp only [rotateToEar] at hok
            by_cases hear : isFrontEar pts n0.v n1.v n2.v ((n3 :: tl).map EarRingNode.v) = true
            · rw [ite_eq_left hear] at hok; have := Option.some.inj hok; subst this
              exact ⟨hinv, n0, n1, n2, n3 :: tl, rfl, Nat.succ_pos _⟩
            · rw [ite_eq_right hear] at hok
              rcases hinv with ⟨hvEq, h3, hwind, hbd⟩; dsimp only at *
              have hlenR : (n1 :: n2 :: n3 :: tl ++ [n0]).length =
                  (n0 :: n1 :: n2 :: n3 :: tl).length := by
                rw [List.length_append, List.length_singleton]; rfl
              have hinv1 : tp_earPartInv pts orig
                  { verts := m.verts, edges := m.edges, tris := m.tris,
                    ring := n1 :: n2 :: n3 :: tl ++ [n0] } := by
                refine ⟨hvEq, hlenR.symm ▸ h3, fun q => ?_, fun i hi => ?_⟩
                · dsimp only
                  have hm : (n1 :: n2 :: n3 :: tl ++ [n0]).map EarRingNode.v =
                      (n1 :: n2 :: n3 :: tl).map EarRingNode.v ++ [n0.v] := by
                    rw [List.map_append]; rfl
                  rw [hm, tp_polyRingWindQ_rot1 pts n0.v
                      ((n1 :: n2 :: n3 :: tl).map EarRingNode.v) q
                      (by rw [List.length_map]; exact Nat.succ_pos _)]
                  exact hwind q
                · exact (hbd i hi).elim Or.inl fun hp =>
                    Or.inr ((tp_ringHasPair_rot1 n0 (n1 :: n2 :: n3 :: tl) i _
                      (by intro h; cases h)).mpr hp)
              exact ih (n1 :: n2 :: n3 :: tl ++ [n0]) (hlenR.symm ▸ Nat.le_add_left 4 tl.length)
                hinv1 hok
private theorem tp_ear_close3_partInv (pts : Array Point64) (orig : List Nat)
    (se : Array MeshEdge) (str : Array MeshTri) (n0 n1 n2 : EarRingNode)
    (hinv : tp_earPartInv pts orig
      { verts := pts, edges := se, tris := str, ring := [n0, n1, n2] }) :
    let m1 := (addMeshTri { verts := pts, edges := se, tris := str } n0.v n1.v n2.v
      n0.outEdge n1.outEdge n2.outEdge .ascend .ascend .ascend).1
    m1.verts = pts ∧ MeshHasBoundaryEdges pts m1 ∧
    ∀ q : PtQ, meshWindQ m1 q = polyRingWindQ pts orig q := by
  rcases hinv with ⟨_, _, hwind, hbd⟩
  have hadd := tp_addMeshTri_wind_and_fixed { verts := pts, edges := se, tris := str }
    n0.v n1.v n2.v n0.outEdge n1.outEdge n2.outEdge .ascend .ascend .ascend
  refine ⟨hadd.1, fun i hi => ?_, fun q => ?_⟩
  · rcases hbd i hi with hm | hr
    · exact hadd.2.2.1 i _ hm
    · rcases hr with ⟨h1, h2, h3⟩ | hr2
      · rw [← h2, ← h1]; exact hadd.2.2.2.1 h3 rfl
      · rcases hr2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · rw [← h2, ← h1]; exact hadd.2.2.2.2.1 h3 rfl
        · rw [← h2, ← h1]; exact hadd.2.2.2.2.2 h3 rfl
  · rw [hadd.2.1 q, ← tp_polyRingWindQ_tri3 pts n0.v n1.v n2.v q]; exact hwind q
private theorem tp_ear_clip_partInv (pts : Array Point64) (orig : List Nat)
    (se : Array MeshEdge) (str : Array MeshTri) (a0 a1 a2 : EarRingNode) (rest : List EarRingNode)
    (hrest1 : 1 ≤ rest.length)
    (hinv : tp_earPartInv pts orig
      { verts := pts, edges := se, tris := str, ring := a0 :: a1 :: a2 :: rest }) :
    let rAdd := addMeshTri { verts := pts, edges := se, tris := str }
      a0.v a1.v a2.v a0.outEdge a1.outEdge none .ascend .ascend .loose
    tp_earPartInv pts orig
      { verts := rAdd.1.verts, edges := rAdd.1.edges, tris := rAdd.1.tris,
        ring := { v := a0.v, outEdge := some rAdd.2.2.2 } :: a2 :: rest } := by
  rcases hinv with ⟨_, _, hwind, hbd⟩
  have hadd := tp_addMeshTri_wind_and_fixed { verts := pts, edges := se, tris := str }
    a0.v a1.v a2.v a0.outEdge a1.outEdge none .ascend .ascend .loose
  generalize addMeshTri { verts := pts, edges := se, tris := str }
    a0.v a1.v a2.v a0.outEdge a1.outEdge none .ascend .ascend .loose = rAdd at hadd ⊢
  refine ⟨hadd.1, Nat.succ_le_succ (Nat.succ_le_succ hrest1), fun q => ?_, fun i hi => ?_⟩
  · have hmk : TriMesh.mk rAdd.1.verts rAdd.1.edges rAdd.1.tris = rAdd.1 := rfl
    have hmap : ({ v := a0.v, outEdge := some rAdd.2.2.2 } :: a2 :: rest).map EarRingNode.v =
        a0.v :: a2.v :: rest.map EarRingNode.v := rfl
    dsimp only; rw [hmk, hmap, hadd.2.1 q, Int.add_assoc, Int.add_comm (triWindQ _ _ _ q),
      ← tp_polyRingWindQ_clipFront pts a0.v a1.v a2.v (rest.map EarRingNode.v) q]
    exact hwind q
  · have hmk : TriMesh.mk rAdd.1.verts rAdd.1.edges rAdd.1.tris = rAdd.1 := rfl
    dsimp only; rw [hmk]
    rcases hbd i hi with hm | hr
    · exact Or.inl (hadd.2.2.1 i _ hm)
    · rcases hr with ⟨h1, h2, h3⟩ | hr2
      · rw [← h2, ← h1]; exact Or.inl (hadd.2.2.2.1 h3 rfl)
      · rcases hr2 with ⟨h1, h2, h3⟩ | hrest
        · rw [← h2, ← h1]; exact Or.inl (hadd.2.2.2.2.1 h3 rfl)
        · exact Or.inr (Or.inr hrest)
private theorem tp_earMeshLoop_partInv (pts : Array Point64) (orig : List Nat) (fuel : Nat)
    (st : EarMeshState) (mOut : TriMesh) (hinv : tp_earPartInv pts orig st)
    (hok : earMeshLoop fuel st = some mOut) :
    mOut.verts = pts ∧ MeshHasBoundaryEdges pts mOut ∧
    ∀ q : PtQ, meshWindQ mOut q = polyRingWindQ pts orig q := by
  induction fuel generalizing st with
  | zero => cases hok
  | succ f ih =>
    cases st with | mk sv se str sring =>
    have hvEq : sv = pts := hinv.1; subst sv
    have h3 : 3 ≤ sring.length := hinv.2.1
    cases sring with
    | nil => cases h3
    | cons n0 r1 => cases r1 with
      | nil => cases h3 with | step h => cases h
      | cons n1 r2 => cases r2 with
        | nil => cases h3 with | step h => cases h with | step h => cases h
        | cons n2 r3 => cases r3 with
          | nil =>
            dsimp only [earMeshLoop] at hok
            by_cases hpos : cross2 pts[n0.v]! pts[n1.v]! pts[n2.v]! > 0
            · rw [ite_eq_left hpos] at hok; have := Option.some.inj hok; subst this
              exact tp_ear_close3_partInv pts orig se str n0 n1 n2 hinv
            · rw [ite_eq_right hpos] at hok; cases hok
          | cons n3 tl =>
            dsimp only [earMeshLoop] at hok
            cases hrot : rotateToEar pts (n0 :: n1 :: n2 :: n3 :: tl).length
                (n0 :: n1 :: n2 :: n3 :: tl) with
            | none => rw [hrot] at hok; cases hok
            | some r' =>
              rw [hrot] at hok
              have hrotSp := tp_rotateToEar_partInv pts orig
                { verts := pts, edges := se, tris := str }
                _ (n0 :: n1 :: n2 :: n3 :: tl) r' (Nat.le_add_left 4 tl.length) hinv hrot
              rcases hrotSp.2 with ⟨a0, a1, a2, rest, rfl, hrest1⟩
              exact ih _
                (tp_ear_clip_partInv pts orig se str a0 a1 a2 rest hrest1 hrotSp.1) hok

public section

/--
  **HEADLINE 1 (`triWindQ_pos_indicator`)**:
  For ANY positively oriented triangle (`cross2 a b c > 0`) and ANY rational point `q : PtQ`:
  1. Unconditionally everywhere on `ℚ²`, `0 ≤ triWindQ a b c q ≤ 1` and
     `strictInTriQ a b c q → triWindQ a b c q = 1`;
  2. Whenever `q` does not lie on any of the three closed edges (`OffTriEdges a b c q`),
     `triWindQ a b c q = if strictInTriQ a b c q then 1 else 0`
     (in particular, `triWindQ a b c q = 1 ↔ strictInTriQ a b c q`).
-/
theorem triWindQ_pos_indicator (a b c : Point64) (q : PtQ) (hpos : cross2 a b c > 0) :
    (0 ≤ triWindQ a b c q ∧ triWindQ a b c q ≤ 1) ∧
    (strictInTriQ a b c q → triWindQ a b c q = 1) ∧
    (OffTriEdges a b c q →
      triWindQ a b c q = (if strictInTriQ a b c q then 1 else 0) ∧
      (triWindQ a b c q = 1 ↔ strictInTriQ a b c q)) := by
  have h := tp_triWind_core a b c q hpos
  refine ⟨h.1, h.2.1, fun hoff => ?_⟩
  have hind := h.2.2 hoff
  refine ⟨hind, ?_⟩
  by_cases hs : strictInTriQ a b c q
  · rw [hind, ite_eq_left hs]; exact ⟨fun _ => hs, fun _ => rfl⟩
  · rw [hind, ite_eq_right hs]; exact ⟨fun h0 => absurd h0 (by decide), fun h => absurd h hs⟩

/--
  **HEADLINE 2 (`earClip_step_winding_partition`)**:
  Removing any vertex `curr = rem[idx]!` between cyclic neighbors `prev` and `next` from a ring
  `rem` of length `≥ 4` conserves exact point-wise winding UNCONDITIONALLY for EVERY `q : PtQ`:
  `polyRingWindQ pts rem q = polyRingWindQ pts (removeIdx rem idx) q + triWindQ prev curr next q`.
-/
theorem earClip_step_winding_partition (pts : Array Point64) (rem : List Nat) (idx : Nat)
    (q : PtQ) (h4 : 4 ≤ rem.length) (hidx : idx < rem.length) :
    polyRingWindQ pts rem q =
      polyRingWindQ pts (removeIdx rem idx) q +
      triWindQ pts[rem[(idx + rem.length - 1) % rem.length]!]!
        pts[rem[idx]!]! pts[rem[(idx + 1) % rem.length]!]! q := by
  have hrm : ∀ (l : List Nat) (k : Nat), removeIdx l k = l.take k ++ l.drop (k + 1) := by
    intro l; unfold removeIdx; induction l with
    | nil => intro k; cases k <;> rfl
    | cons x xs ih =>
      intro k; cases k with
      | zero => rfl
      | succ j =>
        change x :: listEraseIdx xs j = _
        rw [List.take_succ_cons, List.drop_succ_cons, List.cons_append, ih j]
  have hrot_rem : rem = rem.take idx ++ rem[idx]! :: rem.drop (idx + 1) := by
    have h1 := (List.take_append_drop idx rem).symm
    have h2 : rem.drop idx = rem[idx]! :: rem.drop (idx + 1) := by
      rw [getElem!_pos rem idx hidx, List.drop_eq_getElem_cons hidx]
    rw [h2] at h1; exact h1
  let pre := rem.take idx; let suf := rem.drop (idx + 1)
  have hlen_ps : (suf ++ pre).length = rem.length - 1 := by
    rw [List.length_append, List.length_drop, List.length_take, Nat.min_eq_left (Nat.le_of_lt hidx),
      Nat.add_comm, ← Nat.add_sub_assoc (Nat.succ_le_of_lt hidx)]
    exact Nat.add_sub_add_left idx rem.length 1
  have hge3 : 3 ≤ (suf ++ pre).length := by rw [hlen_ps]; exact Nat.le_sub_of_add_le h4
  have hne_ps : suf ++ pre ≠ [] := fun h => by rw [h] at hge3; cases hge3
  rcases List.exists_cons_of_ne_nil hne_ps with ⟨nxt, mid, hsp1⟩
  have hmid_ne : mid ≠ [] := fun h => by
    rw [hsp1, h] at hge3; cases hge3 with | step h => cases h
  rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hmid_ne) with ⟨prv, rmid, hrev⟩
  have hsp : suf ++ pre = nxt :: rmid.reverse ++ [prv] := by
    rw [hsp1]; congr 1
    have := congrArg List.reverse hrev
    rw [List.reverse_reverse, List.reverse_cons] at this; exact this
  have hnxt_eq : nxt = rem[(idx + 1) % rem.length]! := by
    have h0 : (suf ++ pre)[0]! = nxt := by rw [hsp1]; rfl
    rw [← h0]; by_cases hlt : idx + 1 < rem.length
    · rw [Nat.mod_eq_of_lt hlt, getElem!_pos (suf ++ pre) 0 (Nat.lt_of_lt_of_le (d_true rfl) hge3),
        List.getElem_append_left (by rw [List.length_drop]; exact Nat.sub_pos_iff_lt.mpr hlt),
        List.getElem_drop, getElem!_pos rem (idx + 1) hlt]
    · have heq : idx + 1 = rem.length := Nat.le_antisymm hidx (Nat.not_lt.mp hlt)
      have h0p : 0 < pre.length := by
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hidx)]
        exact Nat.lt_of_lt_of_le (d_true rfl) (Nat.le_of_succ_le_succ (heq.symm ▸ h4))
      rw [heq, Nat.mod_self, show suf = [] from List.drop_eq_nil_of_le (Nat.le_of_eq heq.symm),
        List.nil_append, getElem!_pos pre 0 h0p, List.getElem_take,
        getElem!_pos rem 0 (Nat.lt_of_lt_of_le (d_true rfl) h4)]
  have hprv_eq : prv = rem[(idx + rem.length - 1) % rem.length]! := by
    have hlast : (suf ++ pre)[(suf ++ pre).length - 1]! = prv := by
      rw [hsp, List.length_append, List.length_singleton, Nat.add_sub_cancel,
        getElem!_pos _ (nxt :: rmid.reverse).length
          (by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _),
        List.getElem_append_right (Nat.le_refl _)]
      exact List.getElem_singleton _
    rw [← hlast]; cases idx with
    | zero =>
      have hrm1 : rem.length - 1 < rem.length :=
        Nat.sub_lt (Nat.lt_of_lt_of_le (d_true rfl) h4) Nat.zero_lt_one
      have hsp0 : suf ++ pre = suf := List.append_nil suf
      have hspos : 0 < suf.length := hsp0 ▸ Nat.lt_of_lt_of_le (d_true rfl) hge3
      rw [Nat.zero_add, Nat.mod_eq_of_lt hrm1, hsp0,
        getElem!_pos suf (suf.length - 1) (Nat.sub_lt hspos Nat.zero_lt_one),
        List.getElem_drop, getElem!_pos rem (rem.length - 1) hrm1]
      congr 1; rw [List.length_drop, Nat.add_comm 1,
        Nat.sub_add_cancel (Nat.le_sub_of_add_le (Nat.le_trans (d_true rfl) h4))]
    | succ k =>
      have hk : k < rem.length := Nat.lt_trans (Nat.lt_succ_self k) hidx
      have hm : (k + 1 + rem.length - 1) % rem.length = k := by
        rw [Nat.add_right_comm k 1, Nat.add_sub_cancel, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      have hgeS : suf.length ≤ (suf ++ pre).length - 1 := by
        rw [List.length_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hidx),
          Nat.add_sub_assoc (Nat.succ_pos k)]
        exact Nat.le_add_right _ _
      rw [hm, getElem!_pos (suf ++ pre) ((suf ++ pre).length - 1)
          (Nat.sub_lt (Nat.lt_of_lt_of_le (d_true rfl) hge3) Nat.zero_lt_one),
        List.getElem_append_right hgeS, List.getElem_take, getElem!_pos rem k hk]
      congr 1
      rw [List.length_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hidx),
        Nat.add_sub_assoc (Nat.succ_pos k), Nat.add_sub_cancel_left]; rfl
  rw [← hprv_eq, ← hnxt_eq]
  calc polyRingWindQ pts rem q
      = polyRingWindQ pts (pre ++ rem[idx]! :: suf) q := by conv => lhs; rw [hrot_rem]
    _ = polyRingWindQ pts (rem[idx]! :: (suf ++ pre)) q := by
        rw [tp_polyRingWindQ_rot_append]; rfl
    _ = polyRingWindQ pts ((rem[idx]! :: nxt :: rmid.reverse) ++ [prv]) q := by rw [hsp]; rfl
    _ = polyRingWindQ pts (prv :: rem[idx]! :: nxt :: rmid.reverse) q := by
        rw [tp_polyRingWindQ_rot_append]; rfl
    _ = polyRingWindQ pts (prv :: nxt :: rmid.reverse) q +
          triWindQ pts[prv]! pts[rem[idx]!]! pts[nxt]! q :=
        tp_polyRingWindQ_clipFront pts prv rem[idx]! nxt rmid.reverse q
    _ = polyRingWindQ pts ((nxt :: rmid.reverse) ++ [prv]) q + _ := by
        rw [tp_polyRingWindQ_rot1 pts prv (nxt :: rmid.reverse) q (Nat.succ_pos _)]
    _ = polyRingWindQ pts (suf ++ pre) q + _ := by rw [← hsp]
    _ = polyRingWindQ pts (removeIdx rem idx) q + _ := by
        rw [hrm, tp_polyRingWindQ_rot_append pts suf pre]

/--
  **HEADLINE 3 (`flip_preserves_winding_partition`)**:
  Flipping ANY quadrilateral diagonal `(u, v) → (vA, vB)` conserves exact point-wise winding
  UNCONDITIONALLY for EVERY rational point `q : PtQ`, AND guarantees pairwise disjointness of
  open triangle interiors before and after the flip.
-/
theorem flip_preserves_winding_partition (vA u v vB : Point64) (q : PtQ) :
    triWindQ vA u v q + triWindQ vB v u q = triWindQ u vB vA q + triWindQ v vA vB q ∧
    ¬(strictInTriQ vA u v q ∧ strictInTriQ vB v u q) ∧
    ¬(strictInTriQ u vB vA q ∧ strictInTriQ v vA vB q) :=
  ⟨tp_triWindQ_flip_eq vA u v vB q, tp_strictInTriQ_flip_disjoint vA u v vB q⟩

/--
  **HEADLINE 4 (`forceLegalLoop_preserves_winding_and_boundary`)**:
  For ANY valid `TriMesh` `m` (`m.valid`), running `forceLegalLoop m (allLooseEdges m)` empties
  the worklist, preserves `m'.valid`, `m'.verts = m.verts` (zero Steiner points!), `m'.tris.size`,
  `meshArea2`, reaches `locallyDelaunayMesh m'`, preserves `MeshVerticesSubset`, preserves every
  fixed boundary edge verbatim (`MeshHasBoundaryEdges`), and conserves exact point-wise mesh
  winding `meshWindQ m' q = meshWindQ m q` UNCONDITIONALLY for EVERY `q : PtQ`!
-/
theorem forceLegalLoop_preserves_winding_and_boundary (pts : Array Point64) (m : TriMesh)
    (hvalid : m.valid) :
    let (m', st') := forceLegalLoop m (allLooseEdges m)
    st' = [] ∧ m'.valid ∧ m'.verts = m.verts ∧ m'.tris.size = m.tris.size ∧
    meshArea2 m' = meshArea2 m ∧ locallyDelaunayMesh m' ∧
    (MeshVerticesSubset pts m → MeshVerticesSubset pts m') ∧
    (MeshHasBoundaryEdges pts m → MeshHasBoundaryEdges pts m') ∧
    (∀ q : PtQ, meshWindQ m' q = meshWindQ m q) := by
  have hfl := forceLegalLoop_terminates_and_locally_delaunay m hvalid
  have hpr : tp_stepPres m (forceLegalLoop m (allLooseEdges m)).1 :=
    tp_forceLegalLoopFuel_pres _ m (allLooseEdges m)
  generalize forceLegalLoop m (allLooseEdges m) = res at hfl hpr ⊢
  rcases res with ⟨m', st'⟩; dsimp only at hfl hpr ⊢
  refine ⟨hfl.1, hfl.2.1, hpr.1, hfl.2.2.1, hfl.2.2.2.1, hfl.2.2.2.2.2.2,
    fun hsub => ⟨hpr.1.trans hsub.1, fun ti hti => ?_⟩,
    fun hbd i hi => ?_, hpr.2.2.2⟩
  · have htv := hfl.2.1.1 ti hti; rw [hpr.1, hsub.1] at htv; exact ⟨htv.1, htv.2.1, htv.2.2.1⟩
  · rcases hbd i hi with ⟨ej, hej, hfix, hep⟩
    have he := hpr.2.2.1 ej hej hfix
    refine ⟨ej, hpr.2.1.symm ▸ hej, he.2.2.symm ▸ hfix, ?_⟩
    unfold MeshEdge.hasEndpoints; rw [he.1, he.2.1]; exact hep

end

/-! ## 5. Exact Point-Set Partition, Zero Overlaps & Ideal Triangulation Specs -/
private theorem tp_list_sum_nn {α : Type} (l : List α) (f : α → Int) (hnn : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a tl ih =>
    rw [List.foldl_cons, Int.zero_add, tmesh_list_foldl_add_shift]
    exact Int.add_nonneg (hnn a List.mem_cons_self)
      (ih fun x hx => hnn x (List.mem_cons_of_mem a hx))
private theorem tp_list_sum_ge_one {α : Type} (l : List α) (f : α → Int) (hnn : ∀ x ∈ l, 0 ≤ f x)
    (i : Nat) (hi : i < l.length) (h1 : f (l[i]'hi) = 1) :
    1 ≤ l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing i with
  | nil => cases hi
  | cons a tl ih =>
    rw [List.foldl_cons, Int.zero_add, tmesh_list_foldl_add_shift]
    cases i with
    | zero =>
      rw [List.getElem_cons_zero] at h1; rw [h1]
      have h := Int.add_le_add_left
        (tp_list_sum_nn tl f fun x hx => hnn x (List.mem_cons_of_mem a hx)) 1
      rwa [Int.add_zero] at h
    | succ j =>
      have h := Int.add_le_add (hnn a List.mem_cons_self)
        (ih (fun x hx => hnn x (List.mem_cons_of_mem a hx)) j (Nat.lt_of_succ_lt_succ hi) h1)
      rwa [Int.zero_add] at h
private theorem tp_list_sum_ge_two {α : Type} (l : List α) (f : α → Int) (hnn : ∀ x ∈ l, 0 ≤ f x)
    (i j : Nat) (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j)
    (h1 : f (l[i]'hi) = 1) (h2 : f (l[j]'hj) = 1) :
    2 ≤ l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing i j with
  | nil => cases hi
  | cons a tl ih =>
    rw [List.foldl_cons, Int.zero_add, tmesh_list_foldl_add_shift]
    have hnn' := fun x hx => hnn x (List.mem_cons_of_mem a hx)
    cases i with
    | zero => cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        rw [List.getElem_cons_zero] at h1; rw [h1]
        exact Int.add_le_add_left (tp_list_sum_ge_one tl f hnn' j' (Nat.lt_of_succ_lt_succ hj) h2) 1
    | succ i' => cases j with
      | zero =>
        rw [List.getElem_cons_zero] at h2; rw [h2]
        exact Int.add_le_add_left (tp_list_sum_ge_one tl f hnn' i' (Nat.lt_of_succ_lt_succ hi) h1) 1
      | succ j' =>
        have h := Int.add_le_add (hnn a List.mem_cons_self)
          (ih hnn' i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (fun e => hne (congrArg Nat.succ e)) h1 h2)
        rwa [Int.zero_add] at h
private theorem tp_list_sum_exists_one {α : Type} (l : List α) (f : α → Int)
    (h01 : ∀ x ∈ l, f x = 0 ∨ f x = 1) (hsum : l.foldl (fun acc x => acc + f x) 0 = 1) :
    ∃ i, ∃ hi : i < l.length, f (l[i]'hi) = 1 := by
  induction l with
  | nil => cases hsum
  | cons a tl ih =>
    rw [List.foldl_cons, Int.zero_add, tmesh_list_foldl_add_shift] at hsum
    rcases h01 a List.mem_cons_self with h0 | h1
    · rw [h0, Int.zero_add] at hsum
      rcases ih (fun x hx => h01 x (List.mem_cons_of_mem a hx)) hsum with ⟨j, hj, hfj⟩
      exact ⟨j + 1, Nat.succ_lt_succ hj, hfj⟩
    · exact ⟨0, Nat.zero_lt_succ _, h1⟩
private theorem tp_offAllVertexLines_imp_offMeshEdges {pts : Array Point64} {m : TriMesh} {q : PtQ}
    (hsub : MeshVerticesSubset pts m)
    (hpos : ∀ ti, ti < m.tris.size →
      cross2 m.verts[m.tris[ti]!.a]! m.verts[m.tris[ti]!.b]! m.verts[m.tris[ti]!.c]! > 0)
    (hoff : OffAllVertexLines pts q) : OffMeshEdges m q := by
  intro ti hti; have hv := hsub.2 ti hti; have hp := hpos ti hti
  have hneAB : m.tris[ti]!.a ≠ m.tris[ti]!.b := fun e => by
    rw [e, cross2_eq_zero_l] at hp; exact Int.lt_irrefl 0 hp
  have hneBC : m.tris[ti]!.b ≠ m.tris[ti]!.c := fun e => by
    rw [e, cross2_eq_zero_r] at hp; exact Int.lt_irrefl 0 hp
  have hneCA : m.tris[ti]!.c ≠ m.tris[ti]!.a := fun e => by
    rw [e, cross2_eq_zero_mid] at hp; exact Int.lt_irrefl 0 hp
  have hsegF : ∀ i j, i < pts.size → j < pts.size → i ≠ j →
      ptOnClosedSegQ q (triPtQ m.verts[i]!) (triPtQ m.verts[j]!) = false := fun i j hi hj hn => by
    rw [hsub.1]; unfold ptOnClosedSegQ; exact decide_eq_false fun h => hoff i j hi hj hn h.1
  exact ⟨hsegF _ _ hv.1 hv.2.1 hneAB, hsegF _ _ hv.2.1 hv.2.2 hneBC, hsegF _ _ hv.2.2 hv.1 hneCA⟩
private theorem tp_buildEarTriMesh_part (pts : Array Point64) (m0 : TriMesh)
    (hbuild : buildEarTriMesh pts = some m0) :
    m0.verts = pts ∧ MeshVerticesSubset pts m0 ∧ MeshHasBoundaryEdges pts m0 ∧
    ∀ q : PtQ, meshWindQ m0 q = polyRingWindQ pts (List.range pts.size) q := by
  have he2e := triangulateEarAndForceLegal_end_to_end pts m0 hbuild
  unfold buildEarTriMesh buildEarTriMeshRing at hbuild; rw [List.length_range] at hbuild
  by_cases hlt3 : pts.size < 3
  · rw [ite_eq_left hlt3] at hbuild; cases hbuild
  · rw [ite_eq_right hlt3] at hbuild
    have hp := tp_earMeshLoop_partInv pts (List.range pts.size) pts.size _ m0
      (tp_initEarMeshState_partInv pts (Nat.not_lt.mp hlt3)) hbuild
    refine ⟨hp.1, ⟨hp.1, fun ti hti => ?_⟩, hp.2.1, hp.2.2⟩
    have htv := he2e.1.1 ti hti; rw [hp.1] at htv; exact ⟨htv.1, htv.2.1, htv.2.2.1⟩
private theorem tp_mesh_partition_at (pts : Array Point64) (m' : TriMesh) (q : PtQ)
    (hsub : MeshVerticesSubset pts m')
    (hpos : ∀ ti, ti < m'.tris.size →
      cross2 m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]! m'.verts[m'.tris[ti]!.c]! > 0)
    (hwind : meshWindQ m' q = polyRingWindQ pts (List.range pts.size) q) :
    (polyRingWindQ pts (List.range pts.size) q ≤ 1 →
      ∀ ti tj, ti < m'.tris.size → tj < m'.tris.size → ti ≠ tj →
        ¬(strictInTriQ m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]!
            m'.verts[m'.tris[ti]!.c]! q ∧
          strictInTriQ m'.verts[m'.tris[tj]!.a]! m'.verts[m'.tris[tj]!.b]!
            m'.verts[m'.tris[tj]!.c]! q)) ∧
    (polyRingWindQ pts (List.range pts.size) q = 0 →
      ∀ ti, ti < m'.tris.size →
        ¬strictInTriQ m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]!
          m'.verts[m'.tris[ti]!.c]! q) ∧
    ((OffMeshEdges m' q ∨ OffAllVertexLines pts q) →
      (∀ ti, ti < m'.tris.size →
        let t := m'.tris[ti]!
        triWindQ m'.verts[t.a]! m'.verts[t.b]! m'.verts[t.c]! q =
          (if strictInTriQ m'.verts[t.a]! m'.verts[t.b]! m'.verts[t.c]! q then 1 else 0)) ∧
      (polyRingWindQ pts (List.range pts.size) q = 1 →
        ∃ ti, ti < m'.tris.size ∧
          strictInTriQ m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]!
            m'.verts[m'.tris[ti]!.c]! q ∧
          ∀ tj, tj < m'.tris.size →
            strictInTriQ m'.verts[m'.tris[tj]!.a]! m'.verts[m'.tris[tj]!.b]!
              m'.verts[m'.tris[tj]!.c]! q → tj = ti)) := by
  let fT : MeshTri → Int := fun t => triWindQ m'.verts[t.a]! m'.verts[t.b]! m'.verts[t.c]! q
  have hget : ∀ ti, (hti : ti < m'.tris.size) →
      m'.tris.toList[ti]'(by rw [Array.length_toList]; exact hti) = m'.tris[ti]! :=
    fun ti hti => by rw [Array.getElem_toList, getElem!_pos m'.tris ti hti]
  have hnn : ∀ t ∈ m'.tris.toList, 0 ≤ fT t := fun t ht => by
    rcases List.getElem_of_mem ht with ⟨ti, hti, rfl⟩
    rw [hget ti (Array.length_toList ▸ hti)]
    exact (triWindQ_pos_indicator _ _ _ q (hpos ti (Array.length_toList ▸ hti))).1.1
  have hS : m'.tris.toList.foldl (fun acc x => acc + fT x) 0 =
      polyRingWindQ pts (List.range pts.size) q := by rw [Array.foldl_toList]; exact hwind
  have hdisj : polyRingWindQ pts (List.range pts.size) q ≤ 1 →
      ∀ ti tj, ti < m'.tris.size → tj < m'.tris.size → ti ≠ tj →
        ¬(strictInTriQ m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]!
            m'.verts[m'.tris[ti]!.c]! q ∧
          strictInTriQ m'.verts[m'.tris[tj]!.a]! m'.verts[m'.tris[tj]!.b]!
            m'.verts[m'.tris[tj]!.c]! q) := fun hle1 ti tj hti htj hne ⟨h1, h2⟩ => by
    have hge2 := tp_list_sum_ge_two m'.tris.toList fT hnn ti tj
      (by rw [Array.length_toList]; exact hti) (by rw [Array.length_toList]; exact htj) hne
      (by rw [hget ti hti]; exact (triWindQ_pos_indicator _ _ _ q (hpos ti hti)).2.1 h1)
      (by rw [hget tj htj]; exact (triWindQ_pos_indicator _ _ _ q (hpos tj htj)).2.1 h2)
    rw [hS] at hge2; exact absurd (Int.le_trans hge2 hle1) (d_false rfl)
  refine ⟨hdisj, fun h0 ti hti hin => ?_, fun hoffOr => ?_⟩
  · have hge1 := tp_list_sum_ge_one m'.tris.toList fT hnn ti
      (by rw [Array.length_toList]; exact hti)
      (by rw [hget ti hti]; exact (triWindQ_pos_indicator _ _ _ q (hpos ti hti)).2.1 hin)
    rw [hS, h0] at hge1; exact absurd hge1 (d_false rfl)
  · have hoff := hoffOr.elim id (tp_offAllVertexLines_imp_offMeshEdges hsub hpos)
    have hind : ∀ ti, ti < m'.tris.size →
        fT m'.tris[ti]! = if strictInTriQ m'.verts[m'.tris[ti]!.a]!
          m'.verts[m'.tris[ti]!.b]! m'.verts[m'.tris[ti]!.c]! q then 1 else 0 :=
      fun ti hti => ((triWindQ_pos_indicator _ _ _ q (hpos ti hti)).2.2 (hoff ti hti)).1
    refine ⟨hind, fun h1 => ?_⟩
    have h01 : ∀ t ∈ m'.tris.toList, fT t = 0 ∨ fT t = 1 := fun t ht => by
      rcases List.getElem_of_mem ht with ⟨ti, hti, rfl⟩
      have htiA : ti < m'.tris.size := Array.length_toList ▸ hti
      rw [hget ti htiA, hind ti htiA]
      by_cases hp : strictInTriQ m'.verts[m'.tris[ti]!.a]! m'.verts[m'.tris[ti]!.b]!
          m'.verts[m'.tris[ti]!.c]! q
      · rw [ite_eq_left hp]; exact Or.inr rfl
      · rw [ite_eq_right hp]; exact Or.inl rfl
    rcases tp_list_sum_exists_one m'.tris.toList fT h01 (hS.trans h1) with ⟨ti, htiL, hft1⟩
    have hti : ti < m'.tris.size := Array.length_toList ▸ htiL; rw [hget ti hti] at hft1
    have hPti := ((triWindQ_pos_indicator _ _ _ q (hpos ti hti)).2.2 (hoff ti hti)).2.mp hft1
    exact ⟨ti, hti, hPti, fun tj htj hPtj => Classical.byContradiction fun hne =>
      hdisj (h1 ▸ Int.le_refl 1) tj ti htj hti hne ⟨hPtj, hPti⟩⟩

public section

/--
  **HEADLINE 5 (`triangulateEarAndForceLegal_ideal_spec`)**:
  Ideal top-level Constrained Delaunay triangulation specification for ANY polygon `pts` with
  `buildEarTriMesh pts = some m0` (including non-convex L-shape and concave-notch witnesses):
  `st' = [] ∧ IdealTriangulationSpec pts m'` (valid positive mesh, exact area conservation,
  100% local Constrained Delaunay legality, zero Steiner points `MeshVerticesSubset`, exact fixed
  boundary-edge conformity `MeshHasBoundaryEdges`, unconditional exact winding conservation,
  pairwise disjoint open triangle interiors, zero exterior coverage, and exact unique interior
  coverage off mesh edges / vertex lines).
-/
theorem triangulateEarAndForceLegal_ideal_spec (pts : Array Point64) (m0 : TriMesh)
    (hbuild : buildEarTriMesh pts = some m0) :
    let (m', st') := forceLegalLoop m0 (allLooseEdges m0)
    st' = [] ∧ IdealTriangulationSpec pts m' := by
  have he2e := triangulateEarAndForceLegal_end_to_end pts m0 hbuild
  have hp0 := tp_buildEarTriMesh_part pts m0 hbuild
  have hpr : tp_stepPres m0 (forceLegalLoop m0 (allLooseEdges m0)).1 :=
    tp_forceLegalLoopFuel_pres _ m0 (allLooseEdges m0)
  generalize hres : forceLegalLoop m0 (allLooseEdges m0) = res at he2e hpr ⊢
  rcases res with ⟨m', st'⟩; dsimp only at he2e hpr ⊢
  have hst : st' = [] := he2e.2.2.2.1
  have hv' : m'.valid := he2e.2.2.2.2.1
  have hsz' : m'.tris.size = pts.size - 2 := he2e.2.2.2.2.2.1
  have hpos' := he2e.2.2.2.2.2.2.1
  have harea' := he2e.2.2.2.2.2.2.2.1
  have hld' := he2e.2.2.2.2.2.2.2.2.1
  have htri : triangulateEarAndForceLegal pts = some (m', []) := by
    unfold triangulateEarAndForceLegal; rw [hbuild]; dsimp only; rw [hres, hst]
  have hsub' : MeshVerticesSubset pts m' :=
    ⟨hpr.1.trans hp0.1, fun ti hti => by
      have htv := hv'.1 ti hti; rw [hpr.1, hp0.1] at htv; exact ⟨htv.1, htv.2.1, htv.2.2.1⟩⟩
  have hbd' : MeshHasBoundaryEdges pts m' := fun i hi => by
    rcases hp0.2.2.1 i hi with ⟨ej, hej, hfix, hep⟩; have he := hpr.2.2.1 ej hej hfix
    exact ⟨ej, hpr.2.1.symm ▸ hej, he.2.2.symm ▸ hfix,
      by unfold MeshEdge.hasEndpoints; rw [he.1, he.2.1]; exact hep⟩
  have hwind : ∀ q : PtQ, meshWindQ m' q = polyRingWindQ pts (List.range pts.size) q :=
    fun q => (hpr.2.2.2 q).trans (hp0.2.2.2 q)
  exact ⟨hst, htri, hv', hsz', hsub', hbd', hpos', harea', hld', hwind,
    fun q => tp_mesh_partition_at pts m' q hsub' hpos' (hwind q)⟩

/--
  **HEADLINE 6 (`convexPolygon_ideal_triangulation_spec`)**:
  Unconditional ideal Constrained Delaunay triangulation theorem for EVERY strictly convex polygon
  `pts` (`StrictlyConvexPoly pts`, `n ≥ 3`): discharges `buildEarTriMesh pts = some m0`
  automatically and guarantees `∃ m', IdealTriangulationSpec pts m'`.
-/
theorem convexPolygon_ideal_triangulation_spec (pts : Array Point64)
    (hconv : StrictlyConvexPoly pts) :
    ∃ m', IdealTriangulationSpec pts m' := by
  rcases convexPolygon_buildEarTriMesh_some pts hconv with ⟨m0, hbuild⟩
  have h := triangulateEarAndForceLegal_ideal_spec pts m0 hbuild
  generalize forceLegalLoop m0 (allLooseEdges m0) = r at h
  exact ⟨r.1, h.2⟩

end

end LeanQbe.T.Examples.Clipper2.Proofs
