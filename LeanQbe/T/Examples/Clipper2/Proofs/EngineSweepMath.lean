/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import Init.Omega


/-!
  LeanQbe.T.Examples.Clipper2.Proofs.EngineSweepMath: Machine-checked correctness proofs for
  PolyClipping/Clipper2 issues `#24`, `#25`, `#27`, `#28` and the refined E2 (`CheckJoinLeft` /
  `CheckJoinRight`) rounded-crossing Hausdorff bound, complementing
  `LeanQbe.T.Examples.Clipper2.Proofs.EngineMath`.

  Proves:
  1. PolyClipping `#24` (`IsTwistARegion` bounding-box disjointness skip):
     `bboxDisjoint_ring_zero_winding`, `ringBBoxDisjoint_zero_winding`,
     and `bboxDisjoint_no_edge_enters_tri`.
  2. PolyClipping `#25` (`ReuseableDataContainer64` duplicate-attach cycle cloning):
     `dedupMinima_no_shared_vertex` and `dedupMinima_preserves_metadata`.
  3. PolyClipping `#27` (`IsInputTriangleARegion` exact third-unit centroid):
     `div3Floor_spec`, `crossCentroid3_eq_sum`, `centroid3_strictly_inside_triangle`,
     and `issue27_halfUnit_fails_centroid3_succeeds`.
  4. PolyClipping `#28` (`IsValidAelOrder` exact non-crossing side test when `i == 0`):
     `isValidAelOrder_zeroTurn_exactX_all_y` and `issue28_concrete_order`.
  5. Refined E2 (`CheckJoinLeft` / `CheckJoinRight` rounded-crossing Hausdorff bound):
     `checkJoin_roundedCrossing_dist_bound` and
     `checkJoin_identical_edges_rounded_crossing_nonzero_dist`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

public section

/-! ## 1. PolyClipping `#24`: `IsTwistARegion` Bounding-Box Disjointness Skip -/

private theorem edgeWind2_side_identity (a b q2 : Point64) :
    2 * ((b.x - a.x) * (q2.y - 2 * a.y) - (b.y - a.y) * (q2.x - 2 * a.x)) =
      (2 * b.x - q2.x) * (q2.y - 2 * a.y) + (2 * a.x - q2.x) * (2 * b.y - q2.y) := by
  grind

private theorem edgeWind2_zero_of_y_lt (a b q2 : Point64)
    (ha : 2 * a.y < q2.y) (hb : 2 * b.y < q2.y) :
    edgeWind2 a b q2 = 0 := by
  unfold edgeWind2; dsimp only
  split <;> split <;> omega

private theorem edgeWind2_zero_of_y_gt (a b q2 : Point64)
    (ha : 2 * a.y > q2.y) (hb : 2 * b.y > q2.y) :
    edgeWind2 a b q2 = 0 := by
  unfold edgeWind2; dsimp only
  split <;> split <;> omega

private theorem edgeWind2_zero_of_x_gt (a b q2 : Point64)
    (ha : 2 * a.x > q2.x) (hb : 2 * b.x > q2.x) :
    edgeWind2 a b q2 = 0 := by
  unfold edgeWind2; dsimp only
  have hid := edgeWind2_side_identity a b q2
  split
  · next hay =>
    split
    · next hcond =>
      have h1 : 0 ≤ (2 * b.x - q2.x) * (q2.y - 2 * a.y) :=
        Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 < (2 * a.x - q2.x) * (2 * b.y - q2.y) :=
        Int.mul_pos (by omega) (by omega)
      omega
    · rfl
  · next hay =>
    split
    · next hcond =>
      have h1 : (2 * b.x - q2.x) * (q2.y - 2 * a.y) < 0 :=
        Int.mul_neg_of_pos_of_neg (by omega) (by omega)
      have h2 : (2 * a.x - q2.x) * (2 * b.y - q2.y) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    · rfl

private theorem edgeWind2_telescope_of_x_lt (a b q2 : Point64)
    (ha : 2 * a.x < q2.x) (hb : 2 * b.x < q2.x) :
    edgeWind2 a b q2 =
      (if 2 * b.y ≤ q2.y then (0 : Int) else 1) -
      (if 2 * a.y ≤ q2.y then (0 : Int) else 1) := by
  unfold edgeWind2; dsimp only
  have hid := edgeWind2_side_identity a b q2
  by_cases hay : 2 * a.y ≤ q2.y <;> by_cases hby : 2 * b.y ≤ q2.y
  · have hng : ¬ (2 * b.y > q2.y) := by omega
    simp [hay, hby, hng]
  · have h1 : (2 * b.x - q2.x) * (q2.y - 2 * a.y) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    have h2 : (2 * a.x - q2.x) * (2 * b.y - q2.y) < 0 :=
      Int.mul_neg_of_neg_of_pos (by omega) (by omega)
    have hside :
        (b.x - a.x) * (q2.y - 2 * a.y) - (b.y - a.y) * (q2.x - 2 * a.x) < 0 := by omega
    have hgt : 2 * b.y > q2.y := by omega
    simp [hay, hby, hgt, hside]
  · have h1 : 0 < (2 * b.x - q2.x) * (q2.y - 2 * a.y) :=
      Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    have h2 : 0 ≤ (2 * a.x - q2.x) * (2 * b.y - q2.y) :=
      Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hside :
        (b.x - a.x) * (q2.y - 2 * a.y) - (b.y - a.y) * (q2.x - 2 * a.x) > 0 := by omega
    simp only [hay, hby, ↓reduceIte]
    simp; omega
  · simp [hay, hby]

private theorem foldl_range_zero {g : Nat → Int} (n : Nat) (h : ∀ i < n, g i = 0) :
    ∀ k, k ≤ n → (List.range k).foldl (fun acc i => acc + g i) 0 = 0 := by
  intro k hk
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih (by omega), h m (by omega)]
    rfl

private theorem foldl_range_telescope (f : Nat → Int) (n : Nat) :
    ∀ k, k ≤ n →
      (List.range k).foldl (fun acc i => acc + (f ((i + 1) % n) - f i)) 0 =
        f (k % n) - f 0 := by
  intro k hk
  induction k with
  | zero =>
    have h0 : 0 % n = 0 := Nat.zero_mod n
    simp [h0]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih (by omega), Nat.mod_eq_of_lt (by omega : m < n)]
    omega

private theorem list_getElem_bang_mem {ring : List Point64} {i : Nat} (hi : i < ring.length) :
    ring[i]! ∈ ring := by
  rw [getElem!_pos (c := ring) (i := i) hi]
  exact List.getElem_mem hi

/--
  MAIN THEOREM FOR POLYCLIPPING `#24` (`IsTwistARegion` bounding-box disjointness skip):
  For ANY closed ring `ring` whose vertices all lie strictly left of `q2 / 2`, OR all strictly
  right of `q2 / 2`, OR all strictly above `q2 / 2`, OR all strictly below `q2 / 2`, the exact
  rational winding number `ringWind2 ring q2` is identically `0`.
-/
theorem bboxDisjoint_ring_zero_winding (ring : List Point64) (q2 : Point64)
    (hsep :
      (∀ p ∈ ring, 2 * p.x < q2.x) ∨
      (∀ p ∈ ring, 2 * p.x > q2.x) ∨
      (∀ p ∈ ring, 2 * p.y < q2.y) ∨
      (∀ p ∈ ring, 2 * p.y > q2.y)) :
    ringWind2 ring q2 = 0 := by
  unfold ringWind2
  by_cases hn : ring.length = 0
  · simp [hn]
  · have hpos : 0 < ring.length := by omega
    have hne : (ring.length == 0) = false := beq_false_of_ne hn
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rcases hsep with hxlt | hxgt | hylt | hygt
    · -- All vertices strictly left of `q2 / 2`: every edge telescopes via indicator `f`.
      let f : Nat → Int := fun i =>
        if 2 * ring[i]!.y ≤ q2.y then 0 else 1
      have hstep : ∀ k, k ≤ ring.length →
          (List.range k).foldl
            (fun acc i => acc + edgeWind2 ring[i]! ring[(i + 1) % ring.length]! q2) 0 =
          (List.range k).foldl
            (fun acc i => acc + (f ((i + 1) % ring.length) - f i)) 0 := by
        intro k hk
        induction k with
        | zero => rfl
        | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          rw [ih (by omega)]
          have ha : ring[m]! ∈ ring := list_getElem_bang_mem (by omega)
          have hb : ring[(m + 1) % ring.length]! ∈ ring :=
            list_getElem_bang_mem (Nat.mod_lt _ hpos)
          rw [edgeWind2_telescope_of_x_lt _ _ _ (hxlt _ ha) (hxlt _ hb)]
      rw [hstep ring.length (Nat.le_refl _),
          foldl_range_telescope f ring.length ring.length (Nat.le_refl _),
          Nat.mod_self]
      omega
    · refine foldl_range_zero ring.length ?_ ring.length (Nat.le_refl _)
      intro i hi
      exact edgeWind2_zero_of_x_gt _ _ _
        (hxgt _ (list_getElem_bang_mem hi))
        (hxgt _ (list_getElem_bang_mem (Nat.mod_lt _ hpos)))
    · refine foldl_range_zero ring.length ?_ ring.length (Nat.le_refl _)
      intro i hi
      exact edgeWind2_zero_of_y_lt _ _ _
        (hylt _ (list_getElem_bang_mem hi))
        (hylt _ (list_getElem_bang_mem (Nat.mod_lt _ hpos)))
    · refine foldl_range_zero ring.length ?_ ring.length (Nat.le_refl _)
      intro i hi
      exact edgeWind2_zero_of_y_gt _ _ _
        (hygt _ (list_getElem_bang_mem hi))
        (hygt _ (list_getElem_bang_mem (Nat.mod_lt _ hpos)))

/-- Corollary linking `ringBBoxDisjoint` directly to `ringWind2 ring q2 = 0`. -/
theorem ringBBoxDisjoint_zero_winding (ring : List Point64) (l r t b : Int) (q2 : Point64)
    (hdisj : ringBBoxDisjoint ring l r t b = true)
    (hl : 2 * l ≤ q2.x) (hr : q2.x ≤ 2 * r) (ht : 2 * t ≤ q2.y) (hb : q2.y ≤ 2 * b) :
    ringWind2 ring q2 = 0 := by
  unfold ringBBoxDisjoint at hdisj
  simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at hdisj
  apply bboxDisjoint_ring_zero_winding
  rcases hdisj with ((h1 | h2) | h3) | h4
  · exact Or.inl fun p hp => by have := h1 p hp; omega
  · exact Or.inr (Or.inl fun p hp => by have := h2 p hp; omega)
  · exact Or.inr (Or.inr (Or.inl fun p hp => by have := h3 p hp; omega))
  · exact Or.inr (Or.inr (Or.inr fun p hp => by have := h4 p hp; omega))

private theorem rat_add_nonneg_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h1 : 0 + b ≤ a + b := Rat.add_le_add_right.mpr ha
  rw [Rat.zero_add] at h1
  exact Rat.le_trans hb h1

private theorem rat_add_pos_of_nonneg_of_pos {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 < a + b := by
  have hle : b ≤ a + b := by
    have h1 : 0 + b ≤ a + b := Rat.add_le_add_right.mpr ha
    rw [Rat.zero_add] at h1
    exact h1
  by_cases hlt : 0 < a + b
  · exact hlt
  · have hle0 : a + b ≤ 0 := Rat.not_lt.mp hlt
    exact absurd hb (Rat.not_lt.mpr (Rat.le_trans hle hle0))

private theorem rat_convex_lt {u v c s : Rat} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hu : u < c) (hv : v < c) : (1 - s) * u + s * v < c := by
  rw [Rat.lt_iff_sub_pos]
  have heq : c - ((1 - s) * u + s * v) = (1 - s) * (c - u) + s * (c - v) := by grind
  rw [heq]
  have hcu : 0 < c - u := (Rat.lt_iff_sub_pos _ _).mp hu
  have hcv : 0 < c - v := (Rat.lt_iff_sub_pos _ _).mp hv
  have h1s : 0 ≤ 1 - s := (Rat.le_iff_sub_nonneg _ _).mp hs1
  by_cases hsz : s = 0
  · subst hsz
    have : (1 - (0 : Rat)) * (c - u) + (0 : Rat) * (c - v) = c - u := by grind
    rw [this]; exact hcu
  · have hspos : 0 < s := by
      by_cases h : 0 < s
      · exact h
      · have hle : s ≤ 0 := Rat.not_lt.mp h
        exact absurd (Rat.le_antisymm hle hs0) hsz
    exact rat_add_pos_of_nonneg_of_pos
      (Rat.mul_nonneg h1s (Rat.le_of_lt hcu)) (Rat.mul_pos hspos hcv)

private theorem rat_convex_gt {u v c s : Rat} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hu : c < u) (hv : c < v) : c < (1 - s) * u + s * v := by
  rw [Rat.lt_iff_sub_pos]
  have heq : ((1 - s) * u + s * v) - c = (1 - s) * (u - c) + s * (v - c) := by grind
  rw [heq]
  have huc : 0 < u - c := (Rat.lt_iff_sub_pos _ _).mp hu
  have hvc : 0 < v - c := (Rat.lt_iff_sub_pos _ _).mp hv
  have h1s : 0 ≤ 1 - s := (Rat.le_iff_sub_nonneg _ _).mp hs1
  by_cases hsz : s = 0
  · subst hsz
    have : (1 - (0 : Rat)) * (u - c) + (0 : Rat) * (v - c) = u - c := by grind
    rw [this]; exact huc
  · have hspos : 0 < s := by
      by_cases h : 0 < s
      · exact h
      · have hle : s ≤ 0 := Rat.not_lt.mp h
        exact absurd (Rat.le_antisymm hle hs0) hsz
    exact rat_add_pos_of_nonneg_of_pos
      (Rat.mul_nonneg h1s (Rat.le_of_lt huc)) (Rat.mul_pos hspos hvc)

private theorem rat_intCast_lt {a b : Int} (h : a < b) : (a : Rat) < (b : Rat) := by
  rw [Rat.lt_iff_sub_pos]
  have heq : (b : Rat) - (a : Rat) = ((b - a : Int) : Rat) := by rw [Rat.intCast_sub]
  rw [heq]
  exact Rat.intCast_pos.mpr (by omega)

/--
  No-edge-entry theorem for PolyClipping `#24`: if `ringBBoxDisjoint ring l r t b = true`,
  then NO closed edge `(ring[i], ring[(i + 1) % n])` of `ring` contains ANY rational point
  inside the closed bounding box `[l, r] × [t, b]`.
-/
theorem bboxDisjoint_no_edge_enters_tri (ring : List Point64) (l r t b : Int)
    (hdisj : ringBBoxDisjoint ring l r t b = true)
    (i : Nat) (hi : i < ring.length) (s : Rat) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let a := ring[i]!
    let bPt := ring[(i + 1) % ring.length]!
    let p := lerpPtQ a.toPointQ bPt.toPointQ s
    ¬ ((l : Rat) ≤ p.x ∧ p.x ≤ (r : Rat) ∧ (t : Rat) ≤ p.y ∧ p.y ≤ (b : Rat)) := by
  dsimp only
  intro hbox
  have hpos : 0 < ring.length := by omega
  have ha : ring[i]! ∈ ring := list_getElem_bang_mem hi
  have hb : ring[(i + 1) % ring.length]! ∈ ring := list_getElem_bang_mem (Nat.mod_lt _ hpos)
  unfold ringBBoxDisjoint at hdisj
  simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at hdisj
  rcases hbox with ⟨hxl, hxr, hyt, hyb⟩
  dsimp only [lerpPtQ, Point64.toPointQ] at hxl hxr hyt hyb
  rcases hdisj with ((h1 | h2) | h3) | h4
  · have hlt := rat_convex_lt hs0 hs1
      (rat_intCast_lt (h1 _ ha)) (rat_intCast_lt (h1 _ hb))
    exact (Rat.not_lt.mpr hxl) hlt
  · have hgt := rat_convex_gt hs0 hs1
      (rat_intCast_lt (h2 _ ha)) (rat_intCast_lt (h2 _ hb))
    exact (Rat.not_lt.mpr hxr) hgt
  · have hlt := rat_convex_lt hs0 hs1
      (rat_intCast_lt (h3 _ ha)) (rat_intCast_lt (h3 _ hb))
    exact (Rat.not_lt.mpr hyt) hlt
  · have hgt := rat_convex_gt hs0 hs1
      (rat_intCast_lt (h4 _ ha)) (rat_intCast_lt (h4 _ hb))
    exact (Rat.not_lt.mpr hyb) hgt

/-! ## 2. PolyClipping `#25`: `ReuseableDataContainer64` Duplicate-Attach Cycle Cloning -/

private theorem two_mul_tri_div2 (s : Nat) : 2 * (s * (s + 1) / 2) = s * (s + 1) := by
  induction s with
  | zero => rfl
  | succ k ih =>
    have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by grind
    rw [hmul]
    omega

private theorem cantorPair_inj {a1 b1 a2 b2 : Nat}
    (h : cantorPair a1 b1 = cantorPair a2 b2) : a1 = a2 ∧ b1 = b2 := by
  unfold cantorPair at h
  have h1 := two_mul_tri_div2 (a1 + b1)
  have h2 := two_mul_tri_div2 (a2 + b2)
  have hdoub :
      (a1 + b1) * (a1 + b1 + 1) + 2 * b1 = (a2 + b2) * (a2 + b2 + 1) + 2 * b2 := by omega
  have hsum_eq : a1 + b1 = a2 + b2 := by
    by_cases hlt : a1 + b1 < a2 + b2
    · have hle1 : a1 + b1 + 1 ≤ a2 + b2 := by omega
      have hle2 : a1 + b1 + 2 ≤ a2 + b2 + 1 := by omega
      have hprod : (a1 + b1 + 1) * (a1 + b1 + 2) ≤ (a2 + b2) * (a2 + b2 + 1) :=
        Nat.mul_le_mul hle1 hle2
      have hexp :
          (a1 + b1) * (a1 + b1 + 1) + 2 * (a1 + b1) + 2 =
            (a1 + b1 + 1) * (a1 + b1 + 2) := by grind
      omega
    · by_cases hgt : a2 + b2 < a1 + b1
      · have hle1 : a2 + b2 + 1 ≤ a1 + b1 := by omega
        have hle2 : a2 + b2 + 2 ≤ a1 + b1 + 1 := by omega
        have hprod : (a2 + b2 + 1) * (a2 + b2 + 2) ≤ (a1 + b1) * (a1 + b1 + 1) :=
          Nat.mul_le_mul hle1 hle2
        have hexp :
            (a2 + b2) * (a2 + b2 + 1) + 2 * (a2 + b2) + 2 =
              (a2 + b2 + 1) * (a2 + b2 + 2) := by grind
        omega
      · omega
  rw [hsum_eq] at hdoub
  omega

private theorem countMinimaKey_cons (m : MinimaEntry) (l : List MinimaEntry) (c o : Nat) :
    countMinimaKey (m :: l) c o =
      countMinimaKey l c o + (if (m.cycleId == c && m.offset == o) = true then 1 else 0) := by
  unfold countMinimaKey
  rw [List.countP_cons]

private theorem dedupMinimaAux_length (nextFreshId : Nat) (seen ms : List MinimaEntry) :
    (dedupMinimaAux nextFreshId seen ms).length = ms.length := by
  induction ms generalizing seen with
  | nil => rfl
  | cons m rest ih =>
    unfold dedupMinimaAux
    simp only [List.length_cons]
    exact congrArg Nat.succ (ih (m :: seen))

private theorem dedupMinimaAux_getElem (nextFreshId : Nat) (seen ms : List MinimaEntry)
    (i : Nat) (hi : i < ms.length) :
    (dedupMinimaAux nextFreshId seen ms)[i]'(by rw [dedupMinimaAux_length]; exact hi) =
      { ms[i] with
        cycleId := clonedCycleId nextFreshId ms[i].cycleId
          (countMinimaKey seen ms[i].cycleId ms[i].offset +
           countMinimaKey (ms.take i) ms[i].cycleId ms[i].offset) } := by
  induction ms generalizing seen i with
  | nil => simp at hi
  | cons m rest ih =>
    cases i with
    | zero =>
      unfold dedupMinimaAux countMinimaKey
      simp
    | succ k =>
      have hk : k < rest.length := by simp at hi; omega
      have hrec := ih (m :: seen) k hk
      unfold dedupMinimaAux
      simp only [List.getElem_cons_succ]
      rw [hrec]
      have hsum :
          countMinimaKey (m :: seen) rest[k].cycleId rest[k].offset +
            countMinimaKey (rest.take k) rest[k].cycleId rest[k].offset =
          countMinimaKey seen rest[k].cycleId rest[k].offset +
            countMinimaKey ((m :: rest).take (k + 1)) rest[k].cycleId rest[k].offset := by
        simp only [List.take_succ_cons]
        rw [countMinimaKey_cons, countMinimaKey_cons]
        omega
      rw [hsum]

private theorem dedupMinima_getElem (ms : List MinimaEntry) (nextFreshId i : Nat)
    (hi : i < (dedupMinima ms nextFreshId).length) (him : i < ms.length) :
    (dedupMinima ms nextFreshId)[i] =
      { ms[i] with
        cycleId := clonedCycleId nextFreshId ms[i].cycleId
          (countMinimaKey (ms.take i) ms[i].cycleId ms[i].offset) } := by
  have hgi := dedupMinimaAux_getElem nextFreshId [] ms i him
  have hnil : countMinimaKey [] ms[i].cycleId ms[i].offset = 0 := rfl
  rw [hnil, Nat.zero_add] at hgi
  exact hgi

private theorem countMinimaKey_take_lt {ms : List MinimaEntry} {i j : Nat}
    (hij : i < j) (hj : j < ms.length)
    (hcid : ms[i].cycleId = ms[j].cycleId) (hoff : ms[i].offset = ms[j].offset) :
    countMinimaKey (ms.take i) ms[j].cycleId ms[j].offset <
      countMinimaKey (ms.take j) ms[j].cycleId ms[j].offset := by
  induction ms generalizing i j with
  | nil => simp at hj
  | cons m rest ih =>
    cases j with
    | zero => omega
    | succ j' =>
      have hj' : j' < rest.length := by simp at hj; omega
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hcid hoff
        simp only [List.take_zero, List.take_succ_cons, List.getElem_cons_succ]
        rw [countMinimaKey_cons]
        have hzero : countMinimaKey [] rest[j'].cycleId rest[j'].offset = 0 := rfl
        have hmatch :
            (m.cycleId == rest[j'].cycleId && m.offset == rest[j'].offset) = true := by
          simp [hcid, hoff]
        rw [hzero, hmatch]
        simp
      | succ i' =>
        simp only [List.getElem_cons_succ] at hcid hoff ⊢
        simp only [List.take_succ_cons]
        rw [countMinimaKey_cons, countMinimaKey_cons]
        have hlt := ih (by omega : i' < j') hj' hcid hoff
        omega

/--
  MAIN THEOREM 1 FOR POLYCLIPPING `#25`:
  Whenever all input cycle IDs are strictly below `nextFreshId`, NO two distinct entries in
  `dedupMinima ms nextFreshId` can share the same `(cycleId, offset)` vertex identity.
-/
theorem dedupMinima_no_shared_vertex (ms : List MinimaEntry) (nextFreshId : Nat)
    (hfresh : ∀ m ∈ ms, m.cycleId < nextFreshId) :
    ∀ (i j : Nat)
      (hi : i < (dedupMinima ms nextFreshId).length)
      (hj : j < (dedupMinima ms nextFreshId).length),
      i ≠ j →
      ¬ ((dedupMinima ms nextFreshId)[i].cycleId = (dedupMinima ms nextFreshId)[j].cycleId ∧
         (dedupMinima ms nextFreshId)[i].offset = (dedupMinima ms nextFreshId)[j].offset) := by
  have hlt_case :
      ∀ (i j : Nat)
        (hi : i < (dedupMinima ms nextFreshId).length)
        (hj : j < (dedupMinima ms nextFreshId).length),
        i < j →
        ¬ ((dedupMinima ms nextFreshId)[i].cycleId = (dedupMinima ms nextFreshId)[j].cycleId ∧
           (dedupMinima ms nextFreshId)[i].offset = (dedupMinima ms nextFreshId)[j].offset) := by
    intro i j hi hj hij ⟨hcid_eq, hoff_eq⟩
    have hlen : (dedupMinima ms nextFreshId).length = ms.length :=
      dedupMinimaAux_length nextFreshId [] ms
    have him : i < ms.length := by omega
    have hjm : j < ms.length := by omega
    have hgi := dedupMinima_getElem ms nextFreshId i hi him
    have hgj := dedupMinima_getElem ms nextFreshId j hj hjm
    rw [hgi, hgj] at hcid_eq hoff_eq
    dsimp only at hcid_eq hoff_eq
    let occI := countMinimaKey (ms.take i) ms[i].cycleId ms[i].offset
    let occJ := countMinimaKey (ms.take j) ms[j].cycleId ms[j].offset
    have hci_lt : ms[i].cycleId < nextFreshId := hfresh _ (List.getElem_mem him)
    have hcj_lt : ms[j].cycleId < nextFreshId := hfresh _ (List.getElem_mem hjm)
    change clonedCycleId nextFreshId ms[i].cycleId occI =
           clonedCycleId nextFreshId ms[j].cycleId occJ at hcid_eq
    unfold clonedCycleId at hcid_eq
    by_cases hi0 : occI = 0 <;> by_cases hj0 : occJ = 0
    · simp only [hi0, hj0, beq_self_eq_true, ↓reduceIte] at hcid_eq
      have hstrict := countMinimaKey_take_lt hij hjm hcid_eq hoff_eq
      have hi_eq : countMinimaKey (ms.take i) ms[j].cycleId ms[j].offset = occI := by
        dsimp only [occI]; rw [hcid_eq, hoff_eq]
      rw [hi_eq] at hstrict
      change occI < occJ at hstrict
      omega
    · have hjB : (occJ == 0) = false := beq_false_of_ne hj0
      simp only [hi0, hjB, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hcid_eq
      omega
    · have hiB : (occI == 0) = false := beq_false_of_ne hi0
      simp only [hiB, hj0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hcid_eq
      omega
    · have hiB : (occI == 0) = false := beq_false_of_ne hi0
      have hjB : (occJ == 0) = false := beq_false_of_ne hj0
      simp only [hiB, hjB, Bool.false_eq_true, ↓reduceIte] at hcid_eq
      have hcp : cantorPair ms[i].cycleId occI = cantorPair ms[j].cycleId occJ := by omega
      have ⟨hcid_orig, hocc_eq⟩ := cantorPair_inj hcp
      have hstrict := countMinimaKey_take_lt hij hjm hcid_orig hoff_eq
      have hi_eq : countMinimaKey (ms.take i) ms[j].cycleId ms[j].offset = occI := by
        dsimp only [occI]; rw [hcid_orig, hoff_eq]
      rw [hi_eq] at hstrict
      change occI < occJ at hstrict
      omega
  intro i j hi hj hne hboth
  by_cases hij : i < j
  · exact hlt_case i j hi hj hij hboth
  · exact hlt_case j i hj hi (by omega) ⟨hboth.1.symm, hboth.2.symm⟩

/--
  MAIN THEOREM 2 FOR POLYCLIPPING `#25`:
  `dedupMinima` preserves list length and every entry's `offset`, `polytype`, and `isOpen`,
  leaves first occurrences (`occ = 0`) with their original `cycleId`, and maps any two local
  minima of the SAME cycle at the SAME duplicate attachment count `occ` to the SAME cloned
  cycle ID.
-/
theorem dedupMinima_preserves_metadata (ms : List MinimaEntry) (nextFreshId : Nat) :
    (dedupMinima ms nextFreshId).length = ms.length ∧
    (∀ (i : Nat) (hi : i < ms.length) (ho : i < (dedupMinima ms nextFreshId).length),
      (dedupMinima ms nextFreshId)[i].offset = ms[i].offset ∧
      (dedupMinima ms nextFreshId)[i].polytype = ms[i].polytype ∧
      (dedupMinima ms nextFreshId)[i].isOpen = ms[i].isOpen ∧
      (countMinimaKey (ms.take i) ms[i].cycleId ms[i].offset = 0 →
        (dedupMinima ms nextFreshId)[i].cycleId = ms[i].cycleId)) ∧
    (∀ (i j : Nat) (hi : i < ms.length) (hj : j < ms.length)
       (hoi : i < (dedupMinima ms nextFreshId).length)
       (hoj : j < (dedupMinima ms nextFreshId).length),
      ms[i].cycleId = ms[j].cycleId →
      countMinimaKey (ms.take i) ms[i].cycleId ms[i].offset =
        countMinimaKey (ms.take j) ms[j].cycleId ms[j].offset →
      (dedupMinima ms nextFreshId)[i].cycleId = (dedupMinima ms nextFreshId)[j].cycleId) := by
  refine ⟨dedupMinimaAux_length nextFreshId [] ms, ?_, ?_⟩
  · intro i hi ho
    have hgi := dedupMinima_getElem ms nextFreshId i ho hi
    rw [hgi]
    dsimp only
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro hocc0
    rw [hocc0]
    rfl
  · intro i j hi hj hoi hoj hcid hocc
    have hgi := dedupMinima_getElem ms nextFreshId i hoi hi
    have hgj := dedupMinima_getElem ms nextFreshId j hoj hj
    rw [hgi, hgj]
    dsimp only
    rw [hocc, hcid]

/-! ## 3. PolyClipping `#27`: `IsInputTriangleARegion` Exact Third-Unit Centroid -/

/-- Specification of overflow-safe Euclidean division by 3 of `s0 + s1 + s2`. -/
theorem div3Floor_spec (s0 s1 s2 : Int) :
    let (q, r) := div3Floor s0 s1 s2
    s0 + s1 + s2 = 3 * q + r ∧ 0 ≤ r ∧ r < 3 := by
  unfold div3Floor
  dsimp only
  omega

/--
  Exact centroid cross-product identities:
  `crossCentroid3 a b c0 c1 c2` equals BOTH the sum of vertex cross products
  `cross2 a b c0 + cross2 a b c1 + cross2 a b c2` AND the quotient-remainder form
  `3 * cross2 a b ⟨qx, qy, 0⟩ + (b.x - a.x) * ry - (b.y - a.y) * rx`.
-/
theorem crossCentroid3_eq_sum (a b c0 c1 c2 : Point64) :
    let (qx, rx) := div3Floor c0.x c1.x c2.x
    let (qy, ry) := div3Floor c0.y c1.y c2.y
    crossCentroid3 a b c0 c1 c2 =
      cross2 a b c0 + cross2 a b c1 + cross2 a b c2 ∧
    crossCentroid3 a b c0 c1 c2 =
      3 * cross2 a b ⟨qx, qy, 0⟩ + (b.x - a.x) * ry - (b.y - a.y) * rx := by
  have hx := div3Floor_spec c0.x c1.x c2.x
  have hy := div3Floor_spec c0.y c1.y c2.y
  dsimp only at hx hy ⊢
  unfold crossCentroid3 cross2
  constructor <;> grind

/--
  MAIN THEOREM FOR POLYCLIPPING `#27`:
  For ANY non-degenerate triangle `(c0, c1, c2)` (`cross2 c0 c1 c2 ≠ 0`), ALL THREE edge
  cross products against the exact third-unit centroid equal `cross2 c0 c1 c2` — strictly
  nonzero and strictly on the interior side of every triangle edge.
-/
theorem centroid3_strictly_inside_triangle (c0 c1 c2 : Point64)
    (hnd : cross2 c0 c1 c2 ≠ 0) :
    crossCentroid3 c0 c1 c0 c1 c2 = cross2 c0 c1 c2 ∧
    crossCentroid3 c1 c2 c0 c1 c2 = cross2 c0 c1 c2 ∧
    crossCentroid3 c2 c0 c0 c1 c2 = cross2 c0 c1 c2 ∧
    crossCentroid3 c0 c1 c0 c1 c2 ≠ 0 ∧
    crossCentroid3 c1 c2 c0 c1 c2 ≠ 0 ∧
    crossCentroid3 c2 c0 c0 c1 c2 ≠ 0 := by
  have h1 : crossCentroid3 c0 c1 c0 c1 c2 = cross2 c0 c1 c2 := by
    unfold crossCentroid3 cross2; grind
  have h2 : crossCentroid3 c1 c2 c0 c1 c2 = cross2 c0 c1 c2 := by
    unfold crossCentroid3 cross2; grind
  have h3 : crossCentroid3 c2 c0 c0 c1 c2 = cross2 c0 c1 c2 := by
    unfold crossCentroid3 cross2; grind
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩ <;> omega

/--
  Concrete PolyClipping `#27` witness on unit right triangle `[(0,0), (1,0), (0,1)]`:
  the half-unit rounded centroid `(1, 1)` lands ON the scaled hypotenuse `(2,0)-(0,2)`
  (`cross2 = 0`), whereas exact `crossCentroid3` equals `1 ≠ 0` on all three edges.
-/
theorem issue27_halfUnit_fails_centroid3_succeeds :
    let c0 : Point64 := ⟨0, 0, 0⟩
    let c1 : Point64 := ⟨1, 0, 0⟩
    let c2 : Point64 := ⟨0, 1, 0⟩
    roundRat ((2 : Rat) / 3) = 1 ∧
    cross2 ⟨2, 0, 0⟩ ⟨0, 2, 0⟩ ⟨1, 1, 0⟩ = 0 ∧
    crossCentroid3 c0 c1 c0 c1 c2 = 1 ∧
    crossCentroid3 c1 c2 c0 c1 c2 = 1 ∧
    crossCentroid3 c2 c0 c0 c1 c2 = 1 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  have hmk : ((2 : Rat) / 3) = mkRat 2 3 := by
    rw [Rat.mkRat_eq_div]; rfl
  rw [hmk]
  decide

/-! ## 4. PolyClipping `#28`: `IsValidAelOrder` Exact Non-Crossing Side Test (`i == 0`) -/

private theorem rat_ne_zero_of_pos {x : Rat} (hx : 0 < x) : x ≠ 0 := by
  intro hz; rw [hz] at hx; exact Rat.lt_irrefl hx

private theorem rat_intCast_le {a b : Int} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  rw [Rat.le_iff_sub_nonneg]
  have heq : (b : Rat) - (a : Rat) = ((b - a : Int) : Rat) := by rw [Rat.intCast_sub]
  rw [heq]
  exact Rat.intCast_nonneg.mpr (by omega)

/--
  MAIN THEOREM FOR POLYCLIPPING `#28` (`IsValidAelOrder` exact non-crossing side test):
  When `newcomer` is collinear with `resident.top` (`cross2 resident.top newcomer.bot
  newcomer.top = 0`) and `s := cross2 resident.bot resident.top newcomer.bot ≠ 0`, the exact
  rational x-order between `resident` and `newcomer` is strictly constant on the entire
  interval `(resident.top.y, newcomer.bot.y]` and equals the sign of `s` (matching
  `isValidAelOrderZeroTurn`).
-/
theorem isValidAelOrder_zeroTurn_exactX_all_y (resident newcomer : ActiveEdge)
    (hr_dy : resident.top.y < resident.bot.y)
    (hn_dy : newcomer.top.y < newcomer.bot.y)
    (hbot_lo : resident.top.y < newcomer.bot.y)
    (hbot_hi : newcomer.bot.y ≤ resident.bot.y)
    (hzero : cross2 resident.top newcomer.bot newcomer.top = 0)
    (hs_ne : cross2 resident.bot resident.top newcomer.bot ≠ 0) :
    let s := cross2 resident.bot resident.top newcomer.bot
    ∀ y' : Rat, (resident.top.y : Rat) < y' → y' ≤ (newcomer.bot.y : Rat) →
      (exactXQ resident y' < exactXQ newcomer y' ↔ s > 0) ∧
      (exactXQ newcomer y' < exactXQ resident y' ↔ s < 0) ∧
      (isValidAelOrderZeroTurn resident newcomer = true ↔
        exactXQ resident y' < exactXQ newcomer y') ∧
      (isValidAelOrderZeroTurn resident newcomer = false ↔
        exactXQ newcomer y' < exactXQ resident y') := by
  dsimp only
  intro y' hy_lo hy_hi
  have _ : y' ≤ (resident.bot.y : Rat) := Rat.le_trans hy_hi (rat_intCast_le hbot_hi)
  let s : Int := cross2 resident.bot resident.top newcomer.bot
  let dyR : Int := resident.bot.y - resident.top.y
  let dyN : Int := newcomer.bot.y - newcomer.top.y
  let dyNR : Int := newcomer.bot.y - resident.top.y
  have hdyR_pos : (0 : Int) < dyR := by dsimp only [dyR]; omega
  have hdyN_pos : (0 : Int) < dyN := by dsimp only [dyN]; omega
  have hdyNR_pos : (0 : Int) < dyNR := by dsimp only [dyNR]; omega
  have hdyRQ : (0 : Rat) < (dyR : Rat) := Rat.intCast_pos.mpr hdyR_pos
  have hdyNQ : (0 : Rat) < (dyN : Rat) := Rat.intCast_pos.mpr hdyN_pos
  have hdyNRQ : (0 : Rat) < (dyNR : Rat) := Rat.intCast_pos.mpr hdyNR_pos
  have hneR : (dyR : Rat) ≠ 0 := rat_ne_zero_of_pos hdyRQ
  have hneN : (dyN : Rat) ≠ 0 := rat_ne_zero_of_pos hdyNQ
  have hneNR : (dyNR : Rat) ≠ 0 := rat_ne_zero_of_pos hdyNRQ
  -- Anchor `exactXQ resident y'` at `resident.top`.
  have hres_eq :
      exactXQ resident y' =
        (resident.top.x : Rat) +
        ((resident.bot.x - resident.top.x : Int) : Rat) *
          (y' - (resident.top.y : Rat)) / (dyR : Rat) := by
    unfold exactXQ
    dsimp only [dyR] at hneR ⊢
    simp only [Rat.intCast_sub] at hneR ⊢
    grind
  -- Anchor `exactXQ newcomer y'` at `resident.top` using collinearity `hzero`.
  have hzeroQ :
      ((newcomer.bot.x : Rat) - (resident.top.x : Rat)) *
        ((newcomer.top.y : Rat) - (newcomer.bot.y : Rat)) -
      ((newcomer.bot.y : Rat) - (resident.top.y : Rat)) *
        ((newcomer.top.x : Rat) - (newcomer.bot.x : Rat)) = 0 := by
    have h0 : ((cross2 resident.top newcomer.bot newcomer.top : Int) : Rat) = 0 := by
      rw [hzero]; rfl
    unfold cross2 at h0
    simp only [Rat.intCast_sub, Rat.intCast_mul] at h0
    exact h0
  have hnew_eq :
      exactXQ newcomer y' =
        (resident.top.x : Rat) +
        ((newcomer.bot.x - resident.top.x : Int) : Rat) *
          (y' - (resident.top.y : Rat)) / (dyNR : Rat) := by
    unfold exactXQ
    dsimp only [dyN, dyNR] at hneN hneNR ⊢
    simp only [Rat.intCast_sub] at hneN hneNR ⊢
    grind
  -- Exact rational difference `exactXQ newcomer y' - exactXQ resident y'`.
  have hdiff_num :
      ((newcomer.bot.x - resident.top.x : Int) : Rat) * (dyR : Rat) -
      ((resident.bot.x - resident.top.x : Int) : Rat) * (dyNR : Rat) = (s : Rat) := by
    dsimp only [s, dyR, dyNR]; unfold cross2
    simp only [Rat.intCast_sub, Rat.intCast_mul]
    grind
  have hfrac_sub : ∀ (a b d1 d2 : Rat), d1 ≠ 0 → d2 ≠ 0 →
      a / d1 - b / d2 = (a * d2 - b * d1) / (d1 * d2) := by
    intro a b d1 d2 hd1 hd2; grind
  have hdiff :
      exactXQ newcomer y' - exactXQ resident y' =
        ((y' - (resident.top.y : Rat)) * (s : Rat)) / ((dyNR * dyR : Int) : Rat) := by
    rw [hnew_eq, hres_eq]
    have hcancel :
        ((resident.top.x : Rat) +
          ((newcomer.bot.x - resident.top.x : Int) : Rat) *
            (y' - (resident.top.y : Rat)) / (dyNR : Rat)) -
        ((resident.top.x : Rat) +
          ((resident.bot.x - resident.top.x : Int) : Rat) *
            (y' - (resident.top.y : Rat)) / (dyR : Rat)) =
        (((newcomer.bot.x - resident.top.x : Int) : Rat) *
          (y' - (resident.top.y : Rat))) / (dyNR : Rat) -
        (((resident.bot.x - resident.top.x : Int) : Rat) *
          (y' - (resident.top.y : Rat))) / (dyR : Rat) := by grind
    rw [hcancel, hfrac_sub _ _ _ _ hneNR hneR, Rat.intCast_mul]
    congr 1
    rw [← hdiff_num]
    grind
  have hden_pos : (0 : Rat) < ((dyNR * dyR : Int) : Rat) :=
    Rat.intCast_pos.mpr (Int.mul_pos hdyNR_pos hdyR_pos)
  have hden_ne : ((dyNR * dyR : Int) : Rat) ≠ 0 := rat_ne_zero_of_pos hden_pos
  have hdy'_pos : 0 < y' - (resident.top.y : Rat) := (Rat.lt_iff_sub_pos _ _).mp hy_lo
  have hiff_pos : exactXQ resident y' < exactXQ newcomer y' ↔ s > 0 := by
    rw [Rat.lt_iff_sub_pos, hdiff]
    constructor
    · intro hpos
      have hmul :
          0 < (((y' - (resident.top.y : Rat)) * (s : Rat)) / ((dyNR * dyR : Int) : Rat)) *
              ((dyNR * dyR : Int) : Rat) := Rat.mul_pos hpos hden_pos
      rw [Rat.div_mul_cancel hden_ne] at hmul
      by_cases hs : s > 0
      · exact hs
      · have hs_le : (s : Rat) ≤ 0 := rat_intCast_le (by omega)
        have hneg_s : 0 ≤ -(s : Rat) := by
          have := (Rat.le_iff_sub_nonneg _ _).mp hs_le; grind
        have hprod_le : (y' - (resident.top.y : Rat)) * (s : Rat) ≤ 0 := by
          have hnn := Rat.mul_nonneg (Rat.le_of_lt hdy'_pos) hneg_s
          rw [Rat.le_iff_sub_nonneg]
          have : 0 - (y' - (resident.top.y : Rat)) * (s : Rat) =
                 (y' - (resident.top.y : Rat)) * (-(s : Rat)) := by grind
          rw [this]; exact hnn
        exact absurd hmul (Rat.not_lt.mpr hprod_le)
    · intro hs
      rw [Rat.div_def]
      exact Rat.mul_pos (Rat.mul_pos hdy'_pos (Rat.intCast_pos.mpr hs))
        (Rat.inv_pos.mpr hden_pos)
  have hiff_neg : exactXQ newcomer y' < exactXQ resident y' ↔ s < 0 := by
    rw [Rat.lt_iff_sub_pos]
    have hdiff_neg :
        exactXQ resident y' - exactXQ newcomer y' =
          ((y' - (resident.top.y : Rat)) * ((-s : Int) : Rat)) / ((dyNR * dyR : Int) : Rat) := by
      rw [Rat.intCast_neg]
      have : exactXQ resident y' - exactXQ newcomer y' =
             -(exactXQ newcomer y' - exactXQ resident y') := by grind
      rw [this, hdiff, Rat.div_def, Rat.div_def]; grind
    rw [hdiff_neg]
    constructor
    · intro hpos
      have hmul :
          0 < (((y' - (resident.top.y : Rat)) * ((-s : Int) : Rat)) /
                ((dyNR * dyR : Int) : Rat)) * ((dyNR * dyR : Int) : Rat) :=
        Rat.mul_pos hpos hden_pos
      rw [Rat.div_mul_cancel hden_ne] at hmul
      by_cases hs : s < 0
      · exact hs
      · have hns_le : ((-s : Int) : Rat) ≤ 0 := rat_intCast_le (by omega)
        have hpos_s : 0 ≤ -((-s : Int) : Rat) := by
          have := (Rat.le_iff_sub_nonneg _ _).mp hns_le; grind
        have hprod_le : (y' - (resident.top.y : Rat)) * ((-s : Int) : Rat) ≤ 0 := by
          have hnn := Rat.mul_nonneg (Rat.le_of_lt hdy'_pos) hpos_s
          rw [Rat.le_iff_sub_nonneg]
          have : 0 - (y' - (resident.top.y : Rat)) * ((-s : Int) : Rat) =
                 (y' - (resident.top.y : Rat)) * (-((-s : Int) : Rat)) := by grind
          rw [this]; exact hnn
        exact absurd hmul (Rat.not_lt.mpr hprod_le)
    · intro hs
      rw [Rat.div_def]
      exact Rat.mul_pos (Rat.mul_pos hdy'_pos (Rat.intCast_pos.mpr (by omega : 0 < -s)))
        (Rat.inv_pos.mpr hden_pos)
  have hbool : isValidAelOrderZeroTurn resident newcomer = decide (s > 0) := by
    unfold isValidAelOrderZeroTurn
    rw [crossProductSign64_exact, crossProductSign64_exact, hzero]
    have htri0 : triSign 0 = 0 := rfl
    have hnh : resident.isHorizontal = false := by
      unfold ActiveEdge.isHorizontal
      exact beq_false_of_ne (by omega : resident.top.y ≠ resident.bot.y)
    have hts_ne : triSign s ≠ 0 := by
      unfold triSign
      by_cases hp : s > 0 <;> by_cases hn : s < 0 <;> simp [hp, hn] <;> omega
    have hts_neB : (triSign s != 0) = true := bne_iff_ne.mpr hts_ne
    have hts_gt : decide (triSign s > 0) = decide (s > 0) := by
      unfold triSign
      by_cases hp : s > 0 <;> by_cases hn : s < 0 <;> simp [hp, hn] <;> omega
    change (if (triSign 0 == 0 && !resident.isHorizontal && (triSign s != 0)) = true then
              decide (triSign s > 0) else false) = decide (s > 0)
    rw [htri0, hnh, hts_neB]
    simp [hts_gt]
  refine ⟨hiff_pos, hiff_neg, ?_, ?_⟩
  · rw [hbool, decide_eq_true_eq]; exact hiff_pos.symm
  · rw [hbool, decide_eq_false_iff_not, hiff_neg]
    dsimp only [s] at hs_ne ⊢
    omega

/--
  Concrete verification on PolyClipping `#28`'s `resident = (6,8)->(9,1)` and
  `newcomer = (7,5)->(8,3)`: `cross2 = 0`, `s = -2 < 0`, `isValidAelOrderZeroTurn = false`,
  and `exactX newcomer 5 = 7 < 51/7 = exactX resident 5`.
-/
theorem issue28_concrete_order :
    let resident : ActiveEdge := ⟨⟨6, 8, 0⟩, ⟨9, 1, 0⟩, 7⟩
    let newcomer : ActiveEdge := ⟨⟨7, 5, 0⟩, ⟨8, 3, 0⟩, 7⟩
    cross2 resident.top newcomer.bot newcomer.top = 0 ∧
    cross2 resident.bot resident.top newcomer.bot < 0 ∧
    isValidAelOrderZeroTurn resident newcomer = false ∧
    exactX newcomer 5 < exactX resident 5 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  unfold exactX
  dsimp only
  rw [Rat.lt_iff_sub_pos]
  have hsub :
      (((6 : Int) : Rat) + (((9 - 6) * (8 - 5) : Int) : Rat) / ((8 - 1 : Int) : Rat)) -
      (((7 : Int) : Rat) + (((8 - 7) * (5 - 5) : Int) : Rat) / ((5 - 3 : Int) : Rat)) =
      ((2 : Int) : Rat) * ((7 : Int) : Rat)⁻¹ := by
    rw [Rat.div_def, Rat.div_def]; grind
  rw [hsub]
  exact Rat.mul_pos (Rat.intCast_pos.mpr (by omega))
    (Rat.inv_pos.mpr (Rat.intCast_pos.mpr (by omega)))

/-! ## 5. Refined E2 (`CheckJoinLeft` / `CheckJoinRight` Rounded-Crossing Hausdorff Bound) -/

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hlt : x < 0 := Rat.not_le.mp hx
    have hnx : 0 ≤ -x := by
      have hpos := (Rat.lt_iff_sub_pos _ _).mp hlt
      have heq : (0 : Rat) - x = -x := by grind
      rw [heq] at hpos
      exact Rat.le_of_lt hpos
    have heq : x * x = (-x) * (-x) := by grind
    rw [heq]
    exact Rat.mul_nonneg hnx hnx

private theorem rat_inv_nonneg_of_nonneg {x : Rat} (hx : 0 ≤ x) : 0 ≤ x⁻¹ := by
  by_cases h0 : x = 0
  · subst h0; rw [Rat.inv_zero]; exact Rat.le_refl
  · have hpos : 0 < x := by
      by_cases hlt : 0 < x
      · exact hlt
      · exact absurd (Rat.le_antisymm (Rat.not_lt.mp hlt) hx) h0
    exact Rat.le_of_lt (Rat.inv_pos.mpr hpos)

private theorem perpDistSqQ_nonneg (p a b : PointQ) : 0 ≤ perpDistSqQ p a b := by
  unfold perpDistSqQ
  rw [Rat.div_def]
  exact Rat.mul_nonneg (rat_sq_nonneg _)
    (rat_inv_nonneg_of_nonneg (rat_add_nonneg_of_nonneg (rat_sq_nonneg _) (rat_sq_nonneg _)))

/--
  MAIN THEOREM FOR REFINED E2 (`CheckJoinLeft` / `CheckJoinRight` Hausdorff bound):
  Because `adjTop` lies trivially on the line `(adjBot, adjTop)`, for ANY rounded crossing `pt`
  and ANY convex parameter `t ∈ [0, 1]`, the interpolated point `p(t) = (1 - t)·pt + t·adjTop`
  satisfies:
    `perpDistSqQ p(t) adjBot adjTop = (1 - t)^2 * perpDistSqQ pt adjBot adjTop`
    `≤ perpDistSqQ pt adjBot adjTop ≤ τSq`.
  Hence bounding `perpDistSqQ pt adjBot adjTop ≤ τSq` at `pt` bounds the entire merged edge.
-/
theorem checkJoin_roundedCrossing_dist_bound
    (pt adjBot adjTop : PointQ) (t τSq : Rat)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hpt : perpDistSqQ pt adjBot adjTop ≤ τSq) :
    perpDistSqQ (lerpPtQ pt adjTop t) adjBot adjTop =
      (1 - t) * (1 - t) * perpDistSqQ pt adjBot adjTop ∧
    perpDistSqQ (lerpPtQ pt adjTop t) adjBot adjTop ≤ perpDistSqQ pt adjBot adjTop ∧
    perpDistSqQ (lerpPtQ pt adjTop t) adjBot adjTop ≤ τSq := by
  have hcross :
      crossQ adjBot adjTop (lerpPtQ pt adjTop t) = (1 - t) * crossQ adjBot adjTop pt := by
    unfold crossQ lerpPtQ
    grind
  have hscale :
      perpDistSqQ (lerpPtQ pt adjTop t) adjBot adjTop =
        (1 - t) * (1 - t) * perpDistSqQ pt adjBot adjTop := by
    unfold perpDistSqQ
    rw [hcross, Rat.div_def, Rat.div_def]
    grind
  have hle_pt :
      perpDistSqQ (lerpPtQ pt adjTop t) adjBot adjTop ≤ perpDistSqQ pt adjBot adjTop := by
    rw [hscale, Rat.le_iff_sub_nonneg]
    have hfac :
        perpDistSqQ pt adjBot adjTop - (1 - t) * (1 - t) * perpDistSqQ pt adjBot adjTop =
          (t * (2 - t)) * perpDistSqQ pt adjBot adjTop := by grind
    rw [hfac]
    have h2t : 0 ≤ 2 - t := by
      have h1t : 0 ≤ 1 - t := (Rat.le_iff_sub_nonneg _ _).mp ht1
      have h2eq : (2 : Rat) - t = 1 + (1 - t) := by grind
      rw [h2eq]
      exact rat_add_nonneg_of_nonneg (by decide : (0 : Rat) ≤ 1) h1t
    exact Rat.mul_nonneg (Rat.mul_nonneg ht0 h2t) (perpDistSqQ_nonneg pt adjBot adjTop)
  exact ⟨hscale, hle_pt, Rat.le_trans hle_pt hpt⟩

/--
  Concrete E2 witness from `Polygons.txt`: literally identical edges `(650,500) -> (700,100)`
  after grid rounding of crossing `pt = (665, 378)` have `cross2 = -100 ≠ 0` (so zero-tolerance
  `canJoinCollinearEdges` rejects them!), yet exact squared perpendicular distance is only
  `4 / 65 > 0` (`≈ 0.0615`, well below sub-pixel rounding tolerance).
-/
theorem checkJoin_identical_edges_rounded_crossing_nonzero_dist :
    let adjBot : Point64 := ⟨650, 500, 0⟩
    let adjTop : Point64 := ⟨700, 100, 0⟩
    let pt     : Point64 := ⟨665, 378, 0⟩
    let e      : ActiveEdge := ⟨pt, adjTop, 665⟩
    let adj    : ActiveEdge := ⟨adjBot, adjTop, 665⟩
    cross2 adjBot adjTop pt ≠ 0 ∧
    canJoinCollinearEdges e adj pt = false ∧
    perpDistSqQ pt.toPointQ adjBot.toPointQ adjTop.toPointQ = (4 : Rat) / 65 ∧
    perpDistSqQ pt.toPointQ adjBot.toPointQ adjTop.toPointQ > 0 := by
  have hdist :
      perpDistSqQ (⟨665, 378, 0⟩ : Point64).toPointQ
        (⟨650, 500, 0⟩ : Point64).toPointQ
        (⟨700, 100, 0⟩ : Point64).toPointQ = (4 : Rat) / 65 := by
    unfold perpDistSqQ crossQ Point64.toPointQ
    dsimp only
    rw [Rat.div_def, Rat.div_def]
    grind
  refine ⟨by decide, by decide, hdist, ?_⟩
  rw [hdist]
  show (0 : Rat) < (4 : Rat) / 65
  rw [Rat.lt_iff_sub_pos]
  have hsub : (4 : Rat) / 65 - 0 = ((4 : Int) : Rat) * ((65 : Int) : Rat)⁻¹ := by
    rw [Rat.div_def]; grind
  rw [hsub]
  exact Rat.mul_pos (Rat.intCast_pos.mpr (by omega))
    (Rat.inv_pos.mpr (Rat.intCast_pos.mpr (by omega)))

end

end LeanQbe.T.Examples.Clipper2.Proofs
