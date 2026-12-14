/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import Init.Omega

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.CorePipMath: Machine-checked `PointInPolygon` correctness
  proofs for `LeanQbe.T.Examples.Clipper2.Ref.Core` (complementing
  `LeanQbe.T.Examples.Clipper2.Proofs.CoreMath`).
  Pure Lean 4 (`Init` only), zero `sorry`s, zero extra axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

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
  simp only [hs, g0, show ¬(4 < 3) by omega, ↓reduceIte,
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
    unfold crossProductSignQ
    dsimp only [a, d, pt]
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
      exact Rat.mul_pos (Rat.intCast_pos.mpr (by omega))
        (Rat.inv_pos.mpr (Rat.intCast_pos.mpr (by omega)))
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
    have hi : i = polygon.size := by omega
    subst hi
    unfold findFirstNotY64
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨Nat.le_refl _, fun j h1 h2 => by omega, fun h => False.elim h⟩
  | succ k ih =>
    intro hle
    have hlt : i < polygon.size := by omega
    unfold findFirstNotY64
    simp only [hlt, ↓reduceDIte]
    by_cases hy : polygon[i].y = pt.y
    · simp only [hy, beq_self_eq_true, ↓reduceIte]
      have ⟨h1, h2, h3⟩ := ih (i + 1) (by omega) (by omega)
      refine ⟨h1, ?_, h3⟩
      intro j hji hjf
      by_cases hjeq : j = i
      · subst hjeq; rw [getElem!_pos (c := polygon) (i := j) hlt]; exact hy
      · exact h2 j (by omega) hjf
    · have hne : (polygon[i].y == pt.y) = false := beq_false_of_ne hy
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, fun j h1 h2 => by omega, ?_⟩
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
  have hcross_sign : crossProductSign64 prev curr pt = triSign (cross2 prev curr pt) :=
    crossProductSign64_exact prev curr pt
  have hcross_eq_y :
      prev.y = pt.y → cross2 prev curr pt = (pt.y - curr.y) * (pt.x - prev.x) := by
    intro h; unfold cross2; rw [h]; grind
  have hleft_sign : pt.x < curr.x → pt.x < prev.x →
      (isAbove = true → cross2 prev curr pt > 0) ∧
      (isAbove = false → cross2 prev curr pt < 0) := by
    intro h1 h2
    unfold cross2
    constructor
    · intro ht
      simp only [ht, ↓reduceIte] at hprev hcurr
      have hdecomp :
          (curr.x - prev.x) * (pt.y - curr.y) - (curr.y - prev.y) * (pt.x - curr.x) =
          (curr.x - pt.x) * (pt.y - prev.y) + (prev.x - pt.x) * (curr.y - pt.y) := by
        grind
      rw [hdecomp]
      have t1 : 0 ≤ (curr.x - pt.x) * (pt.y - prev.y) :=
        Int.mul_nonneg (by omega) (by omega)
      have t2 : 0 < (prev.x - pt.x) * (curr.y - pt.y) :=
        Int.mul_pos (by omega) (by omega)
      omega
    · intro hf
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hprev hcurr
      have hdecomp :
          (curr.x - prev.x) * (pt.y - curr.y) - (curr.y - prev.y) * (pt.x - curr.x) =
          -((curr.x - pt.x) * (prev.y - pt.y) + (prev.x - pt.x) * (pt.y - curr.y)) := by
        grind
      rw [hdecomp]
      have t1 : 0 ≤ (curr.x - pt.x) * (prev.y - pt.y) :=
        Int.mul_nonneg (by omega) (by omega)
      have t2 : 0 < (prev.x - pt.x) * (pt.y - curr.y) :=
        Int.mul_pos (by omega) (by omega)
      omega
  have hright_sign : pt.x > prev.x → pt.x > curr.x →
      (isAbove = true → cross2 prev curr pt < 0) ∧
      (isAbove = false → cross2 prev curr pt > 0) := by
    intro h1 h2
    unfold cross2
    constructor
    · intro ht
      simp only [ht, ↓reduceIte] at hprev hcurr
      have hdecomp :
          (curr.x - prev.x) * (pt.y - curr.y) - (curr.y - prev.y) * (pt.x - curr.x) =
          -((pt.x - curr.x) * (pt.y - prev.y) + (pt.x - prev.x) * (curr.y - pt.y)) := by
        grind
      rw [hdecomp]
      have t1 : 0 ≤ (pt.x - curr.x) * (pt.y - prev.y) :=
        Int.mul_nonneg (by omega) (by omega)
      have t2 : 0 < (pt.x - prev.x) * (curr.y - pt.y) :=
        Int.mul_pos (by omega) (by omega)
      omega
    · intro hf
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hprev hcurr
      have hdecomp :
          (curr.x - prev.x) * (pt.y - curr.y) - (curr.y - prev.y) * (pt.x - curr.x) =
          (pt.x - curr.x) * (prev.y - pt.y) + (pt.x - prev.x) * (pt.y - curr.y) := by
        grind
      rw [hdecomp]
      have t1 : 0 ≤ (pt.x - curr.x) * (prev.y - pt.y) :=
        Int.mul_nonneg (by omega) (by omega)
      have t2 : 0 < (pt.x - prev.x) * (pt.y - curr.y) :=
        Int.mul_pos (by omega) (by omega)
      omega
  constructor
  · unfold pointOnSeg
    cases isAbove
    · simp only [Bool.false_eq_true, ↓reduceIte] at hprev hcurr
      constructor
      · intro h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        have ⟨⟨⟨⟨hc0, hx1⟩, hx2⟩, hy1⟩, hy2⟩ := h
        refine ⟨?_, ?_, hc0⟩ <;> simp <;> omega
      · intro ⟨hnl, hnr, hc0⟩
        have hbox_x : min prev.x curr.x ≤ pt.x ∧ pt.x ≤ max prev.x curr.x :=
          Classical.byContradiction fun hnot => by
            have hcase :
                (pt.x < prev.x ∧ pt.x < curr.x) ∨ (pt.x > prev.x ∧ pt.x > curr.x) := by
              omega
            rcases hcase with ⟨a, b⟩ | ⟨a, b⟩
            · have := (hleft_sign b a).2 rfl; omega
            · have := (hright_sign a b).2 rfl; omega
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hc0, hbox_x.1⟩, hbox_x.2⟩, by omega⟩, by omega⟩
    · simp only [↓reduceIte] at hprev hcurr
      constructor
      · intro h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        have ⟨⟨⟨⟨hc0, hx1⟩, hx2⟩, hy1⟩, hy2⟩ := h
        refine ⟨?_, ?_, hc0⟩ <;> simp <;> omega
      · intro ⟨hnl, hnr, hc0⟩
        have hbox_x : min prev.x curr.x ≤ pt.x ∧ pt.x ≤ max prev.x curr.x :=
          Classical.byContradiction fun hnot => by
            have hcase :
                (pt.x < prev.x ∧ pt.x < curr.x) ∨ (pt.x > prev.x ∧ pt.x > curr.x) := by
              omega
            rcases hcase with ⟨a, b⟩ | ⟨a, b⟩
            · have := (hleft_sign b a).1 rfl; omega
            · have := (hright_sign a b).1 rfl; omega
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hc0, hbox_x.1⟩, hbox_x.2⟩, by omega⟩, by omega⟩
  · intro hnotOn
    have hc_ne : cross2 prev curr pt ≠ 0 := by
      intro hc0
      by_cases hl : pt.x < curr.x ∧ pt.x < prev.x
      · cases isAbove
        · have := (hleft_sign hl.1 hl.2).2 rfl; omega
        · have := (hleft_sign hl.1 hl.2).1 rfl; omega
      · by_cases hr : pt.x > prev.x ∧ pt.x > curr.x
        · cases isAbove
          · have := (hright_sign hr.1 hr.2).2 rfl; omega
          · have := (hright_sign hr.1 hr.2).1 rfl; omega
        · unfold pointOnSeg at hnotOn
          cases isAbove <;> simp only [↓reduceIte, Bool.false_eq_true] at hprev hcurr
          · have : (cross2 prev curr pt == 0 &&
                    min prev.x curr.x ≤ pt.x && pt.x ≤ max prev.x curr.x &&
                    min prev.y curr.y ≤ pt.y && pt.y ≤ max prev.y curr.y) = true := by
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              exact ⟨⟨⟨⟨hc0, by omega⟩, by omega⟩, by omega⟩, by omega⟩
            rw [this] at hnotOn; contradiction
          · have : (cross2 prev curr pt == 0 &&
                    min prev.x curr.x ≤ pt.x && pt.x ≤ max prev.x curr.x &&
                    min prev.y curr.y ≤ pt.y && pt.y ≤ max prev.y curr.y) = true := by
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              exact ⟨⟨⟨⟨hc0, by omega⟩, by omega⟩, by omega⟩, by omega⟩
            rw [this] at hnotOn; contradiction
    have htoggle :
        (if pt.x < curr.x && pt.x < prev.x then false
         else if pt.x > prev.x && pt.x > curr.x then true
         else decide (crossProductSign64 prev curr pt < 0) == isAbove) =
        (if isAbove then decide (cross2 prev curr pt < 0)
         else decide (cross2 prev curr pt > 0)) := by
      rw [hcross_sign]
      unfold triSign
      by_cases hl : pt.x < curr.x ∧ pt.x < prev.x
      · have hlb : (pt.x < curr.x && pt.x < prev.x) = true := by simp [hl.1, hl.2]
        simp only [hlb, ↓reduceIte]
        cases isAbove
        · have := (hleft_sign hl.1 hl.2).2 rfl; simp; omega
        · have := (hleft_sign hl.1 hl.2).1 rfl; simp; omega
      · have hlb : (pt.x < curr.x && pt.x < prev.x) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hlb, Bool.false_eq_true, ↓reduceIte]
        by_cases hr : pt.x > prev.x ∧ pt.x > curr.x
        · have hrb : (pt.x > prev.x && pt.x > curr.x) = true := by simp [hr.1, hr.2]
          simp only [hrb, ↓reduceIte]
          cases isAbove
          · have := (hright_sign hr.1 hr.2).2 rfl; simp; omega
          · have := (hright_sign hr.1 hr.2).1 rfl; simp; omega
        · have hrb : (pt.x > prev.x && pt.x > curr.x) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          simp only [hrb, Bool.false_eq_true, ↓reduceIte]
          by_cases hc1 : cross2 prev curr pt > 0 <;>
          by_cases hc2 : cross2 prev curr pt < 0 <;>
            cases isAbove <;> simp [hc1, hc2] <;> omega
    dsimp only
    rw [htoggle]
    unfold effParity edgeCrossesLeftRay
    cases isAbove
    · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte,
                 Bool.xor_false] at hprev hcurr ⊢
      have h1 : ¬ prev.y < pt.y := by omega
      have h2 : curr.y < pt.y := hcurr
      simp [h1, h2]
    · simp only [↓reduceIte, Bool.true_and] at hprev hcurr ⊢
      by_cases hpEq : prev.y = pt.y
      · have h1 : ¬ prev.y < pt.y := by omega
        have h2 : ¬ curr.y < pt.y := by omega
        simp only [hpEq, beq_self_eq_true, ↓reduceIte, h2, decide_false]
        have hc := hcross_eq_y hpEq
        have hiff : cross2 prev curr pt < 0 ↔ prev.x < pt.x := by
          rw [hc]
          have hneg : pt.y - curr.y < 0 := by omega
          constructor
          · intro hlt
            exact Classical.byContradiction fun hge => by
              have : 0 ≤ (pt.y - curr.y) * (pt.x - prev.x) :=
                Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
              omega
          · intro hlt
            exact Int.mul_neg_of_neg_of_pos hneg (by omega)
        have hdec : decide (cross2 prev curr pt < 0) = decide (prev.x < pt.x) :=
          Bool.eq_iff_iff.mpr (by simpa using hiff)
        rw [hdec]; simp
      · have h1 : prev.y < pt.y := by omega
        have h2 : ¬ curr.y < pt.y := by omega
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
  have hcross : cross2 prev curr pt = (curr.y - prev.y) * (curr.x - pt.x) := by
    unfold cross2; rw [hcurr]; grind
  constructor
  · unfold pointOnSeg
    constructor
    · intro h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have ⟨⟨⟨⟨hc0, hx1⟩, hx2⟩, hy1⟩, hy2⟩ := h
      rw [hcross] at hc0
      rcases Int.mul_eq_zero.mp hc0 with hy0 | hx0
      · have hpeq : curr.y = prev.y := by omega
        by_cases hcx : curr.x = pt.x
        · exact Or.inl hcx
        · have hpx : prev.x ≠ pt.x := hprev_ne_pt (by omega)
          refine Or.inr ⟨hpeq, ?_⟩
          intro heq
          by_cases h1 : pt.x < prev.x
          · have h2 : pt.x < curr.x := heq.mp h1; omega
          · have h2 : ¬ pt.x < curr.x := fun h => h1 (heq.mpr h); omega
      · exact Or.inl (by omega)
    · intro h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      rcases h with hcx | ⟨hpeq, hbet⟩
      · rw [hcross, hcx, hcurr]
        refine ⟨⟨⟨⟨by simp, by omega⟩, by omega⟩, by omega⟩, by omega⟩
      · rw [hcross, hcurr]
        rw [hcurr] at hpeq
        have h1 : pt.y - prev.y = 0 := by omega
        rw [h1]
        by_cases ha : pt.x < prev.x <;> by_cases hb : pt.x < curr.x
        · exact absurd (propext (iff_of_true ha hb)) hbet
        · refine ⟨⟨⟨⟨by simp, by omega⟩, by omega⟩, by omega⟩, by omega⟩
        · refine ⟨⟨⟨⟨by simp, by omega⟩, by omega⟩, by omega⟩, by omega⟩
        · exact absurd (propext (iff_of_false ha hb)) hbet
  · intro hnotOn
    have hcx_ne : curr.x ≠ pt.x := by
      intro hcx
      have : pointOnSeg pt prev curr = true := by
        unfold pointOnSeg; rw [hcross, hcx, hcurr]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨⟨⟨by simp, by omega⟩, by omega⟩, by omega⟩, by omega⟩
      rw [this] at hnotOn; contradiction
    unfold effParity edgeCrossesLeftRay
    cases isAbove
    · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte,
                 Bool.xor_false] at hprev ⊢
      have h1 : ¬ prev.y < pt.y := by omega
      have h2 : ¬ curr.y < pt.y := by omega
      simp [h1, h2]
    · simp only [↓reduceIte, Bool.true_and, hcurr, beq_self_eq_true] at hprev ⊢
      by_cases hpEq : prev.y = pt.y
      · have h1 : ¬ prev.y < pt.y := by omega
        have h2 : ¬ curr.y < pt.y := by omega
        simp only [hpEq, beq_self_eq_true, ↓reduceIte]
        have hpx_ne := hprev_ne_pt hpEq
        have hsame : (prev.x < pt.x) ↔ (curr.x < pt.x) :=
          Classical.byContradiction fun hdiff => by
            have : pointOnSeg pt prev curr = true := by
              unfold pointOnSeg; rw [hcross, hpEq, hcurr]
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              exact ⟨⟨⟨⟨by simp, by omega⟩, by omega⟩, by omega⟩, by omega⟩
            rw [this] at hnotOn; contradiction
        have hdec : decide (prev.x < pt.x) = decide (curr.x < pt.x) :=
          Bool.eq_iff_iff.mpr (by simpa using hsame)
        rw [hdec]; simp
      · have h1 : prev.y < pt.y := by omega
        have h2 : ¬ curr.y < pt.y := by omega
        have hneB : (prev.y == pt.y) = false := beq_false_of_ne hpEq
        simp only [hneB, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, h1, decide_true]
        have hiff : cross2 prev curr pt < 0 ↔ curr.x < pt.x := by
          rw [hcross, hcurr]
          have hpos : pt.y - prev.y > 0 := by omega
          constructor
          · intro hlt
            by_cases hcx : curr.x < pt.x
            · exact hcx
            · have : 0 ≤ (pt.y - prev.y) * (curr.x - pt.x) :=
                Int.mul_nonneg (by omega) (by omega)
              omega
          · intro hlt
            exact Int.mul_neg_of_pos_of_neg hpos (by omega)
        exact Bool.eq_iff_iff.mpr (by simpa using hiff.symm)

private theorem pip_same_side_step (pt prev curr : Point64) (isAbove : Bool)
    (hprev : if isAbove then prev.y ≤ pt.y else prev.y ≥ pt.y)
    (hcurr : if isAbove then curr.y < pt.y else curr.y > pt.y)
    (hprev_ne_pt : prev.y = pt.y → prev.x ≠ pt.x) :
    pointOnSeg pt prev curr = false ∧
    (effParity pt prev isAbove ^^ effParity pt curr isAbove) =
      edgeCrossesLeftRay pt prev curr := by
  constructor
  · unfold pointOnSeg
    cases isAbove <;> simp only [↓reduceIte, Bool.false_eq_true] at hprev hcurr
    · by_cases hp : prev.y = pt.y
      · have hpx := hprev_ne_pt hp
        have hc : cross2 prev curr pt ≠ 0 := by
          unfold cross2; rw [hp]
          have hEq :
              (curr.x - prev.x) * (pt.y - curr.y) - (curr.y - pt.y) * (pt.x - curr.x) =
              (pt.y - curr.y) * (pt.x - prev.x) := by grind
          rw [hEq]; intro hz
          rcases Int.mul_eq_zero.mp hz with h1 | h2 <;> omega
        simp [beq_false_of_ne hc]
      · have : ¬ (min prev.y curr.y ≤ pt.y) := by omega
        simp [this]
    · by_cases hp : prev.y = pt.y
      · have hpx := hprev_ne_pt hp
        have hc : cross2 prev curr pt ≠ 0 := by
          unfold cross2; rw [hp]
          have hEq :
              (curr.x - prev.x) * (pt.y - curr.y) - (curr.y - pt.y) * (pt.x - curr.x) =
              (pt.y - curr.y) * (pt.x - prev.x) := by grind
          rw [hEq]; intro hz
          rcases Int.mul_eq_zero.mp hz with h1 | h2 <;> omega
        simp [beq_false_of_ne hc]
      · have : ¬ (pt.y ≤ max prev.y curr.y) := by omega
        simp [this]
  · unfold effParity edgeCrossesLeftRay
    cases isAbove <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_and,
                 Bool.false_and] at hprev hcurr ⊢
    · have h1 : ¬ prev.y < pt.y := by omega
      have h2 : ¬ curr.y < pt.y := by omega
      simp [h1, h2]
    · have hcne : (curr.y == pt.y) = false := beq_false_of_ne (by omega)
      simp only [hcne, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
      by_cases hp : prev.y = pt.y
      · have h1 : ¬ prev.y < pt.y := by omega
        simp only [hp, beq_self_eq_true, ↓reduceIte, hcurr, decide_true]
        have hc : cross2 prev curr pt = (pt.y - curr.y) * (pt.x - prev.x) := by
          unfold cross2; rw [hp]; grind
        have hiff : cross2 prev curr pt > 0 ↔ prev.x < pt.x := by
          rw [hc]
          have hpos : pt.y - curr.y > 0 := by omega
          constructor
          · intro hgt
            by_cases hpx : prev.x < pt.x
            · exact hpx
            · have : (pt.y - curr.y) * (pt.x - prev.x) ≤ 0 :=
                Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
              omega
          · intro hlt; exact Int.mul_pos hpos (by omega)
        exact Bool.eq_iff_iff.mpr (by simpa using hiff.symm)
      · have h1 : prev.y < pt.y := by omega
        have hpne : (prev.y == pt.y) = false := beq_false_of_ne hp
        simp [hpne, h1, hcurr]

private theorem bool_xor_step_same (val p q e r1 r2 : Bool)
    (hxor : (p ^^ q) = e) :
    (val ^^ q ^^ (r1 ^^ (r2 ^^ e))) = (val ^^ p ^^ (r1 ^^ r2)) := by
  cases val <;> cases p <;> cases q <;> cases e <;> cases r1 <;> cases r2 <;> simp_all

private theorem bool_xor_step_cross (val tog p e r1 r2 : Bool)
    (hxor : (tog ^^ p) = e) :
    ((val ^^ tog) ^^ false ^^ (r1 ^^ (r2 ^^ e))) = (val ^^ p ^^ (r1 ^^ r2)) := by
  cases val <;> cases tog <;> cases p <;> cases e <;> cases r1 <;> cases r2 <;> simp_all

private theorem bool_xor_close_cross (valEnd tog p r1 e : Bool)
    (h1 : (valEnd ^^ p) = r1) (h2 : (tog ^^ p) = e) :
    (if tog then !valEnd else valEnd) = (r1 ^^ e) := by
  cases valEnd <;> cases tog <;> cases p <;> cases r1 <;> cases e <;> simp_all

private theorem bool_xor_close_same (valEnd p r1 e : Bool)
    (h1 : (valEnd ^^ p) = r1) (h2 : p = e) :
    valEnd = (r1 ^^ e) := by
  cases valEnd <;> cases p <;> cases r1 <;> cases e <;> simp_all

private theorem pipScan64_inv (pt : Point64) (polygon : Path64) (first : Nat)
    (hn : 3 ≤ polygon.size) :
    ∀ rem isAbove val, rem ≤ polygon.size - 1 →
      (if isAbove then
         polygon[(first + ((polygon.size - 1) - rem)) % polygon.size]!.y ≤ pt.y
       else
         polygon[(first + ((polygon.size - 1) - rem)) % polygon.size]!.y ≥ pt.y) →
      (polygon[(first + ((polygon.size - 1) - rem)) % polygon.size]!.y = pt.y →
       polygon[(first + ((polygon.size - 1) - rem)) % polygon.size]!.x ≠ pt.x) →
      match pipScan64 pt polygon first rem isAbove val with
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
            rayCrossingParityFrom pt polygon first ((polygon.size - 1) - rem))) := by
  intro rem
  induction rem with
  | zero =>
    intro isAbove val _ hprev hne
    unfold pipScan64
    simp only [Nat.sub_zero]
    refine ⟨fun k h1 h2 => by omega, hprev, hne, ?_⟩
    cases val <;>
    cases effParity pt (polygon[(first + (polygon.size - 1)) % polygon.size]!) isAbove <;>
    cases rayCrossingParityFrom pt polygon first (polygon.size - 1) <;> rfl
  | succ r ih =>
    intro isAbove val hle hprev hne
    let n := polygon.size
    let done := (n - 1) - (r + 1)
    let prev := polygon[(first + done) % n]!
    let curr := polygon[(first + 1 + done) % n]!
    have hdone_succ : (n - 1) - r = done + 1 := by omega
    have hcurr_eq : polygon[(first + (done + 1)) % n]! = curr := by
      dsimp only [curr]; congr 1; congr 1; omega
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
        cases isAbove <;> simp at hcurr_cond ⊢ <;> omega
      have hne' : curr.y = pt.y → curr.x ≠ pt.x := by
        intro h; cases isAbove <;> simp at hcurr_cond <;> omega
      have hrec := ih isAbove val (by omega)
        (by rw [hdone_succ, hcurr_eq]; exact hprev')
        (by rw [hdone_succ, hcurr_eq]; exact hne')
      generalize hcall : pipScan64 pt polygon first r isAbove val = resPair at hrec ⊢
      rcases resPair with ⟨o, isAboveEnd, valEnd⟩
      cases o with
      | some res =>
        rcases hrec with ⟨hr, k, hk1, hk2, hkon⟩
        exact ⟨hr, k, by omega, hk2, hkon⟩
      | none =>
        rcases hrec with ⟨hall, hlast, hlastNe, hvalEq⟩
        refine ⟨?_, hlast, hlastNe, ?_⟩
        · intro k hk1 hk2
          by_cases hkd : k = done
          · subst hkd; exact hnotOn
          · exact hall k (by omega) hk2
        · rw [hdone_succ, hcurr_eq] at hvalEq
          rw [hvalEq, hpar_succ]
          exact bool_xor_step_same val _ _ _ _ _ hxor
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
          refine ⟨trivial, done, Nat.le_refl _, by omega, ?_⟩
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
          have hcx_ne : curr.x ≠ pt.x := by
            intro hcx
            exact honB (by simp [hcx])
          have hprev' : if isAbove then curr.y ≤ pt.y else curr.y ≥ pt.y := by
            cases isAbove <;> simp <;> omega
          have hrec := ih isAbove val (by omega)
            (by rw [hdone_succ, hcurr_eq]; exact hprev')
            (by rw [hdone_succ, hcurr_eq]; intro _; exact hcx_ne)
          generalize hcall : pipScan64 pt polygon first r isAbove val = resPair at hrec ⊢
          rcases resPair with ⟨o, isAboveEnd, valEnd⟩
          cases o with
          | some res =>
            rcases hrec with ⟨hr, k, hk1, hk2, hkon⟩
            exact ⟨hr, k, by omega, hk2, hkon⟩
          | none =>
            rcases hrec with ⟨hall, hlast, hlastNe, hvalEq⟩
            refine ⟨?_, hlast, hlastNe, ?_⟩
            · intro k hk1 hk2
              by_cases hkd : k = done
              · subst hkd; exact hnotOn
              · exact hall k (by omega) hk2
            · rw [hdone_succ, hcurr_eq] at hvalEq
              rw [hvalEq, hpar_succ]
              exact bool_xor_step_same val _ _ _ _ _ hxor'
      · have hyB : (curr.y == pt.y) = false := beq_false_of_ne hyEq
        simp only [show (polygon[(first + 1 + (polygon.size - 1 - (r + 1))) %
            polygon.size]!.y == pt.y) = false
            from hyB, Bool.false_eq_true, ↓reduceIte]
        have hcurr_opp : if isAbove then curr.y > pt.y else curr.y < pt.y := by
          cases isAbove <;> simp at hsame ⊢ <;> omega
        have ⟨honIff, hxor⟩ :=
          pip_crossing_branch_spec pt prev curr isAbove hprev hcurr_opp hne
        have hprev' : if (!isAbove) then curr.y ≤ pt.y else curr.y ≥ pt.y := by
          cases isAbove <;> simp at hcurr_opp ⊢ <;> omega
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
          have hrec := ih (!isAbove) val (by omega)
            (by rw [hdone_succ, hcurr_eq]; exact hprev')
            (by rw [hdone_succ, hcurr_eq]; exact hne')
          generalize hcall :
            pipScan64 pt polygon first r (!isAbove) val = resPair at hrec ⊢
          rcases resPair with ⟨o, isAboveEnd, valEnd⟩
          cases o with
          | some res =>
            rcases hrec with ⟨hr, k, hk1, hk2, hkon⟩
            exact ⟨hr, k, by omega, hk2, hkon⟩
          | none =>
            rcases hrec with ⟨hall, hlast, hlastNe, hvalEq⟩
            refine ⟨?_, hlast, hlastNe, ?_⟩
            · intro k hk1 hk2
              by_cases hkd : k = done
              · subst hkd; exact hnotOn
              · exact hall k (by omega) hk2
            · rw [hdone_succ, hcurr_eq] at hvalEq
              rw [hvalEq, hpar_succ, heff_curr]
              have hvalF : val = (val ^^ false) := (Bool.xor_false val).symm
              conv => lhs; rw [hvalF]
              exact bool_xor_step_cross val false _ _ _ _ hxor'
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
            have hrec := ih (!isAbove) (!val) (by omega)
              (by rw [hdone_succ, hcurr_eq]; exact hprev')
              (by rw [hdone_succ, hcurr_eq]; exact hne')
            generalize hcall :
              pipScan64 pt polygon first r (!isAbove) (!val) = resPair at hrec ⊢
            rcases resPair with ⟨o, isAboveEnd, valEnd⟩
            cases o with
            | some res =>
              rcases hrec with ⟨hr', k, hk1, hk2, hkon⟩
              exact ⟨hr', k, by omega, hk2, hkon⟩
            | none =>
              rcases hrec with ⟨hall, hlast, hlastNe, hvalEq⟩
              refine ⟨?_, hlast, hlastNe, ?_⟩
              · intro k hk1 hk2
                by_cases hkd : k = done
                · subst hkd; exact hnotOn
                · exact hall k (by omega) hk2
              · rw [hdone_succ, hcurr_eq] at hvalEq
                rw [hvalEq, hpar_succ, heff_curr]
                have hvalT : (!val) = (val ^^ true) := by cases val <;> rfl
                rw [hvalT]
                exact bool_xor_step_cross val true _ _ _ _ hxor'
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
              have hc0 : cross2 prev curr pt = 0 := by
                rw [crossProductSign64_exact] at hd0; unfold triSign at hd0
                by_cases hp : cross2 prev curr pt > 0
                · simp [hp] at hd0
                · by_cases hn' : cross2 prev curr pt < 0
                  · simp [hp, hn'] at hd0
                  · omega
              refine ⟨trivial, done, Nat.le_refl _, by omega, ?_⟩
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
              have hrec := ih (!isAbove) (if tog then !val else val) (by omega)
                (by rw [hdone_succ, hcurr_eq]; exact hprev')
                (by rw [hdone_succ, hcurr_eq]; exact hne')
              generalize hcall :
                pipScan64 pt polygon first r (!isAbove) (if tog then !val else val) =
                  resPair at hrec ⊢
              rcases resPair with ⟨o, isAboveEnd, valEnd⟩
              cases o with
              | some res =>
                rcases hrec with ⟨hr', k, hk1, hk2, hkon⟩
                exact ⟨hr', k, by omega, hk2, hkon⟩
              | none =>
                rcases hrec with ⟨hall, hlast, hlastNe, hvalEq⟩
                refine ⟨?_, hlast, hlastNe, ?_⟩
                · intro k hk1 hk2
                  by_cases hkd : k = done
                  · subst hkd; exact hnotOn
                  · exact hall k (by omega) hk2
                · rw [hdone_succ, hcurr_eq, hval'] at hvalEq
                  rw [hvalEq, hpar_succ, heff_curr]
                  exact bool_xor_step_cross val tog _ _ _ _ hxor'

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
    have hidx : ((first + k) % n + 1) % n = (first + 1 + k) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [hidx]; exact h
  · intro ⟨i, hi, h⟩
    let k := (i + n - first % n) % n
    refine ⟨k, Nat.mod_lt _ hn, ?_⟩
    have hk1 : (first + k) % n = i := by
      dsimp only [k]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : first % n < n := Nat.mod_lt _ hn
      have h2 : first + (i + n - first % n) = (first / n + 1) * n + i := by
        have hdm := Nat.div_add_mod first n
        have hmul : (first / n + 1) * n = n * (first / n) + n := by grind
        dsimp only [n] at hdm h1 hmul ⊢
        omega
      rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
    have hk2 : (first + 1 + k) % n = (i + 1) % n := by
      have h1 : (first + 1 + k) % n = ((first + k) % n + 1) % n := by
        have : first + 1 + k = (first + k) + 1 := by omega
        rw [this]; simp [Nat.add_mod]
      rw [h1, hk1]
    rw [hk1, hk2]; exact h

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
      rw [ih (init ^^ g a), ih (g a)]
      cases init <;> cases g a <;>
      cases t.foldl (fun acc x => acc ^^ g x) false <;> rfl
  let r := first % n
  have hr : r < n := Nat.mod_lt _ hn
  let s := n - r
  have hsplit1 : List.range n = List.range s ++ (List.range r).map (· + s) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_range]
      by_cases his : i < s
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  have hsplit2 : List.range n = List.range r ++ (List.range s).map (· + r) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_range]
      by_cases hir : i < r
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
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
      rw [ih (by omega)]
      have hmod : (first + k) % n = k + r := by
        rw [Nat.add_mod]; change (r + k % n) % n = k + r
        have hkn : k < n := by omega
        have hkr : r + k < n := by omega
        rw [Nat.mod_eq_of_lt hkn, Nat.mod_eq_of_lt hkr]; omega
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
      rw [ih (by omega)]
      have hmod : (first + (k + s)) % n = k := by
        have hdiv := Nat.div_add_mod first n
        have : first + (k + s) = (first / n + 1) * n + k := by dsimp only [s, r]; grind
        rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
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
  rw [hlhs, hrhs]
  cases (List.range r).foldl (fun acc i => acc ^^ f i) false <;>
  cases ((List.range s).map (· + r)).foldl (fun acc i => acc ^^ f i) false <;> rfl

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
      have hidx :
          ((first + a) % polygon.size + 1) % polygon.size =
            (first + 1 + a) % polygon.size := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rw [hidx]; exact ih _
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
  have hn_not_lt : ¬ (polygon.size < 3) := by omega
  simp only [hn_not_lt, ↓reduceIte]
  let n := polygon.size
  let first := findFirstNotY64 pt polygon 0
  have ⟨hf_le, hf_eq, hf_ne⟩ := findFirstNotY64_spec pt polygon 0 (Nat.zero_le _)
  have hf_lt : first < n := by
    rcases hproper with ⟨i, hi, hne⟩
    exact Classical.byContradiction fun hge => by
      have hfeq : first = n := by omega
      exact hne (hf_eq i (Nat.zero_le _) (by omega))
  have hf_ne_n : (first == n) = false := beq_false_of_ne (by omega)
  simp only [show (findFirstNotY64 pt polygon 0 == polygon.size) = false from hf_ne_n,
             Bool.false_eq_true, ↓reduceIte]
  have hfirst_y : polygon[first]!.y ≠ pt.y := hf_ne hf_lt
  let startingAbove : Bool := decide (polygon[first]!.y < pt.y)
  have hinit_prev : if startingAbove then polygon[(first + 0) % n]!.y ≤ pt.y
                    else polygon[(first + 0) % n]!.y ≥ pt.y := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hf_lt]
    dsimp only [startingAbove]
    by_cases hlt : polygon[first]!.y < pt.y
    · simp [hlt]; omega
    · simp [hlt]; omega
  have hinit_ne :
      polygon[(first + 0) % n]!.y = pt.y → polygon[(first + 0) % n]!.x ≠ pt.x := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hf_lt]; intro h; exact absurd h hfirst_y
  have hinv := pipScan64_inv pt polygon first hn (n - 1) startingAbove false (Nat.le_refl _)
    (by
      have h0 : polygon.size - 1 - (polygon.size - 1) = 0 := Nat.sub_self _
      rw [h0]; exact hinit_prev)
    (by
      have h0 : polygon.size - 1 - (polygon.size - 1) = 0 := Nat.sub_self _
      rw [h0]; exact hinit_ne)
  have hsub0 : polygon.size - 1 - (polygon.size - 1) = 0 := Nat.sub_self _
  have hmod0 : (first + 0) % polygon.size = first := by
    rw [Nat.add_zero]; exact Nat.mod_eq_of_lt hf_lt
  rw [hsub0, hmod0] at hinv
  have heff_start : effParity pt polygon[first]! startingAbove = false := by
    unfold effParity; simp [beq_false_of_ne hfirst_y]
  have hpar0 : rayCrossingParityFrom pt polygon first 0 = false := rfl
  have hfull_on : onPolygonBoundary pt polygon = onAnyEdgeFrom pt polygon first n :=
    (onAnyEdgeFrom_eq_onPolygonBoundary pt polygon first (by omega)).symm
  have hfull_par : rayCrossingParity pt polygon = rayCrossingParityFrom pt polygon first n :=
    (rayCrossingParityFrom_eq pt polygon first (by omega)).symm
  have hlast_idx : (first + 1 + (n - 1)) % n = first := by
    have : first + 1 + (n - 1) = n + first := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hf_lt]
  have hpar_full : rayCrossingParityFrom pt polygon first n =
      (rayCrossingParityFrom pt polygon first (n - 1) ^^
       edgeCrossesLeftRay pt polygon[(first + (n - 1)) % n]! polygon[first]!) := by
    unfold rayCrossingParityFrom
    have hrange : List.range n = List.range (n - 1) ++ [n - 1] := by
      have hn1 : n = (n - 1) + 1 := by omega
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
          exact ⟨k, by omega, hkon⟩
        simp [hon]
      | none =>
        rcases hinv with ⟨hall, hlast, hlastNe, hvalEq⟩
        rw [heff_start, hpar0, Bool.false_xor, Bool.false_xor, Bool.xor_false] at hvalEq
        let lastPt := polygon[(first + (n - 1)) % n]!
        let firstPt := polygon[first]!
        change (if isAboveEnd = true then lastPt.y ≤ pt.y else lastPt.y ≥ pt.y) at hlast
        change (lastPt.y = pt.y → lastPt.x ≠ pt.x) at hlastNe
        have hprev_eq : polygon[(first + n - 1) % n]! = lastPt := by
          dsimp only [lastPt]; congr 1; congr 1; omega
        have hon_last : onPolygonBoundary pt polygon = pointOnSeg pt lastPt firstPt := by
          rw [hfull_on]
          unfold onAnyEdgeFrom
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_range]
          constructor
          · intro ⟨k, hk, h⟩
            by_cases hke : k < n - 1
            · rw [hall k (Nat.zero_le _) hke] at h; contradiction
            · have hk' : k = n - 1 := by omega
              subst hk'
              rw [hlast_idx] at h; exact h
          · intro h
            exact ⟨n - 1, by omega, by rw [hlast_idx]; exact h⟩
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
            cases isAboveEnd <;> simp at hdiff ⊢ <;> omega
          have ⟨honIff, hxor⟩ :=
            pip_crossing_branch_spec pt lastPt firstPt isAboveEnd hlast hfirst_opp hlastNe
          have hcross_eq :
              crossProductSign64 lastPt firstPt pt = triSign (cross2 lastPt firstPt pt) :=
            crossProductSign64_exact lastPt firstPt pt
          by_cases hd0 : crossProductSign64 lastPt firstPt pt = 0
          · simp only [hd0, beq_self_eq_true, ↓reduceIte]
            have hc0 : cross2 lastPt firstPt pt = 0 := by
              rw [hcross_eq] at hd0; unfold triSign at hd0
              by_cases hp : cross2 lastPt firstPt pt > 0
              · simp [hp] at hd0
              · by_cases hn' : cross2 lastPt firstPt pt < 0
                · simp [hp, hn'] at hd0
                · omega
            have hon : pointOnSeg pt lastPt firstPt = true := by
              unfold pointOnSeg
              have hbox_x : min lastPt.x firstPt.x ≤ pt.x ∧ pt.x ≤ max lastPt.x firstPt.x :=
                Classical.byContradiction fun hnot => by
                  cases isAboveEnd <;>
                    simp only [↓reduceIte, Bool.false_eq_true] at hlast hfirst_opp
                  · by_cases hl : pt.x < firstPt.x ∧ pt.x < lastPt.x
                    · have hdecomp : cross2 lastPt firstPt pt =
                          -((firstPt.x - pt.x) * (lastPt.y - pt.y) +
                            (lastPt.x - pt.x) * (pt.y - firstPt.y)) := by
                        unfold cross2; grind
                      have t1 : 0 ≤ (firstPt.x - pt.x) * (lastPt.y - pt.y) :=
                        Int.mul_nonneg (by omega) (by omega)
                      have t2 : 0 < (lastPt.x - pt.x) * (pt.y - firstPt.y) :=
                        Int.mul_pos (by omega) (by omega)
                      omega
                    · have hr : pt.x > firstPt.x ∧ pt.x > lastPt.x := by omega
                      have hdecomp2 : cross2 lastPt firstPt pt =
                          (pt.x - firstPt.x) * (lastPt.y - pt.y) +
                          (pt.x - lastPt.x) * (pt.y - firstPt.y) := by
                        unfold cross2; grind
                      have t1 : 0 ≤ (pt.x - firstPt.x) * (lastPt.y - pt.y) :=
                        Int.mul_nonneg (by omega) (by omega)
                      have t2 : 0 < (pt.x - lastPt.x) * (pt.y - firstPt.y) :=
                        Int.mul_pos (by omega) (by omega)
                      omega
                  · by_cases hl : pt.x < firstPt.x ∧ pt.x < lastPt.x
                    · have hdecomp : cross2 lastPt firstPt pt =
                          (firstPt.x - pt.x) * (pt.y - lastPt.y) +
                          (lastPt.x - pt.x) * (firstPt.y - pt.y) := by
                        unfold cross2; grind
                      have t1 : 0 ≤ (firstPt.x - pt.x) * (pt.y - lastPt.y) :=
                        Int.mul_nonneg (by omega) (by omega)
                      have t2 : 0 < (lastPt.x - pt.x) * (firstPt.y - pt.y) :=
                        Int.mul_pos (by omega) (by omega)
                      omega
                    · have hr : pt.x > firstPt.x ∧ pt.x > lastPt.x := by omega
                      have hdecomp2 : cross2 lastPt firstPt pt =
                          -((pt.x - firstPt.x) * (pt.y - lastPt.y) +
                            (pt.x - lastPt.x) * (firstPt.y - pt.y)) := by
                        unfold cross2; grind
                      have t1 : 0 ≤ (pt.x - firstPt.x) * (pt.y - lastPt.y) :=
                        Int.mul_nonneg (by omega) (by omega)
                      have t2 : 0 < (pt.x - lastPt.x) * (firstPt.y - pt.y) :=
                        Int.mul_pos (by omega) (by omega)
                      omega
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              cases isAboveEnd <;>
                simp only [↓reduceIte, Bool.false_eq_true] at hlast hfirst_opp <;>
                exact ⟨⟨⟨⟨hc0, hbox_x.1⟩, hbox_x.2⟩, by omega⟩, by omega⟩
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
              rw [hcross_eq]; unfold triSign
              by_cases hl : pt.x < firstPt.x ∧ pt.x < lastPt.x
              · have hlb : (pt.x < firstPt.x && pt.x < lastPt.x) = true := by
                  simp [hl.1, hl.2]
                simp only [hlb, ↓reduceIte]
                cases isAboveEnd <;>
                  simp only [↓reduceIte, Bool.false_eq_true] at hlast hfirst_opp ⊢
                · have hdecomp : cross2 lastPt firstPt pt =
                      -((firstPt.x - pt.x) * (lastPt.y - pt.y) +
                        (lastPt.x - pt.x) * (pt.y - firstPt.y)) := by
                    unfold cross2; grind
                  have t1 : 0 ≤ (firstPt.x - pt.x) * (lastPt.y - pt.y) :=
                    Int.mul_nonneg (by omega) (by omega)
                  have t2 : 0 < (lastPt.x - pt.x) * (pt.y - firstPt.y) :=
                    Int.mul_pos (by omega) (by omega)
                  have hlt0 : cross2 lastPt firstPt pt < 0 := by omega
                  have hng0 : ¬ cross2 lastPt firstPt pt > 0 := by omega
                  simp [hng0, hlt0]
                · have hdecomp : cross2 lastPt firstPt pt =
                      (firstPt.x - pt.x) * (pt.y - lastPt.y) +
                      (lastPt.x - pt.x) * (firstPt.y - pt.y) := by
                    unfold cross2; grind
                  have t1 : 0 ≤ (firstPt.x - pt.x) * (pt.y - lastPt.y) :=
                    Int.mul_nonneg (by omega) (by omega)
                  have t2 : 0 < (lastPt.x - pt.x) * (firstPt.y - pt.y) :=
                    Int.mul_pos (by omega) (by omega)
                  have hgt0 : cross2 lastPt firstPt pt > 0 := by omega
                  simp [hgt0]
              · have hlb : (pt.x < firstPt.x && pt.x < lastPt.x) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                simp only [hlb, Bool.false_eq_true, ↓reduceIte]
                by_cases hr : pt.x > lastPt.x ∧ pt.x > firstPt.x
                · have hrb : (pt.x > lastPt.x && pt.x > firstPt.x) = true := by
                    simp [hr.1, hr.2]
                  simp only [hrb, ↓reduceIte]
                  cases isAboveEnd <;>
                    simp only [↓reduceIte, Bool.false_eq_true] at hlast hfirst_opp ⊢
                  · have hdecomp : cross2 lastPt firstPt pt =
                        (pt.x - firstPt.x) * (lastPt.y - pt.y) +
                        (pt.x - lastPt.x) * (pt.y - firstPt.y) := by
                      unfold cross2; grind
                    have t1 : 0 ≤ (pt.x - firstPt.x) * (lastPt.y - pt.y) :=
                      Int.mul_nonneg (by omega) (by omega)
                    have t2 : 0 < (pt.x - lastPt.x) * (pt.y - firstPt.y) :=
                      Int.mul_pos (by omega) (by omega)
                    have hgt0 : cross2 lastPt firstPt pt > 0 := by omega
                    simp [hgt0]
                  · have hdecomp : cross2 lastPt firstPt pt =
                        -((pt.x - firstPt.x) * (pt.y - lastPt.y) +
                          (pt.x - lastPt.x) * (firstPt.y - pt.y)) := by
                      unfold cross2; grind
                    have t1 : 0 ≤ (pt.x - firstPt.x) * (pt.y - lastPt.y) :=
                      Int.mul_nonneg (by omega) (by omega)
                    have t2 : 0 < (pt.x - lastPt.x) * (firstPt.y - pt.y) :=
                      Int.mul_pos (by omega) (by omega)
                    have hlt0 : cross2 lastPt firstPt pt < 0 := by omega
                    have hng0 : ¬ cross2 lastPt firstPt pt > 0 := by omega
                    simp [hng0, hlt0]
                · have hrb : (pt.x > lastPt.x && pt.x > firstPt.x) = false := by
                    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                  simp only [hrb, Bool.false_eq_true, ↓reduceIte]
            rw [← hsame_tog] at hxor'
            have hvalFinal := bool_xor_close_cross valEnd _ _ _ _ hvalEq hxor'
            rw [hvalFinal]
        · simp only [Bool.eq_false_iff.mpr hdiff, Bool.false_eq_true, ↓reduceIte]
          have hfirst_same : if isAboveEnd then firstPt.y < pt.y else firstPt.y > pt.y := by
            dsimp only [startingAbove, firstPt] at hdiff ⊢
            cases isAboveEnd <;> simp at hdiff ⊢ <;> omega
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
