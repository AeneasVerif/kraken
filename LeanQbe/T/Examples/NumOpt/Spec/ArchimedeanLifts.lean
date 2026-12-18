/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanGrind
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0TopMPool
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.ArchimedeanLifts`: Universal `ℚ^p → R^p` Optimality Lifts & Primal-Distance Bounds

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) bridge lifting rational optimality certificates
from `ℚ^p` to **any** `[ArchimedeanField R]` (Mathlib `ℝ`, constructive `CReal`, or `Rat`):

1. **Real-Lifted Objectives & Exact `ofRat` Agreement**:
   - `BwenProblem.objR` / `BoxFeasR`, `UnifiedProb.objR` / `BoxFeasR` / `NormBoundsR`,
     `L0BwenProb.objR`, `supportSizeR`, `CardFeasR`, `MinEffectFeasR`, and `suppEqR`.
2. **Continuity & Universal `ℚ^p → R^p` Optimality Lifts**:
   - `BwenProblem.lift_rat_opt_to_archimedean`
   - `UnifiedProb.lift_rat_opt_to_archimedean` (`BWEN`, `ELITIST_L12`, and `GROUP_SGL`)
   - `L0BwenProb.lift_rat_l0_opt_to_archimedean`, `L0BwenProb.lift_rat_card_opt_to_archimedean`,
     `L0BwenProb.lift_rat_min_effect_opt_to_archimedean`,
     `L0BwenProb.lift_topm_rashomon_to_archimedean`, and
     `L0BwenProb.lift_topm_min_effect_rashomon_to_archimedean`.
3. **Sharp Strong-Convexity Primal Distance (`ρ_min * ‖βOut - β*‖₂² ≤ 2 * tol`)**:
   - `BwenProblem.primal_dist_sq_le` / `primal_dist_sq_div_le` / `primal_dist_sq_le_of_rat_opt`
   - `UnifiedProb.primal_dist_sq_le` / `primal_dist_sq_div_le` / `primal_dist_sq_le_of_rat_opt`
     via the zero-subgradient `t → 0+` argument and Minkowski epigraph Cauchy–Schwarz convexity.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open ArchimedeanField

/-! ## 0. Private Pure-Kernel `ArchimedeanField` & `Rat` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· + ·) := ⟨ArchimedeanField.add_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· + ·) := ⟨ArchimedeanField.add_comm⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· * ·) := ⟨ArchimedeanField.mul_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· * ·) := ⟨ArchimedeanField.mul_comm⟩

section CoreKit

variable {R : Type u} [ArchimedeanField R]

private theorem r_sub_le_swap {a b c : Rat} (h : a - b ≤ c) : a - c ≤ b := by
  rw [Rat.sub_right_le_iff_le_add] at h ⊢; rwa [Rat.add_comm]

private theorem r_mul_div_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : d * (x / d) = x := by
  rw [Rat.mul_comm, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]

private theorem af_neg_zero : -(0 : R) = 0 :=
  add_left_cancel (c := (0 : R)) (by rw [add_neg_cancel, add_zero])

private theorem af_neg_neg (a : R) : -(-a) = a :=
  add_left_cancel (c := -a) (by rw [add_neg_cancel, neg_add_cancel])

private theorem af_neg_add (a b : R) : -(a + b) = -a + -b :=
  add_left_cancel (c := a + b) (by
    rw [add_neg_cancel, show (a + b) + (-a + -b) = (a + -a) + (b + -b) by ac_rfl,
      add_neg_cancel, add_neg_cancel, add_zero])

private theorem af_sub_self (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

private theorem af_sub_zero (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, af_neg_zero, add_zero]

private theorem af_sub_add_cancel (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

private theorem af_mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

private theorem af_sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

private theorem af_sub_sub_sub_same (y a b : R) : (y - a) - (y - b) = -(a - b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, af_neg_add, af_neg_neg,
    show (y + -a) + (-y + b) = (y + -y) + (-a + b) by ac_rfl,
    add_neg_cancel, zero_add, sub_eq_add_neg, af_neg_add, af_neg_neg]

private theorem af_add_sub_add_right (a b c : R) : (a + c) - (b + c) = a - b := by
  rw [sub_eq_add_neg, af_neg_add,
    show (a + c) + (-b + -c) = (a + -b) + (c + -c) by ac_rfl,
    add_neg_cancel, add_zero, ← sub_eq_add_neg]

private theorem af_two_mul (a : R) : ofRat 2 * a = a + a := by
  have h2q : (2 : Rat) = 1 + 1 := by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
  rw [h2q, ofRat_add, right_distrib, one_mul]

private theorem af_sqR_mul (a b : R) : sqR (a * b) = sqR a * sqR b := by
  unfold sqR; ac_rfl

private theorem af_sqR_sub (a b : R) : sqR b - sqR a = (b - a) * (b + a) := by
  unfold sqR
  rw [af_sub_mul, left_distrib, left_distrib, mul_comm a b]
  simp only [sub_eq_add_neg, af_neg_add]
  rw [show (b * b + b * a) + (-(b * a) + -(a * a)) = b * b + (b * a + -(b * a)) + -(a * a) by
        ac_rfl,
      add_neg_cancel, add_zero]

private theorem af_sqR_add (a b : R) : sqR (a + b) = sqR a + ofRat 2 * a * b + sqR b := by
  unfold sqR
  rw [right_distrib, left_distrib, left_distrib, mul_comm b a, mul_assoc (ofRat 2),
    af_two_mul (a * b)]
  ac_rfl

private theorem af_convex_self (t l : R) : (ofRat 1 - t) * l + t * l = l := by
  rw [← right_distrib, af_sub_add_cancel, one_mul]

private theorem af_convex_sub (y t sa sb : R) :
    y - ((ofRat 1 - t) * sa + t * sb) = (ofRat 1 - t) * (y - sa) + t * (y - sb) := by
  rw [af_mul_sub, af_mul_sub, sub_eq_add_neg y, sub_eq_add_neg ((ofRat 1 - t) * y),
    sub_eq_add_neg (t * y), af_neg_add,
    show ((ofRat 1 - t) * y + -((ofRat 1 - t) * sa)) + (t * y + -(t * sb)) =
      ((ofRat 1 - t) * y + t * y) + (-((ofRat 1 - t) * sa) + -(t * sb)) by ac_rfl,
    af_convex_self]

private theorem af_convex_eq_add_mul_sub (t a b : R) :
    (ofRat 1 - t) * a + t * b = a + t * (b - a) := by
  rw [af_sub_mul, one_mul, af_mul_sub, sub_eq_add_neg, sub_eq_add_neg]; ac_rfl

private theorem af_convex_add_sub (t a b c d e : R) :
    ((ofRat 1 - t) * a + t * b) + ((ofRat 1 - t) * c + t * d - e) =
      (ofRat 1 - t) * (a + c) + t * (b + d) - e := by
  rw [left_distrib, left_distrib]; simp only [sub_eq_add_neg]; ac_rfl

private theorem af_convex_sub_add (t a b c d e : R) :
    ((ofRat 1 - t) * a + t * b - e) + ((ofRat 1 - t) * c + t * d) =
      (ofRat 1 - t) * (a + c) + t * (b + d) - e := by
  rw [left_distrib, left_distrib]; simp only [sub_eq_add_neg]; ac_rfl

private theorem af_not_le_of_lt {a b : R} (h : a < b) : ¬(b ≤ a) :=
  (lt_iff_le_not_le.mp h).2

private theorem af_lt_of_not_le {a b : R} (h : ¬(b ≤ a)) : a < b :=
  lt_iff_le_not_le.mpr ⟨(le_total a b).elim id (fun hba => absurd hba h), h⟩

private theorem af_ne_of_gt {a b : R} (h : b < a) : a ≠ b :=
  fun heq => af_not_le_of_lt h (heq ▸ le_refl b)

private theorem af_lt_of_le_of_ne {a b : R} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  lt_iff_le_not_le.mpr ⟨hle, fun hba => hne (le_antisymm hle hba)⟩

private theorem af_lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  lt_iff_le_not_le.mpr ⟨le_trans h1 (le_of_lt h2), fun hca => af_not_le_of_lt h2 (le_trans hca h1)⟩

private theorem af_lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  lt_iff_le_not_le.mpr ⟨le_trans (le_of_lt h1) h2, fun hca => af_not_le_of_lt h1 (le_trans h2 hca)⟩

private theorem af_lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  af_lt_of_lt_of_le h1 (le_of_lt h2)

private theorem af_add_le {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

private theorem af_an {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := af_add_le ha hb; rwa [add_zero] at h

private theorem af_add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b :=
  lt_iff_le_not_le.mpr ⟨add_le_add_left (le_of_lt h) c, fun hle =>
    af_not_le_of_lt h (le_of_add_le_add_right (by rwa [add_comm b c, add_comm a c]))⟩

private theorem af_add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact af_add_lt_add_left h c

private theorem af_lt_add_pos_right (a : R) {b : R} (hb : 0 < b) : a < a + b := by
  have h := af_add_lt_add_left hb a; rwa [add_zero] at h

private theorem af_add_pos_of_nonneg_of_pos {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b :=
  af_lt_of_le_of_lt ha (af_lt_add_pos_right a hb)

private theorem af_add_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  af_add_pos_of_nonneg_of_pos (le_of_lt ha) hb

private theorem af_neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-a + -b)
  rwa [show (-a + -b) + a = -b by
        rw [show (-a + -b) + a = (a + -a) + -b by ac_rfl, add_neg_cancel, zero_add],
       show (-a + -b) + b = -a by rw [add_assoc, neg_add_cancel, add_zero]] at h1

private theorem af_neg_lt_neg {a b : R} (h : a < b) : -b < -a :=
  lt_iff_le_not_le.mpr ⟨af_neg_le_neg (le_of_lt h), fun hle =>
    af_not_le_of_lt h (by have h1 := af_neg_le_neg hle; rwa [af_neg_neg, af_neg_neg] at h1)⟩

private theorem af_sub_le {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact af_add_le h1 (af_neg_le_neg h2)

private theorem af_sub_nn {a b : R} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := af_sub_le h (le_refl b); rwa [af_sub_self] at h1

private theorem af_sub_pos {a b : R} (h : b < a) : 0 < a - b := by
  have h1 := af_add_lt_add_right h (-b); rwa [add_neg_cancel, ← sub_eq_add_neg] at h1

private theorem af_sub_le_self (a : R) {b : R} (hb : 0 ≤ b) : a - b ≤ a := by
  have h := af_sub_le (le_refl a) hb; rwa [af_sub_zero] at h

private theorem af_sub_le_iff {a b c : R} : a - b ≤ c ↔ a ≤ c + b :=
  ⟨fun h => by have h1 := add_le_add_right h b; rwa [af_sub_add_cancel] at h1,
   fun h => by
     have h1 := add_le_add_right h (-b)
     rwa [← sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero] at h1⟩

private theorem af_sub_le_swap {a b c : R} (h : a - b ≤ c) : a - c ≤ b :=
  af_sub_le_iff.mpr (by rw [add_comm]; exact af_sub_le_iff.mp h)

private theorem af_le_of_sub_le_sub {a b c d : R} (h1 : a - b ≤ c - d) (h2 : b ≤ d) : a ≤ c := by
  have h := af_add_le h1 h2; rwa [af_sub_add_cancel, af_sub_add_cancel] at h

private theorem af_le_of_le_add_sub {a b c : R} (h : a ≤ a + b - c) : c ≤ b := by
  have h1 := add_le_add_right h c
  rw [af_sub_add_cancel, add_comm a c, add_comm a b] at h1
  exact le_of_add_le_add_right h1

private theorem af_sub_lt_of_lt_add {a b c : R} (h : a < b + c) : a - b < c := by
  have h1 := af_add_lt_add_right h (-b)
  rwa [← sub_eq_add_neg, add_comm b c, add_assoc, add_neg_cancel, add_zero] at h1

private theorem af_lt_add_of_le_of_absR_sub_lt {b a x ε : R}
    (hbd : b ≤ a) (hnear : absR (a - x) < ε) : b < x + ε := by
  have h1 : a - x < ε := af_lt_of_le_of_lt (le_absR (a - x)) hnear
  have h2 := af_add_lt_add_right h1 x
  rw [af_sub_add_cancel, add_comm ε x] at h2
  exact af_lt_of_le_of_lt hbd h2

private theorem af_sqR_sub_pos {a b : R} (ha : 0 < a) (hab : a < b) : 0 < sqR b - sqR a := by
  rw [af_sqR_sub]; exact mul_pos (af_sub_pos hab) (af_add_pos (af_lt_trans ha hab) ha)

end CoreKit

/-! ## 1. Real-Lifted Objectives (`BwenProblem`, `UnifiedProb`, `L0BwenProb`) & `ofRat` Agreement -/

namespace BwenProblem

variable {m n : Nat} {R : Type u} [ArchimedeanField R]

@[expose] public def matVecR (P : BwenProblem m n) (β : Fin n → R) : Fin m → R :=
  fun i => finSumR fun j => ofRat (P.X i j) * β j
@[expose] public def resR (P : BwenProblem m n) (β : Fin n → R) : Fin m → R :=
  fun i => ofRat (P.y i) - P.matVecR β i
@[expose] public def BoxFeasR (P : BwenProblem m n) (β : Fin n → R) : Prop :=
  ∀ j : Fin n, ofRat (P.lo j) ≤ β j ∧ β j ≤ ofRat (P.hi j)
@[expose] public noncomputable def penCoordR (P : BwenProblem m n) (j : Fin n) (z : R) : R :=
  ofRat (P.lamPos j) * posPartR z + ofRat (P.lamNeg j) * negPartR z +
    ofRat (P.rho j / 2) * sqR z
@[expose] public noncomputable def objR (P : BwenProblem m n) (β : Fin n → R) : R :=
  ofRat (1 / 2) * normSqR (P.resR β) + finSumR (fun j => P.penCoordR j (β j))

public section

public theorem boxFeasR_ofRat_iff (P : BwenProblem m n) (β : RVec n) :
    P.BoxFeasR (fun j => ofRat (R := R) (β j)) ↔ P.BoxFeas β := by
  unfold BoxFeasR BoxFeas
  constructor <;> (intro h j; have hj := h j; rw [ofRat_le_iff, ofRat_le_iff] at *; exact hj)

public theorem resR_ofRat (P : BwenProblem m n) (β : RVec n) (i : Fin m) :
    P.resR (fun j => ofRat (R := R) (β j)) i = ofRat (P.res β i) := by
  unfold resR matVecR res vecSub matVec; rw [ofRat_sub, ofRat_finSum]
  congr 1; exact finSumR_congr fun j => (ofRat_mul (P.X i j) (β j)).symm

public theorem penCoordR_ofRat (P : BwenProblem m n) (j : Fin n) (z : Rat) :
    P.penCoordR j (ofRat (R := R) z) = ofRat (P.penCoord j z) := by
  unfold penCoordR penCoord
  rw [ofRat_add, ofRat_add, ofRat_mul, ofRat_mul, ofRat_mul, ofRat_posPart, ofRat_negPart,
    ofRat_sq]

public theorem objR_ofRat (P : BwenProblem m n) (β : RVec n) :
    P.objR (fun j => ofRat (R := R) (β j)) = ofRat (P.obj β) := by
  unfold objR obj; rw [ofRat_add, ofRat_mul, ofRat_normSq, ofRat_finSum]
  congr 1
  · congr 1; unfold normSqR; exact finSumR_congr fun i => by rw [P.resR_ofRat]
  · exact finSumR_congr fun j => P.penCoordR_ofRat j (β j)

end
end BwenProblem

namespace UnifiedProb

variable {R : Type u} [ArchimedeanField R]

@[expose] public def matVecR (P : UnifiedProb) (β : Fin P.p → R) : Fin P.n → R :=
  fun i => finSumR fun j => ofRat (P.X i j) * β j
@[expose] public def resR (P : UnifiedProb) (β : Fin P.p → R) : Fin P.n → R :=
  fun i => ofRat (P.y i) - P.matVecR β i
@[expose] public def BoxFeasR (P : UnifiedProb) (β : Fin P.p → R) : Prop :=
  ∀ j : Fin P.p, loSatR (P.lo j) (β j) ∧ hiSatR (P.hi j) (β j)
@[expose] public def NormBoundsR (P : UnifiedProb) (β : Fin P.p → R) (s : Fin P.effNg → R) : Prop :=
  ∀ g : Fin P.effNg, 0 ≤ s g ∧ rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (β j)) ≤ sqR (s g)
@[expose] public noncomputable def penCoordR (P : UnifiedProb) (j : Fin P.p) (z : R) : R :=
  ofRat (P.lamPos j) * posPartR z + ofRat (P.lamNeg j) * negPartR z +
    ofRat (P.rho j / 2) * sqR z
@[expose] public noncomputable def blockPenR (P : UnifiedProb) (g : Fin P.effNg)
    (β : Fin P.p → R) (s : R) : R :=
  let base := rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (β j))
  match P.gKind g with
  | .bwen => base
  | .elitist =>
    base + ofRat (P.gWeight g / 2) * sqR (rangeSumR (P.g0 g) (P.g1 g) (fun j => absR (β j)))
  | .groupSgl => base + ofRat (P.gWeight g) * s
@[expose] public noncomputable def objR (P : UnifiedProb) (β : Fin P.p → R)
    (s : Fin P.effNg → R) : R :=
  ofRat (1 / 2) * normSqR (P.resR β) + finSumR (fun g : Fin P.effNg => P.blockPenR g β (s g))

/-- Direct `ℓ₀ + BWEN` objective over any `[ArchimedeanField R]` directly on `UnifiedProb`
(supports finite boxes, nonnegative half-lines `[0, +∞)^p`, unconstrained `(-∞, +∞)^p`, and
zero-curvature columns with ZERO `toBwenProblem` / `hlo` / `hhi` / `hcurv` restrictions). -/
@[expose] public noncomputable def l0ObjR (P : UnifiedProb) (lam0 : RVec P.p)
    (β : Fin P.p → R) : R :=
  ofRat (1 / 2) * normSqR (P.resR β) +
    finSumR (fun j : Fin P.p =>
      (open Classical in if β j = 0 then (0 : R) else ofRat (lam0 j)) + P.penCoordR j (β j))

public section

public theorem boxFeasR_ofRat_iff (P : UnifiedProb) (β : RVec P.p) :
    P.BoxFeasR (fun j => ofRat (R := R) (β j)) ↔ P.BoxFeas β := by
  unfold BoxFeasR BoxFeas loSatR hiSatR loSat hiSat
  constructor <;> (intro h j; have hj := h j; cases hlo : P.lo j <;> cases hhi : P.hi j <;>
    simp only [hlo, hhi, ofRat_le_iff] at hj ⊢ <;> exact hj)

public theorem normBoundsR_ofRat_iff (P : UnifiedProb) (β : RVec P.p) (s : Fin P.effNg → Rat) :
    P.NormBoundsR (fun j => ofRat (R := R) (β j)) (fun g => ofRat (s g)) ↔ P.NormBounds β s := by
  unfold NormBoundsR NormBounds
  have hsqEq : ∀ g, rangeSumR (P.g0 g) (P.g1 g) (fun j => ofRat (R := R) (ratSq (β j))) =
      rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (ofRat (R := R) (β j))) :=
    fun g => rangeSumR_congr fun j _ _ => ofRat_sq (β j)
  constructor <;> (intro h g; have hg := h g)
  · rw [← ofRat_zero (R := R), ofRat_le_iff] at hg
    refine ⟨hg.1, (ofRat_le_iff (R := R)).mp ?_⟩
    rw [ofRat_rangeSum, ofRat_sq, hsqEq g]; exact hg.2
  · refine ⟨ofRat_nonneg hg.1, ?_⟩
    have h1 := ofRat_le (R := R) hg.2; rwa [ofRat_rangeSum, ofRat_sq, hsqEq g] at h1

public theorem resR_ofRat (P : UnifiedProb) (β : RVec P.p) (i : Fin P.n) :
    P.resR (fun j => ofRat (R := R) (β j)) i = ofRat (P.res β i) := by
  unfold resR matVecR res vecSub matVec; rw [ofRat_sub, ofRat_finSum]
  congr 1; exact finSumR_congr fun j => (ofRat_mul (P.X i j) (β j)).symm

public theorem penCoordR_ofRat (P : UnifiedProb) (j : Fin P.p) (z : Rat) :
    P.penCoordR j (ofRat (R := R) z) = ofRat (P.penCoord j z) := by
  unfold penCoordR penCoord
  rw [ofRat_add, ofRat_add, ofRat_mul, ofRat_mul, ofRat_mul, ofRat_posPart, ofRat_negPart,
    ofRat_sq]

public theorem blockPenR_ofRat (P : UnifiedProb) (g : Fin P.effNg) (β : RVec P.p) (s : Rat) :
    P.blockPenR g (fun j => ofRat (R := R) (β j)) (ofRat s) = ofRat (P.blockPen g β s) := by
  unfold blockPenR blockPen
  have hbase : rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (ofRat (R := R) (β j))) =
      ofRat (rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j))) := by
    rw [ofRat_rangeSum]; exact rangeSumR_congr fun j _ _ => P.penCoordR_ofRat j (β j)
  cases P.gKind g with
  | bwen => exact hbase
  | elitist =>
    dsimp only
    rw [hbase, ofRat_add, ofRat_mul, ofRat_sq,
      ofRat_rangeSum (R := R) (P.g0 g) (P.g1 g) (fun j => (β j).abs)]
    have habs : rangeSumR (P.g0 g) (P.g1 g) (fun j => absR (ofRat (R := R) (β j))) =
        rangeSumR (P.g0 g) (P.g1 g) (fun j => ofRat (R := R) (β j).abs) :=
      rangeSumR_congr fun j _ _ => (ofRat_abs (R := R) (β j)).symm
    rw [habs]
  | groupSgl => dsimp only; rw [hbase, ofRat_add, ofRat_mul]

public theorem objR_ofRat (P : UnifiedProb) (β : RVec P.p) (s : Fin P.effNg → Rat) :
    P.objR (fun j => ofRat (R := R) (β j)) (fun g => ofRat (s g)) = ofRat (P.unifiedObj β s) := by
  unfold objR unifiedObj; rw [ofRat_add, ofRat_mul, ofRat_normSq, ofRat_finSum]
  congr 1
  · congr 1; unfold normSqR; exact finSumR_congr fun i => by rw [P.resR_ofRat]
  · exact finSumR_congr fun g => P.blockPenR_ofRat g β (s g)

public theorem l0ObjR_ofRat (P : UnifiedProb) (lam0 : RVec P.p) (β : RVec P.p) :
    P.l0ObjR lam0 (fun j => ofRat (R := R) (β j)) =
      ofRat ((1 / 2) * normSq (P.res β) +
        finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j))) := by
  unfold l0ObjR; rw [ofRat_add, ofRat_mul, ofRat_normSq, ofRat_finSum]
  congr 1
  · congr 1; unfold normSqR; exact finSumR_congr fun i => by rw [P.resR_ofRat]
  · refine finSumR_congr fun j => ?_
    rw [ofRat_add, P.penCoordR_ofRat]; congr 1
    by_cases h0 : β j = 0
    · simp [h0, ofRat_zero]
    · have h0R : ofRat (R := R) (β j) ≠ 0 := fun h => h0 (ofRat_eq_zero_iff.mp h)
      simp [h0, h0R]

public theorem l0ObjR_eq_objR_add_l0 (P : UnifiedProb) (lam0 : RVec P.p)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen) (β : Fin P.p → R) :
    P.l0ObjR lam0 β = P.objR β (fun _ => 0) +
      finSumR (fun j => open Classical in if β j = 0 then (0 : R) else ofRat (lam0 j)) := by
  unfold l0ObjR objR
  have hblk : finSumR (fun g : Fin P.effNg => P.blockPenR g β 0) =
      finSumR (fun j : Fin P.p => P.penCoordR j (β j)) := by
    have hcongr : finSumR (fun g : Fin P.effNg => P.blockPenR g β 0) =
        finSumR (fun g : Fin P.effNg =>
          rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (β j))) :=
      finSumR_congr fun g => by unfold blockPenR; rw [hbwen g]
    rw [hcongr]
    exact finSumR_rangeSumR_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono _
  rw [hblk, finSumR_add]; ac_rfl

end
end UnifiedProb

/-- Cardinality (`ℓ₀` norm `‖β‖₀`) of a vector `β : Fin p → R`. -/
@[expose] public noncomputable def supportSizeR {R : Type u} [ArchimedeanField R] {p : Nat}
    (β : Fin p → R) : Nat :=
  open Classical in finCount (fun j => if β j = 0 then false else true)

@[expose] public def CardFeasR {R : Type u} [ArchimedeanField R] {p : Nat}
    (mode : CardMode) (β : Fin p → R) : Prop :=
  match mode with | .atMost K => supportSizeR β ≤ K | .exact K => supportSizeR β = K

@[expose] public def MinEffectFeasR {R : Type u} [ArchimedeanField R] {p : Nat}
    (δ_min : Rat) (β : Fin p → R) : Prop :=
  ∀ j : Fin p, β j = 0 ∨ ofRat (R := R) δ_min ≤ absR (β j)

@[expose] public def suppEqR {R : Type u} [ArchimedeanField R] {p : Nat}
    (β₁ β₂ : Fin p → R) : Prop :=
  ∀ j : Fin p, (β₁ j = 0) ↔ (β₂ j = 0)

namespace L0BwenProb

variable {m p : Nat} {R : Type u} [ArchimedeanField R]

@[expose] public noncomputable def primalL0CoordR (P : L0BwenProb m p) (j : Fin p) (z : R) : R :=
  open Classical in (if z = 0 then (0 : R) else ofRat (P.lam0 j)) + P.toBwenProblem.penCoordR j z

@[expose] public noncomputable def objR (P : L0BwenProb m p) (β : Fin p → R) : R :=
  ofRat (1 / 2) * normSqR (P.toBwenProblem.resR β) + finSumR (fun j => P.primalL0CoordR j (β j))

public section

public theorem objR_eq_bwen_add_l0 (P : L0BwenProb m p) (β : Fin p → R) :
    P.objR β = P.toBwenProblem.objR β +
      finSumR (fun j => open Classical in if β j = 0 then (0 : R) else ofRat (P.lam0 j)) := by
  unfold objR BwenProblem.objR primalL0CoordR; rw [finSumR_add]; ac_rfl

public theorem objR_ofRat (P : L0BwenProb m p) (β : RVec p) :
    P.objR (fun j => ofRat (R := R) (β j)) = ofRat (P.primalL0Obj β) := by
  unfold objR primalL0Obj; rw [ofRat_add, ofRat_mul, ofRat_normSq, ofRat_finSum]
  congr 1
  · congr 1; unfold normSqR; exact finSumR_congr fun i => by rw [P.toBwenProblem.resR_ofRat]
  · refine finSumR_congr fun j => ?_
    unfold primalL0CoordR primalL0Coord
    rw [ofRat_add, P.toBwenProblem.penCoordR_ofRat]; congr 1
    by_cases h0 : β j = 0
    · simp [h0, ofRat_zero]
    · have h0R : ofRat (R := R) (β j) ≠ 0 := fun h => h0 (ofRat_eq_zero_iff.mp h)
      simp [h0, h0R]

public theorem supportSizeR_ofRat (β : RVec p) :
    supportSizeR (fun j => ofRat (R := R) (β j)) = supportCount β := by
  unfold supportSizeR supportCount; refine finCount_congr fun j => ?_
  by_cases h0 : β j = 0
  · simp [h0, ofRat_zero]
  · have h0R : ofRat (R := R) (β j) ≠ 0 := fun h => h0 (ofRat_eq_zero_iff.mp h)
    simp [h0, h0R]

public theorem supportSizeR_eq_of_suppEq (β₁ β₂ : Fin p → R) (h : suppEqR β₁ β₂) :
    supportSizeR β₁ = supportSizeR β₂ := by
  unfold supportSizeR; refine finCount_congr fun j => ?_
  by_cases h1 : β₁ j = 0
  · simp [h1, (h j).mp h1]
  · have h2 : β₂ j ≠ 0 := fun hz => h1 ((h j).mpr hz); simp [h1, h2]

public theorem cardFeasR_ofRat_iff (mode : CardMode) (β : RVec p) :
    CardFeasR mode (fun j => ofRat (R := R) (β j)) ↔ CardFeas mode β := by
  unfold CardFeasR CardFeas; rw [supportSizeR_ofRat]; rfl

public theorem minEffectFeasR_ofRat_iff (δ_min : Rat) (β : RVec p) :
    MinEffectFeasR δ_min (fun j => ofRat (R := R) (β j)) ↔ MinEffectFeas δ_min β := by
  unfold MinEffectFeasR MinEffectFeas
  constructor <;> (intro h j; rcases h j with hz | hge)
  · exact Or.inl (ofRat_eq_zero_iff.mp hz)
  · rw [← ofRat_abs, ofRat_le_iff] at hge; exact Or.inr hge
  · exact Or.inl (ofRat_eq_zero_iff.mpr hz)
  · rw [← ofRat_abs]; exact Or.inr (ofRat_le hge)

public theorem suppEqR_ofRat_iff (β₁ β₂ : RVec p) :
    suppEqR (fun j => ofRat (R := R) (β₁ j)) (fun j => ofRat (R := R) (β₂ j)) ↔ suppEq β₁ β₂ := by
  unfold suppEqR suppEq
  constructor <;> (intro h j; have hj := h j; simp only [ofRat_eq_zero_iff] at hj ⊢; exact hj)

end
end L0BwenProb

/-! ## 2. Continuity & Universal `ℚ^p → R^p` Optimality Lift Theorems -/

section ContinuityAndLift

variable {R : Type u} [ArchimedeanField R]

private theorem dataFit_lip_bound {m p : Nat} (X : Fin m → Fin p → Rat) (y : RVec m)
    (β : Fin p → R) :
    ∃ C : R, 0 ≤ C ∧
      ∀ (γ : Fin p → R) (δ : R), 0 ≤ δ → δ ≤ ofRat 1 →
        (∀ j : Fin p, absR (γ j - β j) ≤ δ) →
        let rγ : Fin m → R := fun i => ofRat (y i) - finSumR (fun j => ofRat (X i j) * γ j)
        let rβ : Fin m → R := fun i => ofRat (y i) - finSumR (fun j => ofRat (X i j) * β j)
        absR (ofRat (1 / 2) * normSqR rγ - ofRat (1 / 2) * normSqR rβ) ≤ C * δ := by
  let rowL1 : Fin m → R := fun i => finSumR (fun j => absR (ofRat (R := R) (X i j)))
  let rβ : Fin m → R := fun i => ofRat (y i) - finSumR (fun j => ofRat (X i j) * β j)
  let C : R := ofRat (1 / 2) * finSumR (fun i => (ofRat 2 * absR (rβ i) + rowL1 i) * rowL1 i)
  have hrow_nn : ∀ i, 0 ≤ rowL1 i := fun i => finSumR_nonneg fun j => absR_nonneg _
  have hC_nn : 0 ≤ C := mul_nonneg (le_of_lt ofRat_half_pos) (finSumR_nonneg fun i =>
    mul_nonneg (af_an (mul_nonneg (le_of_lt ofRat_two_pos) (absR_nonneg (rβ i))) (hrow_nn i))
      (hrow_nn i))
  refine ⟨C, hC_nn, fun γ δ hδ0 hδ1 hclose => ?_⟩
  let rγ : Fin m → R := fun i => ofRat (y i) - finSumR (fun j => ofRat (X i j) * γ j)
  have hdiff_i : ∀ i : Fin m, absR (rγ i - rβ i) ≤ rowL1 i * δ := fun i => by
    have hsub : rγ i - rβ i = -finSumR (fun j => ofRat (X i j) * (γ j - β j)) := by
      dsimp only [rγ, rβ]
      have hfs : finSumR (fun j => ofRat (X i j) * γ j) -
          finSumR (fun j => ofRat (X i j) * β j) =
          finSumR (fun j => ofRat (X i j) * (γ j - β j)) := by
        rw [← finSumR_sub]; exact finSumR_congr fun j => (af_mul_sub _ _ _).symm
      rw [← hfs]; exact af_sub_sub_sub_same _ _ _
    rw [hsub, absR_neg]; refine le_trans (finSumR_absR_le _) ?_
    have hterm : finSumR (fun j => absR (ofRat (X i j) * (γ j - β j))) ≤
        finSumR (fun j => δ * absR (ofRat (X i j))) :=
      finSumR_le fun j => by
        rw [absR_mul, mul_comm δ]
        exact mul_le_mul_of_nonneg_left (hclose j) (absR_nonneg (ofRat (X i j)))
    rw [finSumR_mul_left, mul_comm δ] at hterm; exact hterm
  have hsq_i : ∀ i : Fin m,
      absR (sqR (rγ i) - sqR (rβ i)) ≤ ((ofRat 2 * absR (rβ i) + rowL1 i) * rowL1 i) * δ := by
    intro i; have h1 := sqR_sub_absR_le (rβ i) (rγ i); have hd := hdiff_i i
    have hdl1 : absR (rγ i - rβ i) ≤ rowL1 i := by
      have hm := mul_le_mul_of_nonneg_left hδ1 (hrow_nn i); rw [mul_one] at hm
      exact le_trans hd hm
    have hfac_nn : 0 ≤ ofRat 2 * absR (rβ i) + rowL1 i :=
      af_an (mul_nonneg (le_of_lt ofRat_two_pos) (absR_nonneg (rβ i))) (hrow_nn i)
    have h2 := mul_le_mul_of_nonneg_right (add_le_add_left hdl1 (ofRat 2 * absR (rβ i)))
      (absR_nonneg (rγ i - rβ i))
    have h3 := mul_le_mul_of_nonneg_left hd hfac_nn
    rw [← mul_assoc] at h3; exact le_trans h1 (le_trans h2 h3)
  have hsub_tot : ofRat (1 / 2) * normSqR rγ - ofRat (1 / 2) * normSqR rβ =
      ofRat (1 / 2) * finSumR (fun i => sqR (rγ i) - sqR (rβ i)) := by
    unfold normSqR; rw [finSumR_sub]; exact (af_mul_sub _ _ _).symm
  dsimp only; rw [hsub_tot, absR_mul, absR_of_nonneg (le_of_lt (ofRat_half_pos (R := R)))]
  have hs := le_trans (finSumR_absR_le (fun i => sqR (rγ i) - sqR (rβ i))) (finSumR_le hsq_i)
  have hr : finSumR (fun i => ((ofRat 2 * absR (rβ i) + rowL1 i) * rowL1 i) * δ) =
      δ * finSumR (fun i => (ofRat 2 * absR (rβ i) + rowL1 i) * rowL1 i) := by
    rw [← finSumR_mul_left]; exact finSumR_congr fun i => mul_comm _ δ
  rw [hr] at hs
  have hm := mul_le_mul_of_nonneg_left hs (le_of_lt (ofRat_half_pos (R := R)))
  dsimp only [C]
  rwa [show ofRat (1 / 2) * (δ * finSumR (fun i => (ofRat 2 * absR (rβ i) + rowL1 i) * rowL1 i)) =
    ofRat (1 / 2) * finSumR (fun i => (ofRat 2 * absR (rβ i) + rowL1 i) * rowL1 i) * δ by ac_rfl]
    at hm

private theorem penCoord_lip_bound (lp ln ρ : Rat) (hρ : 0 ≤ ρ) (x : R) :
    ∀ (y δ : R), 0 ≤ δ → δ ≤ ofRat 1 → absR (y - x) ≤ δ →
      absR ((ofRat lp * posPartR y + ofRat ln * negPartR y + ofRat (ρ / 2) * sqR y) -
            (ofRat lp * posPartR x + ofRat ln * negPartR x + ofRat (ρ / 2) * sqR x)) ≤
        (absR (ofRat lp) + absR (ofRat ln) +
          ofRat (ρ / 2) * (ofRat 2 * absR x + ofRat 1)) * δ := by
  intro y δ hδ0 hδ1 hclose
  have ht1 := absR_add_sub_le
    (ofRat lp * posPartR y + ofRat ln * negPartR y) (ofRat (ρ / 2) * sqR y)
    (ofRat lp * posPartR x + ofRat ln * negPartR x) (ofRat (ρ / 2) * sqR x)
  have ht2 := absR_add_sub_le (ofRat lp * posPartR y) (ofRat ln * negPartR y)
    (ofRat lp * posPartR x) (ofRat ln * negPartR x)
  have h1 : absR (ofRat lp * posPartR y - ofRat lp * posPartR x) ≤ absR (ofRat lp) * δ := by
    rw [← af_mul_sub, absR_mul]
    exact mul_le_mul_of_nonneg_left (le_trans (posPartR_sub_absR_le x y) hclose) (absR_nonneg _)
  have h2 : absR (ofRat ln * negPartR y - ofRat ln * negPartR x) ≤ absR (ofRat ln) * δ := by
    rw [← af_mul_sub, absR_mul]
    exact mul_le_mul_of_nonneg_left (le_trans (negPartR_sub_absR_le x y) hclose) (absR_nonneg _)
  have hρ2_nn : (0 : R) ≤ ofRat (ρ / 2) := ofRat_nonneg (rat_div_nonneg hρ (by decide))
  have h3 : absR (ofRat (ρ / 2) * sqR y - ofRat (ρ / 2) * sqR x) ≤
      ofRat (ρ / 2) * (ofRat 2 * absR x + ofRat 1) * δ := by
    rw [← af_mul_sub, absR_mul, absR_of_nonneg hρ2_nn]
    have hfac_nn : 0 ≤ ofRat 2 * absR x + ofRat 1 :=
      af_an (mul_nonneg (le_of_lt ofRat_two_pos) (absR_nonneg x)) (le_of_lt zero_lt_one)
    have hs3 := le_trans (sqR_sub_absR_le x y)
      (le_trans (mul_le_mul_of_nonneg_right
          (add_le_add_left (le_trans hclose hδ1) (ofRat 2 * absR x)) (absR_nonneg (y - x)))
        (mul_le_mul_of_nonneg_left hclose hfac_nn))
    have hm := mul_le_mul_of_nonneg_left hs3 hρ2_nn
    rwa [← mul_assoc] at hm
  have hsum := le_trans ht1 (af_add_le (le_trans ht2 (af_add_le h1 h2)) h3)
  rwa [← right_distrib, ← right_distrib] at hsum

private theorem lip_strict_lt_eps {C1 C2 ε : R} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hε : 0 < ε) :
    let δ := minR (ofRat 1) (ε / (C1 + C2 + ofRat 1))
    0 < δ ∧ δ ≤ ofRat 1 ∧ (C1 + C2) * δ < ε := by
  let L := C1 + C2 + ofRat 1
  have hL_pos : 0 < L := af_add_pos_of_nonneg_of_pos (af_an hC1 hC2) zero_lt_one
  let δ := minR (ofRat 1) (ε / L)
  have hδ_pos : 0 < δ := lt_minR zero_lt_one (div_pos hε hL_pos)
  have hLδ : δ * L ≤ ε := (le_div_iff hL_pos).mp (minR_le_right _ _)
  have hstrict : (C1 + C2) * δ < L * δ :=
    mul_lt_mul_of_pos_right (af_lt_add_pos_right (C1 + C2) zero_lt_one) hδ_pos
  exact ⟨hδ_pos, minR_le_left _ _, af_lt_of_lt_of_le hstrict (by rw [mul_comm]; exact hLδ)⟩

/-- Local continuity of `BwenProblem.objR` at any `β : Fin n → R`. -/
public theorem BwenProblem.objR_continuous {m n : Nat} (P : BwenProblem m n)
    (β : Fin n → R) {ε : R} (hε : 0 < ε) :
    ∃ δ : R, 0 < δ ∧
      ∀ γ : Fin n → R, (∀ j : Fin n, absR (γ j - β j) < δ) →
        absR (P.objR γ - P.objR β) < ε := by
  rcases dataFit_lip_bound (R := R) P.X P.y β with ⟨Cfit, hCfit_nn, hCfit⟩
  let Cpen : R := finSumR fun j : Fin n =>
    absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
      ofRat (P.rho j / 2) * (ofRat 2 * absR (β j) + ofRat 1)
  have hCpen_nn : 0 ≤ Cpen := finSumR_nonneg fun j => by
    have h3 : (0 : R) ≤ ofRat (P.rho j / 2) := ofRat_nonneg (rat_div_nonneg (P.hrho j) (by decide))
    have h4 : (0 : R) ≤ ofRat 2 * absR (β j) + ofRat 1 :=
      af_an (mul_nonneg (le_of_lt ofRat_two_pos) (absR_nonneg (β j))) (le_of_lt zero_lt_one)
    exact af_an (af_an (absR_nonneg _) (absR_nonneg _)) (mul_nonneg h3 h4)
  have ⟨hδ_pos, hδ1, hCδ⟩ := lip_strict_lt_eps hCfit_nn hCpen_nn hε
  refine ⟨minR (ofRat 1) (ε / (Cfit + Cpen + ofRat 1)), hδ_pos, fun γ hγ => ?_⟩
  let δ := minR (ofRat 1) (ε / (Cfit + Cpen + ofRat 1))
  have hγ_le : ∀ j, absR (γ j - β j) ≤ δ := fun j => le_of_lt (hγ j)
  have hfit := hCfit γ δ (le_of_lt hδ_pos) hδ1 hγ_le
  have hpen : absR (finSumR (fun j => P.penCoordR j (γ j)) -
      finSumR (fun j => P.penCoordR j (β j))) ≤ Cpen * δ := by
    rw [← finSumR_sub]; refine le_trans (finSumR_absR_le _) ?_
    have hs := finSumR_le fun j =>
      penCoord_lip_bound (R := R) (P.lamPos j) (P.lamNeg j) (P.rho j) (P.hrho j) (β j)
        (γ j) δ (le_of_lt hδ_pos) hδ1 (hγ_le j)
    have hr : finSumR (fun j : Fin n =>
        (absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
          ofRat (P.rho j / 2) * (ofRat 2 * absR (β j) + ofRat 1)) * δ) = Cpen * δ := by
      dsimp only [Cpen]; rw [mul_comm Cpen δ, ← finSumR_mul_left]
      exact finSumR_congr fun _ => mul_comm _ δ
    rwa [hr] at hs
  unfold BwenProblem.objR
  have htri := absR_add_sub_le
    (ofRat (1 / 2) * normSqR (P.resR γ)) (finSumR (fun j => P.penCoordR j (γ j)))
    (ofRat (1 / 2) * normSqR (P.resR β)) (finSumR (fun j => P.penCoordR j (β j)))
  unfold BwenProblem.resR BwenProblem.matVecR at htri ⊢
  exact af_lt_of_le_of_lt (le_trans htri (by rw [right_distrib]; exact af_add_le hfit hpen)) hCδ

/-- **Universal `ℚ^n → R^n` Optimality Lift for `BwenProblem` (`<= std3`):** -/
public theorem BwenProblem.lift_rat_opt_to_archimedean {m n : Nat} (P : BwenProblem m n)
    {bound : Rat} (hrat : ∀ β' : RVec n, P.BoxFeas β' → bound ≤ P.obj β') :
    ∀ β' : Fin n → R, P.BoxFeasR β' → ofRat (R := R) bound ≤ P.objR β' := by
  intro β' hβ'; apply le_of_forall_pos_lt; intro ε hε
  rcases P.objR_continuous β' hε with ⟨δ, hδ, hcont⟩
  have hex : ∀ j : Fin n,
      ∃ q : Rat, P.lo j ≤ q ∧ q ≤ P.hi j ∧ absR (ofRat (R := R) q - β' j) < δ :=
    fun j => exists_rat_approx_in_box (P.lo j) (P.hi j) (β' j) (hβ' j).1 (hβ' j).2 hδ
  let q : RVec n := fun j => Classical.choose (hex j)
  have hq := fun j => Classical.choose_spec (hex j)
  have hbd : ofRat (R := R) bound ≤ P.objR (fun j => ofRat (q j)) := by
    rw [P.objR_ofRat]; exact ofRat_le (hrat q fun j => ⟨(hq j).1, (hq j).2.1⟩)
  have hnear := hcont (fun j => ofRat (q j)) (fun j => (hq j).2.2)
  exact af_lt_add_of_le_of_absR_sub_lt hbd hnear

/-- Local continuity of `UnifiedProb.objR` in `(β, s)` across all 3 block kinds. -/
public theorem UnifiedProb.objR_continuous (P : UnifiedProb)
    (β : Fin P.p → R) (s : Fin P.effNg → R) {ε : R} (hε : 0 < ε) :
    ∃ δ : R, 0 < δ ∧
      ∀ (γ : Fin P.p → R) (t : Fin P.effNg → R),
        (∀ j : Fin P.p, absR (γ j - β j) < δ) →
        (∀ g : Fin P.effNg, absR (t g - s g) < δ) →
        absR (P.objR γ t - P.objR β s) < ε := by
  rcases dataFit_lip_bound (R := R) P.X P.y β with ⟨Cfit, hCfit_nn, hCfit⟩
  let penLip : Fin P.p → R := fun j =>
    absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
      ofRat (P.rho j / 2) * (ofRat 2 * absR (β j) + ofRat 1)
  have hpenLip_nn : ∀ j, 0 ≤ penLip j := fun j => by
    have h3 : (0 : R) ≤ ofRat (P.rho j / 2) := ofRat_nonneg (rat_div_nonneg (P.hrho j) (by decide))
    have h4 : (0 : R) ≤ ofRat 2 * absR (β j) + ofRat 1 :=
      af_an (mul_nonneg (le_of_lt ofRat_two_pos) (absR_nonneg (β j))) (le_of_lt zero_lt_one)
    exact af_an (af_an (absR_nonneg _) (absR_nonneg _)) (mul_nonneg h3 h4)
  let blkLip : Fin P.effNg → R := fun g =>
    rangeSumR (P.g0 g) (P.g1 g) penLip +
    match P.gKind g with
    | .bwen => 0
    | .elitist =>
      ofRat (P.gWeight g / 2) *
        (ofRat 2 * rangeSumR (P.g0 g) (P.g1 g) (fun j => absR (β j)) + ofRat (P.p : Rat)) *
        ofRat (P.p : Rat)
    | .groupSgl => ofRat (P.gWeight g)
  have hblkLip_nn : ∀ g, 0 ≤ blkLip g := fun g => by
    dsimp only [blkLip]
    have hb := rangeSumR_nonneg (R := R) (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
      (fun j _ _ => hpenLip_nn j)
    cases P.gKind g with
    | bwen => rw [add_zero]; exact hb
    | elitist =>
      have hw : (0 : R) ≤ ofRat (P.gWeight g / 2) :=
        ofRat_nonneg (rat_div_nonneg (P.hgWeight g) (by decide))
      have ha : (0 : R) ≤ rangeSumR (P.g0 g) (P.g1 g) (fun j => absR (β j)) :=
        rangeSumR_nonneg fun j _ _ => absR_nonneg (β j)
      have hp : (0 : R) ≤ ofRat (P.p : Rat) := ofRat_nonneg (Rat.natCast_nonneg (a := P.p))
      have h2a := mul_nonneg (le_of_lt (ofRat_two_pos (R := R))) ha
      exact af_an hb (mul_nonneg (mul_nonneg hw (af_an h2a hp)) hp)
    | groupSgl => exact af_an hb (ofRat_nonneg (P.hgWeight g))
  let Cblk : R := finSumR blkLip
  have ⟨hδ_pos, hδ1, hCδ⟩ := lip_strict_lt_eps hCfit_nn (finSumR_nonneg hblkLip_nn) hε
  refine ⟨minR (ofRat 1) (ε / (Cfit + Cblk + ofRat 1)), hδ_pos, fun γ t hγ ht => ?_⟩
  let δ := minR (ofRat 1) (ε / (Cfit + Cblk + ofRat 1))
  have hγ_le : ∀ j, absR (γ j - β j) ≤ δ := fun j => le_of_lt (hγ j)
  have ht_le : ∀ g, absR (t g - s g) ≤ δ := fun g => le_of_lt (ht g)
  have hfit := hCfit γ δ (le_of_lt hδ_pos) hδ1 hγ_le
  have hblk_step : ∀ g : Fin P.effNg,
      absR (P.blockPenR g γ (t g) - P.blockPenR g β (s g)) ≤ blkLip g * δ := fun g => by
    have hbase : absR (rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (γ j)) -
        rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (β j))) ≤
        rangeSumR (P.g0 g) (P.g1 g) penLip * δ := by
      rw [← rangeSumR_sub]; unfold rangeSumR; refine le_trans (finSumR_absR_le _) ?_
      have hs : finSumR (fun j : Fin P.p =>
          absR (if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.penCoordR j (γ j) - P.penCoordR j (β j)
            else 0)) ≤
          finSumR (fun j : Fin P.p =>
            if P.g0 g ≤ j.val ∧ j.val < P.g1 g then penLip j * δ else 0) :=
        finSumR_le fun j => by
          by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
          · simp only [hr]
            exact penCoord_lip_bound (R := R) (P.lamPos j) (P.lamNeg j) (P.rho j) (P.hrho j)
              (β j) (γ j) δ (le_of_lt hδ_pos) hδ1 (hγ_le j)
          · simp only [hr, ↓reduceIte, absR_zero]; exact le_refl 0
      have hr : finSumR (fun j : Fin P.p =>
          if P.g0 g ≤ j.val ∧ j.val < P.g1 g then penLip j * δ else 0) =
          finSumR (fun j : Fin P.p =>
            if P.g0 g ≤ j.val ∧ j.val < P.g1 g then penLip j else 0) * δ := by
        rw [mul_comm _ δ, ← finSumR_mul_left]
        exact finSumR_congr fun j => by split; exact mul_comm _ δ; exact (mul_zero δ).symm
      rwa [hr] at hs
    unfold blockPenR; dsimp only [blkLip]
    cases P.gKind g with
    | bwen => rw [add_zero]; exact hbase
    | elitist =>
      let Sβ := rangeSumR (P.g0 g) (P.g1 g) (fun j => absR (β j))
      let Sγ := rangeSumR (P.g0 g) (P.g1 g) (fun j => absR (γ j))
      have hSβ_nn : 0 ≤ Sβ := rangeSumR_nonneg fun j _ _ => absR_nonneg (β j)
      have hSdiff : absR (Sγ - Sβ) ≤ ofRat (P.p : Rat) * δ := by
        dsimp only [Sγ, Sβ]; rw [← rangeSumR_sub]; unfold rangeSumR
        refine le_trans (finSumR_absR_le _) ?_
        have hs : finSumR (fun j : Fin P.p =>
            absR (if P.g0 g ≤ j.val ∧ j.val < P.g1 g then absR (γ j) - absR (β j) else 0)) ≤
            finSumR (fun (_ : Fin P.p) => δ) :=
          finSumR_le fun j => by
            split
            · exact le_trans (absR_sub_absR_le (γ j) (β j)) (hγ_le j)
            · rw [absR_zero]; exact le_of_lt hδ_pos
        rwa [finSumR_const] at hs
      have hp_nn : (0 : R) ≤ ofRat (P.p : Rat) := ofRat_nonneg (Rat.natCast_nonneg (a := P.p))
      have hSdiff_p : absR (Sγ - Sβ) ≤ ofRat (P.p : Rat) := by
        have hm := mul_le_mul_of_nonneg_left hδ1 hp_nn; rw [mul_one] at hm; exact le_trans hSdiff hm
      have hsq : absR (sqR Sγ - sqR Sβ) ≤
          (ofRat 2 * Sβ + ofRat (P.p : Rat)) * (ofRat (P.p : Rat) * δ) := by
        have h1 := sqR_sub_absR_le Sβ Sγ; rw [absR_of_nonneg hSβ_nn] at h1
        have hfac_nn : 0 ≤ ofRat 2 * Sβ + ofRat (P.p : Rat) :=
          af_an (mul_nonneg (le_of_lt ofRat_two_pos) hSβ_nn) hp_nn
        exact le_trans h1
          (le_trans (mul_le_mul_of_nonneg_right (add_le_add_left hSdiff_p (ofRat 2 * Sβ))
              (absR_nonneg (Sγ - Sβ)))
            (mul_le_mul_of_nonneg_left hSdiff hfac_nn))
      have hw : (0 : R) ≤ ofRat (P.gWeight g / 2) :=
        ofRat_nonneg (rat_div_nonneg (P.hgWeight g) (by decide))
      have hextra : absR (ofRat (P.gWeight g / 2) * sqR Sγ - ofRat (P.gWeight g / 2) * sqR Sβ) ≤
          ofRat (P.gWeight g / 2) * (ofRat 2 * Sβ + ofRat (P.p : Rat)) * ofRat (P.p : Rat) * δ := by
        rw [← af_mul_sub, absR_mul, absR_of_nonneg hw]
        have hm := mul_le_mul_of_nonneg_left hsq hw
        rwa [← mul_assoc, ← mul_assoc] at hm
      have htri := absR_add_sub_le
        (rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (γ j)))
        (ofRat (P.gWeight g / 2) * sqR Sγ)
        (rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (β j)))
        (ofRat (P.gWeight g / 2) * sqR Sβ)
      dsimp only [Sγ, Sβ] at htri hextra ⊢
      exact le_trans htri (by rw [right_distrib]; exact af_add_le hbase hextra)
    | groupSgl =>
      have hw : (0 : R) ≤ ofRat (P.gWeight g) := ofRat_nonneg (P.hgWeight g)
      have hextra : absR (ofRat (P.gWeight g) * t g - ofRat (P.gWeight g) * s g) ≤
          ofRat (P.gWeight g) * δ := by
        rw [← af_mul_sub, absR_mul, absR_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (ht_le g) hw
      have htri := absR_add_sub_le
        (rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (γ j))) (ofRat (P.gWeight g) * t g)
        (rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (β j))) (ofRat (P.gWeight g) * s g)
      exact le_trans htri (by rw [right_distrib]; exact af_add_le hbase hextra)
  have hblk_tot : absR (finSumR (fun g => P.blockPenR g γ (t g)) -
      finSumR (fun g => P.blockPenR g β (s g))) ≤ Cblk * δ := by
    rw [← finSumR_sub]; refine le_trans (finSumR_absR_le _) ?_
    have hs := finSumR_le hblk_step
    have hr : finSumR (fun g => blkLip g * δ) = Cblk * δ := by
      dsimp only [Cblk]; rw [mul_comm Cblk δ, ← finSumR_mul_left]
      exact finSumR_congr fun _ => mul_comm _ δ
    rwa [hr] at hs
  unfold UnifiedProb.objR
  have htri := absR_add_sub_le
    (ofRat (1 / 2) * normSqR (P.resR γ)) (finSumR (fun g => P.blockPenR g γ (t g)))
    (ofRat (1 / 2) * normSqR (P.resR β)) (finSumR (fun g => P.blockPenR g β (s g)))
  unfold UnifiedProb.resR UnifiedProb.matVecR at htri ⊢
  exact af_lt_of_le_of_lt (le_trans htri (by rw [right_distrib]; exact af_add_le hfit hblk_tot)) hCδ

/-- **Universal `ℚ^p → R^p` Optimality Lift for `UnifiedProb` (`BWEN` + `ELITIST_L12` + `GROUP_SGL`,
`<= std3`):** -/
public theorem UnifiedProb.lift_rat_opt_to_archimedean (P : UnifiedProb) {bound : Rat}
    (hrat : ∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat),
      P.BoxFeas β' → P.NormBounds β' s' → bound ≤ P.unifiedObj β' s') :
    ∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
      P.BoxFeasR β' → P.NormBoundsR β' s' → ofRat (R := R) bound ≤ P.objR β' s' := by
  intro β' s' hβ' hs'; apply le_of_forall_pos_lt; intro ε hε
  rcases P.objR_continuous β' s' hε with ⟨δ, hδ, hcont⟩
  have ht_ex : ∀ g : Fin P.effNg,
      ∃ tg : Rat, 0 ≤ tg ∧ absR (ofRat (R := R) tg - s' g) < δ ∧
        (s' g = 0 → tg = 0) ∧ (0 < s' g → s' g < ofRat (R := R) tg) := fun g => by
    have hs0 := (hs' g).1
    by_cases hz : s' g = 0
    · refine ⟨0, Rat.le_refl, ?_, fun _ => rfl, fun hpos => absurd hz (af_ne_of_gt hpos)⟩
      rw [hz, ofRat_zero, af_sub_self, absR_zero]; exact hδ
    · rcases exists_rat_between (R := R) (af_lt_add_pos_right (s' g) hδ) with ⟨tg, h1, h2⟩
      refine ⟨tg, Rat.le_of_lt ((ofRat_lt_iff (R := R)).mp (by
          rw [ofRat_zero]; exact af_lt_of_le_of_lt hs0 h1)), ?_,
        fun h0 => absurd h0 hz, fun _ => h1⟩
      rw [absR_lt_iff]
      have hneg : -δ < 0 := by have h0 := af_neg_lt_neg hδ; rwa [af_neg_zero] at h0
      exact ⟨af_lt_trans hneg (af_sub_pos h1), af_sub_lt_of_lt_add h2⟩
  let t : Fin P.effNg → Rat := fun g => Classical.choose (ht_ex g)
  have ht := fun g => Classical.choose_spec (ht_ex g)
  have hblk_ex : ∀ j : Fin P.p, ∃ g : Fin P.effNg, P.g0 g ≤ j.val ∧ j.val < P.g1 g ∧
      ∀ g' : Fin P.effNg, (P.g0 g' ≤ j.val ∧ j.val < P.g1 g') → g' = g := fun j =>
    partition_unique_blockR P.effNg P.gPtr P.hgPtrMono j.val
      (by rw [P.hgPtr0]; exact Nat.zero_le _) (by rw [P.hgPtrLast]; exact j.isLt)
  let blk : Fin P.p → Fin P.effNg := fun j => Classical.choose (hblk_ex j)
  have hblk := fun j => Classical.choose_spec (hblk_ex j)
  have hp_pos : (0 : R) < ofRat (P.p : Rat) := ofRat_pos (Rat.natCast_pos.mpr P.hp.1)
  have hq_ex : ∀ j : Fin P.p,
      ∃ qj : Rat, loSat (P.lo j) qj ∧ hiSat (P.hi j) qj ∧
        absR (ofRat (R := R) qj - β' j) < δ ∧ (s' (blk j) = 0 → qj = 0) ∧
        (0 < s' (blk j) →
          sqR (ofRat (R := R) qj) - sqR (β' j) ≤
            (sqR (ofRat (R := R) (t (blk j))) - sqR (s' (blk j))) / ofRat (P.p : Rat)) := by
    intro j; let g := blk j; have hs0 := (hs' g).1
    by_cases hz : s' g = 0
    · have hle0 : sqR (β' j) ≤ 0 := by
        have h1 := rangeSumR_le_of_nonneg_single (R := R) (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
          (f := fun k => sqR (β' k)) (fun k _ _ => sq_nonneg (β' k)) (hblk j).1 (hblk j).2.1
        have h2 := (hs' g).2
        rw [hz, show sqR (0 : R) = 0 from mul_zero 0] at h2; exact le_trans h1 h2
      have hβ0 : β' j = 0 := sqR_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg (β' j)))
      have hlo0 : loSat (P.lo j) 0 := by
        have h := (hβ' j).1; rw [hβ0] at h
        cases hlo : P.lo j with
        | none => trivial
        | some l => rw [hlo] at h; exact (ofRat_le_iff (R := R)).mp (by rw [ofRat_zero]; exact h)
      have hhi0 : hiSat (P.hi j) 0 := by
        have h := (hβ' j).2; rw [hβ0] at h
        cases hhi : P.hi j with
        | none => trivial
        | some h' => rw [hhi] at h; exact (ofRat_le_iff (R := R)).mp (by rw [ofRat_zero]; exact h)
      refine ⟨0, hlo0, hhi0, ?_, fun _ => rfl, fun hpos => absurd hz (af_ne_of_gt hpos)⟩
      rw [hβ0, ofRat_zero, af_sub_self, absR_zero]; exact hδ
    · have hpos : 0 < s' g := af_lt_of_le_of_ne hs0 (Ne.symm hz)
      have ht_gt : s' g < ofRat (R := R) (t g) := (ht g).2.2.2 hpos
      have hΔ_pos : 0 < sqR (ofRat (R := R) (t g)) - sqR (s' g) := af_sqR_sub_pos hpos ht_gt
      let fac : R := ofRat 2 * absR (β' j) + ofRat 1
      have hfac_pos : 0 < fac :=
        af_add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt ofRat_two_pos) (absR_nonneg (β' j)))
          zero_lt_one
      let margin : R := (sqR (ofRat (R := R) (t g)) - sqR (s' g)) / ofRat (P.p : Rat)
      let δj : R := minR δ (minR (ofRat 1) (margin / fac))
      have hδj_pos : 0 < δj :=
        lt_minR hδ (lt_minR zero_lt_one (div_pos (div_pos hΔ_pos hp_pos) hfac_pos))
      rcases exists_rat_approx_in_box_opt (P.lo j) (P.hi j) (β' j) (hβ' j).1 (hβ' j).2 hδj_pos
        with ⟨qj, hloq, hhiq, hdist⟩
      have hdist_1 : absR (ofRat (R := R) qj - β' j) ≤ ofRat 1 :=
        le_of_lt (af_lt_of_lt_of_le hdist (le_trans (minR_le_right _ _) (minR_le_left _ _)))
      have hdist_m : absR (ofRat (R := R) qj - β' j) ≤ margin / fac :=
        le_of_lt (af_lt_of_lt_of_le hdist (le_trans (minR_le_right _ _) (minR_le_right _ _)))
      have hdist_δ : absR (ofRat (R := R) qj - β' j) < δ :=
        af_lt_of_lt_of_le hdist (minR_le_left _ _)
      refine ⟨qj, hloq, hhiq, hdist_δ, fun h0 => absurd h0 hz, fun _ => ?_⟩
      have hle2 : absR (sqR (ofRat (R := R) qj) - sqR (β' j)) ≤ fac * (margin / fac) :=
        le_trans (sqR_sub_absR_le (β' j) (ofRat qj))
          (le_trans (mul_le_mul_of_nonneg_right
              (add_le_add_left hdist_1 (ofRat 2 * absR (β' j))) (absR_nonneg _))
            (mul_le_mul_of_nonneg_left hdist_m (le_of_lt hfac_pos)))
      rw [mul_comm, div_mul_cancel (af_ne_of_gt hfac_pos)] at hle2
      exact le_trans (le_absR _) hle2
  let q : RVec P.p := fun j => Classical.choose (hq_ex j)
  have hq := fun j => Classical.choose_spec (hq_ex j)
  have hq_norm : P.NormBounds q t := by
    intro g; refine ⟨(ht g).1, ?_⟩
    rw [← ofRat_le_iff (R := R), ofRat_rangeSum, ofRat_sq,
      rangeSumR_congr (fun j _ _ => ofRat_sq (q j))]
    by_cases hz : s' g = 0
    · have h0 : rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (ofRat (R := R) (q j))) = 0 := by
        unfold rangeSumR
        rw [finSumR_congr (g := fun _ => (0 : R)) (fun j => by
          by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
          · simp only [hr]
            have hgb : g = blk j := (hblk j).2.2 g hr
            have hqj0 : q j = 0 := (hq j).2.2.2.1 (hgb ▸ hz)
            rw [hqj0, ofRat_zero]; exact mul_zero 0
          · simp [hr]), finSumR_zero]
      rw [h0]; exact sq_nonneg _
    · have hpos : 0 < s' g := af_lt_of_le_of_ne (hs' g).1 (Ne.symm hz)
      have hΔ_nn : 0 ≤ (sqR (ofRat (R := R) (t g)) - sqR (s' g)) / ofRat (P.p : Rat) :=
        div_nonneg (le_of_lt (af_sqR_sub_pos hpos ((ht g).2.2.2 hpos))) hp_pos
      have hdiff_le :
          rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (ofRat (R := R) (q j))) -
          rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (β' j)) ≤
          sqR (ofRat (R := R) (t g)) - sqR (s' g) := by
        rw [← rangeSumR_sub]; unfold rangeSumR
        have hs : finSumR (fun j : Fin P.p =>
            if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
              sqR (ofRat (R := R) (q j)) - sqR (β' j) else 0) ≤
            finSumR (fun (_ : Fin P.p) =>
              (sqR (ofRat (R := R) (t g)) - sqR (s' g)) / ofRat (P.p : Rat)) :=
          finSumR_le fun j => by
            by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
            · simp only [hr]; have hgb : g = blk j := (hblk j).2.2 g hr
              have hstep : sqR (ofRat (R := R) (q j)) - sqR (β' j) ≤
                  (sqR (ofRat (R := R) (t (blk j))) - sqR (s' (blk j))) / ofRat (P.p : Rat) :=
                (hq j).2.2.2.2 (hgb ▸ hpos)
              simp only [← hgb] at hstep; exact hstep
            · simp only [hr, ↓reduceIte]; exact hΔ_nn
        rwa [finSumR_const, mul_comm, div_mul_cancel (af_ne_of_gt hp_pos)] at hs
      exact af_le_of_sub_le_sub hdiff_le (hs' g).2
  have hbd : ofRat (R := R) bound ≤ P.objR (fun j => ofRat (q j)) (fun g => ofRat (t g)) := by
    rw [P.objR_ofRat]; exact ofRat_le (hrat q t (fun j => ⟨(hq j).1, (hq j).2.1⟩) hq_norm)
  have hnear := hcont (fun j => ofRat (q j)) (fun g => ofRat (t g))
    (fun j => (hq j).2.2.1) (fun g => (ht g).2.1)
  exact af_lt_add_of_le_of_absR_sub_lt hbd hnear

private theorem cardFeas_of_eq {p : Nat} {mode : CardMode} {q : RVec p} {β' : Fin p → R}
    (hcard : CardFeasR mode β') (heq : supportCount q = supportSizeR β') : CardFeas mode q := by
  cases mode with
  | atMost K => unfold CardFeas; unfold CardFeasR at hcard; rw [heq]; exact hcard
  | exact K => unfold CardFeas; unfold CardFeasR at hcard; rw [heq]; exact hcard

/-- Extended-box (`Option Rat`) support- and `MinEffectFeas`-preserving rational approximation
(covers finite boxes `[lo, hi]`, nonnegative half-lines `[0, +∞)`, and unconstrained `(-∞, +∞)`). -/
public theorem exists_rat_approx_in_box_opt_min_effect (lo hi : Option Rat) (δ : Rat) (hδ : 0 ≤ δ)
    (x : R) (hlo : loSatR lo x) (hhi : hiSatR hi x)
    (hme : x = 0 ∨ ofRat (R := R) δ ≤ absR x) {ε : R} (hε : 0 < ε) :
    ∃ q : Rat, loSat lo q ∧ hiSat hi q ∧ (q = 0 ↔ x = 0) ∧ (q = 0 ∨ δ ≤ q.abs) ∧
      absR (ofRat (R := R) q - x) < ε := by
  rcases archimedean x with ⟨M1, hM1⟩
  rcases archimedean (-x) with ⟨M2, hM2⟩
  let lo' : Rat := match lo with | some l => l | none => -((M2 : Rat) + 1)
  let hi' : Rat := match hi with | some h => h | none => (M1 : Rat) + 1
  have hlo' : ofRat (R := R) lo' ≤ x := by
    cases lo with
    | some l => exact hlo
    | none =>
      dsimp only [lo']; rw [ofRat_neg, ofRat_add]
      have h1 := af_neg_le_neg (le_of_lt (af_lt_trans hM2 (af_lt_add_pos_right _ zero_lt_one)))
      rwa [af_neg_neg] at h1
  have hhi' : x ≤ ofRat (R := R) hi' := by
    cases hi with
    | some h => exact hhi
    | none =>
      dsimp only [hi']; rw [ofRat_add]
      exact le_of_lt (af_lt_trans hM1 (af_lt_add_pos_right _ zero_lt_one))
  rcases exists_rat_approx_in_box_min_effect lo' hi' δ hδ x hlo' hhi' hme hε with
    ⟨q, hql, hqh, hsupp, hmeq, hdist⟩
  refine ⟨q, ?_, ?_, hsupp, hmeq, hdist⟩
  · cases lo with
    | none => trivial
    | some _ => exact hql
  · cases hi with
    | none => trivial
    | some _ => exact hqh

/-- Support- & `MinEffectFeas`-preserving rational approximation directly on `UnifiedProb.l0ObjR`
via `UnifiedProb.objR_continuous` at `s = 0` (ZERO `toBwenProblem`, ZERO `hlo`, ZERO `hhi`, ZERO
`hcurv` — covers nonnegative Beer-Lambert `[0, +∞)^p` and zero-curvature columns!). -/
public theorem UnifiedProb.exists_rat_approx_l0_same_supp (P : UnifiedProb) (lam0 : RVec P.p)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen) {δ_min : Rat} (hδ : 0 ≤ δ_min)
    (β' : Fin P.p → R) (hβ' : P.BoxFeasR β') (hme : MinEffectFeasR δ_min β')
    {ε : R} (hε : 0 < ε) :
    ∃ q : RVec P.p, P.BoxFeas q ∧ (∀ j : Fin P.p, q j = 0 ↔ β' j = 0) ∧
      supportCount q = supportSizeR β' ∧ MinEffectFeas δ_min q ∧
      absR (P.l0ObjR lam0 (fun j => ofRat (R := R) (q j)) - P.l0ObjR lam0 β') < ε := by
  rcases P.objR_continuous β' (fun _ => 0) hε with ⟨δ, hδ_pos, hcont⟩
  have hex : ∀ j : Fin P.p,
      ∃ qj : Rat, loSat (P.lo j) qj ∧ hiSat (P.hi j) qj ∧ (qj = 0 ↔ β' j = 0) ∧
        (qj = 0 ∨ δ_min ≤ qj.abs) ∧ absR (ofRat (R := R) qj - β' j) < δ :=
    fun j => exists_rat_approx_in_box_opt_min_effect (P.lo j) (P.hi j) δ_min hδ (β' j)
      (hβ' j).1 (hβ' j).2 (hme j) hδ_pos
  let q : RVec P.p := fun j => Classical.choose (hex j)
  have hq := fun j => Classical.choose_spec (hex j)
  have hsupp_eq : suppEqR (fun j => ofRat (R := R) (q j)) β' := fun j => by
    rw [ofRat_eq_zero_iff]; exact (hq j).2.2.1
  have hcard_eq : supportCount q = supportSizeR β' := by
    rw [← L0BwenProb.supportSizeR_ofRat (R := R) q]
    exact L0BwenProb.supportSizeR_eq_of_suppEq _ _ hsupp_eq
  have hl0_same :
      finSumR (fun j => open Classical in if ofRat (R := R) (q j) = 0 then (0 : R)
        else ofRat (lam0 j)) =
      finSumR (fun j => open Classical in if β' j = 0 then (0 : R) else ofRat (lam0 j)) := by
    refine finSumR_congr fun j => ?_
    by_cases h0 : β' j = 0
    · simp [h0, (hsupp_eq j).mpr h0]
    · have h0q : ofRat (R := R) (q j) ≠ 0 := fun hz => h0 ((hsupp_eq j).mp hz)
      simp [h0, h0q]
  have hdiff : P.l0ObjR lam0 (fun j => ofRat (R := R) (q j)) - P.l0ObjR lam0 β' =
      P.objR (fun j => ofRat (R := R) (q j)) (fun _ => 0) - P.objR β' (fun _ => 0) := by
    rw [P.l0ObjR_eq_objR_add_l0 lam0 hbwen, P.l0ObjR_eq_objR_add_l0 lam0 hbwen, hl0_same]
    exact af_add_sub_add_right _ _ _
  refine ⟨q, fun j => ⟨(hq j).1, (hq j).2.1⟩, fun j => (hq j).2.2.1, hcard_eq,
    fun j => (hq j).2.2.2.1, ?_⟩
  rw [hdiff]
  exact hcont (fun j => ofRat (q j)) (fun _ => 0) (fun j => (hq j).2.2.2.2) (fun _ => by
    rw [af_sub_self, absR_zero]; exact hδ_pos)

/-- Core support- & `MinEffectFeas`-preserving rational approximation for `L0BwenProb`. -/
public theorem L0BwenProb.exists_rat_approx_same_supp {m p : Nat} (P : L0BwenProb m p)
    {δ_min : Rat} (hδ : 0 ≤ δ_min) (β' : Fin p → R)
    (hβ' : P.toBwenProblem.BoxFeasR β') (hme : MinEffectFeasR δ_min β')
    {ε : R} (hε : 0 < ε) :
    ∃ q : RVec p, P.BoxFeas q ∧ (∀ j : Fin p, q j = 0 ↔ β' j = 0) ∧
      supportCount q = supportSizeR β' ∧ MinEffectFeas δ_min q ∧
      absR (P.objR (fun j => ofRat (R := R) (q j)) - P.objR β') < ε := by
  rcases P.toBwenProblem.objR_continuous β' hε with ⟨δ, hδ_pos, hcont⟩
  have hex : ∀ j : Fin p,
      ∃ qj : Rat, P.lo j ≤ qj ∧ qj ≤ P.hi j ∧ (qj = 0 ↔ β' j = 0) ∧
        (qj = 0 ∨ δ_min ≤ qj.abs) ∧ absR (ofRat (R := R) qj - β' j) < δ :=
    fun j => exists_rat_approx_in_box_min_effect (P.lo j) (P.hi j) δ_min hδ (β' j)
      (hβ' j).1 (hβ' j).2 (hme j) hδ_pos
  let q : RVec p := fun j => Classical.choose (hex j)
  have hq := fun j => Classical.choose_spec (hex j)
  have hsupp_eq : suppEqR (fun j => ofRat (R := R) (q j)) β' := fun j => by
    rw [ofRat_eq_zero_iff]; exact (hq j).2.2.1
  have hcard_eq : supportCount q = supportSizeR β' := by
    rw [← L0BwenProb.supportSizeR_ofRat (R := R) q]
    exact L0BwenProb.supportSizeR_eq_of_suppEq _ _ hsupp_eq
  have hl0_same :
      finSumR (fun j => open Classical in if ofRat (R := R) (q j) = 0 then (0 : R)
        else ofRat (P.lam0 j)) =
      finSumR (fun j => open Classical in if β' j = 0 then (0 : R) else ofRat (P.lam0 j)) := by
    refine finSumR_congr fun j => ?_
    by_cases h0 : β' j = 0
    · simp [h0, (hsupp_eq j).mpr h0]
    · have h0q : ofRat (R := R) (q j) ≠ 0 := fun hz => h0 ((hsupp_eq j).mp hz)
      simp [h0, h0q]
  have hdiff : P.objR (fun j => ofRat (R := R) (q j)) - P.objR β' =
      P.toBwenProblem.objR (fun j => ofRat (R := R) (q j)) - P.toBwenProblem.objR β' := by
    rw [P.objR_eq_bwen_add_l0, P.objR_eq_bwen_add_l0, hl0_same]; exact af_add_sub_add_right _ _ _
  refine ⟨q, fun j => ⟨(hq j).1, (hq j).2.1⟩, fun j => (hq j).2.2.1, hcard_eq,
    fun j => (hq j).2.2.2.1, ?_⟩
  rw [hdiff]; exact hcont (fun j => ofRat (q j)) (fun j => (hq j).2.2.2.2)

/-- **Universal `ℚ^p → R^p` Optimality Lift for `ℓ₀`-Penalized `L0BwenProb` (`<= std3`):** -/
public theorem L0BwenProb.lift_rat_l0_opt_to_archimedean {m p : Nat} (P : L0BwenProb m p)
    {bound : Rat} (hrat : ∀ β' : RVec p, P.BoxFeas β' → bound ≤ P.primalL0Obj β') :
    ∀ β' : Fin p → R, P.toBwenProblem.BoxFeasR β' → ofRat (R := R) bound ≤ P.objR β' := by
  intro β' hβ'; apply le_of_forall_pos_lt; intro ε hε
  have hme0 : MinEffectFeasR (R := R) 0 β' := fun j =>
    Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β' j))
  rcases P.exists_rat_approx_same_supp Rat.le_refl β' hβ' hme0 hε with ⟨q, hq_feas, _, _, _, hnear⟩
  have hbd : ofRat (R := R) bound ≤ P.objR (fun j => ofRat (q j)) := by
    rw [P.objR_ofRat]; exact ofRat_le (hrat q hq_feas)
  exact af_lt_add_of_le_of_absR_sub_lt hbd hnear

/-- **Universal `ℚ^p → R^p` Cardinality-Constrained (`‖β‖₀ ≤ K` and `‖β‖₀ = K`) `ℓ₀` Lift:** -/
public theorem L0BwenProb.lift_rat_card_opt_to_archimedean {m p : Nat} (P : L0BwenProb m p)
    (mode : CardMode) {bound : Rat}
    (hrat : ∀ β' : RVec p, P.BoxFeas β' → CardFeas mode β' → bound ≤ P.primalL0Obj β') :
    ∀ β' : Fin p → R, P.toBwenProblem.BoxFeasR β' → CardFeasR mode β' →
      ofRat (R := R) bound ≤ P.objR β' := by
  intro β' hβ' hcard; apply le_of_forall_pos_lt; intro ε hε
  have hme0 : MinEffectFeasR (R := R) 0 β' := fun j =>
    Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β' j))
  rcases P.exists_rat_approx_same_supp Rat.le_refl β' hβ' hme0 hε with
    ⟨q, hq_feas, _, hcard_eq, _, hnear⟩
  have hbd : ofRat (R := R) bound ≤ P.objR (fun j => ofRat (q j)) := by
    rw [P.objR_ofRat]; exact ofRat_le (hrat q hq_feas (cardFeas_of_eq hcard hcard_eq))
  exact af_lt_add_of_le_of_absR_sub_lt hbd hnear

/-- **Universal `ℚ^p → R^p` Cardinality + `MinEffectFeas` `ℓ₀` Lift:** -/
public theorem L0BwenProb.lift_rat_min_effect_opt_to_archimedean {m p : Nat} (P : L0BwenProb m p)
    (mode : CardMode) {δ_min : Rat} (hδ : 0 ≤ δ_min) {bound : Rat}
    (hrat : ∀ β' : RVec p, P.BoxFeas β' → CardFeas mode β' → MinEffectFeas δ_min β' →
      bound ≤ P.primalL0Obj β') :
    ∀ β' : Fin p → R, P.toBwenProblem.BoxFeasR β' → CardFeasR mode β' →
      MinEffectFeasR δ_min β' → ofRat (R := R) bound ≤ P.objR β' := by
  intro β' hβ' hcard hme; apply le_of_forall_pos_lt; intro ε hε
  rcases P.exists_rat_approx_same_supp hδ β' hβ' hme hε with
    ⟨q, hq_feas, _, hcard_eq, hq_me, hnear⟩
  have hbd : ofRat (R := R) bound ≤ P.objR (fun j => ofRat (q j)) := by
    rw [P.objR_ofRat]; exact ofRat_le (hrat q hq_feas (cardFeas_of_eq hcard hcard_eq) hq_me)
  exact af_lt_add_of_le_of_absR_sub_lt hbd hnear

private theorem lift_topm_rashomon_core {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {δ_min : Rat} (hδ0 : 0 ≤ δ_min) {M : Nat} {pool : TopMPool p} {tol : Rat}
    (hvalid : TopMPoolValid P mode M pool)
    (hout : ∀ q : RVec p, P.BoxFeas q → CardFeas mode q → MinEffectFeas δ_min q →
      (∀ a : Nat, a < pool.len → ¬ suppEq q (pool.beta a)) →
      pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - P.primalL0Obj q ≤ tol)
    (hin : ∀ a : Nat, a < pool.len →
      ∀ q : RVec p, P.BoxFeas q → CardFeas mode q → MinEffectFeas δ_min q →
      suppEq q (pool.beta a) → pool.pHi a - P.primalL0Obj q ≤ tol) :
    (∀ β' : Fin p → R, P.toBwenProblem.BoxFeasR β' → CardFeasR mode β' →
      MinEffectFeasR δ_min β' →
      (∀ a : Nat, a < pool.len → ¬ suppEqR β' (fun j => ofRat (pool.beta a j))) →
      pool.len = M ∧ 0 < M ∧
        ofRat (R := R) (pool.pHi (M - 1)) - P.objR β' ≤ ofRat tol ∧
        P.objR (fun j => ofRat (pool.beta (M - 1) j)) - P.objR β' ≤ ofRat tol) ∧
    (∀ a : Nat, a < pool.len →
      ∀ β' : Fin p → R, P.toBwenProblem.BoxFeasR β' → CardFeasR mode β' →
      MinEffectFeasR δ_min β' → suppEqR β' (fun j => ofRat (pool.beta a j)) →
      ofRat (R := R) (pool.pHi a) - P.objR β' ≤ ofRat tol ∧
        P.objR (fun j => ofRat (pool.beta a j)) - P.objR β' ≤ ofRat tol) := by
  constructor
  · intro β' hβ' hcard hme hnot
    rcases P.exists_rat_approx_same_supp hδ0 β' hβ' hme (zero_lt_one (R := R)) with
      ⟨q0, hq0_feas, hq0_supp, hq0_card_eq, hq0_me, _⟩
    have hq0_not : ∀ a : Nat, a < pool.len → ¬ suppEq q0 (pool.beta a) := fun a ha hsq =>
      hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hq0_supp j).symm.trans (hsq j)
    have ⟨hfull, hMpos, _⟩ := hout q0 hq0_feas (cardFeas_of_eq hcard hq0_card_eq) hq0_me hq0_not
    have hbound : ofRat (R := R) (pool.pHi (M - 1) - tol) ≤ P.objR β' := by
      apply le_of_forall_pos_lt; intro ε hε
      rcases P.exists_rat_approx_same_supp hδ0 β' hβ' hme hε with
        ⟨q, hq_feas, hq_supp, hq_card_eq, hq_me, hnear⟩
      have hq_not : ∀ a : Nat, a < pool.len → ¬ suppEq q (pool.beta a) := fun a ha hsq =>
        hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hq_supp j).symm.trans (hsq j)
      have hq_opt := (hout q hq_feas (cardFeas_of_eq hcard hq_card_eq) hq_me hq_not).2.2
      have hbd : ofRat (R := R) (pool.pHi (M - 1) - tol) ≤ P.objR (fun j => ofRat (q j)) := by
        rw [P.objR_ofRat]; exact ofRat_le (r_sub_le_swap hq_opt)
      exact af_lt_add_of_le_of_absR_sub_lt hbd hnear
    rw [ofRat_sub] at hbound
    have hobj_mR : P.objR (fun j => ofRat (R := R) (pool.beta (M - 1) j)) ≤
        ofRat (pool.pHi (M - 1)) := by
      rw [P.objR_ofRat]
      have hlt : M - 1 < pool.len := by rw [hfull]; exact Nat.sub_lt hMpos Nat.zero_lt_one
      exact ofRat_le (hvalid.2.1 (M - 1) hlt).2.2
    have h1 := af_sub_le_swap hbound
    exact ⟨hfull, hMpos, h1, le_trans (af_sub_le hobj_mR (le_refl _)) h1⟩
  · intro a ha β' hβ' hcard hme hsupp
    have hbound : ofRat (R := R) (pool.pHi a - tol) ≤ P.objR β' := by
      apply le_of_forall_pos_lt; intro ε hε
      rcases P.exists_rat_approx_same_supp hδ0 β' hβ' hme hε with
        ⟨q, hq_feas, hq_supp, hq_card_eq, hq_me, hnear⟩
      have hq_supp_a : suppEq q (pool.beta a) := fun j => by
        have hs := hsupp j; rw [ofRat_eq_zero_iff] at hs; exact (hq_supp j).trans hs
      have hq_opt := hin a ha q hq_feas (cardFeas_of_eq hcard hq_card_eq) hq_me hq_supp_a
      have hbd : ofRat (R := R) (pool.pHi a - tol) ≤ P.objR (fun j => ofRat (q j)) := by
        rw [P.objR_ofRat]; exact ofRat_le (r_sub_le_swap hq_opt)
      exact af_lt_add_of_le_of_absR_sub_lt hbd hnear
    rw [ofRat_sub] at hbound
    have hobj_aR : P.objR (fun j => ofRat (R := R) (pool.beta a j)) ≤ ofRat (pool.pHi a) := by
      rw [P.objR_ofRat]; exact ofRat_le (hvalid.2.1 a ha).2.2
    have h1 := af_sub_le_swap hbound
    exact ⟨h1, le_trans (af_sub_le hobj_aR (le_refl _)) h1⟩

/-- **Universal `ℚ^p → R^p` Top-`M` Rashomon Pool Optimality Lift (`<= std3`):** -/
public theorem L0BwenProb.lift_topm_rashomon_to_archimedean {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {M : Nat} {pool : TopMPool p} {tol : Rat}
    (hinv : L0TopMPoolInv P mode M pool tol []) :
    (∀ β' : Fin p → R, P.toBwenProblem.BoxFeasR β' → CardFeasR mode β' →
      (∀ a : Nat, a < pool.len → ¬ suppEqR β' (fun j => ofRat (pool.beta a j))) →
      pool.len = M ∧ 0 < M ∧
        ofRat (R := R) (pool.pHi (M - 1)) - P.objR β' ≤ ofRat tol ∧
        P.objR (fun j => ofRat (pool.beta (M - 1) j)) - P.objR β' ≤ ofRat tol) ∧
    (∀ a : Nat, a < pool.len →
      ∀ β' : Fin p → R, P.toBwenProblem.BoxFeasR β' → CardFeasR mode β' →
      suppEqR β' (fun j => ofRat (pool.beta a j)) →
      ofRat (R := R) (pool.pHi a) - P.objR β' ≤ ofRat tol ∧
        P.objR (fun j => ofRat (pool.beta a j)) - P.objR β' ≤ ofRat tol) := by
  have hrash := l0_topm_stack_empty_rashomon_opt hinv
  have hcore := lift_topm_rashomon_core (R := R) Rat.le_refl hrash.1
    (fun q hq hc _ hnot => let r := hrash.2.1 q hq hc hnot; ⟨r.1, r.2.1, r.2.2.1⟩)
    (fun a ha q hq hc _ hs => (hrash.2.2.1 a ha q hq hc hs).1)
  have hme0 : ∀ β' : Fin p → R, MinEffectFeasR (R := R) 0 β' := fun β' j =>
    Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β' j))
  exact ⟨fun β' hβ' hc hnot => hcore.1 β' hβ' hc (hme0 β') hnot,
    fun a ha β' hβ' hc hs => hcore.2 a ha β' hβ' hc (hme0 β') hs⟩

/-- **Universal `ℚ^p → R^p` Minimum-Effect Top-`M` Rashomon Pool Optimality Lift (`<= std3`):** -/
public theorem L0BwenProb.lift_topm_min_effect_rashomon_to_archimedean {m p : Nat}
    {P : L0BwenProb m p} {mode : CardMode} {δ_min : Rat} (hδ : 0 < δ_min)
    {M : Nat} {pool : TopMPool p} {tol : Rat}
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol []) :
    (∀ β' : Fin p → R, P.toBwenProblem.BoxFeasR β' → CardFeasR mode β' →
      MinEffectFeasR δ_min β' →
      (∀ a : Nat, a < pool.len → ¬ suppEqR β' (fun j => ofRat (pool.beta a j))) →
      pool.len = M ∧ 0 < M ∧
        ofRat (R := R) (pool.pHi (M - 1)) - P.objR β' ≤ ofRat tol ∧
        P.objR (fun j => ofRat (pool.beta (M - 1) j)) - P.objR β' ≤ ofRat tol) ∧
    (∀ a : Nat, a < pool.len →
      ∀ β' : Fin p → R, P.toBwenProblem.BoxFeasR β' → CardFeasR mode β' →
      MinEffectFeasR δ_min β' → suppEqR β' (fun j => ofRat (pool.beta a j)) →
      ofRat (R := R) (pool.pHi a) - P.objR β' ≤ ofRat tol ∧
        P.objR (fun j => ofRat (pool.beta a j)) - P.objR β' ≤ ofRat tol) := by
  have hrash := l0_topm_min_effect_rashomon_opt hδ hinv
  exact lift_topm_rashomon_core (R := R) (Rat.le_of_lt hδ) hrash.1.1
    (fun q hq hc hm hnot => let r := hrash.2.2.2.1 q hq hc hm hnot; ⟨r.1, r.2.1, r.2.2.1⟩)
    (fun a ha q hq hc hm hs => (hrash.2.2.2.2.1 a ha q hq hc hm hs).1)

end ContinuityAndLift

/-! ## 3. Sharp Strong-Convexity Primal Distance (`ρ_min * ‖βOut - β*‖₂² ≤ 2 * tol`) in `R` -/

section StrongConvexity

variable {R : Type u} [ArchimedeanField R]

private theorem le_convex_comb {a b t l : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1)
    (ha : l ≤ a) (hb : l ≤ b) : l ≤ (ofRat 1 - t) * a + t * b := by
  have h1 := mul_le_mul_of_nonneg_left ha (af_sub_nn ht1)
  have h2 := mul_le_mul_of_nonneg_left hb ht0
  have hs := af_add_le h1 h2; rwa [af_convex_self] at hs

private theorem convex_comb_le {a b t u : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1)
    (ha : a ≤ u) (hb : b ≤ u) : (ofRat 1 - t) * a + t * b ≤ u := by
  have h1 := mul_le_mul_of_nonneg_left ha (af_sub_nn ht1)
  have h2 := mul_le_mul_of_nonneg_left hb ht0
  have hs := af_add_le h1 h2; rwa [af_convex_self] at hs

/-- Shared `t → 0+` strong-convexity extraction yielding `ofRat ρMin * D ≤ ofRat (2 * tol)`. -/
private theorem strong_convexity_finish {F_star F_out D : R} {ρMin tol : Rat}
    (_hρPos : 0 < ρMin) (_hD : 0 ≤ D) (hle_opt : F_star ≤ F_out)
    (hgap : F_out - F_star ≤ ofRat tol)
    (hstep : ∀ t : R, 0 < t → t < ofRat 1 →
      F_star ≤ (ofRat 1 - t) * F_star + t * F_out - ofRat (ρMin / 2) * t * (ofRat 1 - t) * D) :
    ofRat (R := R) ρMin * D ≤ ofRat (2 * tol) := by
  have htol_nn : (0 : R) ≤ ofRat tol := le_trans (af_sub_nn hle_opt) hgap
  have h2tol_nn : (0 : R) ≤ ofRat (2 * tol) := by
    rw [ofRat_mul]; exact mul_nonneg (le_of_lt ofRat_two_pos) htol_nn
  let A : R := ofRat ρMin * D
  let B : R := ofRat (2 * tol)
  have hbound : ∀ t : R, 0 < t → t < ofRat 1 → (ofRat 1 - t) * A ≤ B := by
    intro t ht0 ht1
    have hs := hstep t ht0 ht1
    rw [af_convex_eq_add_mul_sub] at hs
    have hmul_gap := mul_le_mul_of_nonneg_left hgap (le_of_lt ht0)
    have hmul_t : t * (ofRat (ρMin / 2) * (ofRat 1 - t) * D) ≤ t * ofRat tol := by
      rw [show t * (ofRat (ρMin / 2) * (ofRat 1 - t) * D) =
        ofRat (ρMin / 2) * t * (ofRat 1 - t) * D by ac_rfl]
      exact le_trans (af_le_of_le_add_sub hs) hmul_gap
    have hcancel_t : ofRat (ρMin / 2) * (ofRat 1 - t) * D ≤ ofRat tol := by
      by_cases hle : ofRat (ρMin / 2) * (ofRat 1 - t) * D ≤ ofRat tol
      · exact hle
      · exfalso
        exact af_not_le_of_lt (mul_lt_mul_of_pos_left (af_lt_of_not_le hle) ht0) hmul_t
    have hmul2 := mul_le_mul_of_nonneg_left hcancel_t (le_of_lt (ofRat_two_pos (R := R)))
    have h2_eq : ofRat (R := R) 2 * ofRat (ρMin / 2) = ofRat ρMin := by
      rw [← ofRat_mul, r_mul_div_cancel (by decide : (2 : Rat) ≠ 0)]
    dsimp only [A, B]; rw [ofRat_mul, ← h2_eq]
    rwa [show ofRat (R := R) 2 * (ofRat (ρMin / 2) * (ofRat 1 - t) * D) =
      (ofRat 1 - t) * (ofRat 2 * ofRat (ρMin / 2) * D) by ac_rfl] at hmul2
  by_cases hle : A ≤ B
  · exact hle
  · exfalso
    have hBA : B < A := af_lt_of_not_le hle
    have hApos : 0 < A := af_lt_of_le_of_lt h2tol_nn hBA
    have hgapAB : 0 < A - B := af_sub_pos hBA
    let t : R := minR (ofRat (1 / 2)) ((A - B) / (ofRat 2 * A))
    have ht_pos : 0 < t := lt_minR ofRat_half_pos (div_pos hgapAB (mul_pos ofRat_two_pos hApos))
    have hhalf_lt1 : ofRat (R := R) (1 / 2) < ofRat 1 := by
      have h2h : ofRat (R := R) (1 / 2) + ofRat (1 / 2) = ofRat 1 := by
        rw [← af_two_mul, ← ofRat_mul, r_mul_div_cancel (by decide : (2 : Rat) ≠ 0)]
      rw [← h2h]; exact af_lt_add_pos_right _ ofRat_half_pos
    have ht_lt1 : t < ofRat 1 := af_lt_of_le_of_lt (minR_le_left _ _) hhalf_lt1
    have hts := hbound t ht_pos ht_lt1
    have hmul := mul_le_mul_of_nonneg_right (minR_le_right _ _ : t ≤ (A - B) / (ofRat 2 * A))
      (le_of_lt hApos)
    have hcancel : (A - B) / (ofRat 2 * A) * A = (A - B) / ofRat 2 := by
      have h2ne : ofRat (R := R) 2 ≠ 0 := af_ne_of_gt ofRat_two_pos
      apply mul_right_cancel h2ne
      rw [div_mul_cancel h2ne, show (A - B) / (ofRat 2 * A) * A * ofRat 2 =
        (A - B) / (ofRat 2 * A) * (ofRat 2 * A) by ac_rfl,
        div_mul_cancel (af_ne_of_gt (mul_pos ofRat_two_pos hApos))]
    rw [hcancel] at hmul
    have hhalf : (A - B) / ofRat 2 < A - B := by
      rw [div_lt_iff ofRat_two_pos, mul_comm, af_two_mul]; exact af_lt_add_pos_right _ hgapAB
    rw [af_sub_mul, one_mul] at hts
    exact af_not_le_of_lt (af_lt_of_le_of_lt hmul hhalf) (af_sub_le_swap hts)

private theorem asym_l1_convex {lp ln : Rat} (hlam : 0 ≤ lp + ln)
    {t a b : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) :
    let z := (ofRat 1 - t) * a + t * b
    ofRat lp * posPartR z + ofRat ln * negPartR z ≤
      (ofRat 1 - t) * (ofRat lp * posPartR a + ofRat ln * negPartR a) +
      t * (ofRat lp * posPartR b + ofRat ln * negPartR b) := by
  intro z; rw [asym_l1_decomp, asym_l1_decomp, asym_l1_decomp]
  have hcoeff_nn : (0 : R) ≤ (ofRat lp + ofRat ln) / ofRat 2 := by
    rw [← ofRat_add]; exact div_nonneg (ofRat_nonneg hlam) ofRat_two_pos
  have habs : absR z ≤ (ofRat 1 - t) * absR a + t * absR b := by
    dsimp only [z]; have ht := absR_triangle ((ofRat 1 - t) * a) (t * b)
    rwa [absR_mul, absR_mul, absR_of_nonneg (af_sub_nn ht1), absR_of_nonneg ht0] at ht
  have hm := add_le_add_right (mul_le_mul_of_nonneg_left habs hcoeff_nn)
    (((ofRat lp - ofRat ln) / ofRat 2) * z)
  dsimp only [z] at hm ⊢
  have heq :
      ((ofRat lp + ofRat ln) / ofRat 2) * ((ofRat 1 - t) * absR a + t * absR b) +
        ((ofRat lp - ofRat ln) / ofRat 2) * ((ofRat 1 - t) * a + t * b) =
      (ofRat 1 - t) *
          (((ofRat lp + ofRat ln) / ofRat 2) * absR a + ((ofRat lp - ofRat ln) / ofRat 2) * a) +
        t * (((ofRat lp + ofRat ln) / ofRat 2) * absR b +
          ((ofRat lp - ofRat ln) / ofRat 2) * b) := by
    simp only [left_distrib]; ac_rfl
  rwa [heq] at hm

private theorem penCoordR_strongly_convex {lp ln ρ ρMin : Rat}
    (hlam : 0 ≤ lp + ln) (hρMin : ofRat (R := R) ρMin ≤ ofRat ρ)
    {t a b : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) :
    let z := (ofRat 1 - t) * a + t * b
    (ofRat lp * posPartR z + ofRat ln * negPartR z + ofRat (ρ / 2) * sqR z) ≤
      (ofRat 1 - t) * (ofRat lp * posPartR a + ofRat ln * negPartR a + ofRat (ρ / 2) * sqR a) +
      t * (ofRat lp * posPartR b + ofRat ln * negPartR b + ofRat (ρ / 2) * sqR b) -
      ofRat (ρMin / 2) * t * (ofRat 1 - t) * sqR (b - a) := by
  intro z
  have hl1 := asym_l1_convex (R := R) hlam ht0 ht1 (a := a) (b := b)
  have hρ_le : ofRat (R := R) (ρMin / 2) ≤ ofRat (ρ / 2) := by
    rw [ofRat_div ρMin 2 (by decide), ofRat_div ρ 2 (by decide), div_le_iff ofRat_two_pos,
      div_mul_cancel (af_ne_of_gt ofRat_two_pos)]
    exact hρMin
  have hmul := mul_le_mul_of_nonneg_right hρ_le
    (mul_nonneg (mul_nonneg ht0 (af_sub_nn ht1)) (sq_nonneg (b - a)))
  have hsq : ofRat (ρ / 2) * sqR z ≤
      (ofRat 1 - t) * (ofRat (ρ / 2) * sqR a) + t * (ofRat (ρ / 2) * sqR b) -
      ofRat (ρMin / 2) * t * (ofRat 1 - t) * sqR (b - a) := by
    dsimp only [z]
    rw [sqR_convex_comb t a b, af_mul_sub, left_distrib,
      show ofRat (ρ / 2) * ((ofRat 1 - t) * sqR a) = (ofRat 1 - t) * (ofRat (ρ / 2) * sqR a) by
        ac_rfl,
      show ofRat (ρ / 2) * (t * sqR b) = t * (ofRat (ρ / 2) * sqR b) by ac_rfl,
      show ofRat (ρMin / 2) * t * (ofRat 1 - t) * sqR (b - a) =
        ofRat (ρMin / 2) * (t * (ofRat 1 - t) * sqR (b - a)) by ac_rfl,
      show ofRat (ρ / 2) * (t * (ofRat 1 - t) * sqR (b - a)) =
        ofRat (ρ / 2) * (t * (ofRat 1 - t) * sqR (b - a)) from rfl]
    exact af_sub_le (le_refl _) hmul
  have htot := af_add_le hl1 hsq
  dsimp only [z] at htot ⊢
  rwa [af_convex_add_sub] at htot

private theorem dataFit_convex {m p : Nat} (X : Fin m → Fin p → Rat) (y : RVec m)
    {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) (a b : Fin p → R) :
    let z : Fin p → R := fun j => (ofRat 1 - t) * a j + t * b j
    ofRat (1 / 2) * normSqR (fun i => ofRat (y i) - finSumR (fun j => ofRat (X i j) * z j)) ≤
      (ofRat 1 - t) *
        (ofRat (1 / 2) * normSqR (fun i => ofRat (y i) - finSumR (fun j => ofRat (X i j) * a j))) +
      t *
        (ofRat (1 / 2) * normSqR (fun i => ofRat (y i) - finSumR (fun j => ofRat (X i j) * b j)))
    := by
  intro z
  let ra : Fin m → R := fun i => ofRat (y i) - finSumR (fun j => ofRat (X i j) * a j)
  let rb : Fin m → R := fun i => ofRat (y i) - finSumR (fun j => ofRat (X i j) * b j)
  have hres : ∀ i : Fin m,
      ofRat (y i) - finSumR (fun j => ofRat (X i j) * z j) = (ofRat 1 - t) * ra i + t * rb i := by
    intro i; dsimp only [z, ra, rb]
    rw [finSumR_congr (g := fun j => (ofRat 1 - t) * (ofRat (X i j) * a j) +
        t * (ofRat (X i j) * b j)) (fun j => by rw [left_distrib]; congr 1 <;> ac_rfl),
      finSumR_add, finSumR_mul_left, finSumR_mul_left]
    exact af_convex_sub _ _ _ _
  have hsum : normSqR (fun i => ofRat (y i) - finSumR (fun j => ofRat (X i j) * z j)) ≤
      (ofRat 1 - t) * normSqR ra + t * normSqR rb := by
    unfold normSqR; rw [← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_add]
    refine finSumR_le fun i => ?_
    dsimp only; rw [hres i, sqR_convex_comb t (ra i) (rb i)]
    exact af_sub_le_self _ (mul_nonneg (mul_nonneg ht0 (af_sub_nn ht1)) (sq_nonneg (rb i - ra i)))
  have hm := mul_le_mul_of_nonneg_left hsum (le_of_lt ofRat_half_pos)
  rw [left_distrib,
    show ofRat (1 / 2) * ((ofRat 1 - t) * normSqR ra) =
      (ofRat 1 - t) * (ofRat (1 / 2) * normSqR ra) by ac_rfl,
    show ofRat (1 / 2) * (t * normSqR rb) =
      t * (ofRat (1 / 2) * normSqR rb) by ac_rfl] at hm
  exact hm

/-- **Sharp Strong-Convexity Primal Distance Theorem for `BwenProblem` (`<= std3`):** -/
public theorem BwenProblem.primal_dist_sq_le {m n : Nat} (P : BwenProblem m n)
    {βOut βStar : Fin n → R} {ρMin tol : Rat}
    (hOut : P.BoxFeasR βOut) (hStar : P.BoxFeasR βStar)
    (hρPos : 0 < ρMin) (hρ : ∀ j : Fin n, ofRat (R := R) ρMin ≤ ofRat (P.rho j))
    (hgap : P.objR βOut - P.objR βStar ≤ ofRat tol)
    (hmin : ∀ z : Fin n → R, P.BoxFeasR z → P.objR βStar ≤ P.objR z) :
    ofRat (R := R) ρMin * normSqR (fun j => βOut j - βStar j) ≤ ofRat (2 * tol) := by
  apply strong_convexity_finish hρPos (normSqR_nonneg _) (hmin βOut hOut) hgap
  intro t ht0 ht1
  let z : Fin n → R := fun j => (ofRat 1 - t) * βStar j + t * βOut j
  have hz_feas : P.BoxFeasR z := fun j =>
    ⟨le_convex_comb (le_of_lt ht0) (le_of_lt ht1) (hStar j).1 (hOut j).1,
     convex_comb_le (le_of_lt ht0) (le_of_lt ht1) (hStar j).2 (hOut j).2⟩
  have hopt := hmin z hz_feas
  have hfit := dataFit_convex (R := R) P.X P.y (le_of_lt ht0) (le_of_lt ht1) βStar βOut
  have hpen : finSumR (fun j => P.penCoordR j (z j)) ≤
      (ofRat 1 - t) * finSumR (fun j => P.penCoordR j (βStar j)) +
      t * finSumR (fun j => P.penCoordR j (βOut j)) -
      ofRat (ρMin / 2) * t * (ofRat 1 - t) * normSqR (fun j => βOut j - βStar j) := by
    unfold normSqR
    rw [← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_add, ← finSumR_sub]
    exact finSumR_le fun j =>
      penCoordR_strongly_convex (R := R) (P.hlam j) (hρ j) (le_of_lt ht0) (le_of_lt ht1)
        (a := βStar j) (b := βOut j)
  unfold BwenProblem.objR BwenProblem.resR BwenProblem.matVecR at hopt ⊢
  have htot := le_trans hopt (af_add_le hfit hpen)
  rwa [af_convex_add_sub] at htot

/-- Equivalent divided form: `‖βOut - βStar‖₂² ≤ ofRat (2 * tol / ρMin)`. -/
public theorem BwenProblem.primal_dist_sq_div_le {m n : Nat} (P : BwenProblem m n)
    {βOut βStar : Fin n → R} {ρMin tol : Rat}
    (hOut : P.BoxFeasR βOut) (hStar : P.BoxFeasR βStar)
    (hρPos : 0 < ρMin) (hρ : ∀ j : Fin n, ofRat (R := R) ρMin ≤ ofRat (P.rho j))
    (hgap : P.objR βOut - P.objR βStar ≤ ofRat tol)
    (hmin : ∀ z : Fin n → R, P.BoxFeasR z → P.objR βStar ≤ P.objR z) :
    normSqR (fun j => βOut j - βStar j) ≤ ofRat (R := R) (2 * tol / ρMin) := by
  have h := P.primal_dist_sq_le hOut hStar hρPos hρ hgap hmin
  rw [ofRat_div (2 * tol) ρMin (Rat.ne_of_gt hρPos), le_div_iff (ofRat_pos hρPos), mul_comm]
  exact h

/-- **End-to-End Rational Certificate → Real Primal Distance (`BwenProblem`, `<= std3`):** -/
public theorem BwenProblem.primal_dist_sq_le_of_rat_opt {m n : Nat} (P : BwenProblem m n)
    {βOut : RVec n} {βStar : Fin n → R} {ρMin tol : Rat}
    (hOut : P.BoxFeas βOut)
    (hrat : ∀ γ : RVec n, P.BoxFeas γ → P.obj βOut - P.obj γ ≤ tol)
    (hStar : P.BoxFeasR βStar)
    (hmin : ∀ z : Fin n → R, P.BoxFeasR z → P.objR βStar ≤ P.objR z)
    (hρPos : 0 < ρMin) (hρ : ∀ j : Fin n, ρMin ≤ P.rho j) :
    ofRat (R := R) ρMin * normSqR (fun j => ofRat (βOut j) - βStar j) ≤ ofRat (2 * tol) ∧
    normSqR (fun j => ofRat (βOut j) - βStar j) ≤ ofRat (2 * tol / ρMin) := by
  have hlift := P.lift_rat_opt_to_archimedean (R := R) (bound := P.obj βOut - tol)
    (fun γ hγ => r_sub_le_swap (hrat γ hγ)) βStar hStar
  rw [ofRat_sub, ← P.objR_ofRat] at hlift
  have hgap : P.objR (fun j => ofRat (R := R) (βOut j)) - P.objR βStar ≤ ofRat tol :=
    af_sub_le_swap hlift
  have hOutR := (P.boxFeasR_ofRat_iff (R := R) βOut).mpr hOut
  have hρR : ∀ j, ofRat (R := R) ρMin ≤ ofRat (P.rho j) := fun j => ofRat_le (hρ j)
  exact ⟨P.primal_dist_sq_le hOutR hStar hρPos hρR hgap hmin,
    P.primal_dist_sq_div_le hOutR hStar hρPos hρR hgap hmin⟩

private theorem normBoundsR_convex (P : UnifiedProb)
    {a b : Fin P.p → R} {sa sb : Fin P.effNg → R}
    (ha : P.NormBoundsR a sa) (hb : P.NormBoundsR b sb)
    {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) :
    P.NormBoundsR (fun j => (ofRat 1 - t) * a j + t * b j)
      (fun g => (ofRat 1 - t) * sa g + t * sb g) := by
  intro g; have hsa := (ha g).1; have hsb := (hb g).1; have h1mt : 0 ≤ ofRat 1 - t := af_sub_nn ht1
  refine ⟨af_an (mul_nonneg h1mt hsa) (mul_nonneg ht0 hsb), ?_⟩
  have hcs := rangeSumR_cauchy_schwarz (R := R) (P.g0 g) (P.g1 g) a b
  have hprod : sqR (rangeSumR (P.g0 g) (P.g1 g) (fun j => a j * b j)) ≤ sqR (sa g * sb g) := by
    have hna := rangeSumR_nonneg (R := R) (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
      (f := fun j => sqR (a j)) (fun j _ _ => sq_nonneg (a j))
    rw [af_sqR_mul]
    exact le_trans hcs (le_trans (mul_le_mul_of_nonneg_left (hb g).2 hna)
      (mul_le_mul_of_nonneg_right (ha g).2 (sq_nonneg (sb g))))
  have hdot_le : rangeSumR (P.g0 g) (P.g1 g) (fun j => a j * b j) ≤ sa g * sb g :=
    le_of_sqR_le (mul_nonneg hsa hsb) hprod
  have hexp : rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR ((ofRat 1 - t) * a j + t * b j)) =
      sqR (ofRat 1 - t) * rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (a j)) +
      ofRat 2 * t * (ofRat 1 - t) * rangeSumR (P.g0 g) (P.g1 g) (fun j => a j * b j) +
      sqR t * rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (b j)) := by
    rw [← rangeSumR_mul_left, ← rangeSumR_mul_left, ← rangeSumR_mul_left,
      ← rangeSumR_add, ← rangeSumR_add]
    exact rangeSumR_congr fun j _ _ => by
      rw [af_sqR_add, af_sqR_mul, af_sqR_mul,
        show ofRat 2 * ((ofRat 1 - t) * a j) * (t * b j) =
          ofRat 2 * t * (ofRat 1 - t) * (a j * b j) by ac_rfl]
  rw [hexp]
  have hm1 := mul_le_mul_of_nonneg_left (ha g).2 (sq_nonneg (ofRat 1 - t))
  have hm2 := mul_le_mul_of_nonneg_left hdot_le
    (mul_nonneg (mul_nonneg (le_of_lt ofRat_two_pos) ht0) h1mt)
  have hm3 := mul_le_mul_of_nonneg_left (hb g).2 (sq_nonneg t)
  rw [af_sqR_add, af_sqR_mul, af_sqR_mul,
    show ofRat 2 * ((ofRat 1 - t) * sa g) * (t * sb g) =
      ofRat 2 * t * (ofRat 1 - t) * (sa g * sb g) by ac_rfl]
  exact af_add_le (af_add_le hm1 hm2) hm3

/-- **Sharp Strong-Convexity Primal Distance Theorem for `UnifiedProb` (`BWEN` + `ELITIST_L12` +
`GROUP_SGL`, `<= std3`):** -/
public theorem UnifiedProb.primal_dist_sq_le (P : UnifiedProb)
    {βOut βStar : Fin P.p → R} {sOut sStar : Fin P.effNg → R} {ρMin tol : Rat}
    (hOut : P.BoxFeasR βOut) (hsOut : P.NormBoundsR βOut sOut)
    (hStar : P.BoxFeasR βStar) (hsStar : P.NormBoundsR βStar sStar)
    (hρPos : 0 < ρMin) (hρ : ∀ j : Fin P.p, ofRat (R := R) ρMin ≤ ofRat (P.rho j))
    (hgap : P.objR βOut sOut - P.objR βStar sStar ≤ ofRat tol)
    (hmin : ∀ (z : Fin P.p → R) (s : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z s → P.objR βStar sStar ≤ P.objR z s) :
    ofRat (R := R) ρMin * normSqR (fun j => βOut j - βStar j) ≤ ofRat (2 * tol) := by
  apply strong_convexity_finish hρPos (normSqR_nonneg _) (hmin βOut sOut hOut hsOut) hgap
  intro t ht0 ht1
  let z : Fin P.p → R := fun j => (ofRat 1 - t) * βStar j + t * βOut j
  let s : Fin P.effNg → R := fun g => (ofRat 1 - t) * sStar g + t * sOut g
  have h1mt : 0 ≤ ofRat 1 - t := af_sub_nn (le_of_lt ht1)
  have hz_feas : P.BoxFeasR z := fun j => by
    constructor
    · have hlo1 := (hStar j).1; have hlo2 := (hOut j).1
      cases hlo : P.lo j with
      | none => trivial
      | some l =>
        rw [hlo] at hlo1 hlo2; exact le_convex_comb (le_of_lt ht0) (le_of_lt ht1) hlo1 hlo2
    · have hhi1 := (hStar j).2; have hhi2 := (hOut j).2
      cases hhi : P.hi j with
      | none => trivial
      | some h' =>
        rw [hhi] at hhi1 hhi2; exact convex_comb_le (le_of_lt ht0) (le_of_lt ht1) hhi1 hhi2
  have hopt := hmin z s hz_feas (normBoundsR_convex P hsStar hsOut (le_of_lt ht0) (le_of_lt ht1))
  have hfit := dataFit_convex (R := R) P.X P.y (le_of_lt ht0) (le_of_lt ht1) βStar βOut
  have hblk : ∀ g : Fin P.effNg,
      P.blockPenR g z (s g) ≤
        (ofRat 1 - t) * P.blockPenR g βStar (sStar g) +
        t * P.blockPenR g βOut (sOut g) -
        ofRat (ρMin / 2) * t * (ofRat 1 - t) *
          rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (βOut j - βStar j)) := fun g => by
    have hbase : rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (z j)) ≤
        (ofRat 1 - t) * rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (βStar j)) +
        t * rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (βOut j)) -
        ofRat (ρMin / 2) * t * (ofRat 1 - t) *
          rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (βOut j - βStar j)) := by
      rw [← rangeSumR_mul_left, ← rangeSumR_mul_left, ← rangeSumR_mul_left,
        ← rangeSumR_add, ← rangeSumR_sub]
      exact rangeSumR_le fun j _ _ =>
        penCoordR_strongly_convex (R := R) (Rat.add_nonneg (P.hlamPos j) (P.hlamNeg j))
          (hρ j) (le_of_lt ht0) (le_of_lt ht1) (a := βStar j) (b := βOut j)
    unfold blockPenR
    cases P.gKind g with
    | bwen => exact hbase
    | elitist =>
      let A := rangeSumR (P.g0 g) (P.g1 g) (fun j => absR (βStar j))
      let B := rangeSumR (P.g0 g) (P.g1 g) (fun j => absR (βOut j))
      let C := rangeSumR (P.g0 g) (P.g1 g) (fun j => absR (z j))
      have hC_nn : 0 ≤ C := rangeSumR_nonneg fun j _ _ => absR_nonneg (z j)
      have hA_nn' : 0 ≤ A := rangeSumR_nonneg fun j _ _ => absR_nonneg (βStar j)
      have hB_nn' : 0 ≤ B := rangeSumR_nonneg fun j _ _ => absR_nonneg (βOut j)
      have hC_le : C ≤ (ofRat 1 - t) * A + t * B := by
        dsimp only [C, A, B]; rw [← rangeSumR_mul_left, ← rangeSumR_mul_left, ← rangeSumR_add]
        refine rangeSumR_le fun j _ _ => ?_; dsimp only [z]
        have htri := absR_triangle ((ofRat 1 - t) * βStar j) (t * βOut j)
        rwa [absR_mul, absR_mul, absR_of_nonneg h1mt, absR_of_nonneg (le_of_lt ht0)] at htri
      have hcomb_nn : 0 ≤ (ofRat 1 - t) * A + t * B :=
        af_an (mul_nonneg h1mt hA_nn') (mul_nonneg (le_of_lt ht0) hB_nn')
      have hC_sq : sqR C ≤ (ofRat 1 - t) * sqR A + t * sqR B := by
        have h1sq := sqR_le_sqR_of_absR_le (a := C) (b := (ofRat 1 - t) * A + t * B)
          (by rw [absR_of_nonneg hC_nn, absR_of_nonneg hcomb_nn]; exact hC_le)
        rw [sqR_convex_comb t A B] at h1sq
        exact le_trans h1sq
          (af_sub_le_self _ (mul_nonneg (mul_nonneg (le_of_lt ht0) h1mt) (sq_nonneg (B - A))))
      have hw : (0 : R) ≤ ofRat (P.gWeight g / 2) :=
        ofRat_nonneg (rat_div_nonneg (P.hgWeight g) (by decide))
      have hm := mul_le_mul_of_nonneg_left hC_sq hw
      rw [left_distrib,
        show ofRat (P.gWeight g / 2) * ((ofRat 1 - t) * sqR A) =
          (ofRat 1 - t) * (ofRat (P.gWeight g / 2) * sqR A) by ac_rfl,
        show ofRat (P.gWeight g / 2) * (t * sqR B) =
          t * (ofRat (P.gWeight g / 2) * sqR B) by ac_rfl] at hm
      dsimp only [C, A, B] at hm
      have htot := af_add_le hbase hm
      rwa [af_convex_sub_add] at htot
    | groupSgl =>
      dsimp only [s]
      have hlin : ofRat (P.gWeight g) * ((ofRat 1 - t) * sStar g + t * sOut g) =
          (ofRat 1 - t) * (ofRat (P.gWeight g) * sStar g) +
          t * (ofRat (P.gWeight g) * sOut g) := by
        rw [left_distrib]; congr 1 <;> ac_rfl
      rw [hlin]
      have htot := add_le_add_right hbase
        ((ofRat 1 - t) * (ofRat (P.gWeight g) * sStar g) + t * (ofRat (P.gWeight g) * sOut g))
      rwa [af_convex_sub_add] at htot
  have hblk_tot : finSumR (fun g => P.blockPenR g z (s g)) ≤
      (ofRat 1 - t) * finSumR (fun g => P.blockPenR g βStar (sStar g)) +
      t * finSumR (fun g => P.blockPenR g βOut (sOut g)) -
      ofRat (ρMin / 2) * t * (ofRat 1 - t) * normSqR (fun j => βOut j - βStar j) := by
    unfold normSqR
    rw [← finSumR_rangeSumR_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono
      (fun j => sqR (βOut j - βStar j)),
      ← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_add, ← finSumR_sub]
    exact finSumR_le hblk
  unfold UnifiedProb.objR UnifiedProb.resR UnifiedProb.matVecR at hopt ⊢
  have htot := le_trans hopt (af_add_le hfit hblk_tot)
  rwa [af_convex_add_sub] at htot

/-- Equivalent divided form for `UnifiedProb`: `‖βOut - βStar‖₂² ≤ ofRat (2 * tol / ρMin)`. -/
public theorem UnifiedProb.primal_dist_sq_div_le (P : UnifiedProb)
    {βOut βStar : Fin P.p → R} {sOut sStar : Fin P.effNg → R} {ρMin tol : Rat}
    (hOut : P.BoxFeasR βOut) (hsOut : P.NormBoundsR βOut sOut)
    (hStar : P.BoxFeasR βStar) (hsStar : P.NormBoundsR βStar sStar)
    (hρPos : 0 < ρMin) (hρ : ∀ j : Fin P.p, ofRat (R := R) ρMin ≤ ofRat (P.rho j))
    (hgap : P.objR βOut sOut - P.objR βStar sStar ≤ ofRat tol)
    (hmin : ∀ (z : Fin P.p → R) (s : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z s → P.objR βStar sStar ≤ P.objR z s) :
    normSqR (fun j => βOut j - βStar j) ≤ ofRat (R := R) (2 * tol / ρMin) := by
  have h := P.primal_dist_sq_le hOut hsOut hStar hsStar hρPos hρ hgap hmin
  rw [ofRat_div (2 * tol) ρMin (Rat.ne_of_gt hρPos), le_div_iff (ofRat_pos hρPos), mul_comm]
  exact h

/-- **End-to-End Rational Certificate → Real Primal Distance (`UnifiedProb`, `<= std3`):** -/
public theorem UnifiedProb.primal_dist_sq_le_of_rat_opt (P : UnifiedProb)
    {βOut : RVec P.p} {sOut : Fin P.effNg → Rat}
    {βStar : Fin P.p → R} {sStar : Fin P.effNg → R} {ρMin tol : Rat}
    (hOut : P.BoxFeas βOut) (hsOut : P.NormBounds βOut sOut)
    (hrat : ∀ (γ : RVec P.p) (s : Fin P.effNg → Rat),
      P.BoxFeas γ → P.NormBounds γ s → P.unifiedObj βOut sOut - P.unifiedObj γ s ≤ tol)
    (hStar : P.BoxFeasR βStar) (hsStar : P.NormBoundsR βStar sStar)
    (hmin : ∀ (z : Fin P.p → R) (s : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z s → P.objR βStar sStar ≤ P.objR z s)
    (hρPos : 0 < ρMin) (hρ : ∀ j : Fin P.p, ρMin ≤ P.rho j) :
    ofRat (R := R) ρMin * normSqR (fun j => ofRat (βOut j) - βStar j) ≤ ofRat (2 * tol) ∧
    normSqR (fun j => ofRat (βOut j) - βStar j) ≤ ofRat (2 * tol / ρMin) := by
  have hlift := P.lift_rat_opt_to_archimedean (R := R) (bound := P.unifiedObj βOut sOut - tol)
    (fun γ s hγ hs => r_sub_le_swap (hrat γ s hγ hs)) βStar sStar hStar hsStar
  rw [ofRat_sub, ← P.objR_ofRat] at hlift
  have hgap : P.objR (fun j => ofRat (R := R) (βOut j)) (fun g => ofRat (sOut g)) -
      P.objR βStar sStar ≤ ofRat tol := af_sub_le_swap hlift
  have hOutR := (P.boxFeasR_ofRat_iff (R := R) βOut).mpr hOut
  have hsOutR := (P.normBoundsR_ofRat_iff (R := R) βOut sOut).mpr hsOut
  have hρR : ∀ j, ofRat (R := R) ρMin ≤ ofRat (P.rho j) := fun j => ofRat_le (hρ j)
  exact ⟨P.primal_dist_sq_le hOutR hsOutR hStar hsStar hρPos hρR hgap hmin,
    P.primal_dist_sq_div_le hOutR hsOutR hStar hsStar hρPos hρR hgap hmin⟩

end StrongConvexity

/-! ## 4. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 BwenProblem.objR_ofRat
#assert_std3 BwenProblem.objR_continuous
#assert_std3 BwenProblem.lift_rat_opt_to_archimedean
#assert_std3 UnifiedProb.objR_ofRat
#assert_std3 UnifiedProb.l0ObjR_ofRat
#assert_std3 UnifiedProb.l0ObjR_eq_objR_add_l0
#assert_std3 UnifiedProb.objR_continuous
#assert_std3 UnifiedProb.lift_rat_opt_to_archimedean
#assert_std3 exists_rat_approx_in_box_opt_min_effect
#assert_std3 UnifiedProb.exists_rat_approx_l0_same_supp
#assert_std3 L0BwenProb.objR_ofRat
#assert_std3 L0BwenProb.exists_rat_approx_same_supp
#assert_std3 L0BwenProb.lift_rat_l0_opt_to_archimedean
#assert_std3 L0BwenProb.lift_rat_card_opt_to_archimedean
#assert_std3 L0BwenProb.lift_rat_min_effect_opt_to_archimedean
#assert_std3 L0BwenProb.lift_topm_rashomon_to_archimedean
#assert_std3 L0BwenProb.lift_topm_min_effect_rashomon_to_archimedean
#assert_std3 BwenProblem.primal_dist_sq_le
#assert_std3 BwenProblem.primal_dist_sq_div_le
#assert_std3 BwenProblem.primal_dist_sq_le_of_rat_opt
#assert_std3 UnifiedProb.primal_dist_sq_le
#assert_std3 UnifiedProb.primal_dist_sq_div_le
#assert_std3 UnifiedProb.primal_dist_sq_le_of_rat_opt

end LeanQbe.T.Examples.NumOpt.Spec
