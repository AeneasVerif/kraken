/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Examples.NumOpt.Spec.Convex.GapSafeScreen
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardTreeBound
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0El0psScreen`: Pure Tier-0 Formal Soundness Proofs for `EL0PS-1` & `EL0PS-3`

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`, over `ℚ^p` and any `[ArchimedeanField R]`)
formal soundness proofs for `EL0PS-1` and `EL0PS-3` (`EL0PS-2` and `EL0PS-4` live in
`LeanQbe.T.Examples.NumOpt.Spec.L0.L0El0psTricks`):

1. **`EL0PS-1` — `COMP_DISTINCT` Cluster `MUST_PICK` & Singleton `FIX1` Screening**:
   - `l0_el0ps_cluster_fix0_sound` / `_R`, `l0_el0ps_cluster_must_pick_sound` / `_R`,
     `l0_el0ps_cluster_singleton_fix1_sound` / `_R`, `ScreenRefines` + `stackCardPotential`
     non-increase, and `L0TopMPoolInv` / `L0TopMCompPoolInv` preservation.
2. **`EL0PS-3` — Continuous Node-Relaxation Inner Gap-Safe Sphere Screening**:
   - `nodeRelaxBwenProb`, `l0_el0ps_inner_sphere_screen_zero` / `_R` (rational square form,
     zero `sqrt`), and `l0_el0ps_node_relax_inner_sphere_screen_zero` / `_R`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open ArchimedeanField

/-! ## 0a. Private Pure-Kernel `Rat` & `[ArchimedeanField R]` Micro-Kits -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_not_le {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h
private theorem r_lt_of_not_le {a b : Rat} (h : ¬(b ≤ a)) : a < b := Rat.not_le.mp h
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_lt_r {a b c : Rat} (h : a < b) : a + c < b + c :=
  r_lt_of_not_le fun hle => r_not_le h (Rat.add_le_add_right.mp hle)
private theorem r_add_lt_l {a b c : Rat} (h : a < b) : c + a < c + b := by
  rw [Rat.add_comm c a, Rat.add_comm c b]; exact r_add_lt_r h
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a :=
  Rat.sub_right_le_iff_le_add.mpr (r_le_add_r hb)
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_ar (c := -b) h; rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_le_of_sub_nn {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := r_ar (c := b) h; rwa [Rat.zero_add, r_sub_add_cancel] at h1
private theorem r_sub_nonpos {a b : Rat} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := r_ar (c := -b) h; rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b := by
  have h1 := r_add_lt_r (c := -b) h; rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_lt_of_sub_pos {a b : Rat} (h : 0 < a - b) : b < a := by
  have h1 := r_add_lt_r (c := b) h; rwa [Rat.zero_add, r_sub_add_cancel] at h1
private theorem r_lt_sub_iff {a b c : Rat} : a < b - c ↔ a + c < b :=
  ⟨fun h => by have h1 := r_add_lt_r (c := c) h; rwa [r_sub_add_cancel] at h1,
   fun h => by
     have h1 := r_add_lt_r (c := -c) h
     rwa [← Rat.sub_eq_add_neg, r_add_sub_cancel, ← Rat.sub_eq_add_neg] at h1⟩
private theorem r_neg_lt_neg {a b : Rat} (h : a < b) : -b < -a :=
  r_lt_of_not_le fun hle => r_not_le h (by
    have h1 := Rat.neg_le_neg hle; rwa [Rat.neg_neg, Rat.neg_neg] at h1)
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  have h2 : (2 : Rat) = 1 + 1 := by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
  rw [h2, Rat.add_mul, Rat.one_mul]
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide)]
private theorem r_div_two_mul_two (x : Rat) : x / 2 * 2 = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.mul_one]
private theorem r_half_lt {a : Rat} (ha : 0 < a) : a / 2 < a := by
  have hpos : 0 < a / 2 := rat_div_pos ha (by decide)
  have hadd : a / 2 + a / 2 = a := by rw [← r_two_mul, Rat.mul_comm, r_div_two_mul_two]
  have h := r_add_lt_l (c := a / 2) hpos; rwa [Rat.add_zero, hadd] at h
private theorem r_sq_sub_sq (a b : Rat) : ratSq a - ratSq b = (a - b) * (a + b) := by
  unfold ratSq
  rw [r_sub_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]
  rw [show a * a + a * b + (-(a * b) + -(b * b)) =
        a * a + (a * b + -(a * b)) + -(b * b) by ac_rfl,
    Rat.add_neg_cancel, Rat.add_zero]

private theorem ar_not_le {R : Type u} [ArchimedeanField R] {a b : R} (h : a < b) : ¬(b ≤ a) :=
  (lt_iff_le_not_le.mp h).2
private theorem ar_lt_of_not_le {R : Type u} [ArchimedeanField R] {a b : R}
    (h : ¬(b ≤ a)) : a < b :=
  lt_iff_le_not_le.mpr ⟨(le_total a b).resolve_right h, h⟩
private theorem ar_le_of_not_lt {R : Type u} [ArchimedeanField R] {a b : R}
    (h : ¬(b < a)) : a ≤ b :=
  Classical.byContradiction fun hna => h (ar_lt_of_not_le hna)
private theorem ar_lt_of_le_of_lt {R : Type u} [ArchimedeanField R] {a b c : R}
    (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ar_lt_of_not_le fun h => ar_not_le h2 (le_trans h h1)
private theorem ar_lt_of_lt_of_le {R : Type u} [ArchimedeanField R] {a b c : R}
    (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ar_lt_of_not_le fun h => ar_not_le h1 (le_trans h2 h)
private theorem ar_ne_of_gt {R : Type u} [ArchimedeanField R] {a b : R} (h : b < a) : a ≠ b :=
  fun heq => ar_not_le h (heq ▸ le_refl b)
private theorem ar_add_le_add {R : Type u} [ArchimedeanField R] {a b c d : R}
    (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)
private theorem ar_add_lt_add_right {R : Type u} [ArchimedeanField R] {a b : R}
    (h : a < b) (c : R) : a + c < b + c :=
  ar_lt_of_not_le fun hle => ar_not_le h (le_of_add_le_add_right hle)
private theorem ar_add_lt_add_left {R : Type u} [ArchimedeanField R] {a b : R}
    (h : a < b) (c : R) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]; exact ar_add_lt_add_right h c
private theorem ar_add_nonneg {R : Type u} [ArchimedeanField R] {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := ar_add_le_add ha hb; rwa [zero_add] at h
private theorem ar_add_pos_of_nonneg_of_pos {R : Type u} [ArchimedeanField R] {a b : R}
    (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h := ar_lt_of_le_of_lt (add_le_add_right ha (0 : R)) (ar_add_lt_add_left hb a)
  rwa [zero_add] at h
private theorem ar_le_add_r {R : Type u} [ArchimedeanField R] {a b : R} (hb : 0 ≤ b) :
    a ≤ a + b := by
  have h := add_le_add_left hb a; rwa [add_zero] at h
private theorem ar_lt_add_r {R : Type u} [ArchimedeanField R] {a b : R} (hb : 0 < b) :
    a < a + b := by
  have h := ar_add_lt_add_left hb a; rwa [add_zero] at h
private theorem ar_sub_self {R : Type u} [ArchimedeanField R] (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]
private theorem ar_neg_zero {R : Type u} [ArchimedeanField R] : -(0 : R) = 0 :=
  add_left_cancel (c := (0 : R)) (by rw [add_neg_cancel, add_zero])
private theorem ar_neg_neg {R : Type u} [ArchimedeanField R] (a : R) : -(-a) = a :=
  add_left_cancel (c := -a) (by rw [add_neg_cancel, neg_add_cancel])
private theorem ar_neg_add {R : Type u} [ArchimedeanField R] (a b : R) : -(a + b) = -a + -b :=
  add_left_cancel (c := a + b) (by
    rw [add_neg_cancel, show a + b + (-a + -b) = (a + -a) + (b + -b) by ac_rfl,
      add_neg_cancel, add_neg_cancel, zero_add])
private theorem ar_neg_sub {R : Type u} [ArchimedeanField R] (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, ar_neg_add, ar_neg_neg, add_comm, ← sub_eq_add_neg]
private theorem ar_sub_add_cancel {R : Type u} [ArchimedeanField R] (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
private theorem ar_add_sub_cancel {R : Type u} [ArchimedeanField R] (a b : R) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
private theorem ar_add_sub_add {R : Type u} [ArchimedeanField R] (a b c d : R) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, ar_neg_add]; ac_rfl
private theorem ar_sub_sub_self_left {R : Type u} [ArchimedeanField R] (x y : R) :
    x - y - x = -y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, show x + -y + -x = (x + -x) + -y by ac_rfl,
    add_neg_cancel, zero_add]
private theorem ar_add_sub_self_left {R : Type u} [ArchimedeanField R] (x y : R) :
    x + y - x = y := by
  rw [sub_eq_add_neg, show x + y + -x = (x + -x) + y by ac_rfl, add_neg_cancel, zero_add]
private theorem ar_mul_sub {R : Type u} [ArchimedeanField R] (a b c : R) :
    a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]
private theorem ar_sub_mul {R : Type u} [ArchimedeanField R] (a b c : R) :
    (a - b) * c = a * c - b * c := by
  rw [mul_comm, ar_mul_sub, mul_comm c a, mul_comm c b]
private theorem ar_neg_le_neg {R : Type u} [ArchimedeanField R] {a b : R} (h : a ≤ b) :
    -b ≤ -a := by
  have h1 := add_le_add_right (add_le_add_left h (-a)) (-b)
  rwa [neg_add_cancel, zero_add, show -a + b + -b = -a + (b + -b) by ac_rfl,
    add_neg_cancel, add_zero] at h1
private theorem ar_neg_pos {R : Type u} [ArchimedeanField R] {a : R} (h : a < 0) : 0 < -a :=
  ar_lt_of_not_le fun hle => ar_not_le h (by
    have h1 := ar_neg_le_neg hle; rwa [ar_neg_neg, ar_neg_zero] at h1)
private theorem ar_sub_nonneg {R : Type u} [ArchimedeanField R] {a b : R} (h : b ≤ a) :
    0 ≤ a - b := by
  have h1 := add_le_add_right h (-b); rwa [add_neg_cancel, ← sub_eq_add_neg] at h1
private theorem ar_sub_pos {R : Type u} [ArchimedeanField R] {a b : R} (h : b < a) :
    0 < a - b := by
  have h1 := ar_add_lt_add_right h (-b); rwa [add_neg_cancel, ← sub_eq_add_neg] at h1
private theorem ar_sub_nonpos {R : Type u} [ArchimedeanField R] {a b : R} (h : a ≤ b) :
    a - b ≤ 0 := by
  have h1 := add_le_add_right h (-b); rwa [add_neg_cancel, ← sub_eq_add_neg] at h1
private theorem ar_le_of_sub_nonneg {R : Type u} [ArchimedeanField R] {a b : R}
    (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := add_le_add_right h b; rwa [zero_add, ar_sub_add_cancel] at h1
private theorem ar_sub_le_iff {R : Type u} [ArchimedeanField R] {a b c : R} :
    a - b ≤ c ↔ a ≤ c + b :=
  ⟨fun h => by have h1 := add_le_add_right h b; rwa [ar_sub_add_cancel] at h1,
   fun h => by
     have h1 := add_le_add_right h (-b)
     rwa [← sub_eq_add_neg, ← sub_eq_add_neg, ar_add_sub_cancel] at h1⟩
private theorem ar_le_sub_iff {R : Type u} [ArchimedeanField R] {a b c : R} :
    a ≤ b - c ↔ a + c ≤ b :=
  ⟨fun h => by have h1 := add_le_add_right h c; rwa [ar_sub_add_cancel] at h1,
   fun h => by
     have h1 := add_le_add_right h (-c)
     rwa [← sub_eq_add_neg, ← sub_eq_add_neg, ar_add_sub_cancel] at h1⟩
private theorem ar_sub_lt_iff {R : Type u} [ArchimedeanField R] {a b c : R} :
    a - b < c ↔ a < c + b := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le, ar_sub_le_iff, ar_le_sub_iff]
private theorem ar_sub_le_sub {R : Type u} [ArchimedeanField R] {a b c d : R}
    (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact ar_add_le_add h1 (ar_neg_le_neg h2)
private theorem ar_ofRat_two_mul {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 2 * x = x + x := by
  have h2 : ofRat (R := R) 2 = ofRat 1 + ofRat 1 := by
    rw [← ofRat_add]
    exact congrArg ofRat (by
      change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add])
  rw [h2, right_distrib, one_mul]
private theorem ar_half_mul_two {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := by
  rw [← ofRat_mul]; exact congrArg ofRat r_half_mul_two
private theorem ar_rho_half_mul_two {R : Type u} [ArchimedeanField R] (r : Rat) :
    ofRat (R := R) (r / 2) * ofRat 2 = ofRat r := by
  rw [← ofRat_mul]; exact congrArg ofRat (r_div_two_mul_two r)
private theorem ar_sq_neg {R : Type u} [ArchimedeanField R] (a : R) : sqR (-a) = sqR a := by
  unfold sqR; rw [neg_mul, mul_neg, ar_neg_neg]
private theorem ar_sq_add {R : Type u} [ArchimedeanField R] (a b : R) :
    sqR (a + b) = sqR a + ofRat 2 * a * b + sqR b := by
  unfold sqR
  rw [right_distrib, left_distrib, left_distrib, mul_comm b a,
    show a * a + a * b + (a * b + b * b) = a * a + (a * b + a * b) + b * b by ac_rfl,
    ← ar_ofRat_two_mul (a * b), mul_assoc]
private theorem ar_sq_sub {R : Type u} [ArchimedeanField R] (a b : R) :
    sqR (a - b) = sqR a - ofRat 2 * a * b + sqR b := by
  rw [sub_eq_add_neg, ar_sq_add, ar_sq_neg, mul_neg, ← sub_eq_add_neg]
private theorem ar_half_rho_sq_sub {R : Type u} [ArchimedeanField R] (r : Rat) (x ε : R) :
    ofRat (r / 2) * sqR (x - ε) - ofRat (r / 2) * sqR x =
      -ε * (ofRat r * x) + ofRat (r / 2) * sqR ε := by
  rw [← ar_mul_sub, ar_sq_sub,
    show sqR x - ofRat 2 * x * ε + sqR ε - sqR x = -(ofRat 2 * x * ε) + sqR ε by
      rw [sub_eq_add_neg, sub_eq_add_neg,
        show sqR x + -(ofRat 2 * x * ε) + sqR ε + -sqR x =
          (sqR x + -sqR x) + -(ofRat 2 * x * ε) + sqR ε by ac_rfl,
        add_neg_cancel, zero_add],
    left_distrib, mul_neg,
    show ofRat (r / 2) * (ofRat 2 * x * ε) = ε * ((ofRat (r / 2) * ofRat 2) * x) by ac_rfl,
    ar_rho_half_mul_two, neg_mul]
private theorem ar_half_rho_sq_add {R : Type u} [ArchimedeanField R] (r : Rat) (x ε : R) :
    ofRat (r / 2) * sqR (x + ε) - ofRat (r / 2) * sqR x =
      ε * (ofRat r * x) + ofRat (r / 2) * sqR ε := by
  have h := ar_half_rho_sq_sub (R := R) r x (-ε)
  rw [sub_eq_add_neg x (-ε), ar_neg_neg, ar_sq_neg] at h; exact h
private theorem ar_posPart_nonneg {R : Type u} [ArchimedeanField R] {x : R} (hx : 0 ≤ x) :
    posPartR x = x := by unfold posPartR; simp [hx]
private theorem ar_posPart_nonpos {R : Type u} [ArchimedeanField R] {x : R} (hx : x ≤ 0) :
    posPartR x = 0 := by
  unfold posPartR; by_cases h : 0 ≤ x
  · simp [le_antisymm hx h]
  · simp [h]
private theorem ar_negPart_nonneg {R : Type u} [ArchimedeanField R] {x : R} (hx : 0 ≤ x) :
    negPartR x = 0 := by
  unfold negPartR; by_cases h : x ≤ 0
  · simp [le_antisymm h hx, ar_neg_zero]
  · simp [h]
private theorem ar_negPart_nonpos {R : Type u} [ArchimedeanField R] {x : R} (hx : x ≤ 0) :
    negPartR x = -x := by unfold negPartR; simp [hx]

/-! ## 0. Real Node Predicates -/

/-- `COMP_DISTINCT` mutual-exclusion feasibility (alias of `CompDisjointFeas`). -/
public abbrev CompDistinctFeas {p nComp : Nat} (compId : Fin p → Fin nComp)
    (β : RVec p) : Prop :=
  CompDisjointFeas compId β

/-- Node assignment consistency over any `[ArchimedeanField R]`. -/
@[expose] public def ConsistentR {R : Type u} [ArchimedeanField R] {p : Nat}
    (ν : Fin p → NodeState) (β : Fin p → R) : Prop :=
  ∀ j : Fin p, (ν j = .fixed0 → β j = 0) ∧ (ν j = .fixed1 → β j ≠ 0)

/-- `COMP_DISTINCT` mutual-exclusion feasibility over any `[ArchimedeanField R]`. -/
@[expose] public def CompDistinctFeasR {R : Type u} [ArchimedeanField R] {p nComp : Nat}
    (compId : Fin p → Fin nComp) (β : Fin p → R) : Prop :=
  ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → compId j₁ = compId j₂ → β j₁ = 0 ∨ β j₂ = 0

private theorem screenRefines_refl {p : Nat} (ν : Fin p → NodeState) : ScreenRefines ν ν :=
  fun _ => Or.inl rfl

private theorem screenRefines_trans {p : Nat} {ν₁ ν₂ ν₃ : Fin p → NodeState}
    (h12 : ScreenRefines ν₁ ν₂) (h23 : ScreenRefines ν₂ ν₃) : ScreenRefines ν₁ ν₃ := by
  intro j
  rcases h23 j with heq23 | ⟨hu2, hf3⟩
  · rw [heq23]; exact h12 j
  · rcases h12 j with heq12 | ⟨_, hf2 | hf2⟩
    · exact Or.inr ⟨heq12 ▸ hu2, hf3⟩
    · rw [hf2] at hu2; cases hu2
    · rw [hf2] at hu2; cases hu2

private theorem rat_max_zero_nonpos {a : Rat} (ha : a ≤ 0) : max (0 : Rat) a = 0 := by
  change (if (0 : Rat) ≤ a then a else 0) = 0
  by_cases h : (0 : Rat) ≤ a
  · simp [Rat.le_antisymm ha h]
  · simp [h]

private theorem rat_max_zero_nonneg {a : Rat} (ha : 0 ≤ a) : max (0 : Rat) a = a := by
  change (if (0 : Rat) ≤ a then a else 0) = a; simp [ha]

private theorem rat_max_le {a b c : Rat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  change (if a ≤ b then b else a) ≤ c; split <;> assumption

private theorem rat_add_max_zero (a μ : Rat) : μ + max (0 : Rat) (a - μ) = max μ a := by
  change μ + (if (0 : Rat) ≤ a - μ then a - μ else 0) = if μ ≤ a then a else μ
  by_cases h : μ ≤ a
  · have h' : (0 : Rat) ≤ a - μ := r_sub_nn h
    simp only [h, h', ↓reduceIte]; rw [Rat.add_comm, r_sub_add_cancel]
  · have h' : ¬((0 : Rat) ≤ a - μ) := fun hs => h (r_le_of_sub_nn hs)
    simp only [h, h', ↓reduceIte, Rat.add_zero]

private theorem foldl_max_congr {α : Type} (l : List α) (p₁ p₂ : α → Bool) (g₁ g₂ : α → Rat)
    (init : Rat) (hp : ∀ x ∈ l, p₁ x = p₂ x) (hg : ∀ x ∈ l, p₁ x = true → g₁ x = g₂ x) :
    l.foldl (fun acc x => if p₁ x then max acc (g₁ x) else acc) init =
      l.foldl (fun acc x => if p₂ x then max acc (g₂ x) else acc) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    have hpa := hp a List.mem_cons_self
    cases h1 : p₁ a with
    | false =>
      rw [← hpa, h1]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih init (fun x hx => hp x (List.mem_cons_of_mem a hx))
        (fun x hx => hg x (List.mem_cons_of_mem a hx))
    | true =>
      have hga := hg a List.mem_cons_self h1
      rw [← hpa, h1, hga]; simp only [↓reduceIte]
      exact ih (max init (g₂ a)) (fun x hx => hp x (List.mem_cons_of_mem a hx))
        (fun x hx => hg x (List.mem_cons_of_mem a hx))

private theorem foldl_max_false {α : Type} (l : List α) (p : α → Bool) (g : α → Rat)
    (init : Rat) (hf : ∀ x ∈ l, p x = false) :
    l.foldl (fun acc x => if p x then max acc (g x) else acc) init = init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, hf a List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    exact ih init (fun x hx => hf x (List.mem_cons_of_mem a hx))

private theorem consistent_of_supp_iff {R : Type u} [ArchimedeanField R] {p : Nat}
    {ν : Fin p → NodeState} {β : Fin p → R} {q : RVec p}
    (hcons : ConsistentR ν β) (hsupp : ∀ j : Fin p, q j = 0 ↔ β j = 0) :
    Consistent ν q := fun j =>
  ⟨fun hf0 => (hsupp j).mpr ((hcons j).1 hf0),
   fun hf1 hqz => (hcons j).2 hf1 ((hsupp j).mp hqz)⟩

private theorem compDistinct_of_supp_iff {R : Type u} [ArchimedeanField R] {p nComp : Nat}
    {compId : Fin p → Fin nComp} {β : Fin p → R} {q : RVec p}
    (hcomp : CompDistinctFeasR compId β) (hsupp : ∀ j : Fin p, q j = 0 ↔ β j = 0) :
    CompDistinctFeas compId q := by
  intro j₁ j₂ hne hcid
  rcases hcomp j₁ j₂ hne hcid with hz1 | hz2
  · exact Or.inl ((hsupp j₁).mpr hz1)
  · exact Or.inr ((hsupp j₂).mpr hz2)

/-! ## 1. `EL0PS-1` — `COMP_DISTINCT` Cluster `MUST_PICK` & Singleton `FIX1` Screening -/

/-- Cluster dual lower bound after excluding all undecided members of cluster `c`
(`D_cluster_without_c(θ, μ)`). -/
@[expose] public def cardClusterDualWithout {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (ν : Fin p → NodeState) (K : Nat) (θ : RVec m)
    (μ : Rat) (c : Fin nComp) : Rat :=
  P.cardClusterDualObj compId ν K θ μ +
    max 0 (clusterGain compId ν (fun i => P.conjCoord i (P.xtVec θ i) - P.lam0 i) c - μ)

/-- Cluster dual lower bound after forcing free member `j` (`compId j = c`) active. -/
@[expose] public def cardClusterDualForce1 {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (ν : Fin p → NodeState) (K : Nat) (θ : RVec m)
    (μ : Rat) (j : Fin p) : Rat :=
  let g : Fin p → Rat := fun i => P.conjCoord i (P.xtVec θ i) - P.lam0 i
  P.cardClusterDualObj compId ν K θ μ +
    max μ (clusterGain compId ν g (compId j)) - g j

/-- Stage-1 `EL0PS-1` cluster `FIX0` map. -/
@[expose] public def el0psClusterStage1 {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (ν : Fin p → NodeState) (K : Nat) (θ : RVec m)
    (μ cutoff : Rat) : Fin p → NodeState :=
  fun j =>
    match ν j with
    | .undec =>
      if clusterHasFixed1 compId ν (compId j) then .fixed0
      else if K ≤ nodeFixed1Count ν then .fixed0
      else if cutoff < cardClusterDualForce1 P compId ν K θ μ j then .fixed0
      else .undec
    | s => s

/-- Simultaneous `EL0PS-1` cluster `FIX0` + `MUST_PICK` singleton `FIX1` screening operator. -/
@[expose] public def el0psClusterScreenAssign {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (ν : Fin p → NodeState) (K : Nat) (θ : RVec m)
    (μ cutoff : Rat) : Fin p → NodeState :=
  let ν₀ := el0psClusterStage1 P compId ν K θ μ cutoff
  fun j =>
    match ν₀ j with
    | .undec =>
      if cutoff < cardClusterDualWithout P compId ν K θ μ (compId j) ∧
         (finCount (fun i => (compId i == compId j) && (ν₀ i == .undec)) == 1) = true then
        .fixed1
      else .undec
    | s => s

/-- Top-`M` pool validity where every incumbent satisfies `CompDistinctFeas compId`. -/
@[expose] public def TopMCompPoolValid {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (mode : CardMode) (M : Nat) (pool : TopMPool p) : Prop :=
  TopMPoolValid P mode M pool ∧
    ∀ a : Nat, a < pool.len → CompDistinctFeas compId (pool.beta a)

/-- 3-clause Top-`M` Rashomon pool invariant under `CompDistinctFeas compId`. -/
@[expose] public def L0TopMCompPoolInv {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (mode : CardMode) (M : Nat) (pool : TopMPool p)
    (tol : Rat) (stack : List (Fin p → NodeState)) : Prop :=
  TopMCompPoolValid P compId mode M pool ∧
    ∀ β : RVec p, P.BoxFeas β → CardFeas mode β → CompDistinctFeas compId β →
      (∃ a : Nat, a < pool.len ∧ suppEq β (pool.beta a) ∧
        pool.pHi a - P.primalL0Obj β ≤ tol) ∨
      (∃ ν ∈ stack, Consistent ν β) ∨
      (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - P.primalL0Obj β ≤ tol)

private theorem r_sub_sub_eq_sub_add (a b c : Rat) : a - (b - c) = a - b + c := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl

private theorem r_branch_dual_alg (A B μ F F1 gj C C1 M Mmax : Rat)
    (hF : F1 - F = gj) (hC : C1 - C = -M) (hM : μ + M = Mmax) :
    A - (B - 1) * μ - F1 - C1 = A - B * μ - F - C + Mmax - gj := by
  have hF1 : F1 = F + gj := by
    have h := congrArg (· + F) hF; rw [r_sub_add_cancel, Rat.add_comm] at h; exact h
  have hC1 : C1 = C - M := by
    have h := congrArg (· + C) hC
    rw [r_sub_add_cancel, Rat.add_comm, ← Rat.sub_eq_add_neg] at h; exact h
  rw [hF1, hC1, ← hM, r_sub_mul, Rat.one_mul]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl

private theorem cardClusterDualObj_clusterFixAll0_eq {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (ν : Fin p → NodeState) (K : Nat) (θ : RVec m)
    {μ : Rat} (hμ : 0 ≤ μ) (c : Fin nComp) :
    P.cardClusterDualObj compId (clusterFixAll0 (fun j => compId j == c) ν) K θ μ =
      cardClusterDualWithout P compId ν K θ μ c := by
  let ν₀ := clusterFixAll0 (fun j => compId j == c) ν
  let g : Fin p → Rat := fun i => P.conjCoord i (P.xtVec θ i) - P.lam0 i
  have hf1_cnt : nodeFixed1Count ν₀ = nodeFixed1Count ν := by
    unfold nodeFixed1Count
    refine finCount_congr fun j => ?_
    dsimp only [ν₀]; unfold clusterFixAll0
    by_cases hjc : compId j = c <;> cases ν j <;> simp [hjc] <;> rfl
  have hf1_iff0 : ∀ j : Fin p, ν₀ j = .fixed1 ↔ ν j = .fixed1 := by
    intro j; dsimp only [ν₀]; unfold clusterFixAll0
    by_cases hjc : compId j = c
    · simp only [hjc, beq_self_eq_true, Bool.true_and]
      cases ν j <;> decide
    · simp [hjc]
  have hf1_sum : finSum (fun j => if ν₀ j = .fixed1 then g j else 0) =
      finSum (fun j => if ν j = .fixed1 then g j else 0) :=
    finSum_congr fun j => by by_cases h1 : ν j = .fixed1 <;> simp [h1, hf1_iff0 j]
  have hcg_other : ∀ c' : Fin nComp, c' ≠ c →
      clusterGain compId ν₀ g c' = clusterGain compId ν g c' := by
    intro c' hne
    unfold clusterGain
    have hhas : clusterHasFixed1 compId ν₀ c' = clusterHasFixed1 compId ν c' := by
      unfold clusterHasFixed1
      suffices hfn : (fun j : Fin p => (compId j == c') && (ν₀ j == .fixed1)) =
          (fun j : Fin p => (compId j == c') && (ν j == .fixed1)) by rw [hfn]
      funext j; dsimp only [ν₀]; unfold clusterFixAll0
      by_cases hjc : compId j = c
      · simp only [hjc, beq_self_eq_true, Bool.true_and]
        cases ν j <;> rfl
      · simp [hjc]
    rw [hhas]
    split
    · rfl
    · refine foldl_max_congr (List.finRange p) _ _ g g 0 (fun j _ => ?_) (fun _ _ _ => rfl)
      dsimp only [ν₀]; unfold clusterFixAll0
      by_cases hjc : compId j = c
      · have hne' : (compId j == c') = false := by simp [hjc, Ne.symm hne]
        simp [hne']
      · have hne'' : (compId j == c) = false := by simp [hjc]
        simp [hne'']
  have hcg_c : clusterGain compId ν₀ g c = 0 := by
    unfold clusterGain
    split
    · rfl
    · refine foldl_max_false (List.finRange p) _ g 0 fun j _ => ?_
      dsimp only [ν₀]; unfold clusterFixAll0
      by_cases hjc : compId j = c
      · simp only [hjc, beq_self_eq_true, Bool.true_and]
        cases ν j <;> rfl
      · simp [hjc]
  have hdiff : finSum (fun c' : Fin nComp => max 0 (clusterGain compId ν₀ g c' - μ)) -
      finSum (fun c' : Fin nComp => max 0 (clusterGain compId ν g c' - μ)) =
      -max 0 (clusterGain compId ν g c - μ) := by
    rw [← finSum_sub]
    have hc : finSum (fun c' : Fin nComp =>
        max 0 (clusterGain compId ν₀ g c' - μ) - max 0 (clusterGain compId ν g c' - μ)) =
        finSum (fun c' : Fin nComp =>
          if c' = c then -max 0 (clusterGain compId ν g c - μ) else 0) := by
      refine finSum_congr fun c' => ?_
      by_cases hcc : c' = c
      · subst hcc; simp only [↓reduceIte, hcg_c]
        rw [rat_max_zero_nonpos (r_sub_nonpos hμ), r_zero_sub]
      · simp only [hcc, ↓reduceIte, hcg_other c' hcc, Rat.sub_self]
    rw [hc, finSum_ite_eq]
  have hS0 : finSum (fun c' => max 0 (clusterGain compId ν₀ g c' - μ)) =
      finSum (fun c' => max 0 (clusterGain compId ν g c' - μ)) -
        max 0 (clusterGain compId ν g c - μ) := by
    have h1 := congrArg (· + finSum (fun c' => max 0 (clusterGain compId ν g c' - μ))) hdiff
    rw [r_sub_add_cancel, Rat.add_comm, ← Rat.sub_eq_add_neg] at h1; exact h1
  unfold cardClusterDualWithout L0BwenProb.cardClusterDualObj
  change dot P.y θ - 1 / 2 * normSq θ - ((K - nodeFixed1Count ν₀ : Nat) : Rat) * μ -
      finSum (fun j => if ν₀ j = .fixed1 then g j else 0) -
      finSum (fun c' => max 0 (clusterGain compId ν₀ g c' - μ)) = _
  rw [hf1_cnt, hf1_sum, hS0, r_sub_sub_eq_sub_add]

private theorem cardClusterDualObj_branchClusterFix1_eq {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) {ν : Fin p → NodeState} {K : Nat}
    (hlt : nodeFixed1Count ν < K) (θ : RVec m) {μ : Rat} (hμ : 0 ≤ μ)
    {j : Fin p} (hu : ν j = .undec) (hnf1 : clusterHasFixed1 compId ν (compId j) = false) :
    P.cardClusterDualObj compId (branchClusterFix1 compId ν j) K θ μ =
      cardClusterDualForce1 P compId ν K θ μ j := by
  let ν₁ := branchClusterFix1 compId ν j
  let c := compId j
  let g : Fin p → Rat := fun i => P.conjCoord i (P.xtVec θ i) - P.lam0 i
  have hno_f1_in_c : ∀ i : Fin p, compId i = c → ν i ≠ .fixed1 := by
    intro i hic hf1
    have hany : clusterHasFixed1 compId ν c = true := by
      unfold clusterHasFixed1
      rw [List.any_eq_true]
      exact ⟨i, List.mem_finRange i, by simp [hic, hf1]⟩
    rw [hnf1] at hany; cases hany
  have hf1_iff : ∀ i : Fin p, (ν₁ i == .fixed1) = (if i = j then true else (ν i == .fixed1)) := by
    intro i; dsimp only [ν₁]; unfold branchClusterFix1
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      by_cases hic : compId i = compId j
      · have hne1 := hno_f1_in_c i hic
        simp only [hic, ↓reduceIte]
        cases hs : ν i with
        | fixed1 => exact absurd hs hne1
        | fixed0 => rfl
        | undec => rfl
      · simp [hic]
  have hf1_cnt : nodeFixed1Count ν₁ = nodeFixed1Count ν + 1 := by
    unfold nodeFixed1Count
    rw [finCount_congr hf1_iff]
    have hup := finCount_update (fun i => ν i == .fixed1) j true
    have hne : (ν j == .fixed1) = false := by rw [hu]; rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hup; exact hup
  have hbud : ((K - nodeFixed1Count ν₁ : Nat) : Rat) =
      ((K - nodeFixed1Count ν : Nat) : Rat) - 1 := by
    rw [hf1_cnt]
    have hnat : K - (nodeFixed1Count ν + 1) + 1 = K - nodeFixed1Count ν := by
      rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)]
    have hc : (((K - (nodeFixed1Count ν + 1) + 1 : Nat) : Rat)) =
        ((K - nodeFixed1Count ν : Nat) : Rat) := congrArg (fun n : Nat => (n : Rat)) hnat
    rw [Rat.natCast_add] at hc
    rw [← hc, show ((1 : Nat) : Rat) = 1 from rfl, r_add_sub_cancel]
  have hf1_sum : finSum (fun i => if ν₁ i = .fixed1 then g i else 0) -
      finSum (fun i => if ν i = .fixed1 then g i else 0) = g j := by
    rw [← finSum_sub]
    have hc : finSum (fun i => (if ν₁ i = .fixed1 then g i else 0) -
        (if ν i = .fixed1 then g i else 0)) =
        finSum (fun i => if i = j then g j else 0) := by
      refine finSum_congr fun i => ?_
      by_cases hij : i = j
      · subst hij; dsimp only [ν₁]; unfold branchClusterFix1
        have hn1 : ¬(ν i = .fixed1) := by rw [hu]; decide
        simp only [↓reduceIte, hn1, r_sub_zero]
      · simp only [hij, ↓reduceIte]; dsimp only [ν₁]; unfold branchClusterFix1
        simp only [hij, ↓reduceIte]
        by_cases hic : compId i = compId j
        · have hne1 := hno_f1_in_c i hic
          have h01 : NodeState.fixed0 ≠ .fixed1 := by decide
          simp only [hic, ↓reduceIte, hne1, h01, Rat.sub_self]
        · simp only [hic, ↓reduceIte, Rat.sub_self]
    rw [hc, finSum_ite_eq]
  have hcg_other : ∀ c' : Fin nComp, c' ≠ c →
      clusterGain compId ν₁ g c' = clusterGain compId ν g c' := by
    intro c' hne
    unfold clusterGain
    have hhas : clusterHasFixed1 compId ν₁ c' = clusterHasFixed1 compId ν c' := by
      unfold clusterHasFixed1
      suffices hfn : (fun i : Fin p => (compId i == c') && (ν₁ i == .fixed1)) =
          (fun i : Fin p => (compId i == c') && (ν i == .fixed1)) by rw [hfn]
      funext i; dsimp only [ν₁]; unfold branchClusterFix1
      by_cases hij : i = j
      · subst hij; have hne' : (compId i == c') = false := by simp [c, Ne.symm hne]
        simp [hne']
      · simp only [hij, ↓reduceIte]
        by_cases hic : compId i = c
        · have hne' : (compId i == c') = false := by simp [hic, Ne.symm hne]
          simp [hne']
        · simp [hic, c]
    rw [hhas]
    split
    · rfl
    · refine foldl_max_congr (List.finRange p) _ _ g g 0 (fun i _ => ?_) (fun _ _ _ => rfl)
      dsimp only [ν₁]; unfold branchClusterFix1
      by_cases hij : i = j
      · subst hij; have hne' : (compId i == c') = false := by simp [c, Ne.symm hne]
        simp [hne']
      · simp only [hij, ↓reduceIte]
        by_cases hic : compId i = c
        · have hne' : (compId i == c') = false := by simp [hic, Ne.symm hne]
          simp [hne']
        · simp [hic, c]
  have hcg_c : clusterGain compId ν₁ g c = 0 := by
    unfold clusterGain
    have hhas1 : clusterHasFixed1 compId ν₁ c = true := by
      unfold clusterHasFixed1
      rw [List.any_eq_true]
      exact ⟨j, List.mem_finRange j, by dsimp only [ν₁, c]; simp [branchClusterFix1]⟩
    simp [hhas1]
  have hdiff_cl : finSum (fun c' : Fin nComp => max 0 (clusterGain compId ν₁ g c' - μ)) -
      finSum (fun c' : Fin nComp => max 0 (clusterGain compId ν g c' - μ)) =
      -max 0 (clusterGain compId ν g c - μ) := by
    rw [← finSum_sub]
    have hc : finSum (fun c' : Fin nComp =>
        max 0 (clusterGain compId ν₁ g c' - μ) - max 0 (clusterGain compId ν g c' - μ)) =
        finSum (fun c' : Fin nComp =>
          if c' = c then -max 0 (clusterGain compId ν g c - μ) else 0) := by
      refine finSum_congr fun c' => ?_
      by_cases hcc : c' = c
      · subst hcc; simp only [↓reduceIte, hcg_c]
        rw [rat_max_zero_nonpos (r_sub_nonpos hμ), r_zero_sub]
      · simp only [hcc, ↓reduceIte, hcg_other c' hcc, Rat.sub_self]
    rw [hc, finSum_ite_eq]
  unfold cardClusterDualForce1 L0BwenProb.cardClusterDualObj
  have hmax_eq := rat_add_max_zero (clusterGain compId ν g c) μ
  change dot P.y θ - 1 / 2 * normSq θ - ((K - nodeFixed1Count ν₁ : Nat) : Rat) * μ -
      finSum (fun i => if ν₁ i = .fixed1 then g i else 0) -
      finSum (fun c' => max 0 (clusterGain compId ν₁ g c' - μ)) = _
  rw [hbud]
  exact r_branch_dual_alg _ _ _ _ _ _ _ _ _ _ hf1_sum hdiff_cl hmax_eq

/-- Lift of `l0_card_cluster_mu_weak_duality` to any `[ArchimedeanField R]`. -/
public theorem l0_el0ps_cluster_mu_weak_duality_R {R : Type u} [ArchimedeanField R]
    {m p nComp : Nat} (P : L0BwenProb m p) (compId : Fin p → Fin nComp)
    {ν : Fin p → NodeState} {K : Nat} {β : Fin p → R}
    (hβ : P.toBwenProblem.BoxFeasR β) (hcons : ConsistentR ν β)
    (hcomp : CompDistinctFeasR compId β) (hcard : supportSizeR β ≤ K)
    (θ : RVec m) {μ : Rat} (hμ : 0 ≤ μ) :
    ofRat (R := R) (P.cardClusterDualObj compId ν K θ μ) ≤ P.objR β := by
  apply le_of_forall_pos_lt; intro ε hε
  have hme0 : MinEffectFeasR (R := R) 0 β := fun j =>
    Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β j))
  rcases P.exists_rat_approx_same_supp (R := R) Rat.le_refl β hβ hme0 hε with
    ⟨q, hq_feas, hq_supp, hq_card_eq, _, hnear⟩
  have hq_cons : Consistent ν q := consistent_of_supp_iff hcons hq_supp
  have hq_comp : CompDistinctFeas compId q := compDistinct_of_supp_iff hcomp hq_supp
  have hq_card : supportCount q ≤ K := by rw [hq_card_eq]; exact hcard
  have hwd := (P.l0_card_cluster_mu_weak_duality compId hq_feas hq_cons hq_comp hq_card θ hμ)
  have hbd : ofRat (R := R) (P.cardClusterDualObj compId ν K θ μ) ≤
      P.objR (fun j => ofRat (q j)) := by
    rw [P.objR_ofRat]; exact ofRat_le (Rat.le_trans hwd.1 hwd.2)
  have hlt : P.objR (fun j => ofRat (q j)) - P.objR β < ε :=
    ar_lt_of_le_of_lt (le_absR _) hnear
  exact ar_lt_of_le_of_lt hbd (by rw [add_comm]; exact ar_sub_lt_iff.mp hlt)

public section

/-- **`EL0PS-1` Theorem 1 (`ℚ^p`) — `COMP_DISTINCT` Cluster `FIX0` Screening Soundness:**
Under `CompDistinctFeas compId β`, if undecided `j` has `cutoff < cardClusterDualForce1`
(forcing `j` active pushes the cluster lower bound strictly above `cutoff`), then every
node-feasible `β` with `P.primalL0Obj β ≤ cutoff` satisfies `β j = 0`! -/
public theorem l0_el0ps_cluster_fix0_sound {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    {θ : RVec m} {μ cutoff : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcomp : CompDistinctFeas compId β)
    (hcard : supportCount β ≤ K) (hμ : 0 ≤ μ) (hU : P.primalL0Obj β ≤ cutoff)
    (j : Fin p) (hu : ν j = .undec)
    (hscr : cutoff < cardClusterDualForce1 P compId ν K θ μ j) :
    β j = 0 := by
  by_cases h0 : β j = 0
  · exact h0
  · exfalso
    have hnf1 : clusterHasFixed1 compId ν (compId j) = false := by
      cases h : clusterHasFixed1 compId ν (compId j) with
      | false => rfl
      | true =>
        exfalso
        unfold clusterHasFixed1 at h
        rw [List.any_eq_true] at h
        rcases h with ⟨i, _, hi⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hi
        have hnz_i : β i ≠ 0 := (hcons i).2 hi.2
        have hne : i ≠ j := fun heq => by rw [heq, hu] at hi; cases hi.2
        rcases hcomp i j hne hi.1 with hzi | hzj
        · exact hnz_i hzi
        · exact h0 hzj
    have hltK : nodeFixed1Count ν < K := by
      have hdec := consistent_supportCount_decomp hcons
      have hpos : 1 ≤ undecActiveCount ν β := by
        by_cases hz : undecActiveCount ν β = 0
        · have hall := (finCount_eq_zero_iff _).mp hz j
          simp [hu, h0] at hall
        · exact Nat.pos_of_ne_zero hz
      exact Nat.le_trans (Nat.add_le_add_left hpos _) (hdec ▸ hcard)
    have hcons1 : Consistent (branchClusterFix1 compId ν j) β := by
      rcases l0_card_cluster_branch_sound compId hcons hcomp j with hc0 | hc1
      · exfalso
        have hzj : β j = 0 := (hc0 j).1 (by simp [setAssign])
        exact h0 hzj
      · exact hc1
    have hwd := P.l0_card_cluster_mu_weak_duality compId hβ hcons1 hcomp hcard θ hμ
    rw [cardClusterDualObj_branchClusterFix1_eq P compId hltK θ hμ hu hnf1] at hwd
    exact r_not_le hscr (r_tr (r_tr hwd.1 hwd.2) hU)

/-- **`EL0PS-1` Theorem 1 (`[ArchimedeanField R]`) — Cluster `FIX0` Screening Soundness:** -/
public theorem l0_el0ps_cluster_fix0_sound_R {R : Type u} [ArchimedeanField R]
    {m p nComp : Nat} (P : L0BwenProb m p) (compId : Fin p → Fin nComp)
    {ν : Fin p → NodeState} {K : Nat} {β : Fin p → R}
    {θ : RVec m} {μ cutoff : Rat}
    (hβ : P.toBwenProblem.BoxFeasR β) (hcons : ConsistentR ν β)
    (hcomp : CompDistinctFeasR compId β) (hcard : supportSizeR β ≤ K)
    (hμ : 0 ≤ μ) (hU : P.objR β ≤ ofRat cutoff)
    (j : Fin p) (hu : ν j = .undec)
    (hscr : cutoff < cardClusterDualForce1 P compId ν K θ μ j) :
    β j = 0 := by
  by_cases h0 : β j = 0
  · exact h0
  · exfalso
    let η := cardClusterDualForce1 P compId ν K θ μ j - cutoff
    have hη : (0 : R) < ofRat (η / 2) :=
      ofRat_pos (rat_div_pos (r_sub_pos hscr) (by decide))
    have hme0 : MinEffectFeasR (R := R) 0 β := fun i =>
      Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β i))
    rcases P.exists_rat_approx_same_supp (R := R) Rat.le_refl β hβ hme0 hη with
      ⟨q, hq_feas, hq_supp, hq_card_eq, _, hnear⟩
    have hq_obj : P.primalL0Obj q ≤ cutoff + η / 2 := by
      have h1 := (absR_lt_iff.mp hnear).2
      rw [P.objR_ofRat] at h1
      have h2 : ofRat (R := R) (P.primalL0Obj q) ≤ ofRat (cutoff + η / 2) := by
        rw [ofRat_add]
        have hlt : ofRat (R := R) (P.primalL0Obj q) < P.objR β + ofRat (η / 2) := by
          rw [add_comm]; exact ar_sub_lt_iff.mp h1
        exact le_of_lt (ar_lt_of_lt_of_le hlt (add_le_add_right hU _))
      exact (ofRat_le_iff (R := R)).mp h2
    have hq_card : supportCount q ≤ K := by rw [hq_card_eq]; exact hcard
    have hcut_lt : cutoff + η / 2 < cardClusterDualForce1 P compId ν K θ μ j := by
      have hadd := r_add_lt_l (c := cutoff) (r_half_lt (r_sub_pos hscr))
      dsimp only [η] at hadd ⊢
      rw [Rat.add_comm cutoff (cardClusterDualForce1 P compId ν K θ μ j - cutoff),
        r_sub_add_cancel] at hadd
      exact hadd
    have hqz := l0_el0ps_cluster_fix0_sound (θ := θ) (μ := μ) (cutoff := cutoff + η / 2)
      P compId hq_feas (consistent_of_supp_iff hcons hq_supp)
      (compDistinct_of_supp_iff hcomp hq_supp) hq_card hμ hq_obj j hu hcut_lt
    exact h0 ((hq_supp j).mp hqz)

/-- **`EL0PS-1` Theorem 2 (`[ArchimedeanField R]`) — Cluster `MUST_PICK` Soundness:**
If excluding all undecided members of cluster `c` raises the cluster dual lower bound strictly
above `cutoff`, then EVERY node-feasible `β` over `R` with `P.objR β ≤ ofRat cutoff` activates at
least one free member of `c`! -/
public theorem l0_el0ps_cluster_must_pick_sound_R {R : Type u} [ArchimedeanField R]
    {m p nComp : Nat} (P : L0BwenProb m p) (compId : Fin p → Fin nComp)
    {ν : Fin p → NodeState} {K : Nat} {β : Fin p → R}
    {θ : RVec m} {μ cutoff : Rat}
    (hβ : P.toBwenProblem.BoxFeasR β) (hcons : ConsistentR ν β)
    (hcomp : CompDistinctFeasR compId β) (hcard : supportSizeR β ≤ K)
    (hμ : 0 ≤ μ) (hU : P.objR β ≤ ofRat cutoff)
    (c : Fin nComp)
    (hmp : cutoff < cardClusterDualWithout P compId ν K θ μ c) :
    ∃ j : Fin p, compId j = c ∧ ν j = .undec ∧ β j ≠ 0 := by
  by_cases hex : ∃ j : Fin p, compId j = c ∧ ν j = .undec ∧ β j ≠ 0
  · exact hex
  · exfalso
    have hcons0 : ConsistentR (clusterFixAll0 (fun j => compId j == c) ν) β := by
      intro i; unfold clusterFixAll0
      by_cases hic : compId i = c
      · by_cases hui : ν i = .undec
        · simp only [hic, beq_self_eq_true, hui, Bool.and_self, ↓reduceIte]
          have hzi : β i = 0 := by
            by_cases hz : β i = 0
            · exact hz
            · exact False.elim (hex ⟨i, hic, hui, hz⟩)
          exact ⟨fun _ => hzi, fun hf => by cases hf⟩
        · have hne : (ν i == .undec) = false := by cases hs : ν i <;> simp [hs] at hui ⊢
          simp [hic, hne]; exact hcons i
      · have hne : (compId i == c) = false := by simp [hic]
        simp [hne]; exact hcons i
    have hwd := l0_el0ps_cluster_mu_weak_duality_R P compId hβ hcons0 hcomp hcard θ hμ
    rw [cardClusterDualObj_clusterFixAll0_eq P compId ν K θ hμ c] at hwd
    have hle : cardClusterDualWithout P compId ν K θ μ c ≤ cutoff :=
      (ofRat_le_iff (R := R)).mp (le_trans hwd hU)
    exact r_not_le hmp hle

/-- **`EL0PS-1` Theorem 2 (`ℚ^p`) — `COMP_DISTINCT` Cluster `MUST_PICK` Soundness:** -/
public theorem l0_el0ps_cluster_must_pick_sound {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    {θ : RVec m} {μ cutoff : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcomp : CompDistinctFeas compId β)
    (hcard : supportCount β ≤ K) (hμ : 0 ≤ μ) (hU : P.primalL0Obj β ≤ cutoff)
    (c : Fin nComp)
    (hmp : cutoff < cardClusterDualWithout P compId ν K θ μ c) :
    ∃ j : Fin p, compId j = c ∧ ν j = .undec ∧ β j ≠ 0 :=
  l0_el0ps_cluster_must_pick_sound_R (R := Rat) (β := β) P compId
    ((P.toBwenProblem.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hcons hcomp
    (by have h : supportSizeR (R := Rat) β = supportCount β :=
          L0BwenProb.supportSizeR_ofRat (R := Rat) β
        exact h ▸ hcard)
    hμ (by have h : P.objR (R := Rat) β = P.primalL0Obj β := P.objR_ofRat (R := Rat) β
           rw [h]; exact hU)
    c hmp

/-- **`EL0PS-1` Corollary 3 (`[ArchimedeanField R]`) — Singleton `FIX1` & Sibling `FIX0`:** -/
public theorem l0_el0ps_cluster_singleton_fix1_sound_R {R : Type u} [ArchimedeanField R]
    {m p nComp : Nat} (P : L0BwenProb m p) (compId : Fin p → Fin nComp)
    {ν : Fin p → NodeState} {K : Nat} {β : Fin p → R}
    {θ : RVec m} {μ cutoff : Rat}
    (hβ : P.toBwenProblem.BoxFeasR β) (hcons : ConsistentR ν β)
    (hcomp : CompDistinctFeasR compId β) (hcard : supportSizeR β ≤ K)
    (hμ : 0 ≤ μ) (hU : P.objR β ≤ ofRat cutoff)
    {c : Fin nComp} {j : Fin p} (hcj : compId j = c) (hu : ν j = .undec)
    (huniq : ∀ j' : Fin p, compId j' = c → ν j' = .undec → j' = j)
    (hmp : cutoff < cardClusterDualWithout P compId ν K θ μ c) :
    β j ≠ 0 ∧ (∀ j' : Fin p, compId j' = c → j' ≠ j → β j' = 0) ∧
      ConsistentR (branchClusterFix1 compId ν j) β := by
  rcases l0_el0ps_cluster_must_pick_sound_R (θ := θ) (μ := μ) (cutoff := cutoff)
      P compId hβ hcons hcomp hcard hμ hU c hmp with
    ⟨j₀, hcj0, hu0, hnz0⟩
  have heq := huniq j₀ hcj0 hu0
  subst heq
  have hsib : ∀ j' : Fin p, compId j' = c → j' ≠ j₀ → β j' = 0 := by
    intro j' hcid hne
    rcases hcomp j' j₀ hne (hcid.trans hcj.symm) with hz' | hz0
    · exact hz'
    · exact absurd hz0 hnz0
  refine ⟨hnz0, hsib, fun i => ?_⟩
  unfold branchClusterFix1
  by_cases hij : i = j₀
  · subst hij; simp only [↓reduceIte]; exact ⟨fun hf => (by cases hf), fun _ => hnz0⟩
  · simp only [hij, ↓reduceIte]
    by_cases hcid : compId i = compId j₀
    · simp only [hcid, ↓reduceIte]
      exact ⟨fun _ => hsib i (hcid.trans hcj) hij, fun hf => (by cases hf)⟩
    · simp only [hcid, ↓reduceIte]; exact hcons i

/-- **`EL0PS-1` Corollary 3 (`ℚ^p`) — Singleton `FIX1` & Sibling `FIX0` Propagation:** -/
public theorem l0_el0ps_cluster_singleton_fix1_sound {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    {θ : RVec m} {μ cutoff : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcomp : CompDistinctFeas compId β)
    (hcard : supportCount β ≤ K) (hμ : 0 ≤ μ) (hU : P.primalL0Obj β ≤ cutoff)
    {c : Fin nComp} {j : Fin p} (hcj : compId j = c) (hu : ν j = .undec)
    (huniq : ∀ j' : Fin p, compId j' = c → ν j' = .undec → j' = j)
    (hmp : cutoff < cardClusterDualWithout P compId ν K θ μ c) :
    β j ≠ 0 ∧ (∀ j' : Fin p, compId j' = c → j' ≠ j → β j' = 0) ∧
      Consistent (branchClusterFix1 compId ν j) β :=
  l0_el0ps_cluster_singleton_fix1_sound_R (R := Rat) (β := β) P compId
    ((P.toBwenProblem.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hcons hcomp
    (by have h : supportSizeR (R := Rat) β = supportCount β :=
          L0BwenProb.supportSizeR_ofRat (R := Rat) β
        exact h ▸ hcard)
    hμ (by have h : P.objR (R := Rat) β = P.primalL0Obj β := P.objR_ofRat (R := Rat) β
           rw [h]; exact hU)
    hcj hu huniq hmp

/-- Simultaneous `el0psClusterScreenAssign` satisfies `ScreenRefines` and never increases
`stackCardPotential`. -/
public theorem l0_el0ps_cluster_screen_refines {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (ν : Fin p → NodeState) (K : Nat) (θ : RVec m)
    (μ cutoff : Rat) :
    ScreenRefines ν (el0psClusterScreenAssign P compId ν K θ μ cutoff) := by
  refine screenRefines_trans (ν₂ := el0psClusterStage1 P compId ν K θ μ cutoff) ?_ ?_
  · intro j; unfold el0psClusterStage1
    cases ν j with
    | fixed0 => exact Or.inl rfl
    | fixed1 => exact Or.inl rfl
    | undec =>
      by_cases h1 : clusterHasFixed1 compId ν (compId j) = true
      · simp [h1]
      · by_cases h2 : K ≤ nodeFixed1Count ν
        · simp [h1, h2]
        · by_cases h3 : cutoff < cardClusterDualForce1 P compId ν K θ μ j
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
  · intro j; unfold el0psClusterScreenAssign
    cases hs : el0psClusterStage1 P compId ν K θ μ cutoff j with
    | fixed0 => exact Or.inl rfl
    | fixed1 => exact Or.inl rfl
    | undec =>
      dsimp only
      split
      · exact Or.inr ⟨rfl, Or.inr rfl⟩
      · exact Or.inl rfl

public theorem l0_el0ps_cluster_screen_potential_le {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (ν : Fin p → NodeState) (K : Nat) (θ : RVec m)
    (μ cutoff : Rat) (rest : List (Fin p → NodeState)) :
    stackCardPotential K (el0psClusterScreenAssign P compId ν K θ μ cutoff :: rest) ≤
      stackCardPotential K (ν :: rest) :=
  stackCardPotential_screen K (l0_el0ps_cluster_screen_refines P compId ν K θ μ cutoff) rest

/-- Soundness of simultaneous `el0psClusterScreenAssign` (stage-1 `FIX0` followed by stage-2
singleton `MUST_PICK → FIX1`!). -/
public theorem l0_el0ps_cluster_screen_simultaneous_sound {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    {θ : RVec m} {μ cutoff : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcomp : CompDistinctFeas compId β)
    (hcard : supportCount β ≤ K) (hμ : 0 ≤ μ) (hU : P.primalL0Obj β ≤ cutoff) :
    Consistent (el0psClusterScreenAssign P compId ν K θ μ cutoff) β := by
  let ν₀ := el0psClusterStage1 P compId ν K θ μ cutoff
  have hcons₀ : Consistent ν₀ β := by
    intro j; dsimp only [ν₀]; unfold el0psClusterStage1
    cases hs : ν j with
    | fixed0 => exact ⟨fun _ => (hcons j).1 hs, fun hf => (by cases hf)⟩
    | fixed1 => exact ⟨fun hf => (by cases hf), fun _ => (hcons j).2 hs⟩
    | undec =>
      by_cases h1 : clusterHasFixed1 compId ν (compId j) = true
      · simp only [h1, ↓reduceIte]
        refine ⟨fun _ => ?_, fun hf => (by cases hf)⟩
        unfold clusterHasFixed1 at h1; rw [List.any_eq_true] at h1
        rcases h1 with ⟨i, _, hi⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hi
        have hnzi := (hcons i).2 hi.2
        have hne : i ≠ j := fun heq => by rw [heq, hs] at hi; cases hi.2
        rcases hcomp i j hne hi.1 with hzi | hzj
        · exact absurd hzi hnzi
        · exact hzj
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : K ≤ nodeFixed1Count ν
        · simp only [h2, ↓reduceIte]
          have hle1 := consistent_fixed1_le_supportCount hcons
          have heqK : nodeFixed1Count ν = K := Nat.le_antisymm (Nat.le_trans hle1 hcard) h2
          exact ⟨fun _ => (l0_card_collapse_eq heqK hcons hcard).1 j hs, fun hf => (by cases hf)⟩
        · simp only [h2, ↓reduceIte]
          by_cases h3 : cutoff < cardClusterDualForce1 P compId ν K θ μ j
          · simp only [h3, ↓reduceIte]
            exact ⟨fun _ => l0_el0ps_cluster_fix0_sound P compId hβ hcons hcomp hcard hμ hU j hs h3,
              fun hf => (by cases hf)⟩
          · simp only [h3, ↓reduceIte]; exact ⟨fun hf => (by cases hf), fun hf => (by cases hf)⟩
  have hmp_transfer : ∀ c : Fin nComp,
      cutoff < cardClusterDualWithout P compId ν K θ μ c →
      ∃ j' : Fin p, compId j' = c ∧ ν₀ j' = .undec ∧ β j' ≠ 0 := by
    intro c hmp
    rcases l0_el0ps_cluster_must_pick_sound P compId hβ hcons hcomp hcard hμ hU c hmp with
      ⟨j', hcj', hu', hnz'⟩
    refine ⟨j', hcj', ?_, hnz'⟩
    cases hs0 : ν₀ j' with
    | undec => rfl
    | fixed0 => exact absurd ((hcons₀ j').1 hs0) hnz'
    | fixed1 =>
      exfalso
      have hs0' : el0psClusterStage1 P compId ν K θ μ cutoff j' = .fixed1 := hs0
      revert hs0'
      unfold el0psClusterStage1; rw [hu']; dsimp only
      by_cases h1 : clusterHasFixed1 compId ν (compId j') = true
      · simp [h1]
      · by_cases h2 : K ≤ nodeFixed1Count ν
        · simp [h1, h2]
        · by_cases h3 : cutoff < cardClusterDualForce1 P compId ν K θ μ j'
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
  intro j; unfold el0psClusterScreenAssign
  cases hs0 : el0psClusterStage1 P compId ν K θ μ cutoff j with
  | fixed0 =>
    have h0 : ν₀ j = .fixed0 := hs0
    exact ⟨fun _ => (hcons₀ j).1 h0, fun hf => (by cases hf)⟩
  | fixed1 =>
    have h1 : ν₀ j = .fixed1 := hs0
    exact ⟨fun hf => (by cases hf), fun _ => (hcons₀ j).2 h1⟩
  | undec =>
    have hu0 : ν₀ j = .undec := hs0
    by_cases hcond : cutoff < cardClusterDualWithout P compId ν K θ μ (compId j) ∧
        (finCount (fun i => (compId i == compId j) &&
          (el0psClusterStage1 P compId ν K θ μ cutoff i == .undec)) == 1) = true
    · simp only [hcond, and_self, ↓reduceIte]
      rcases hmp_transfer (compId j) hcond.1 with ⟨j', hcj', hu0', hnz'⟩
      have hcnt1 : finCount (fun i => (compId i == compId j) && (ν₀ i == .undec)) = 1 := by
        simpa [ν₀] using hcond.2
      have heq_j : j' = j := by
        by_cases hjj : j' = j
        · exact hjj
        · exfalso
          have hdisj : ∀ i : Fin p, (i == j) = true → (i == j') = false := by
            intro i hi; simp only [beq_iff_eq] at hi; subst hi; simp [Ne.symm hjj]
          have hadd := finCount_add_disjoint (fun i : Fin p => i == j)
            (fun i : Fin p => i == j') hdisj
          have h1eq : ∀ x : Fin p, finCount (fun i : Fin p => i == x) = 1 := fun x => by
            have hup := finCount_update (fun (_ : Fin p) => false) x true
            rw [finCount_false] at hup
            rw [finCount_congr (g := fun i => if i = x then true else false)
              (fun i => by by_cases h : i = x <;> simp [h])]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add] at hup
            exact hup
          have h1j := h1eq j; have h1j' := h1eq j'
          have hle2 : finCount (fun i : Fin p => (i == j) || (i == j')) ≤
              finCount (fun i => (compId i == compId j) && (ν₀ i == .undec)) := by
            refine finCount_le fun i hi => ?_
            simp only [Bool.or_eq_true, beq_iff_eq] at hi
            rcases hi with rfl | rfl
            · simp [hu0]
            · simp [hcj', hu0']
          rw [hadd, h1j, h1j', hcnt1] at hle2; exact absurd hle2 (by decide)
      subst heq_j
      exact ⟨fun hf => (by cases hf), fun _ => hnz'⟩
    · simp only [hcond, ↓reduceIte]; exact ⟨fun hf => (by cases hf), fun hf => (by cases hf)⟩

/-- **`EL0PS-1` Top-`M` Rashomon Pool Preservation (`L0TopMCompPoolInv`):**
Applying `el0psClusterScreenAssign` at cutoff `U_M = pool[M - 1].pHi` preserves
`L0TopMCompPoolInv`! -/
public theorem l0_el0ps_cluster_topm_comp_screen {m p nComp : Nat} {P : L0BwenProb m p}
    {compId : Fin p → Fin nComp} {mode : CardMode} {M : Nat} {pool : TopMPool p}
    {tol μ U_M : Rat} {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMCompPoolInv P compId mode M pool tol (ν :: rest))
    (hthresh : poolThreshold M pool = some U_M) (htol : 0 ≤ tol)
    (θ : RVec m) (hμ : 0 ≤ μ) :
    L0TopMCompPoolInv P compId mode M pool tol
      (el0psClusterScreenAssign P compId ν mode.cap θ μ U_M :: rest) := by
  have ⟨hMpos, hMle, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
  have hfull : pool.len = M := Nat.le_antisymm hinv.1.1.1 hMle
  refine ⟨hinv.1, fun β hβ hmode hcomp => ?_⟩
  rcases hinv.2 β hβ hmode hcomp with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases hU : P.primalL0Obj β ≤ U_M
      · exact Or.inr (Or.inl ⟨el0psClusterScreenAssign P compId b mode.cap θ μ U_M, by simp,
          l0_el0ps_cluster_screen_simultaneous_sound P compId hβ hcons hcomp
            (cardFeas_le_cap hmode) hμ hU⟩)
      · exact Or.inr (Or.inr ⟨hfull, hMpos,
          r_tr (r_sub_nonpos (hUeq ▸ Rat.le_of_lt (r_lt_of_not_le hU))) htol⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- **`EL0PS-1` Top-`M` Rashomon Pool Preservation (`L0TopMPoolInv`):**
Whenever `ν` has at most one non-`fixed0` column per cluster (e.g., singleton clusters or after
`FIX0` elimination of sibling replicates), `el0psClusterScreenAssign` preserves `L0TopMPoolInv`
at cutoff `U_M = pool[M - 1].pHi`! -/
public theorem l0_el0ps_cluster_topm_screen {m p nComp : Nat} {P : L0BwenProb m p}
    {compId : Fin p → Fin nComp} {mode : CardMode} {M : Nat} {pool : TopMPool p}
    {tol μ U_M : Rat} {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol (ν :: rest))
    (hsingle : ∀ j₁ j₂ : Fin p, compId j₁ = compId j₂ → ν j₁ ≠ .fixed0 → ν j₂ ≠ .fixed0 → j₁ = j₂)
    (hthresh : poolThreshold M pool = some U_M) (htol : 0 ≤ tol)
    (θ : RVec m) (hμ : 0 ≤ μ) :
    L0TopMPoolInv P mode M pool tol
      (el0psClusterScreenAssign P compId ν mode.cap θ μ U_M :: rest) := by
  have ⟨hMpos, hMle, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
  have hfull : pool.len = M := Nat.le_antisymm hinv.1.1 hMle
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · have hcomp : CompDistinctFeas compId β := by
        intro j₁ j₂ hne hcid
        by_cases h1 : b j₁ = .fixed0
        · exact Or.inl ((hcons j₁).1 h1)
        · by_cases h2 : b j₂ = .fixed0
          · exact Or.inr ((hcons j₂).1 h2)
          · exact absurd (hsingle j₁ j₂ hcid h1 h2) hne
      by_cases hU : P.primalL0Obj β ≤ U_M
      · exact Or.inr (Or.inl ⟨el0psClusterScreenAssign P compId b mode.cap θ μ U_M, by simp,
          l0_el0ps_cluster_screen_simultaneous_sound P compId hβ hcons hcomp
            (cardFeas_le_cap hmode) hμ hU⟩)
      · exact Or.inr (Or.inr ⟨hfull, hMpos,
          r_tr (r_sub_nonpos (hUeq ▸ Rat.le_of_lt (r_lt_of_not_le hU))) htol⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

end

/-! ## 2. `EL0PS-3` — Continuous Node-Relaxation Inner Gap-Safe Sphere Screening -/

public theorem nodeRelax_hbox {m p : Nat} (P : L0BwenProb m p)
    (ν : Fin p → NodeState) (j : Fin p) :
    (if ν j = .fixed0 then 0 else P.lo j) ≤ (if ν j = .fixed0 then 0 else P.hi j) := by
  by_cases h : ν j = .fixed0
  · simp [h]
  · simp [h, P.hbox j]

/-- Node continuous / perspective convex relaxation `BwenProblem` restricted to non-`FIXED0`
columns (`FIXED0` columns are pinned to `[0, 0]`; `undec` and `fixed1` columns retain
`[P.lo j, P.hi j]` with `0 ∈ [P.lo j, P.hi j]` and relaxation weights `lpRel, lnRel, rhoRel`). -/
@[expose] public def nodeRelaxBwenProb {m p : Nat} (P : L0BwenProb m p)
    (ν : Fin p → NodeState) (lpRel lnRel rhoRel : RVec p)
    (hlamRel : ∀ j : Fin p, 0 ≤ lpRel j + lnRel j)
    (hrhoRel : ∀ j : Fin p, 0 ≤ rhoRel j)
    (hcurvRel : ∀ j : Fin p, 0 < finSum (fun i => ratSq (P.X i j)) + rhoRel j) :
    BwenProblem m p where
  X := P.X
  y := P.y
  lamPos := lpRel
  lamNeg := lnRel
  rho := rhoRel
  lo := fun j => if ν j = .fixed0 then 0 else P.lo j
  hi := fun j => if ν j = .fixed0 then 0 else P.hi j
  hlam := hlamRel
  hrho := hrhoRel
  hbox := nodeRelax_hbox P ν
  hcurv := hcurvRel

/-- Residual correlation `⟨X[:, j], resR β⟩` of a `BwenProblem` over `[ArchimedeanField R]`. -/
@[expose] public noncomputable def bwenCorrR {R : Type u} [ArchimedeanField R] {m p : Nat}
    (P_rel : BwenProblem m p) (β : Fin p → R) (j : Fin p) : R :=
  finSumR fun i : Fin m => ofRat (P_rel.X i j) * P_rel.resR β i

private theorem ar_fenchel_combine {R : Type u} [ArchimedeanField R]
    {vz vq pq pz conj A B δ ε : R}
    (hfq : vq ≤ pq + conj) (hv : vz - vq ≤ A * δ) (hp : pq - pz ≤ B * δ)
    (hlt : (A + B) * δ < ε) : vz < pz + conj + ε := by
  have h1 : (vz - vq) + (pq - pz) ≤ (A + B) * δ := by
    rw [right_distrib]; exact ar_add_le_add hv hp
  have h2 : vz - (pz + conj) ≤ (vz - vq) + (pq - pz) := by
    have h3 := add_le_add_right (ar_sub_nonneg hfq) (vz - (pz + conj))
    rw [zero_add] at h3
    rwa [show pq + conj - vq + (vz - (pz + conj)) = (vz - vq) + (pq - pz) by
      simp only [sub_eq_add_neg, ar_neg_add]
      rw [show pq + conj + -vq + (vz + (-pz + -conj)) =
            (conj + -conj) + (vz + -vq + (pq + -pz)) by ac_rfl,
        add_neg_cancel, zero_add]] at h3
  have hlt' := ar_lt_of_le_of_lt (le_trans h2 h1) hlt
  rw [add_comm (pz + conj) ε]; exact ar_sub_lt_iff.mp hlt'

private theorem ar_dual_low_alg {R : Type u} [ArchimedeanField R]
    {Hres Hyθ Hdiff Sβv Spen Sconj : R}
    (hsq : Hres - Hyθ = Hdiff - Sβv) (hpen : 0 ≤ Spen + Sconj - Sβv) :
    Hyθ - Sconj ≤ Hres + Spen - Hdiff := by
  apply ar_le_of_sub_nonneg
  have heq : Hres + Spen - Hdiff - (Hyθ - Sconj) = (Hres - Hyθ) - Hdiff + (Spen + Sconj) := by
    simp only [sub_eq_add_neg, ar_neg_add, ar_neg_neg]; ac_rfl
  rw [heq, hsq]
  rwa [show Hdiff - Sβv - Hdiff + (Spen + Sconj) = Spen + Sconj - Sβv by
    simp only [sub_eq_add_neg]
    rw [show Hdiff + -Sβv + -Hdiff + (Spen + Sconj) =
          (Hdiff + -Hdiff) + (Spen + Sconj + -Sβv) by ac_rfl,
      add_neg_cancel, zero_add]]

private theorem bwen_penCoordR_fenchel_ineq {R : Type u} [ArchimedeanField R] {m p : Nat}
    (P_rel : BwenProblem m p) (j : Fin p) (v : Rat) {z : R}
    (hz : ofRat (P_rel.lo j) ≤ z ∧ z ≤ ofRat (P_rel.hi j)) :
    ofRat v * z ≤ P_rel.penCoordR j z + ofRat (P_rel.conjCoord j v) := by
  apply le_of_forall_pos_lt; intro ε hε
  let L : R := absR (ofRat v) + absR (ofRat (P_rel.lamPos j)) + absR (ofRat (P_rel.lamNeg j)) +
    ofRat (P_rel.rho j / 2) * (ofRat 2 * absR z + ofRat 1) + ofRat 1
  have hρ2 : (0 : R) ≤ ofRat (P_rel.rho j / 2) :=
    ofRat_nonneg (rat_div_nonneg (P_rel.hrho j) (by decide))
  have h2z : (0 : R) ≤ ofRat 2 * absR z + ofRat 1 :=
    ar_add_nonneg (mul_nonneg (le_of_lt (ofRat_two_pos (R := R))) (absR_nonneg z))
      (le_of_lt zero_lt_one)
  have hL_pos : 0 < L :=
    ar_add_pos_of_nonneg_of_pos
      (ar_add_nonneg (ar_add_nonneg (ar_add_nonneg (absR_nonneg _) (absR_nonneg _))
        (absR_nonneg _)) (mul_nonneg hρ2 h2z))
      zero_lt_one
  let δ : R := minR (ofRat 1) (ε / L)
  have hδ_pos : 0 < δ := lt_minR zero_lt_one (div_pos hε hL_pos)
  have hδ1 : δ ≤ ofRat 1 := minR_le_left _ _
  rcases exists_rat_approx_in_box (P_rel.lo j) (P_rel.hi j) z hz.1 hz.2 hδ_pos with
    ⟨q, hql, hqh, hqd⟩
  have hqd_le : absR (ofRat (R := R) q - z) ≤ δ := le_of_lt hqd
  have hfq := ofRat_le (R := R) (P_rel.penCoord_fenchel_ineq j v ⟨hql, hqh⟩)
  rw [ofRat_mul, ofRat_add, ← P_rel.penCoordR_ofRat] at hfq
  have hv_diff : ofRat v * z - ofRat v * ofRat q ≤ absR (ofRat v) * δ := by
    have h1 := le_absR (ofRat v * (z - ofRat q))
    rw [absR_mul, absR_sub z (ofRat q), ar_mul_sub] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hqd_le (absR_nonneg (ofRat v)))
  have hp_diff : P_rel.penCoordR j (ofRat q) - P_rel.penCoordR j z ≤
      (absR (ofRat (P_rel.lamPos j)) + absR (ofRat (P_rel.lamNeg j)) +
        ofRat (P_rel.rho j / 2) * (ofRat 2 * absR z + ofRat 1)) * δ := by
    unfold BwenProblem.penCoordR
    have h1 : ofRat (P_rel.lamPos j) * (posPartR (ofRat q) - posPartR z) ≤
        absR (ofRat (P_rel.lamPos j)) * δ := by
      have ha := le_absR (ofRat (P_rel.lamPos j) * (posPartR (ofRat q) - posPartR z))
      rw [absR_mul] at ha
      exact le_trans ha (mul_le_mul_of_nonneg_left
        (le_trans (posPartR_sub_absR_le z (ofRat q)) hqd_le) (absR_nonneg _))
    have h2 : ofRat (P_rel.lamNeg j) * (negPartR (ofRat q) - negPartR z) ≤
        absR (ofRat (P_rel.lamNeg j)) * δ := by
      have ha := le_absR (ofRat (P_rel.lamNeg j) * (negPartR (ofRat q) - negPartR z))
      rw [absR_mul] at ha
      exact le_trans ha (mul_le_mul_of_nonneg_left
        (le_trans (negPartR_sub_absR_le z (ofRat q)) hqd_le) (absR_nonneg _))
    have h3 : ofRat (P_rel.rho j / 2) * (sqR (ofRat q) - sqR z) ≤
        ofRat (P_rel.rho j / 2) * (ofRat 2 * absR z + ofRat 1) * δ := by
      have hs := le_trans (le_absR (sqR (ofRat q) - sqR z))
        (le_trans (sqR_sub_absR_le z (ofRat q))
          (le_trans (mul_le_mul_of_nonneg_right
              (add_le_add_left (le_trans hqd_le hδ1) (ofRat 2 * absR z))
              (absR_nonneg _))
            (mul_le_mul_of_nonneg_left hqd_le h2z)))
      have hm := mul_le_mul_of_nonneg_left hs hρ2
      rwa [← mul_assoc] at hm
    rw [ar_add_sub_add, ar_add_sub_add, ← ar_mul_sub, ← ar_mul_sub, ← ar_mul_sub,
      right_distrib, right_distrib]
    exact ar_add_le_add (ar_add_le_add h1 h2) h3
  have hLδ : L * δ ≤ ε := by rw [mul_comm]; exact (le_div_iff hL_pos).mp (minR_le_right _ _)
  have hstrict : (L - ofRat 1) * δ < ε :=
    ar_lt_of_lt_of_le (mul_lt_mul_of_pos_right (ar_sub_lt_iff.mpr (ar_lt_add_r zero_lt_one)) hδ_pos)
      hLδ
  have hLsub : absR (ofRat v) + (absR (ofRat (P_rel.lamPos j)) + absR (ofRat (P_rel.lamNeg j)) +
      ofRat (P_rel.rho j / 2) * (ofRat 2 * absR z + ofRat 1)) = L - ofRat 1 := by
    dsimp only [L]; rw [ar_add_sub_cancel]; ac_rfl
  rw [← hLsub] at hstrict
  exact ar_fenchel_combine hfq hv_diff hp_diff hstrict

private theorem bwen_dual_gap_sphere_R {R : Type u} [ArchimedeanField R] {m p : Nat}
    (P_rel : BwenProblem m p) {β_rel : RVec p} {θ_rel : RVec m} {gap_rel : Rat}
    (hβ : P_rel.BoxFeas β_rel) (hgap : P_rel.obj β_rel - P_rel.dualObj θ_rel ≤ gap_rel)
    {βstar : Fin p → R} (hstar : P_rel.BoxFeasR βstar)
    (hmin : ∀ z : Fin p → R, P_rel.BoxFeasR z → P_rel.objR βstar ≤ P_rel.objR z) :
    normSqR (fun i => P_rel.resR βstar i - ofRat (θ_rel i)) ≤ ofRat (2 * gap_rel) := by
  have hadj : finSumR (fun i : Fin m => P_rel.matVecR βstar i * ofRat (θ_rel i)) =
      finSumR (fun j : Fin p => βstar j * ofRat (P_rel.xtVec θ_rel j)) := by
    unfold BwenProblem.matVecR BwenProblem.xtVec BwenProblem.col dot
    have h1 : finSumR (fun i : Fin m =>
          finSumR (fun j : Fin p => ofRat (P_rel.X i j) * βstar j) * ofRat (θ_rel i)) =
        finSumR (fun i : Fin m =>
          finSumR (fun j : Fin p => ofRat (P_rel.X i j) * βstar j * ofRat (θ_rel i))) :=
      finSumR_congr fun i => by
        rw [mul_comm _ (ofRat (θ_rel i)), ← finSumR_mul_left]
        exact finSumR_congr fun j => by ac_rfl
    rw [h1, finSumR_swap]
    refine finSumR_congr fun j => ?_
    rw [ofRat_finSum, ← finSumR_mul_left]
    exact finSumR_congr fun i => by rw [ofRat_mul]; ac_rfl
  have hsq : ofRat (1 / 2) * normSqR (P_rel.resR βstar) -
      ofRat (dot P_rel.y θ_rel - (1 / 2) * normSq θ_rel) =
      ofRat (1 / 2) * normSqR (fun i => P_rel.resR βstar i - ofRat (θ_rel i)) -
      finSumR (fun j => βstar j * ofRat (P_rel.xtVec θ_rel j)) := by
    rw [ofRat_sub, ofRat_mul, ofRat_normSq]
    have hdot : ofRat (R := R) (dot P_rel.y θ_rel) =
        finSumR (fun i => P_rel.resR βstar i * ofRat (θ_rel i)) +
        finSumR (fun i => P_rel.matVecR βstar i * ofRat (θ_rel i)) := by
      unfold dot BwenProblem.resR; rw [ofRat_finSum, ← finSumR_add]
      exact finSumR_congr fun i => by rw [ofRat_mul, ar_sub_mul, ar_sub_add_cancel]
    have hns : normSqR (fun i => P_rel.resR βstar i - ofRat (θ_rel i)) =
        normSqR (P_rel.resR βstar) -
        ofRat 2 * finSumR (fun i => P_rel.resR βstar i * ofRat (θ_rel i)) +
        normSqR (fun i => ofRat (R := R) (θ_rel i)) := by
      unfold normSqR sqR
      rw [finSumR_congr (g := fun i => P_rel.resR βstar i * P_rel.resR βstar i +
          (-(ofRat 2) * (P_rel.resR βstar i * ofRat (θ_rel i)) +
            ofRat (θ_rel i) * ofRat (θ_rel i))) (fun i => by
          change sqR (P_rel.resR βstar i - ofRat (θ_rel i)) = _
          rw [ar_sq_sub]; unfold sqR; rw [sub_eq_add_neg, add_assoc, neg_mul, mul_assoc]),
        finSumR_add, finSumR_add, finSumR_mul_left, neg_mul, ← add_assoc, ← sub_eq_add_neg]
    have h2h : ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := ar_half_mul_two
    rw [hns, hdot, hadj]
    have hdist : ofRat (1 / 2) * (normSqR (P_rel.resR βstar) -
        ofRat 2 * finSumR (fun i => P_rel.resR βstar i * ofRat (θ_rel i)) +
        normSqR (fun i => ofRat (θ_rel i))) =
        ofRat (1 / 2) * normSqR (P_rel.resR βstar) -
        (ofRat (1 / 2) * ofRat 2) * finSumR (fun i => P_rel.resR βstar i * ofRat (θ_rel i)) +
        ofRat (1 / 2) * normSqR (fun i => ofRat (θ_rel i)) := by
      rw [left_distrib, ar_mul_sub, mul_assoc]
    rw [hdist, h2h, one_mul]
    simp only [sub_eq_add_neg, ar_neg_add, ar_neg_neg]; ac_rfl
  have hpen_nn : (0 : R) ≤ finSumR (fun j =>
      P_rel.penCoordR j (βstar j) + ofRat (P_rel.conjCoord j (P_rel.xtVec θ_rel j)) -
      βstar j * ofRat (P_rel.xtVec θ_rel j)) :=
    finSumR_nonneg fun j => by
      have hf := bwen_penCoordR_fenchel_ineq P_rel j (P_rel.xtVec θ_rel j) (hstar j)
      rw [mul_comm] at hf; exact ar_sub_nonneg hf
  rw [finSumR_sub, finSumR_add, ← ofRat_finSum] at hpen_nn
  have hlow : ofRat (R := R) (P_rel.dualObj θ_rel) ≤
      P_rel.objR βstar -
      ofRat (1 / 2) * normSqR (fun i => P_rel.resR βstar i - ofRat (θ_rel i)) := by
    unfold BwenProblem.dualObj BwenProblem.objR
    rw [ofRat_sub (dot P_rel.y θ_rel - 1 / 2 * normSq θ_rel)]
    exact ar_dual_low_alg hsq hpen_nn
  have hopt : P_rel.objR βstar ≤ ofRat (P_rel.obj β_rel) := by
    rw [← P_rel.objR_ofRat]
    exact hmin (fun j => ofRat (β_rel j)) ((P_rel.boxFeasR_ofRat_iff β_rel).mpr hβ)
  have hgapR := ofRat_le (R := R) hgap; rw [ofRat_sub] at hgapR
  have hhalf : ofRat (1 / 2) * normSqR (fun i => P_rel.resR βstar i - ofRat (θ_rel i)) ≤
      ofRat gap_rel :=
    le_trans (ar_le_sub_iff.mpr (by rw [add_comm]; exact ar_le_sub_iff.mp hlow))
      (le_trans (ar_sub_le_sub hopt (le_refl _)) hgapR)
  have hm := mul_le_mul_of_nonneg_left hhalf (le_of_lt (ofRat_two_pos (R := R)))
  have h2h : ofRat (R := R) 2 * ofRat (1 / 2) = ofRat 1 := by
    rw [mul_comm]; exact ar_half_mul_two
  rw [← mul_assoc, h2h, one_mul, ← ofRat_mul] at hm; exact hm

private theorem ar_step_down_obj_eq {R : Type u} [ArchimedeanField R] (C R2 c L r x ε : R) :
    C * sqR ε - c * (-ε) + (L * (-ε) + (-ε * (r * x) + R2 * sqR ε)) =
      ((C + R2) * ε - (L - c) - r * x) * ε := by
  unfold sqR
  rw [ar_sub_mul, ar_sub_mul, right_distrib, right_distrib, ar_sub_mul, mul_neg, mul_neg, neg_mul]
  simp only [sub_eq_add_neg, ar_neg_add, ar_neg_neg]
  have h1 : C * (ε * ε) = C * ε * ε := (mul_assoc _ _ _).symm
  have h2 : R2 * (ε * ε) = R2 * ε * ε := (mul_assoc _ _ _).symm
  have h3 : ε * (r * x) = r * x * ε := by ac_rfl
  rw [h1, h2, h3]; ac_rfl

private theorem ar_step_up_obj_eq {R : Type u} [ArchimedeanField R] (C R2 c L r x ε : R) :
    C * sqR ε - c * ε + (L * (-ε) + (ε * (r * x) + R2 * sqR ε)) =
      ((C + R2) * ε - (c + L) + r * x) * ε := by
  unfold sqR
  rw [right_distrib, ar_sub_mul, right_distrib, right_distrib, right_distrib, mul_neg]
  simp only [sub_eq_add_neg, ar_neg_add]
  have h1 : C * (ε * ε) = C * ε * ε := (mul_assoc _ _ _).symm
  have h2 : R2 * (ε * ε) = R2 * ε * ε := (mul_assoc _ _ _).symm
  have h3 : ε * (r * x) = r * x * ε := by ac_rfl
  rw [h1, h2, h3]; ac_rfl

public section

/-- **`EL0PS-3` Theorem 1a (`[ArchimedeanField R]`, Pure Squared-Margin Form):**
For any convex node relaxation `P_rel : BwenProblem m p`, feasible `(β_rel, θ_rel)` with
`P_rel.obj β_rel - P_rel.dualObj θ_rel ≤ gap_rel`, and free column `j` (`0 ∈ [lo j, hi j]`) whose
dual-sphere margin clears `2 * gap_rel * colSq j`, EVERY global minimizer `βstar` over `R` satisfies
`βstar j = 0`! -/
public theorem l0_el0ps_inner_sphere_screen_zero_sq_R {R : Type u} [ArchimedeanField R]
    {m p : Nat} (P_rel : BwenProblem m p) {β_rel : RVec p} {θ_rel : RVec m} {gap_rel : Rat}
    (hβ : P_rel.BoxFeas β_rel) (hgap : P_rel.obj β_rel - P_rel.dualObj θ_rel ≤ gap_rel)
    {βstar : Fin p → R} (hstar : P_rel.BoxFeasR βstar)
    (hmin : ∀ z : Fin p → R, P_rel.BoxFeasR z → P_rel.objR βstar ≤ P_rel.objR z)
    (j : Fin p) (h0in : P_rel.lo j ≤ 0 ∧ 0 ≤ P_rel.hi j)
    (hpos : P_rel.xtVec θ_rel j < P_rel.lamPos j)
    (hneg : -P_rel.lamNeg j < P_rel.xtVec θ_rel j)
    (hsqPos : 2 * gap_rel * P_rel.colSq j < ratSq (P_rel.lamPos j - P_rel.xtVec θ_rel j))
    (hsqNeg : 2 * gap_rel * P_rel.colSq j < ratSq (P_rel.xtVec θ_rel j + P_rel.lamNeg j)) :
    βstar j = 0 := by
  have hsph := bwen_dual_gap_sphere_R P_rel hβ hgap hstar hmin
  have hcs := cauchy_schwarz_sqR (R := R) (fun i => ofRat (P_rel.X i j))
    (fun i => P_rel.resR βstar i - ofRat (θ_rel i))
  have hdiff : dotR (fun i => ofRat (P_rel.X i j))
      (fun i => P_rel.resR βstar i - ofRat (θ_rel i)) =
      bwenCorrR P_rel βstar j - ofRat (P_rel.xtVec θ_rel j) := by
    unfold dotR bwenCorrR BwenProblem.xtVec BwenProblem.col dot
    rw [ofRat_finSum, ← finSumR_sub]
    exact finSumR_congr fun i => by rw [ofRat_mul, ar_mul_sub]
  rw [hdiff] at hcs
  have hcol : normSqR (fun i => ofRat (R := R) (P_rel.X i j)) = ofRat (P_rel.colSq j) := by
    unfold BwenProblem.colSq BwenProblem.col; rw [ofRat_normSq]
  rw [hcol] at hcs
  have hbd : sqR (bwenCorrR P_rel βstar j - ofRat (P_rel.xtVec θ_rel j)) ≤
      ofRat (2 * gap_rel * P_rel.colSq j) := by
    have hm := mul_le_mul_of_nonneg_left hsph (ofRat_nonneg (normSq_nonneg (P_rel.col j)))
    unfold BwenProblem.colSq at hcs ⊢
    rw [ofRat_mul, mul_comm (ofRat (2 * gap_rel))]
    exact le_trans hcs hm
  have hc_lt : bwenCorrR P_rel βstar j < ofRat (P_rel.lamPos j) := by
    by_cases h : bwenCorrR P_rel βstar j < ofRat (P_rel.lamPos j)
    · exact h
    · exfalso
      have hge : ofRat (P_rel.lamPos j) ≤ bwenCorrR P_rel βstar j := ar_le_of_not_lt h
      have habs : absR (ofRat (P_rel.lamPos j) - ofRat (P_rel.xtVec θ_rel j)) ≤
          absR (bwenCorrR P_rel βstar j - ofRat (P_rel.xtVec θ_rel j)) := by
        have hpR := le_of_lt (ofRat_lt (R := R) hpos)
        rw [absR_of_nonneg (ar_sub_nonneg hpR), absR_of_nonneg (ar_sub_nonneg (le_trans hpR hge))]
        exact ar_sub_le_sub hge (le_refl _)
      have hsq1 := sqR_le_sqR_of_absR_le habs
      rw [← ofRat_sub, ← ofRat_sq] at hsq1
      exact ar_not_le (ofRat_lt (R := R) hsqPos) (le_trans hsq1 hbd)
  have hc_gt : -ofRat (P_rel.lamNeg j) < bwenCorrR P_rel βstar j := by
    by_cases h : -ofRat (P_rel.lamNeg j) < bwenCorrR P_rel βstar j
    · exact h
    · exfalso
      have hle : bwenCorrR P_rel βstar j ≤ -ofRat (P_rel.lamNeg j) := ar_le_of_not_lt h
      have habs : absR (ofRat (P_rel.xtVec θ_rel j) + ofRat (P_rel.lamNeg j)) ≤
          absR (bwenCorrR P_rel βstar j - ofRat (P_rel.xtVec θ_rel j)) := by
        have hnR := le_of_lt (ofRat_lt (R := R) hneg); rw [ofRat_neg] at hnR
        have hsum_nn : 0 ≤ ofRat (R := R) (P_rel.xtVec θ_rel j) + ofRat (P_rel.lamNeg j) := by
          have h1 := add_le_add_right hnR (ofRat (P_rel.lamNeg j))
          rwa [neg_add_cancel] at h1
        rw [absR_of_nonneg hsum_nn, absR_of_nonpos (ar_sub_nonpos (le_trans hle hnR)), ar_neg_sub]
        have hneg_le : ofRat (R := R) (P_rel.lamNeg j) ≤ -bwenCorrR P_rel βstar j := by
          have h1 := ar_neg_le_neg hle; rwa [ar_neg_neg] at h1
        rw [sub_eq_add_neg]; exact add_le_add_left hneg_le _
      have hsq1 := sqR_le_sqR_of_absR_le habs
      rw [← ofRat_add, ← ofRat_sq] at hsq1
      exact ar_not_le (ofRat_lt (R := R) hsqNeg) (le_trans hsq1 hbd)
  have hset_sub : ∀ z : R,
      P_rel.objR (fun k => if k = j then z else βstar k) - P_rel.objR βstar =
      ofRat (P_rel.colSq j / 2) * sqR (z - βstar j) - bwenCorrR P_rel βstar j * (z - βstar j) +
        (P_rel.penCoordR j z - P_rel.penCoordR j (βstar j)) := by
    intro z; unfold BwenProblem.objR
    have hpen : finSumR (fun k => P_rel.penCoordR k (if k = j then z else βstar k)) -
        finSumR (fun k => P_rel.penCoordR k (βstar k)) =
        P_rel.penCoordR j z - P_rel.penCoordR j (βstar j) := by
      rw [← finSumR_sub]
      rw [finSumR_congr (g := fun k =>
          if k = j then P_rel.penCoordR j z - P_rel.penCoordR j (βstar j) else 0)
        (fun k => by
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj, ar_sub_self]), finSumR_ite_eq]
    have hres_i : ∀ i : Fin m, P_rel.resR (fun k => if k = j then z else βstar k) i =
        P_rel.resR βstar i - (z - βstar j) * ofRat (P_rel.X i j) := fun i => by
      unfold BwenProblem.resR BwenProblem.matVecR
      have hd : finSumR (fun k => ofRat (P_rel.X i k) * (if k = j then z else βstar k)) -
          finSumR (fun k => ofRat (P_rel.X i k) * βstar k) =
          ofRat (P_rel.X i j) * z - ofRat (P_rel.X i j) * βstar j := by
        rw [← finSumR_sub]
        rw [finSumR_congr (g := fun k =>
            if k = j then ofRat (P_rel.X i j) * z - ofRat (P_rel.X i j) * βstar j else 0)
          (fun k => by
            by_cases hkj : k = j
            · subst hkj; simp
            · simp [hkj, ar_sub_self]), finSumR_ite_eq]
      have h1 : finSumR (fun k => ofRat (P_rel.X i k) * (if k = j then z else βstar k)) =
          finSumR (fun k => ofRat (P_rel.X i k) * βstar k) +
            (z - βstar j) * ofRat (P_rel.X i j) := by
        rw [← ar_sub_add_cancel
            (finSumR fun k => ofRat (P_rel.X i k) * (if k = j then z else βstar k))
            (finSumR fun k => ofRat (P_rel.X i k) * βstar k),
          hd, ar_sub_mul, mul_comm z, mul_comm (βstar j), add_comm]
      rw [h1, sub_eq_add_neg, ar_neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
    have hns : normSqR (P_rel.resR (fun k => if k = j then z else βstar k)) -
        normSqR (P_rel.resR βstar) =
        ofRat (P_rel.colSq j) * sqR (z - βstar j) -
          ofRat 2 * bwenCorrR P_rel βstar j * (z - βstar j) := by
      unfold normSqR bwenCorrR BwenProblem.colSq BwenProblem.col normSq
      rw [ofRat_finSum, ← finSumR_sub, mul_comm _ (sqR (z - βstar j)), ← finSumR_mul_left,
        show ofRat 2 * finSumR (fun i => ofRat (P_rel.X i j) * P_rel.resR βstar i) *
            (z - βstar j) =
          finSumR (fun i => ofRat 2 * (z - βstar j) *
            (ofRat (P_rel.X i j) * P_rel.resR βstar i)) by
          rw [mul_assoc, mul_comm (finSumR _), ← mul_assoc, ← finSumR_mul_left],
        ← finSumR_sub]
      exact finSumR_congr fun i => by
        rw [hres_i i, ofRat_sq, ar_sq_sub]
        let d := z - βstar j
        change sqR (P_rel.resR βstar i) -
            ofRat 2 * P_rel.resR βstar i * (d * ofRat (P_rel.X i j)) +
            sqR (d * ofRat (P_rel.X i j)) - sqR (P_rel.resR βstar i) =
          sqR d * sqR (ofRat (R := R) (P_rel.X i j)) -
            ofRat 2 * d * (ofRat (P_rel.X i j) * P_rel.resR βstar i)
        unfold sqR
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          show P_rel.resR βstar i * P_rel.resR βstar i +
                -(ofRat 2 * P_rel.resR βstar i * (d * ofRat (P_rel.X i j))) +
                d * ofRat (P_rel.X i j) * (d * ofRat (P_rel.X i j)) +
                -(P_rel.resR βstar i * P_rel.resR βstar i) =
              (P_rel.resR βstar i * P_rel.resR βstar i +
                -(P_rel.resR βstar i * P_rel.resR βstar i)) +
              d * d * (ofRat (P_rel.X i j) * ofRat (P_rel.X i j)) +
              -(ofRat 2 * d * (ofRat (P_rel.X i j) * P_rel.resR βstar i)) by ac_rfl,
          add_neg_cancel, zero_add]
    have h12 : ofRat (R := R) (1 / 2) * ofRat (P_rel.colSq j) = ofRat (P_rel.colSq j / 2) := by
      rw [← ofRat_mul]
      exact congrArg ofRat (by rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm])
    have h2h : ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := ar_half_mul_two
    have hfit : ofRat (1 / 2) *
        (normSqR (P_rel.resR (fun k => if k = j then z else βstar k)) -
          normSqR (P_rel.resR βstar)) =
        ofRat (P_rel.colSq j / 2) * sqR (z - βstar j) -
          bwenCorrR P_rel βstar j * (z - βstar j) := by
      rw [hns]
      have hdist : ofRat (1 / 2) * (ofRat (P_rel.colSq j) * sqR (z - βstar j) -
          ofRat 2 * bwenCorrR P_rel βstar j * (z - βstar j)) =
          (ofRat (1 / 2) * ofRat (P_rel.colSq j)) * sqR (z - βstar j) -
          (ofRat (1 / 2) * ofRat 2) * (bwenCorrR P_rel βstar j * (z - βstar j)) := by
        rw [ar_mul_sub, ← mul_assoc]; congr 1; ac_rfl
      rw [hdist, h12, h2h, one_mul]
    rw [ar_add_sub_add, ← ar_mul_sub, hfit, hpen]
  have hcurv_pos : (0 : R) < ofRat (P_rel.curv j) := ofRat_pos (P_rel.curv_pos j)
  have hcurv_half : ofRat (R := R) (P_rel.colSq j / 2) + ofRat (P_rel.rho j / 2) =
      ofRat (P_rel.curv j) / ofRat 2 := by
    rw [← ofRat_add, ← ofRat_div _ 2 (by decide)]; unfold BwenProblem.curv
    exact congrArg ofRat (by rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul])
  by_cases hgt : 0 < βstar j
  · exfalso
    let Δ : R := ofRat (P_rel.lamPos j) - bwenCorrR P_rel βstar j
    have hΔ : 0 < Δ := ar_sub_pos hc_lt
    let ε : R := minR (βstar j) (Δ / ofRat (P_rel.curv j))
    have hε_pos : 0 < ε := lt_minR hgt (div_pos hΔ hcurv_pos)
    have hε_x : ε ≤ βstar j := minR_le_left _ _
    have hε_c : ε * ofRat (P_rel.curv j) ≤ Δ := (le_div_iff hcurv_pos).mp (minR_le_right _ _)
    let z : R := βstar j - ε
    have hz_feas : P_rel.BoxFeasR (fun k => if k = j then z else βstar k) := fun k => by
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]
        have hlo0 := ofRat_le (R := R) h0in.1; rw [ofRat_zero] at hlo0
        have hhiS := (hstar k).2
        exact ⟨le_trans hlo0 (ar_sub_nonneg hε_x),
          le_trans (ar_sub_le_iff.mpr (ar_le_add_r (le_of_lt hε_pos))) hhiS⟩
      · simp [hkj, hstar k]
    have hopt := hmin _ hz_feas
    have hsub := hset_sub z
    have hpen_z : P_rel.penCoordR j z - P_rel.penCoordR j (βstar j) =
        ofRat (P_rel.lamPos j) * (-ε) +
          (-ε * (ofRat (P_rel.rho j) * βstar j) + ofRat (P_rel.rho j / 2) * sqR ε) := by
      have hx0 : 0 ≤ βstar j := le_of_lt hgt
      have hz0 : 0 ≤ z := ar_sub_nonneg hε_x
      unfold BwenProblem.penCoordR
      rw [ar_posPart_nonneg hx0, ar_negPart_nonneg hx0, ar_posPart_nonneg hz0,
        ar_negPart_nonneg hz0, mul_zero, add_zero, add_zero, ar_add_sub_add, ← ar_mul_sub]
      dsimp only [z]
      rw [ar_sub_sub_self_left, ar_half_rho_sq_sub]
    have hdz : z - βstar j = -ε := ar_sub_sub_self_left _ _
    rw [hpen_z, hdz, ar_sq_neg, ar_step_down_obj_eq] at hsub
    have hrho_nn : 0 ≤ ofRat (P_rel.rho j) * βstar j :=
      mul_nonneg (ofRat_nonneg (P_rel.hrho j)) (le_of_lt hgt)
    have hhalf_Δ : (ofRat (P_rel.curv j) / ofRat 2) * ε ≤ Δ / ofRat 2 := by
      rw [le_div_iff ofRat_two_pos]
      have h1 : (ofRat (P_rel.curv j) / ofRat 2) * ε * ofRat 2 =
          ((ofRat (P_rel.curv j) / ofRat 2) * ofRat 2) * ε := by ac_rfl
      rw [h1, div_mul_cancel (ar_ne_of_gt ofRat_two_pos), mul_comm]; exact hε_c
    have hlt_Δ : Δ / ofRat 2 < Δ := by
      rw [div_lt_iff ofRat_two_pos, mul_comm, ar_ofRat_two_mul]; exact ar_lt_add_r hΔ
    have hneg_fac : (ofRat (P_rel.colSq j / 2) + ofRat (P_rel.rho j / 2)) * ε -
        Δ - ofRat (P_rel.rho j) * βstar j < 0 := by
      rw [hcurv_half]
      have h1 : (ofRat (P_rel.curv j) / ofRat 2) * ε - Δ < 0 :=
        ar_sub_lt_iff.mpr (by rw [zero_add]; exact ar_lt_of_le_of_lt hhalf_Δ hlt_Δ)
      exact ar_lt_of_le_of_lt (ar_sub_le_iff.mpr (ar_le_add_r hrho_nn)) h1
    have hprod := mul_lt_mul_of_pos_right hneg_fac hε_pos; rw [zero_mul] at hprod
    exact ar_not_le hprod (hsub ▸ ar_sub_nonneg hopt)
  · by_cases hlt : βstar j < 0
    · exfalso
      let Δ : R := bwenCorrR P_rel βstar j + ofRat (P_rel.lamNeg j)
      have hΔ : 0 < Δ := by
        have h1 := ar_add_lt_add_right hc_gt (ofRat (P_rel.lamNeg j))
        rwa [neg_add_cancel] at h1
      let ε : R := minR (-βstar j) (Δ / ofRat (P_rel.curv j))
      have hε_pos : 0 < ε := lt_minR (ar_neg_pos hlt) (div_pos hΔ hcurv_pos)
      have hε_x : ε ≤ -βstar j := minR_le_left _ _
      have hε_c : ε * ofRat (P_rel.curv j) ≤ Δ := (le_div_iff hcurv_pos).mp (minR_le_right _ _)
      let z : R := βstar j + ε
      have hz0 : z ≤ 0 := by
        have h1 := add_le_add_left hε_x (βstar j); rwa [add_neg_cancel] at h1
      have hz_feas : P_rel.BoxFeasR (fun k => if k = j then z else βstar k) := fun k => by
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte]
          have hhi0 := ofRat_le (R := R) h0in.2; rw [ofRat_zero] at hhi0
          have hloS := (hstar k).1
          exact ⟨le_trans hloS (ar_le_add_r (le_of_lt hε_pos)), le_trans hz0 hhi0⟩
        · simp [hkj, hstar k]
      have hopt := hmin _ hz_feas
      have hsub := hset_sub z
      have hpen_z : P_rel.penCoordR j z - P_rel.penCoordR j (βstar j) =
          ofRat (P_rel.lamNeg j) * (-ε) +
            (ε * (ofRat (P_rel.rho j) * βstar j) + ofRat (P_rel.rho j / 2) * sqR ε) := by
        have hx0 : βstar j ≤ 0 := le_of_lt hlt
        unfold BwenProblem.penCoordR
        rw [ar_posPart_nonpos hx0, ar_negPart_nonpos hx0, ar_posPart_nonpos hz0,
          ar_negPart_nonpos hz0, mul_zero, zero_add, zero_add, ar_add_sub_add, ← ar_mul_sub]
        dsimp only [z]
        rw [show -(βstar j + ε) - -βstar j = -ε by
            rw [ar_neg_add, sub_eq_add_neg, ar_neg_neg,
              show -βstar j + -ε + βstar j = (-βstar j + βstar j) + -ε by ac_rfl,
              neg_add_cancel, zero_add],
          ar_half_rho_sq_add]
      have hdz : z - βstar j = ε := ar_add_sub_self_left _ _
      rw [hpen_z, hdz, ar_step_up_obj_eq] at hsub
      have hrho_np : ofRat (P_rel.rho j) * βstar j ≤ 0 := by
        have h1 := ar_neg_le_neg (mul_nonneg (ofRat_nonneg (P_rel.hrho j))
          (le_of_lt (ar_neg_pos hlt)))
        rwa [mul_neg, ar_neg_neg, ar_neg_zero] at h1
      have hhalf_Δ : (ofRat (P_rel.curv j) / ofRat 2) * ε ≤ Δ / ofRat 2 := by
        rw [le_div_iff ofRat_two_pos]
        have h1 : (ofRat (P_rel.curv j) / ofRat 2) * ε * ofRat 2 =
            ((ofRat (P_rel.curv j) / ofRat 2) * ofRat 2) * ε := by ac_rfl
        rw [h1, div_mul_cancel (ar_ne_of_gt ofRat_two_pos), mul_comm]; exact hε_c
      have hlt_Δ : Δ / ofRat 2 < Δ := by
        rw [div_lt_iff ofRat_two_pos, mul_comm, ar_ofRat_two_mul]; exact ar_lt_add_r hΔ
      have hneg_fac : (ofRat (P_rel.colSq j / 2) + ofRat (P_rel.rho j / 2)) * ε -
          Δ + ofRat (P_rel.rho j) * βstar j < 0 := by
        rw [hcurv_half]
        have h1 : (ofRat (P_rel.curv j) / ofRat 2) * ε - Δ < 0 :=
          ar_sub_lt_iff.mpr (by rw [zero_add]; exact ar_lt_of_le_of_lt hhalf_Δ hlt_Δ)
        have h2 := add_le_add_left hrho_np ((ofRat (P_rel.curv j) / ofRat 2) * ε - Δ)
        rw [add_zero] at h2
        exact ar_lt_of_le_of_lt h2 h1
      have hprod := mul_lt_mul_of_pos_right hneg_fac hε_pos; rw [zero_mul] at hprod
      exact ar_not_le hprod (hsub ▸ ar_sub_nonneg hopt)
    · exact le_antisymm (ar_le_of_not_lt hgt) (ar_le_of_not_lt hlt)

/-- **`EL0PS-3` Theorem 1 (`[ArchimedeanField R]`, Rational Sphere-Radius Form):**
Given `0 ≤ r_sphere` with `2 * gap_rel ≤ ratSq r_sphere` and `0 ≤ cn` with `colSq j ≤ ratSq cn`
(pure rational square form — zero `sqrt`!), if `[⟨X_j, θ_rel⟩ - cn * r_sphere,
⟨X_j, θ_rel⟩ + cn * r_sphere] ⊂ (-lamNeg j, lamPos j)` (implied in particular by
`|⟨X_j, θ_rel⟩| + cn * r_sphere < min (lamPos j) (lamNeg j)`), then `βstar j = 0` at EVERY global
minimizer `βstar` of `P_rel` over `R`! -/
public theorem l0_el0ps_inner_sphere_screen_zero_R {R : Type u} [ArchimedeanField R]
    {m p : Nat} (P_rel : BwenProblem m p) {β_rel : RVec p} {θ_rel : RVec m}
    {gap_rel r_sphere cn : Rat} {j : Fin p}
    (hβ : P_rel.BoxFeas β_rel) (_hgap0 : 0 ≤ gap_rel)
    (hgap : P_rel.obj β_rel - P_rel.dualObj θ_rel ≤ gap_rel)
    (hr0 : 0 ≤ r_sphere) (hrSq : 2 * gap_rel ≤ ratSq r_sphere)
    (hcn0 : 0 ≤ cn) (hcnSq : P_rel.colSq j ≤ ratSq cn)
    {βstar : Fin p → R} (hstar : P_rel.BoxFeasR βstar)
    (hmin : ∀ z : Fin p → R, P_rel.BoxFeasR z → P_rel.objR βstar ≤ P_rel.objR z)
    (h0in : P_rel.lo j ≤ 0 ∧ 0 ≤ P_rel.hi j)
    (hhi : P_rel.xtVec θ_rel j + cn * r_sphere < P_rel.lamPos j)
    (hlo : -P_rel.lamNeg j < P_rel.xtVec θ_rel j - cn * r_sphere) :
    βstar j = 0 := by
  have hcr0 : 0 ≤ cn * r_sphere := Rat.mul_nonneg hcn0 hr0
  have hprod_le : 2 * gap_rel * P_rel.colSq j ≤ ratSq (cn * r_sphere) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hrSq (normSq_nonneg (P_rel.col j))
    have h2 := Rat.mul_le_mul_of_nonneg_left hcnSq (ratSq_nonneg r_sphere)
    have h3 : ratSq r_sphere * ratSq cn = ratSq (cn * r_sphere) := by unfold ratSq; ac_rfl
    unfold BwenProblem.colSq at *; exact r_tr h1 (h3 ▸ h2)
  have hsq_lt : ∀ a b : Rat, 0 ≤ a → a < b → ratSq a < ratSq b := fun a b ha hab => by
    have hpos : 0 < (b - a) * (b + a) :=
      rat_mul_pos (r_sub_pos hab) (r_lt_le (r_le_lt ha hab) (r_le_add_r ha))
    rw [← r_sq_sub_sq] at hpos; exact r_lt_of_sub_pos hpos
  have hp1 := hsq_lt _ _ hcr0 (r_lt_sub_iff.mpr (by rw [Rat.add_comm]; exact hhi))
  have hn1 := hsq_lt _ _ hcr0 (by
    have h1 := r_add_lt_r (c := P_rel.lamNeg j) (r_lt_sub_iff.mp hlo)
    rwa [Rat.add_comm (-P_rel.lamNeg j), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1)
  exact l0_el0ps_inner_sphere_screen_zero_sq_R P_rel hβ hgap hstar hmin j h0in
    (r_le_lt (r_le_add_r hcr0) hhi) (r_lt_le hlo (r_sub_le_self hcr0))
    (r_le_lt hprod_le hp1) (r_le_lt hprod_le hn1)

/-- **`EL0PS-3` Theorem 1 (`ℚ^p`) — Inner Gap-Safe Sphere Screening (`BwenProblem`):** -/
public theorem l0_el0ps_inner_sphere_screen_zero {m p : Nat} (P_rel : BwenProblem m p)
    {β_rel βstar : RVec p} {θ_rel : RVec m} {gap_rel r_sphere cn : Rat} {j : Fin p}
    (hβ : P_rel.BoxFeas β_rel) (hgap0 : 0 ≤ gap_rel)
    (hgap : P_rel.obj β_rel - P_rel.dualObj θ_rel ≤ gap_rel)
    (hr0 : 0 ≤ r_sphere) (hrSq : 2 * gap_rel ≤ ratSq r_sphere)
    (hcn0 : 0 ≤ cn) (hcnSq : P_rel.colSq j ≤ ratSq cn)
    (hstar : P_rel.BoxFeas βstar)
    (hmin : ∀ z : RVec p, P_rel.BoxFeas z → P_rel.obj βstar ≤ P_rel.obj z)
    (h0in : P_rel.lo j ≤ 0 ∧ 0 ≤ P_rel.hi j)
    (hhi : P_rel.xtVec θ_rel j + cn * r_sphere < P_rel.lamPos j)
    (hlo : -P_rel.lamNeg j < P_rel.xtVec θ_rel j - cn * r_sphere) :
    βstar j = 0 :=
  l0_el0ps_inner_sphere_screen_zero_R (R := Rat) (βstar := βstar) (j := j)
    P_rel hβ hgap0 hgap hr0 hrSq hcn0 hcnSq
    ((P_rel.boxFeasR_ofRat_iff (R := Rat) βstar).mpr hstar)
    (fun z hz => by
      have h1 : P_rel.objR (R := Rat) βstar = P_rel.obj βstar := P_rel.objR_ofRat (R := Rat) βstar
      have h2 : P_rel.objR (R := Rat) z = P_rel.obj z := P_rel.objR_ofRat (R := Rat) z
      rw [h1, h2]; exact hmin z ((P_rel.boxFeasR_ofRat_iff (R := Rat) z).mp hz))
    h0in hhi hlo

/-- **`EL0PS-3` Node-Relaxation Specialization (`[ArchimedeanField R]`):**
At any BnB node `ν`, for `P_rel := nodeRelaxBwenProb P ν lpRel lnRel rhoRel ...`, any free column
`j` (`ν j ≠ .fixed0`) satisfying `|⟨X_j, θ_rel⟩| + cn * r_sphere` strictly inside
`(-lnRel j, lpRel j)` vanishes at EVERY global minimizer `βstar` of `P_rel` over `R`! -/
public theorem l0_el0ps_node_relax_inner_sphere_screen_zero_R {R : Type u} [ArchimedeanField R]
    {m p : Nat} (P : L0BwenProb m p) (ν : Fin p → NodeState)
    (lpRel lnRel rhoRel : RVec p)
    (hlamRel : ∀ i : Fin p, 0 ≤ lpRel i + lnRel i)
    (hrhoRel : ∀ i : Fin p, 0 ≤ rhoRel i)
    (hcurvRel : ∀ i : Fin p, 0 < finSum (fun k => ratSq (P.X k i)) + rhoRel i)
    {β_rel : RVec p} {θ_rel : RVec m} {gap_rel r_sphere cn : Rat} {j : Fin p}
    (hβ : (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).BoxFeas β_rel)
    (hgap0 : 0 ≤ gap_rel)
    (hgap : (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).obj β_rel -
      (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).dualObj θ_rel ≤ gap_rel)
    (hr0 : 0 ≤ r_sphere) (hrSq : 2 * gap_rel ≤ ratSq r_sphere)
    (hcn0 : 0 ≤ cn) (hcnSq : P.colSq j ≤ ratSq cn)
    {βstar : Fin p → R}
    (hstar : (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).BoxFeasR βstar)
    (hmin : ∀ z : Fin p → R,
      (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).BoxFeasR z →
      (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).objR βstar ≤
        (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).objR z)
    (hhi : (P.xtVec θ_rel j).abs + cn * r_sphere < lpRel j)
    (hlo : (P.xtVec θ_rel j).abs + cn * r_sphere < lnRel j) :
    βstar j = 0 := by
  let Prel := nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel
  have h0in : Prel.lo j ≤ 0 ∧ 0 ≤ Prel.hi j := by
    dsimp only [Prel, nodeRelaxBwenProb]
    by_cases h : ν j = .fixed0 <;> simp [h, P.hzero j]
  have hcnSq' : Prel.colSq j ≤ ratSq cn := hcnSq
  have hv_le := rat_le_abs (P.xtVec θ_rel j)
  have hv_neg := rat_neg_le_abs (P.xtVec θ_rel j)
  exact l0_el0ps_inner_sphere_screen_zero_R (j := j) Prel hβ hgap0 hgap hr0 hrSq hcn0 hcnSq'
    hstar hmin h0in
    (by change P.xtVec θ_rel j + cn * r_sphere < lpRel j; exact r_le_lt (r_ar hv_le) hhi)
    (by
      change -lnRel j < P.xtVec θ_rel j - cn * r_sphere
      have h1 := r_neg_lt_neg (r_le_lt (r_ar hv_neg) hlo)
      rwa [Rat.neg_add, Rat.neg_neg, ← Rat.sub_eq_add_neg] at h1)

/-- **`EL0PS-3` Node-Relaxation Specialization (`ℚ^p`):** -/
public theorem l0_el0ps_node_relax_inner_sphere_screen_zero
    {m p : Nat} (P : L0BwenProb m p) (ν : Fin p → NodeState)
    (lpRel lnRel rhoRel : RVec p)
    (hlamRel : ∀ i : Fin p, 0 ≤ lpRel i + lnRel i)
    (hrhoRel : ∀ i : Fin p, 0 ≤ rhoRel i)
    (hcurvRel : ∀ i : Fin p, 0 < finSum (fun k => ratSq (P.X k i)) + rhoRel i)
    {β_rel βstar : RVec p} {θ_rel : RVec m} {gap_rel r_sphere cn : Rat} {j : Fin p}
    (hβ : (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).BoxFeas β_rel)
    (hgap0 : 0 ≤ gap_rel)
    (hgap : (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).obj β_rel -
      (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).dualObj θ_rel ≤ gap_rel)
    (hr0 : 0 ≤ r_sphere) (hrSq : 2 * gap_rel ≤ ratSq r_sphere)
    (hcn0 : 0 ≤ cn) (hcnSq : P.colSq j ≤ ratSq cn)
    (hstar : (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).BoxFeas βstar)
    (hmin : ∀ z : RVec p,
      (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).BoxFeas z →
      (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).obj βstar ≤
        (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).obj z)
    (hhi : (P.xtVec θ_rel j).abs + cn * r_sphere < lpRel j)
    (hlo : (P.xtVec θ_rel j).abs + cn * r_sphere < lnRel j) :
    βstar j = 0 := by
  let Prel := nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel
  exact l0_el0ps_node_relax_inner_sphere_screen_zero_R (R := Rat) (βstar := βstar) (j := j)
    P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel hβ hgap0 hgap hr0 hrSq hcn0 hcnSq
    ((Prel.boxFeasR_ofRat_iff (R := Rat) βstar).mpr hstar)
    (fun z hz => by
      have h1 : Prel.objR (R := Rat) βstar = Prel.obj βstar := Prel.objR_ofRat (R := Rat) βstar
      have h2 : Prel.objR (R := Rat) z = Prel.obj z := Prel.objR_ofRat (R := Rat) z
      rw [h1, h2]; exact hmin z ((Prel.boxFeasR_ofRat_iff (R := Rat) z).mp hz))
    hhi hlo

end

/-! ## 3. `<= std3` Compile-Time Axiom Guards (`EL0PS-1` & `EL0PS-3`) -/

#assert_std3 l0_el0ps_cluster_mu_weak_duality_R
#assert_std3 l0_el0ps_cluster_fix0_sound
#assert_std3 l0_el0ps_cluster_fix0_sound_R
#assert_std3 l0_el0ps_cluster_must_pick_sound
#assert_std3 l0_el0ps_cluster_must_pick_sound_R
#assert_std3 l0_el0ps_cluster_singleton_fix1_sound
#assert_std3 l0_el0ps_cluster_singleton_fix1_sound_R
#assert_std3 l0_el0ps_cluster_screen_refines
#assert_std3 l0_el0ps_cluster_screen_potential_le
#assert_std3 l0_el0ps_cluster_screen_simultaneous_sound
#assert_std3 l0_el0ps_cluster_topm_comp_screen
#assert_std3 l0_el0ps_cluster_topm_screen
#assert_std3 l0_el0ps_inner_sphere_screen_zero_sq_R
#assert_std3 l0_el0ps_inner_sphere_screen_zero_R
#assert_std3 l0_el0ps_inner_sphere_screen_zero
#assert_std3 l0_el0ps_node_relax_inner_sphere_screen_zero_R
#assert_std3 l0_el0ps_node_relax_inner_sphere_screen_zero

end LeanQbe.T.Examples.NumOpt.Spec
