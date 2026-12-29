/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0TopMPool
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0PwqDuality`: Generalized Piecewise-Quadratic Asymmetric & Rail-Clipped `ℓ₀` Duality

Pure Tier-0 (`Init`-only, `0` Mathlib, `0` `Init.Grind`, `<= std3`, over `ℚ^p` and EVERY
`[ArchimedeanField R]`) mathematical specification for generalized piecewise-quadratic
(asymmetric and rail-clipped) `ℓ₀`-cardinality optimization:

1. **Per-Channel Piecewise-Quadratic Primal Loss & Fenchel Conjugate**:
   - `PwqChannelValid`, `pwqPointLoss`/`R`, `pwqDualFeas`/`R`, `pwqPointConj`/`R` unifying
     symmetric `ℓ₂`, asymmetric Expectile, Tobit right-censored (`wn = 0`, `dLo = some 0 ⇒ 0 ≤ θ`),
     and one- or two-sided Huber losses.
   - Exact pointwise Fenchel–Young (`pwq_fenchel_young`, `pwq_fenchel_young_R`), nonnegativity,
     monotonicity/antitonicity, exact asymmetric interval enclosure `f(r) ≤ max (f rLo) (f rHi)`,
     and global local Lipschitz continuity.
2. **Full `PwqProb` Weak Duality & Verified Safe Screening (`FIX0`, `FIX1`, `MP_COMP`, `MP_DOM0`)**:
   - `PwqChannels`, `PwqProb`, `pwqL0Obj`/`R`, `PwqNodeState` (with optional `MUST_PICK` groups),
     standard & `COMP_DISTINCT` weak duality (`pwq_l0_weak_duality`/`_R`,
     `pwq_l0_comp_weak_duality`/`_R`), and all four verified screening rules.
3. **Top-`M` Rashomon Pool Soundness & Universal `ℚ^p → R^p` Lifts**:
   - Reuses `TopMPool` for `pwq_topm_rashomon_sound`/`_R` and
     `pwq_topm_min_effect_rashomon_sound`/`_R`.
4. **Nonnegative `PWQ` Primal-Sphere Bound Tightening (`OP_PWQ_OBBT`)**:
   - Zero-`sqrt` weighted Cauchy–Schwarz (`weighted_cauchy_schwarz_sqR`) and exact signed-`y`
     nonnegative primal-sphere OBBT (`pwq_primal_obbt_sound`/`_R`).
5. **Outward-Rounded `iv64` Bridge Lemmas**:
   - `iv64_pwq_point_f_hi_sound`, `iv64_pwq_point_conj_hi_sound`, and
     `iv64_pwq_primal_obbt_sound`/`_R`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open ArchimedeanField

/-! ## 0. Private Pure-Kernel `Rat` & `[ArchimedeanField R]` Micro-Kits -/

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

section RatKitPrivate
private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_not_le {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h
private theorem r_lt_of_not_le {a b : Rat} (h : ¬(b ≤ a)) : a < b := Rat.not_le.mp h
private theorem r_le_of_lt {a b : Rat} (h : a < b) : a ≤ b := Rat.le_of_lt h
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  r_lt_of_not_le fun h => r_not_le h2 (r_tr h h1)
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  r_lt_of_not_le fun h => r_not_le h1 (r_tr h2 h)
private theorem r_ne_of_gt {a b : Rat} (h : b < a) : a ≠ b :=
  fun heq => r_not_le h (heq ▸ Rat.le_refl)
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_sub_np {a b : Rat} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_sub_le_trans {a b c d t : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (h3 : b - c ≤ t) :
    a - d ≤ t := r_tr (r_sub_le h1 h2) h3
private theorem r_max0_ge_l (a : Rat) : 0 ≤ max (0 : Rat) a := L0BwenProb.rat_max_ge_left 0 a
private theorem r_max0_ge_r (a : Rat) : a ≤ max (0 : Rat) a := L0BwenProb.rat_max_ge_right 0 a
private theorem r_max0_eq_of_le {a : Rat} (h : 0 ≤ a) : max (0 : Rat) a = a := by
  change (if (0 : Rat) ≤ a then a else 0) = a; rw [ite_eq_left h]
private theorem r_max0_eq_zero {a : Rat} (h : a ≤ 0) : max (0 : Rat) a = 0 := by
  change (if (0 : Rat) ≤ a then a else 0) = 0
  by_cases h0 : (0 : Rat) ≤ a
  · rw [ite_eq_left h0, Rat.le_antisymm h h0]
  · rw [ite_eq_right h0]
private theorem r_max_sub_max (x μ : Rat) :
    max (0 : Rat) (x - μ) - max (0 : Rat) (μ - x) = x - μ := by
  by_cases h : μ ≤ x
  · rw [r_max0_eq_of_le (r_sub_nn h), r_max0_eq_zero (r_sub_np h), r_sub_zero]
  · have hlt := r_le_of_lt (r_lt_of_not_le h)
    rw [r_max0_eq_zero (r_sub_np hlt), r_max0_eq_of_le (r_sub_nn hlt), Rat.sub_eq_add_neg 0,
      Rat.zero_add, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm,
      ← Rat.sub_eq_add_neg]
private theorem r_two_mul_ne_zero {w : Rat} (hw : w ≠ 0) : (2 * w : Rat) ≠ 0 := fun h => hw (by
  have h1 := congrArg (· / 2) h
  rw [Rat.mul_comm, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide),
    Rat.mul_one, Rat.div_def, Rat.zero_mul] at h1; exact h1)
private theorem r_two_w_pos {w : Rat} (hw0 : 0 ≤ w) (hwne : w ≠ 0) : (0 : Rat) < 2 * w :=
  rat_mul_pos (by decide) (r_lt_of_not_le fun hle => hwne (Rat.le_antisymm hle hw0))
private theorem r_max_le {a b c : Rat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  change (if a ≤ b then b else a) ≤ c; split <;> assumption
private theorem r_sub_replace_diff (F A A' d : Rat) (h : A - A' = d) : F - A' = F - A + d := by
  rw [← h]; simp only [Rat.sub_eq_add_neg]
  rw [show F + -A + (A + -A') = F + -A' + (-A + A) by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_four_cancel (s c1 a1 b1 c2 a2 b2 : Rat) :
    (s + (c1 + a1) - b1) - (s + (c2 + a2) - b2) = (c1 - c2) + ((a1 - b1) - (a2 - b2)) := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show s + (c1 + a1) + -b1 + (-s + (-c2 + -a2) + b2) =
      (c1 + -c2) + (a1 + -b1 + (-a2 + b2)) + (s + -s) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero]
end RatKitPrivate

section ArchKitPrivate
variable {R : Type u} [ArchimedeanField R]
private theorem af_neg_zero : -(0 : R) = 0 :=
  add_left_cancel (c := 0) (by rw [add_neg_cancel, add_zero])
private theorem af_neg_neg (a : R) : -(-a) = a :=
  add_left_cancel (c := -a) (by rw [add_neg_cancel, neg_add_cancel])
private theorem af_neg_add (a b : R) : -(a + b) = -a + -b := add_left_cancel (c := a + b) (by
  rw [add_neg_cancel, show (a + b) + (-a + -b) = (a + -a) + (b + -b) by ac_rfl,
    add_neg_cancel, add_neg_cancel, add_zero])
private theorem af_sub_self (a : R) : a - a = 0 := by rw [sub_eq_add_neg, add_neg_cancel]
private theorem af_sub_zero (a : R) : a - 0 = a := by rw [sub_eq_add_neg, af_neg_zero, add_zero]
private theorem af_zero_sub (a : R) : 0 - a = -a := by rw [sub_eq_add_neg, zero_add]
private theorem af_neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, af_neg_add, af_neg_neg, add_comm, ← sub_eq_add_neg]
private theorem af_sub_add_cancel (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
private theorem af_add_sub_cancel (a b : R) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
private theorem af_mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]
private theorem af_sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]
private theorem af_sq_neg (a : R) : sqR (-a) = sqR a := by
  unfold sqR; rw [neg_mul, mul_neg, af_neg_neg]
private theorem af_not_le {a b : R} (h : a < b) : ¬(b ≤ a) := (lt_iff_le_not_le.mp h).2
private theorem af_lt_of_not_le {a b : R} (h : ¬(b ≤ a)) : a < b :=
  lt_iff_le_not_le.mpr ⟨(le_total a b).resolve_right h, h⟩
private theorem af_le_of_not_lt {a b : R} (h : ¬(b < a)) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exact False.elim (h (af_lt_of_not_le hab))
private theorem af_ne_of_gt {a b : R} (h : b < a) : a ≠ b :=
  fun heq => af_not_le h (heq ▸ le_refl b)
private theorem af_lt_of_le_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  af_lt_of_not_le fun h => af_not_le h2 (le_trans h h1)
private theorem af_lt_of_lt_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  af_lt_of_not_le fun h => af_not_le h1 (le_trans h2 h)
private theorem af_add_le {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)
private theorem af_an {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := af_add_le ha hb; rwa [add_zero] at h
private theorem af_le_add_r {a b : R} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := add_le_add_left hb a; rwa [add_zero] at h
private theorem af_add_lt_r {a b : R} (h : a < b) (c : R) : a + c < b + c :=
  af_lt_of_not_le fun hle => af_not_le h (le_of_add_le_add_right hle)
private theorem af_add_lt_l {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]; exact af_add_lt_r h c
private theorem af_add_pos_nn_pos {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b :=
  af_lt_of_le_lt ha (by have h := af_add_lt_l hb a; rwa [add_zero] at h)
private theorem af_neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right (add_le_add_left h (-a)) (-b)
  rwa [neg_add_cancel, zero_add, show -a + b + -b = -a + (b + -b) by ac_rfl,
    add_neg_cancel, add_zero] at h1
private theorem af_neg_nn {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := af_neg_le_neg h; rwa [af_neg_zero] at h1
private theorem af_sub_le {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact af_add_le h1 (af_neg_le_neg h2)
private theorem af_sub_nn {a b : R} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := af_sub_le h (le_refl b); rwa [af_sub_self] at h1
private theorem af_le_of_sub_nn {a b : R} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := add_le_add_right h b; rwa [zero_add, af_sub_add_cancel] at h1
private theorem af_sub_le_iff {a b c : R} : a - b ≤ c ↔ a ≤ c + b :=
  ⟨fun h => by have h1 := add_le_add_right h b; rwa [af_sub_add_cancel] at h1,
   fun h => by have h1 := add_le_add_right h (-b); rwa [← sub_eq_add_neg, ← sub_eq_add_neg,
     af_add_sub_cancel] at h1⟩
private theorem af_mul_nonpos_nn {a b : R} (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  have h := mul_nonneg (af_neg_nn ha) hb; rw [neg_mul] at h
  have h1 := af_neg_le_neg h; rwa [af_neg_neg, af_neg_zero] at h1
private theorem af_mul_nn_nonpos {a b : R} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  rw [mul_comm]; exact af_mul_nonpos_nn hb ha
private theorem af_two_mul (a : R) : ofRat 2 * a = a + a := by
  have h2q : (2 : Rat) = 1 + 1 := by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
  rw [h2q, ofRat_add, right_distrib, one_mul]
private theorem af_half_two : ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := by
  rw [← ofRat_mul]
  exact congrArg ofRat (by rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide)])
private theorem af_two_half : ofRat (R := R) 2 * ofRat (1 / 2) = ofRat 1 := by
  rw [mul_comm]; exact af_half_two
private theorem af_ofRat_max (a b : Rat) : ofRat (R := R) (max a b) = maxR (ofRat a) (ofRat b) := by
  classical
  change ofRat (if a ≤ b then b else a) = if ofRat a ≤ ofRat b then ofRat b else ofRat a
  by_cases h : a ≤ b
  · simp [h, ofRat_le (R := R) h]
  · have hR : ¬(ofRat (R := R) a ≤ ofRat b) := fun hr => h ((ofRat_le_iff (R := R)).mp hr)
    simp [h, hR]
private theorem af_sub_three (a1 a2 a3 b1 b2 b3 : R) :
    (a1 + a2 + a3) - (b1 + b2 + b3) = (a1 - b1) + (a2 - b2) + (a3 - b3) := by
  simp only [sub_eq_add_neg, af_neg_add]; ac_rfl
private theorem af_le_posPartR (x : R) : x ≤ posPartR x := by
  classical unfold posPartR; by_cases h : 0 ≤ x
  · simp [h, le_refl]
  · simp [h]; exact le_of_lt (af_lt_of_not_le h)
private theorem af_posPartR_nn (x : R) : 0 ≤ posPartR x := by
  classical unfold posPartR; split
  · assumption
  · exact le_refl 0
private theorem af_negPartR_eq_posPartR_neg (x : R) : negPartR x = posPartR (-x) := by
  classical unfold negPartR posPartR; by_cases h : x ≤ 0
  · simp [h, af_neg_nn h]
  · have hn : ¬(0 ≤ -x) := fun h0 => h (by
      have h1 := af_neg_le_neg h0; rwa [af_neg_neg, af_neg_zero] at h1)
    simp [h, hn]
end ArchKitPrivate

/-! ## 1. Per-Channel Piecewise-Quadratic Primal Loss & Fenchel Conjugate -/

/-- Valid per-channel generalized piecewise-quadratic parameters `(wp, wn, dLo, dHi)`. -/
@[expose] public def PwqChannelValid (wp wn : Rat) (dLo dHi : Option Rat) : Prop :=
  0 ≤ wp ∧ 0 ≤ wn ∧ (match dLo with | none => True | some dl => dl ≤ 0) ∧
  (match dHi with | none => True | some dh => 0 ≤ dh) ∧ (wp = 0 → dHi = some 0) ∧
  (wn = 0 → dLo = some 0)
/-- One-sided convex quadratic/Huber branch over `ℚ` (`u ≥ 0`, `w ≥ 0`, optional cap `cap`). -/
@[expose] public def pwqHalfLoss (w : Rat) (cap : Option Rat) (u : Rat) : Rat :=
  if w = 0 then 0 else match cap with
    | none => (1 / 2) * w * ratSq u
    | some d => if w * u ≤ d then (1 / 2) * w * ratSq u else d * u - ratSq d / (2 * w)
/-- One-sided convex quadratic/Huber branch over any `[ArchimedeanField R]`. -/
@[expose] public noncomputable def pwqHalfLossR {R : Type u} [ArchimedeanField R]
    (w : Rat) (cap : Option Rat) (u : R) : R :=
  open Classical in if w = 0 then 0 else match cap with
    | none => ofRat (1 / 2) * ofRat w * sqR u
    | some d => if ofRat w * u ≤ ofRat d then ofRat (1 / 2) * ofRat w * sqR u
      else ofRat d * u - ofRat (ratSq d / (2 * w))
/-- Exact per-channel generalized piecewise-quadratic primal loss `f_i(r)` over `ℚ`. -/
@[expose] public def pwqPointLoss (wp wn : Rat) (dLo dHi : Option Rat) (r : Rat) : Rat :=
  if 0 ≤ r then pwqHalfLoss wp dHi r else pwqHalfLoss wn (dLo.map (- ·)) (-r)
/-- Exact per-channel generalized piecewise-quadratic primal loss `f_i(r)` over `R`. -/
@[expose] public noncomputable def pwqPointLossR {R : Type u} [ArchimedeanField R]
    (wp wn : Rat) (dLo dHi : Option Rat) (r : R) : R :=
  open Classical in if 0 ≤ r then pwqHalfLossR wp dHi r else pwqHalfLossR wn (dLo.map (- ·)) (-r)
/-- Exact dual feasibility `loSat dLo θ ∧ hiSat dHi θ` over `ℚ` (`dLo = some 0 ⇒ 0 ≤ θ`). -/
@[expose] public def pwqDualFeas (dLo dHi : Option Rat) (θ : Rat) : Prop :=
  loSat dLo θ ∧ hiSat dHi θ
/-- Exact dual feasibility `loSatR dLo θ ∧ hiSatR dHi θ` over `[ArchimedeanField R]`. -/
@[expose] public def pwqDualFeasR {R : Type u} [ArchimedeanField R]
    (dLo dHi : Option Rat) (θ : R) : Prop :=
  loSatR dLo θ ∧ hiSatR dHi θ
/-- Exact convex Fenchel conjugate `f_i*(θ)` over `ℚ`. -/
@[expose] public def pwqPointConj (wp wn : Rat) (θ : Rat) : Rat :=
  if 0 < θ then (if wp = 0 then 0 else ratSq θ / (2 * wp))
  else if θ < 0 then (if wn = 0 then 0 else ratSq θ / (2 * wn)) else 0
/-- Exact convex Fenchel conjugate `f_i*(θ)` over `[ArchimedeanField R]`. -/
@[expose] public noncomputable def pwqPointConjR {R : Type u} [ArchimedeanField R]
    (wp wn : Rat) (θ : R) : R :=
  open Classical in
  if 0 < θ then (if wp = 0 then 0 else sqR θ / ofRat (2 * wp))
  else if θ < 0 then (if wn = 0 then 0 else sqR θ / ofRat (2 * wn)) else 0

section PointwiseTheory
variable {R : Type u} [ArchimedeanField R]
private theorem pwqHalfLossR_ofRat (w : Rat) (cap : Option Rat) (u : Rat) :
    pwqHalfLossR (R := R) w cap (ofRat u) = ofRat (pwqHalfLoss w cap u) := by
  classical unfold pwqHalfLossR pwqHalfLoss
  by_cases hw : w = 0
  · simp [hw, ofRat_zero]
  · simp only [hw, ↓reduceIte]
    cases cap with
    | none => rw [ofRat_mul, ofRat_mul, ofRat_sq]
    | some d =>
      by_cases hle : w * u ≤ d
      · have hleR : ofRat (R := R) w * ofRat u ≤ ofRat d := by rw [← ofRat_mul]; exact ofRat_le hle
        simp only [hle, hleR, ↓reduceIte, ofRat_mul, ofRat_sq]
      · have hleR : ¬(ofRat (R := R) w * ofRat u ≤ ofRat d) := fun hr =>
          hle ((ofRat_le_iff (R := R)).mp (by rwa [ofRat_mul]))
        simp only [hle, hleR, ↓reduceIte, ofRat_sub, ofRat_mul]
public theorem pwqPointLossR_ofRat (wp wn : Rat) (dLo dHi : Option Rat) (r : Rat) :
    pwqPointLossR (R := R) wp wn dLo dHi (ofRat r) = ofRat (pwqPointLoss wp wn dLo dHi r) := by
  classical unfold pwqPointLossR pwqPointLoss
  by_cases hr : 0 ≤ r
  · simp only [hr, ofRat_nonneg (R := R) hr, ↓reduceIte]; exact pwqHalfLossR_ofRat wp dHi r
  · have hrR : ¬((0 : R) ≤ ofRat r) := fun h =>
      hr ((ofRat_le_iff (R := R)).mp (by rwa [ofRat_zero]))
    simp only [hr, hrR, ↓reduceIte, ← ofRat_neg]; exact pwqHalfLossR_ofRat wn (dLo.map (- ·)) (-r)
private theorem pwqPointLossR_rat_eq (wp wn : Rat) (dLo dHi : Option Rat) (r : Rat) :
    pwqPointLossR (R := Rat) wp wn dLo dHi r = pwqPointLoss wp wn dLo dHi r :=
  pwqPointLossR_ofRat (R := Rat) wp wn dLo dHi r
public theorem pwqPointConjR_ofRat (wp wn : Rat) (θ : Rat) :
    pwqPointConjR (R := R) wp wn (ofRat θ) = ofRat (pwqPointConj wp wn θ) := by
  classical unfold pwqPointConjR pwqPointConj
  by_cases hpos : 0 < θ
  · simp only [hpos, ofRat_pos (R := R) hpos, ↓reduceIte]
    by_cases hw : wp = 0
    · simp [hw, ofRat_zero]
    · simp only [hw, ↓reduceIte, ofRat_div _ _ (r_two_mul_ne_zero hw), ofRat_sq]
  · have hposR : ¬((0 : R) < ofRat θ) := fun h =>
      hpos ((ofRat_lt_iff (R := R)).mp (by rwa [ofRat_zero]))
    simp only [hpos, hposR, ↓reduceIte]
    by_cases hneg : θ < 0
    · have hnegR : ofRat (R := R) θ < 0 := by rw [← ofRat_zero (R := R)]; exact ofRat_lt hneg
      simp only [hneg, hnegR, ↓reduceIte]
      by_cases hw : wn = 0
      · simp [hw, ofRat_zero]
      · simp only [hw, ↓reduceIte, ofRat_div _ _ (r_two_mul_ne_zero hw), ofRat_sq]
    · have hnegR : ¬(ofRat (R := R) θ < 0) := fun h =>
        hneg ((ofRat_lt_iff (R := R)).mp (by rwa [ofRat_zero]))
      simp only [hneg, hnegR, ↓reduceIte, ofRat_zero]
private theorem pwqPointConjR_rat_eq (wp wn : Rat) (θ : Rat) :
    pwqPointConjR (R := Rat) wp wn θ = pwqPointConj wp wn θ :=
  pwqPointConjR_ofRat (R := Rat) wp wn θ
public theorem pwqDualFeasR_ofRat_iff (dLo dHi : Option Rat) (θ : Rat) :
    pwqDualFeasR (R := R) dLo dHi (ofRat θ) ↔ pwqDualFeas dLo dHi θ := by
  unfold pwqDualFeasR pwqDualFeas loSatR hiSatR loSat hiSat
  cases dLo <;> cases dHi <;> simp only [ofRat_le_iff]
private theorem pwq_quad_sub_lin_eq {w : Rat} (hwne : w ≠ 0) (d : Rat) (u : R) :
    ofRat (1 / 2) * ofRat w * sqR u - (ofRat d * u - ofRat (ratSq d / (2 * w))) =
      sqR (ofRat w * u - ofRat d) / ofRat (2 * w) := by
  have h2w_ne := r_two_mul_ne_zero hwne
  have h2wR_ne : ofRat (R := R) (2 * w) ≠ 0 := fun h => h2w_ne (ofRat_eq_zero_iff.mp h)
  apply mul_right_cancel h2wR_ne
  rw [div_mul_cancel h2wR_ne, af_sub_mul, af_sub_mul, ofRat_div _ _ h2w_ne, div_mul_cancel h2wR_ne,
    ofRat_sq, ofRat_mul]
  have h1 : ofRat (R := R) (1 / 2) * ofRat w * sqR u * (ofRat 2 * ofRat w) =
      sqR (ofRat w * u) := by
    unfold sqR
    rw [show ofRat (R := R) (1 / 2) * ofRat w * (u * u) * (ofRat 2 * ofRat w) =
        (ofRat (1 / 2) * ofRat 2) * (ofRat w * u * (ofRat w * u)) by ac_rfl, af_half_two, one_mul]
  have h2 : sqR (ofRat (R := R) w * u - ofRat d) =
      sqR (ofRat w * u) - ofRat d * u * (ofRat 2 * ofRat w) + sqR (ofRat d) := by
    unfold sqR; rw [af_sub_mul, af_mul_sub, af_mul_sub,
      show ofRat (R := R) d * u * (ofRat 2 * ofRat w) =
        ofRat 2 * (ofRat w * u * ofRat d) by ac_rfl, af_two_mul]
    simp only [sub_eq_add_neg, af_neg_add, af_neg_neg]; ac_rfl
  rw [h1, h2]; simp only [sub_eq_add_neg, af_neg_add, af_neg_neg]; ac_rfl
private theorem pwqHalfLossR_zero (w : Rat) (cap : Option Rat)
    (hcap : match cap with | none => True | some d => 0 ≤ d) :
    pwqHalfLossR (R := R) w cap 0 = 0 := by
  classical unfold pwqHalfLossR
  by_cases hw : w = 0
  · simp [hw]
  · simp only [hw, ↓reduceIte]
    cases cap with
    | none => unfold sqR; simp [mul_zero]
    | some d =>
      have h0 : ofRat (R := R) w * 0 ≤ ofRat d := by rw [mul_zero]; exact ofRat_nonneg hcap
      simp only [h0, ↓reduceIte]; unfold sqR; simp [mul_zero]
public theorem pwqPointLossR_zero {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) :
    pwqPointLossR (R := R) wp wn dLo dHi 0 = 0 := by
  classical unfold pwqPointLossR; simp only [le_refl, ↓reduceIte]
  exact pwqHalfLossR_zero wp dHi hv.2.2.2.1
public theorem pwqPointLoss_zero {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) : pwqPointLoss wp wn dLo dHi 0 = 0 := by
  rw [← pwqPointLossR_rat_eq]; exact pwqPointLossR_zero (R := Rat) hv
public theorem pwqPointConjR_nonneg {wp wn : Rat} (hwp : 0 ≤ wp) (hwn : 0 ≤ wn) (θ : R) :
    0 ≤ pwqPointConjR wp wn θ := by
  classical unfold pwqPointConjR
  by_cases hp : 0 < θ
  · simp only [hp, ↓reduceIte]; by_cases hw : wp = 0
    · simp [hw, le_refl]
    · simp only [hw, ↓reduceIte]; exact div_nonneg (sq_nonneg θ) (ofRat_pos (r_two_w_pos hwp hw))
  · simp only [hp, ↓reduceIte]; by_cases hn : θ < 0
    · simp only [hn, ↓reduceIte]; by_cases hw : wn = 0
      · simp [hw, le_refl]
      · simp only [hw, ↓reduceIte]; exact div_nonneg (sq_nonneg θ) (ofRat_pos (r_two_w_pos hwn hw))
    · simp [hn, le_refl]
public theorem pwqPointConj_nonneg {wp wn : Rat} (hwp : 0 ≤ wp) (hwn : 0 ≤ wn) (θ : Rat) :
    0 ≤ pwqPointConj wp wn θ := by
  rw [← pwqPointConjR_rat_eq]; exact pwqPointConjR_nonneg (R := Rat) hwp hwn θ
private theorem pwqHalfLossR_nonneg {w : Rat} {cap : Option Rat} {u : R}
    (hw : 0 ≤ w) (hcap : match cap with | none => True | some d => 0 ≤ d) :
    0 ≤ pwqHalfLossR w cap u := by
  classical unfold pwqHalfLossR
  by_cases hw0 : w = 0
  · simp [hw0, le_refl]
  · simp only [hw0, ↓reduceIte]
    have hq : (0 : R) ≤ ofRat (1 / 2) * ofRat w * sqR u :=
      mul_nonneg (mul_nonneg (le_of_lt ofRat_half_pos) (ofRat_nonneg hw)) (sq_nonneg u)
    cases cap with
    | none => exact hq
    | some d =>
      by_cases hle : ofRat (R := R) w * u ≤ ofRat d
      · simp only [hle, ↓reduceIte]; exact hq
      · simp only [hle, ↓reduceIte]
        have hgt := af_lt_of_not_le hle
        have h2w : (0 : R) < ofRat (2 * w) := ofRat_pos (r_two_w_pos hw hw0)
        have h2w_ne := af_ne_of_gt h2w
        have hd : (0 : R) ≤ ofRat d := ofRat_nonneg hcap
        have heq : ofRat (R := R) d * u - ofRat (ratSq d / (2 * w)) =
            (ofRat d * (ofRat (2 * w) * u - ofRat d)) / ofRat (2 * w) := by
          apply mul_right_cancel h2w_ne
          rw [div_mul_cancel h2w_ne, af_sub_mul, ofRat_div _ _ (r_ne_of_gt (r_two_w_pos hw hw0)),
            div_mul_cancel h2w_ne, ofRat_sq, af_mul_sub]
          unfold sqR; congr 1; ac_rfl
        rw [heq]; refine div_nonneg (mul_nonneg hd (af_sub_nn ?_)) h2w
        rw [ofRat_mul, mul_assoc, af_two_mul]
        exact le_trans (le_of_lt hgt) (af_le_add_r (le_trans hd (le_of_lt hgt)))
private theorem pwqHalfLossR_le_quad {w : Rat} {cap : Option Rat} {u : R} (hw : 0 ≤ w) :
    pwqHalfLossR w cap u ≤ ofRat (1 / 2) * ofRat w * sqR u := by
  classical unfold pwqHalfLossR
  by_cases hw0 : w = 0
  · simp [hw0, ofRat_zero, mul_zero, zero_mul, le_refl]
  · simp only [hw0, ↓reduceIte]
    cases cap with
    | none => exact le_refl _
    | some d =>
      by_cases hle : ofRat (R := R) w * u ≤ ofRat d
      · simp only [hle, ↓reduceIte]; exact le_refl _
      · simp only [hle, ↓reduceIte]
        apply af_le_of_sub_nn; rw [pwq_quad_sub_lin_eq hw0 d u]
        exact div_nonneg (sq_nonneg _) (ofRat_pos (r_two_w_pos hw hw0))
public theorem pwqPointLossR_nonneg {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r : R) :
    0 ≤ pwqPointLossR wp wn dLo dHi r := by
  classical unfold pwqPointLossR; split
  · exact pwqHalfLossR_nonneg hv.1 hv.2.2.2.1
  · refine pwqHalfLossR_nonneg hv.2.1 ?_
    cases hd : dLo with
    | none => trivial
    | some dl => have hdl := hv.2.2.1; rw [hd] at hdl; exact r_neg_nn hdl
public theorem pwqPointLoss_nonneg {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r : Rat) :
    0 ≤ pwqPointLoss wp wn dLo dHi r := by
  rw [← pwqPointLossR_rat_eq]; exact pwqPointLossR_nonneg (R := Rat) hv r
public theorem pwqPointLossR_le_half_quad {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r : R) :
    pwqPointLossR wp wn dLo dHi r ≤
      open Classical in ofRat (1 / 2) * (if 0 ≤ r then ofRat wp else ofRat wn) * sqR r := by
  classical unfold pwqPointLossR
  by_cases hr : 0 ≤ r
  · simp only [hr, ↓reduceIte]; exact pwqHalfLossR_le_quad hv.1
  · simp only [hr, ↓reduceIte]
    have h := pwqHalfLossR_le_quad (R := R) (cap := dLo.map (- ·)) (u := -r) hv.2.1
    rwa [af_sq_neg] at h
public theorem pwqPointLoss_le_half_quad {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r : Rat) :
    pwqPointLoss wp wn dLo dHi r ≤ (1 / 2) * (if 0 ≤ r then wp else wn) * ratSq r := by
  have h0 := pwqPointLossR_le_half_quad (R := Rat) hv r
  rw [pwqPointLossR_rat_eq] at h0
  by_cases hr : 0 ≤ r <;> simp only [hr, ↓reduceIte] at h0 ⊢ <;> exact h0
private theorem pwqHalfLossR_fenchel_young {w : Rat} {cap : Option Rat} {u t : R}
    (hw : 0 ≤ w) (hz : w = 0 → cap = some 0) (ht : 0 ≤ t) (hhi : hiSatR cap t) :
    t * u ≤ pwqHalfLossR w cap u + (if w = 0 then 0 else sqR t / ofRat (2 * w)) := by
  classical
  by_cases hw0 : w = 0
  · rw [hz hw0] at hhi
    have ht0 : t = 0 := le_antisymm (by simpa [hiSatR, ofRat_zero] using hhi) ht
    subst ht0; unfold pwqHalfLossR; simp [hw0, zero_mul, add_zero, le_refl]
  · have h2wPos : (0 : R) < ofRat (2 * w) := ofRat_pos (r_two_w_pos hw hw0)
    have h2wNe := af_ne_of_gt h2wPos
    have hquad_case : t * u ≤ ofRat (1 / 2) * ofRat w * sqR u + sqR t / ofRat (2 * w) := by
      apply af_le_of_sub_nn
      have hid : ofRat (1 / 2) * ofRat w * sqR u + sqR t / ofRat (2 * w) - t * u =
          sqR (ofRat w * u - t) / ofRat (2 * w) := by
        apply mul_right_cancel h2wNe
        rw [div_mul_cancel h2wNe, af_sub_mul, right_distrib, div_mul_cancel h2wNe]
        have h1 : ofRat (R := R) (1 / 2) * ofRat w * sqR u * ofRat (2 * w) =
            sqR (ofRat w * u) := by
          rw [ofRat_mul]; unfold sqR
          rw [show ofRat (R := R) (1 / 2) * ofRat w * (u * u) * (ofRat 2 * ofRat w) =
              (ofRat (1 / 2) * ofRat 2) * (ofRat w * u * (ofRat w * u)) by ac_rfl,
            af_half_two, one_mul]
        have h2 : t * u * ofRat (2 * w) = ofRat 2 * (ofRat w * u * t) := by rw [ofRat_mul]; ac_rfl
        have h3 : sqR (ofRat (R := R) w * u - t) =
            sqR (ofRat w * u) + sqR t - ofRat 2 * (ofRat w * u * t) := by
          unfold sqR; rw [af_sub_mul, af_mul_sub, af_mul_sub, af_two_mul]
          simp only [sub_eq_add_neg, af_neg_add, af_neg_neg]; ac_rfl
        rw [h1, h2, h3]
      rw [hid]; exact div_nonneg (sq_nonneg _) h2wPos
    unfold pwqHalfLossR; simp only [hw0, ↓reduceIte]
    cases cap with
    | none => exact hquad_case
    | some d =>
      by_cases hle : ofRat (R := R) w * u ≤ ofRat d
      · simp only [hle, ↓reduceIte]; exact hquad_case
      · simp only [hle, ↓reduceIte]
        have htd : t ≤ ofRat d := hhi
        have hgt := af_lt_of_not_le hle
        apply af_le_of_sub_nn
        have hfac :
            ofRat (R := R) d * u - ofRat (ratSq d / (2 * w)) + sqR t / ofRat (2 * w) - t * u =
              ((ofRat d - t) * (ofRat (2 * w) * u - (ofRat d + t))) / ofRat (2 * w) := by
          apply mul_right_cancel h2wNe
          rw [div_mul_cancel h2wNe, af_sub_mul, right_distrib, af_sub_mul,
            ofRat_div _ _ (r_ne_of_gt (r_two_w_pos hw hw0)), div_mul_cancel h2wNe,
            div_mul_cancel h2wNe, ofRat_sq]
          have hL : (ofRat (R := R) d - t) * (ofRat (2 * w) * u - (ofRat d + t)) =
              ofRat d * u * ofRat (2 * w) - t * u * ofRat (2 * w) - sqR (ofRat d) + sqR t := by
            unfold sqR; rw [af_mul_sub, af_sub_mul, af_sub_mul, left_distrib, left_distrib]
            simp only [sub_eq_add_neg, af_neg_add, af_neg_neg]
            rw [show ofRat (R := R) d * (ofRat (2 * w) * u) + -(t * (ofRat (2 * w) * u)) +
                  (-(ofRat d * ofRat d) + -(ofRat d * t) + (t * ofRat d + t * t)) =
                ofRat d * u * ofRat (2 * w) + -(t * u * ofRat (2 * w)) + -(ofRat d * ofRat d) +
                  t * t + (-(ofRat d * t) + ofRat d * t) by ac_rfl,
              neg_add_cancel, add_zero]
          rw [hL]; simp only [sub_eq_add_neg]; ac_rfl
        rw [hfac]
        refine div_nonneg (mul_nonneg (af_sub_nn htd) (af_sub_nn ?_)) h2wPos
        rw [ofRat_mul, mul_assoc, af_two_mul]
        exact af_add_le (le_of_lt hgt) (le_trans htd (le_of_lt hgt))

/-- **Headline Theorem 1 (`[ArchimedeanField R]`) — Exact Pointwise Fenchel–Young Inequality:**
For ALL valid `(wp, wn, dLo, dHi)`, ALL `r : R`, and ALL `θ : R` with `pwqDualFeasR dLo dHi θ`:
`θ * r - pwqPointConjR wp wn θ ≤ pwqPointLossR wp wn dLo dHi r`. -/
public theorem pwq_fenchel_young_R {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r θ : R) (hfeas : pwqDualFeasR dLo dHi θ) :
    θ * r - pwqPointConjR wp wn θ ≤ pwqPointLossR wp wn dLo dHi r := by
  classical
  apply af_sub_le_iff.mpr
  have hf_nn := pwqPointLossR_nonneg hv r
  have hc_nn := pwqPointConjR_nonneg hv.1 hv.2.1 θ
  by_cases hr : 0 ≤ r
  · by_cases hθ : 0 < θ
    · have hconj : pwqPointConjR wp wn θ = if wp = 0 then 0 else sqR θ / ofRat (2 * wp) := by
        unfold pwqPointConjR; simp [hθ]
      have hloss : pwqPointLossR wp wn dLo dHi r = pwqHalfLossR wp dHi r := by
        unfold pwqPointLossR; simp [hr]
      rw [hconj, hloss]
      exact pwqHalfLossR_fenchel_young hv.1 hv.2.2.2.2.1 (le_of_lt hθ) hfeas.2
    · exact le_trans (af_mul_nonpos_nn (af_le_of_not_lt hθ) hr) (af_an hf_nn hc_nn)
  · have hrneg : r ≤ 0 := le_of_lt (af_lt_of_not_le hr)
    by_cases hθ : θ < 0
    · have hnotPos : ¬(0 < θ) := fun hp =>
        af_not_le (af_lt_of_lt_le hp (le_of_lt hθ)) (le_refl 0)
      have hconj : pwqPointConjR wp wn θ = if wn = 0 then 0 else sqR (-θ) / ofRat (2 * wn) := by
        unfold pwqPointConjR; simp only [hnotPos, hθ, ↓reduceIte, af_sq_neg]
      have hloss : pwqPointLossR wp wn dLo dHi r = pwqHalfLossR wn (dLo.map (- ·)) (-r) := by
        unfold pwqPointLossR; simp [hr]
      have hhi : hiSatR (dLo.map (- ·)) (-θ) := by
        have hlo := hfeas.1; cases hd : dLo with
        | none => trivial
        | some dl =>
          rw [hd] at hlo; change -θ ≤ ofRat (-dl); rw [ofRat_neg]; exact af_neg_le_neg hlo
      have hz : wn = 0 → dLo.map (- ·) = some 0 := fun h0 => by rw [hv.2.2.2.2.2 h0]; rfl
      have hprod : θ * r = (-θ) * (-r) := by rw [neg_mul, mul_neg, af_neg_neg]
      rw [hprod, hconj, hloss]
      exact pwqHalfLossR_fenchel_young hv.2.1 hz (af_neg_nn (le_of_lt hθ)) hhi
    · exact le_trans (af_mul_nn_nonpos (af_le_of_not_lt hθ) hrneg) (af_an hf_nn hc_nn)

/-- **Headline Theorem 1 (`ℚ`) — Exact Pointwise Fenchel–Young Inequality:** -/
public theorem pwq_fenchel_young {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r θ : Rat) (hfeas : pwqDualFeas dLo dHi θ) :
    θ * r - pwqPointConj wp wn θ ≤ pwqPointLoss wp wn dLo dHi r := by
  rw [← pwqPointConjR_rat_eq, ← pwqPointLossR_rat_eq]
  exact pwq_fenchel_young_R (R := Rat) hv r θ
    ((pwqDualFeasR_ofRat_iff (R := Rat) dLo dHi θ).mpr hfeas)
private theorem pwqHalfLossR_mono {w : Rat} {cap : Option Rat} {u₁ u₂ : R}
    (hw : 0 ≤ w) (hcap : match cap with | none => True | some d => 0 ≤ d)
    (hu₁ : 0 ≤ u₁) (hle : u₁ ≤ u₂) :
    pwqHalfLossR w cap u₁ ≤ pwqHalfLossR w cap u₂ := by
  classical unfold pwqHalfLossR
  by_cases hw0 : w = 0
  · simp [hw0, le_refl]
  · simp only [hw0, ↓reduceIte]
    have hq_le : ofRat (1 / 2) * ofRat w * sqR u₁ ≤ ofRat (1 / 2) * ofRat w * sqR u₂ :=
      mul_le_mul_of_nonneg_left
        (sqR_le_sqR_of_absR_le (by
          rw [absR_of_nonneg hu₁, absR_of_nonneg (le_trans hu₁ hle)]; exact hle))
        (mul_nonneg (le_of_lt ofRat_half_pos) (ofRat_nonneg hw))
    cases cap with
    | none => exact hq_le
    | some d =>
      have hd : (0 : R) ≤ ofRat d := ofRat_nonneg hcap
      have h2wPos : (0 : R) < ofRat (2 * w) := ofRat_pos (r_two_w_pos hw hw0)
      have h2wNe := af_ne_of_gt h2wPos
      by_cases h1 : ofRat (R := R) w * u₁ ≤ ofRat d
      · by_cases h2 : ofRat (R := R) w * u₂ ≤ ofRat d
        · simp only [h1, h2, ↓reduceIte]; exact hq_le
        · simp only [h1, h2, ↓reduceIte]
          have hgt := af_lt_of_not_le h2
          have hmid1 : ofRat (1 / 2) * ofRat w * sqR u₁ ≤ ofRat (ratSq d / (2 * w)) := by
            rw [ofRat_div _ _ (r_ne_of_gt (r_two_w_pos hw hw0)), le_div_iff h2wPos, ofRat_sq]
            have hlhs : ofRat (R := R) (1 / 2) * ofRat w * sqR u₁ * ofRat (2 * w) =
                sqR (ofRat w * u₁) := by
              rw [ofRat_mul]; unfold sqR
              rw [show ofRat (R := R) (1 / 2) * ofRat w * (u₁ * u₁) * (ofRat 2 * ofRat w) =
                  (ofRat (1 / 2) * ofRat 2) * (ofRat w * u₁ * (ofRat w * u₁)) by ac_rfl,
                af_half_two, one_mul]
            rw [hlhs]
            exact sqR_le_sqR_of_absR_le (by
              rw [absR_of_nonneg (mul_nonneg (ofRat_nonneg hw) hu₁), absR_of_nonneg hd]; exact h1)
          have hmid2 : ofRat (R := R) (ratSq d / (2 * w)) ≤
              ofRat d * u₂ - ofRat (ratSq d / (2 * w)) := by
            apply af_le_of_sub_nn
            have hwPos : (0 : R) < ofRat w :=
              ofRat_pos (r_lt_of_not_le fun h => hw0 (Rat.le_antisymm h hw))
            have hwNe := af_ne_of_gt hwPos
            have hid : ofRat (R := R) d * u₂ - ofRat (ratSq d / (2 * w)) -
                ofRat (ratSq d / (2 * w)) = (ofRat d * (ofRat w * u₂ - ofRat d)) / ofRat w := by
              apply mul_right_cancel hwNe
              rw [div_mul_cancel hwNe, af_sub_mul, af_sub_mul, af_mul_sub]
              have hdiv2 : ofRat (R := R) (ratSq d / (2 * w)) * ofRat w +
                  ofRat (ratSq d / (2 * w)) * ofRat w = sqR (ofRat d) := by
                rw [← af_two_mul, ofRat_div _ _ (r_ne_of_gt (r_two_w_pos hw hw0)), ofRat_sq,
                  show ofRat (R := R) 2 * (sqR (ofRat d) / ofRat (2 * w) * ofRat w) =
                    (sqR (ofRat d) / ofRat (2 * w)) * (ofRat 2 * ofRat w) by ac_rfl,
                  ← ofRat_mul, div_mul_cancel h2wNe]
              simp only [sub_eq_add_neg]
              rw [show ofRat (R := R) d * u₂ * ofRat w +
                    -(ofRat (ratSq d / (2 * w)) * ofRat w) +
                    -(ofRat (ratSq d / (2 * w)) * ofRat w) =
                  ofRat d * (ofRat w * u₂) +
                    -(ofRat (ratSq d / (2 * w)) * ofRat w +
                      ofRat (ratSq d / (2 * w)) * ofRat w) by rw [af_neg_add]; ac_rfl, hdiv2]
              unfold sqR; ac_rfl
            rw [hid]; exact div_nonneg (mul_nonneg hd (af_sub_nn (le_of_lt hgt))) hwPos
          exact le_trans hmid1 hmid2
      · have h2 : ¬(ofRat (R := R) w * u₂ ≤ ofRat d) := fun hle2 =>
          h1 (le_trans (mul_le_mul_of_nonneg_left hle (ofRat_nonneg hw)) hle2)
        simp only [h1, h2, ↓reduceIte]
        exact af_sub_le (mul_le_mul_of_nonneg_left hle hd) (le_refl _)

/-- **Headline Theorem 2a (`[ArchimedeanField R]`) — Monotonicity on `[0, +∞)`:** -/
public theorem pwqPointLossR_mono_nonneg {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {r₁ r₂ : R} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    pwqPointLossR wp wn dLo dHi r₁ ≤ pwqPointLossR wp wn dLo dHi r₂ := by
  classical unfold pwqPointLossR; simp only [hr₁, le_trans hr₁ hle, ↓reduceIte]
  exact pwqHalfLossR_mono hv.1 hv.2.2.2.1 hr₁ hle

/-- **Headline Theorem 2a (`ℚ`) — Monotonicity on `[0, +∞)`:** -/
public theorem pwqPointLoss_mono_nonneg {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {r₁ r₂ : Rat} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    pwqPointLoss wp wn dLo dHi r₁ ≤ pwqPointLoss wp wn dLo dHi r₂ := by
  rw [← pwqPointLossR_rat_eq, ← pwqPointLossR_rat_eq]
  exact pwqPointLossR_mono_nonneg (R := Rat) hv hr₁ hle

/-- **Headline Theorem 2b (`[ArchimedeanField R]`) — Antitonicity on `(-∞, 0]`:** -/
public theorem pwqPointLossR_anti_nonpos {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {r₁ r₂ : R} (hle : r₁ ≤ r₂) (hr₂ : r₂ ≤ 0) :
    pwqPointLossR wp wn dLo dHi r₂ ≤ pwqPointLossR wp wn dLo dHi r₁ := by
  classical
  by_cases hz : r₂ = 0
  · subst hz; rw [pwqPointLossR_zero hv]; exact pwqPointLossR_nonneg hv r₁
  · have hlt2 : r₂ < 0 := lt_iff_le_not_le.mpr ⟨hr₂, fun h0 => hz (le_antisymm hr₂ h0)⟩
    have hn1 : ¬(0 ≤ r₁) := af_not_le (af_lt_of_le_lt hle hlt2)
    have hn2 : ¬(0 ≤ r₂) := af_not_le hlt2
    unfold pwqPointLossR; simp only [hn1, hn2, ↓reduceIte]
    have hcap : match dLo.map (- ·) with | none => True | some d => 0 ≤ d := by
      cases hd : dLo with
      | none => trivial
      | some dl => have hdl := hv.2.2.1; rw [hd] at hdl; exact r_neg_nn hdl
    exact pwqHalfLossR_mono hv.2.1 hcap (af_neg_nn hr₂) (af_neg_le_neg hle)

/-- **Headline Theorem 2b (`ℚ`) — Antitonicity on `(-∞, 0]`:** -/
public theorem pwqPointLoss_anti_nonpos {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {r₁ r₂ : Rat} (hle : r₁ ≤ r₂) (hr₂ : r₂ ≤ 0) :
    pwqPointLoss wp wn dLo dHi r₂ ≤ pwqPointLoss wp wn dLo dHi r₁ := by
  rw [← pwqPointLossR_rat_eq, ← pwqPointLossR_rat_eq]
  exact pwqPointLossR_anti_nonpos (R := Rat) hv hle hr₂

/-- **Headline Theorem 2c (`[ArchimedeanField R]`) — Exact Asymmetric Interval Enclosure:** -/
public theorem pwqPointLossR_interval_le {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {rLo r rHi : R} (hlo : rLo ≤ r) (hhi : r ≤ rHi) :
    pwqPointLossR wp wn dLo dHi r ≤
      maxR (pwqPointLossR wp wn dLo dHi rLo) (pwqPointLossR wp wn dLo dHi rHi) := by
  classical by_cases hr : 0 ≤ r
  · exact le_trans (pwqPointLossR_mono_nonneg hv hr hhi) (le_maxR_right _ _)
  · exact le_trans (pwqPointLossR_anti_nonpos hv hlo (le_of_lt (af_lt_of_not_le hr)))
      (le_maxR_left _ _)

/-- **Headline Theorem 2c (`ℚ`) — Exact Asymmetric Interval Enclosure:** -/
public theorem pwqPointLoss_interval_le {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {rLo r rHi : Rat} (hlo : rLo ≤ r) (hhi : r ≤ rHi) :
    pwqPointLoss wp wn dLo dHi r ≤
      max (pwqPointLoss wp wn dLo dHi rLo) (pwqPointLoss wp wn dLo dHi rHi) := by
  have h := pwqPointLossR_interval_le (R := Rat) hv hlo hhi
  rw [pwqPointLossR_rat_eq, pwqPointLossR_rat_eq, pwqPointLossR_rat_eq] at h
  have hm : maxR (R := Rat) (pwqPointLoss wp wn dLo dHi rLo) (pwqPointLoss wp wn dLo dHi rHi) =
      max (pwqPointLoss wp wn dLo dHi rLo) (pwqPointLoss wp wn dLo dHi rHi) :=
    (af_ofRat_max (R := Rat) _ _).symm
  rwa [hm] at h

/-- Symmetric `ℓ₂` specialization (`wp = wn = 1`, `dLo = dHi = none`). -/
public theorem pwqPointLoss_eq_half_sq (r : Rat) :
    pwqPointLoss 1 1 none none r = (1 / 2) * ratSq r := by
  unfold pwqPointLoss pwqHalfLoss
  have h1 : (1 : Rat) ≠ 0 := by decide
  by_cases hr : 0 ≤ r
  · simp [hr, h1, Rat.mul_one]
  · simp only [hr, h1, Option.map_none, ↓reduceIte, Rat.mul_one]
    unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg r r, Rat.neg_neg]

/-- Tobit right-censoring (`wn = 0`): negative residuals `r < 0` incur zero penalty. -/
public theorem pwqPointLoss_tobit_neg_zero (wp : Rat) (dLo dHi : Option Rat) {r : Rat}
    (hr : r < 0) : pwqPointLoss wp 0 dLo dHi r = 0 := by
  unfold pwqPointLoss pwqHalfLoss; simp [r_not_le hr]

/-- Tobit dual nonnegativity (`dLo = some 0 ⇒ 0 ≤ θ`). -/
public theorem pwqDualFeas_tobit_nonneg (dHi : Option Rat) {θ : Rat}
    (hf : pwqDualFeas (some 0) dHi θ) : 0 ≤ θ := hf.1

end PointwiseTheory

/-! ## 2. `PwqProb`, Node/`MUST_PICK` States, Weak Duality, & Safe Screening -/

/-- Per-channel piecewise-quadratic loss parameters for an `n`-sample problem. -/
public structure PwqChannels (n : Nat) where
  wPos : RVec n
  wNeg : RVec n
  dLo : Fin n → Option Rat
  dHi : Fin n → Option Rat
/-- Validity across all `n` channels of a `PwqChannels`. -/
@[expose] public def PwqValidChannels {n : Nat} (ch : PwqChannels n) : Prop :=
  ∀ i : Fin n, PwqChannelValid (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i)
/-- Complete generalized piecewise-quadratic `ℓ₀` optimization problem record. -/
public structure PwqProb where
  prob : UnifiedProb
  ch : PwqChannels prob.n
  lam0 : RVec prob.p
  hValid : PwqValidChannels ch
  hlam0 : ∀ j : Fin prob.p, 0 ≤ lam0 j
/-- Data-fit loss `∑_i f_i(r_i)` over `ℚ`. -/
@[expose] public def pwqDataFit {n : Nat} (ch : PwqChannels n) (r : RVec n) : Rat :=
  finSum fun i : Fin n => pwqPointLoss (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i) (r i)
/-- Data-fit loss `∑_i f_i(r_i)` over `[ArchimedeanField R]`. -/
@[expose] public noncomputable def pwqDataFitR {R : Type u} [ArchimedeanField R] {n : Nat}
    (ch : PwqChannels n) (r : Fin n → R) : R :=
  finSumR fun i : Fin n => pwqPointLossR (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i) (r i)
/-- Data-fit dual value `⟨y, θ⟩ - ∑_i f_i*(θ_i)` over `ℚ`. -/
@[expose] public def pwqDataFitDual {n : Nat} (y : RVec n) (ch : PwqChannels n)
    (θ : RVec n) : Rat :=
  dot y θ - finSum (fun i : Fin n => pwqPointConj (ch.wPos i) (ch.wNeg i) (θ i))
/-- Data-fit dual value `⟨y, θ⟩ - ∑_i f_i*(θ_i)` over `[ArchimedeanField R]`. -/
@[expose] public noncomputable def pwqDataFitDualR {R : Type u} [ArchimedeanField R] {n : Nat}
    (y : RVec n) (ch : PwqChannels n) (θ : Fin n → R) : R :=
  dotR (fun i => ofRat (y i)) θ - finSumR (fun i => pwqPointConjR (ch.wPos i) (ch.wNeg i) (θ i))
/-- Full generalized piecewise-quadratic `ℓ₀` primal objective over `ℚ`. -/
@[expose] public def pwqL0Obj (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (β : RVec P.p) : Rat :=
  pwqDataFit ch (P.res β) +
    finSum (fun j : Fin P.p => P.penCoord j (β j) + if β j = 0 then 0 else lam0 j)
/-- Full generalized piecewise-quadratic `ℓ₀` primal objective over `[ArchimedeanField R]`. -/
@[expose] public noncomputable def pwqL0ObjR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p) (β : Fin P.p → R) : R :=
  pwqDataFitR ch (P.resR β) +
    finSumR (fun j : Fin P.p =>
      P.penCoordR j (β j) + open Classical in if β j = 0 then (0 : R) else ofRat (lam0 j))
/-- Generalized BnB coordinate state supporting `nMp` optional `MUST_PICK` groups. -/
public inductive PwqNodeState (nMp : Nat) where
  | undec | fixed0 | fixed1 | mustPick (g : Fin nMp)
  deriving DecidableEq, Repr
/-- Embed a standard 3-state `NodeState` into `PwqNodeState 0`. -/
@[expose] public def NodeState.toPwq : NodeState → PwqNodeState 0
  | .undec => .undec | .fixed0 => .fixed0 | .fixed1 => .fixed1
/-- Update a single coordinate in a `PwqNodeState` assignment. -/
@[expose] public def setPwqState {p nMp : Nat} (ν : Fin p → PwqNodeState nMp)
    (j : Fin p) (s : PwqNodeState nMp) : Fin p → PwqNodeState nMp :=
  fun i => if i = j then s else ν i
/-- Number of coordinates fixed to `fixed1`. -/
@[expose] public def pwqFixed1Count {p nMp : Nat} (ν : Fin p → PwqNodeState nMp) : Nat :=
  finCount (fun j => ν j == .fixed1)
/-- Node consistency over `ℚ` (with `MUST_PICK` groups). -/
@[expose] public def PwqNodeConsistent {p nMp : Nat} (ν : Fin p → PwqNodeState nMp)
    (mpActive : Fin nMp → Bool) (β : RVec p) : Prop :=
  (∀ j : Fin p, ν j = .fixed0 → β j = 0) ∧ (∀ j : Fin p, ν j = .fixed1 → β j ≠ 0) ∧
  (∀ g : Fin nMp, mpActive g = true → ∃ j : Fin p, ν j = .mustPick g ∧ β j ≠ 0)
/-- Node consistency over `[ArchimedeanField R]` (with `MUST_PICK` groups). -/
@[expose] public def PwqNodeConsistentR {R : Type u} [ArchimedeanField R] {p nMp : Nat}
    (ν : Fin p → PwqNodeState nMp) (mpActive : Fin nMp → Bool) (β : Fin p → R) : Prop :=
  (∀ j : Fin p, ν j = .fixed0 → β j = 0) ∧ (∀ j : Fin p, ν j = .fixed1 → β j ≠ 0) ∧
  (∀ g : Fin nMp, mpActive g = true → ∃ j : Fin p, ν j = .mustPick g ∧ β j ≠ 0)
/-- Every `mustPick g` tag references an active `MUST_PICK` group. -/
@[expose] public def PwqNodeWf {p nMp : Nat} (ν : Fin p → PwqNodeState nMp)
    (mpActive : Fin nMp → Bool) : Prop :=
  ∀ j : Fin p, ∀ g : Fin nMp, ν j = .mustPick g → mpActive g = true
/-- `COMP_DISTINCT` mutual exclusion over `[ArchimedeanField R]`. -/
@[expose] public def CompDisjointFeasR {R : Type u} [ArchimedeanField R] {p nComp : Nat}
    (compId : Fin p → Fin nComp) (β : Fin p → R) : Prop :=
  ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → compId j₁ = compId j₂ → β j₁ = 0 ∨ β j₂ = 0
/-- All members of each `mustPick g` group share the same compound cluster. -/
@[expose] public def PwqNodeCompWf {p nMp nComp : Nat} (compId : Fin p → Fin nComp)
    (ν : Fin p → PwqNodeState nMp) : Prop :=
  ∀ (g : Fin nMp) (j₁ j₂ : Fin p), ν j₁ = .mustPick g → ν j₂ = .mustPick g → compId j₁ = compId j₂
/-- Valid per-coordinate conjugate upper bounds `C` for dual `θ` on non-`fixed0` coordinates. -/
@[expose] public def PwqCoordConjBounds {nMp : Nat} (P : UnifiedProb) (θ : RVec P.n)
    (ν : Fin P.p → PwqNodeState nMp) (C : Fin P.p → Rat) : Prop :=
  ∀ j : Fin P.p, ν j ≠ .fixed0 → ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
    P.xtVec θ j * z ≤ P.penCoord j z + C j
/-- Valid per-`MUST_PICK`-group excess upper bounds `mpMax`. -/
@[expose] public def PwqMpBounds {p nMp : Nat} (lam0 C : Fin p → Rat)
    (ν : Fin p → PwqNodeState nMp) (mpActive : Fin nMp → Bool) (mpMax : Fin nMp → Rat) : Prop :=
  ∀ g : Fin nMp, mpActive g = true → ∀ j : Fin p, ν j = .mustPick g → C j - lam0 j ≤ mpMax g
/-- Valid `COMP_DISTINCT` per-cluster `UNDEC` excess upper bounds `clG`. -/
@[expose] public def PwqCompClusterBounds {p nMp nComp : Nat} (compId : Fin p → Fin nComp)
    (lam0 C : Fin p → Rat) (ν : Fin p → PwqNodeState nMp) (clG : Fin nComp → Rat)
    (μ : Rat) : Prop :=
  ∀ c : Fin nComp, 0 ≤ clG c ∧ ∀ j : Fin p, compId j = c → ν j = .undec → C j - lam0 j - μ ≤ clG c
/-- Sum of `C j - lam0 j` over `fixed1` coordinates (`fixed1_excess`). -/
@[expose] public def pwqFixed1Excess {p nMp : Nat} (ν : Fin p → PwqNodeState nMp)
    (lam0 C : Fin p → Rat) : Rat :=
  finSum fun j : Fin p => if ν j = .fixed1 then C j - lam0 j else 0
/-- Total `MUST_PICK` dual bonus `∑_{g active} max(0, μ - mpMax g)`. -/
@[expose] public def pwqMustPickBonus {nMp : Nat} (mpActive : Fin nMp → Bool)
    (mpMax : Fin nMp → Rat) (μ : Rat) : Rat :=
  finSum fun g : Fin nMp => if mpActive g then max 0 (μ - mpMax g) else 0
/-- Standard `μ`-shifted conjugate excess over `undec` and `mustPick` coordinates. -/
@[expose] public def pwqStdTopKExcess {p nMp : Nat} (ν : Fin p → PwqNodeState nMp)
    (mpActive : Fin nMp → Bool) (lam0 C : Fin p → Rat) (μ : Rat) : Rat :=
  finSum (fun j : Fin p => if ν j = .undec then max 0 (C j - lam0 j - μ) else 0) +
  finSum (fun g : Fin nMp => if mpActive g then
    finSum (fun j : Fin p => if ν j = .mustPick g then max 0 (C j - lam0 j - μ) else 0) else 0)
/-- `COMP_DISTINCT` `μ`-shifted conjugate excess over cluster caps `clG` and `MUST_PICK` groups. -/
@[expose] public def pwqCompTopKExcess {nMp nComp : Nat} (mpActive : Fin nMp → Bool)
    (clG : Fin nComp → Rat) (mpMax : Fin nMp → Rat) (μ : Rat) : Rat :=
  finSum clG + finSum (fun g : Fin nMp => if mpActive g then max 0 (mpMax g - μ) else 0)
/-- Bundled validity hypotheses for a standard PWQ cardinality + `MUST_PICK` dual certificate. -/
@[expose] public def PwqDualHyp {nMp : Nat} (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 C : Fin P.p → Rat) (ν : Fin P.p → PwqNodeState nMp) (mpActive : Fin nMp → Bool)
    (mpMax : Fin nMp → Rat) (θ : RVec P.n) (μ : Rat) : Prop :=
  PwqValidChannels ch ∧ (∀ i : Fin P.n, pwqDualFeas (ch.dLo i) (ch.dHi i) (θ i)) ∧
  PwqCoordConjBounds P θ ν C ∧ PwqNodeWf ν mpActive ∧ 0 ≤ μ ∧ PwqMpBounds lam0 C ν mpActive mpMax
/-- Bundled validity hypotheses for a `COMP_DISTINCT` PWQ cardinality + `MUST_PICK` dual cert. -/
@[expose] public def PwqCompDualHyp {nMp nComp : Nat} (P : UnifiedProb) (ch : PwqChannels P.n)
    (compId : Fin P.p → Fin nComp) (lam0 C : Fin P.p → Rat) (ν : Fin P.p → PwqNodeState nMp)
    (mpActive : Fin nMp → Bool) (clG : Fin nComp → Rat) (mpMax : Fin nMp → Rat)
    (θ : RVec P.n) (μ : Rat) : Prop :=
  PwqDualHyp P ch lam0 C ν mpActive mpMax θ μ ∧ PwqNodeCompWf compId ν ∧
  PwqCompClusterBounds compId lam0 C ν clG μ
/-- Full standard PWQ cardinality + `MUST_PICK` node dual lower bound. -/
@[expose] public def pwqNodeDualBound {nMp : Nat} (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 C : Fin P.p → Rat) (ν : Fin P.p → PwqNodeState nMp) (mpActive : Fin nMp → Bool)
    (mpMax : Fin nMp → Rat) (K : Nat) (θ : RVec P.n) (μ : Rat) : Rat :=
  pwqDataFitDual P.y ch θ -
    (pwqFixed1Excess ν lam0 C + ((K - pwqFixed1Count ν : Nat) : Rat) * μ +
      pwqStdTopKExcess ν mpActive lam0 C μ - pwqMustPickBonus mpActive mpMax μ)
/-- Full `COMP_DISTINCT` PWQ cardinality + `MUST_PICK` node dual lower bound. -/
@[expose] public def pwqCompNodeDualBound {nMp nComp : Nat} (P : UnifiedProb)
    (ch : PwqChannels P.n) (lam0 C : Fin P.p → Rat) (ν : Fin P.p → PwqNodeState nMp)
    (mpActive : Fin nMp → Bool) (clG : Fin nComp → Rat) (mpMax : Fin nMp → Rat)
    (K : Nat) (θ : RVec P.n) (μ : Rat) : Rat :=
  pwqDataFitDual P.y ch θ -
    (pwqFixed1Excess ν lam0 C + ((K - pwqFixed1Count ν : Nat) : Rat) * μ +
      pwqCompTopKExcess mpActive clG mpMax μ - pwqMustPickBonus mpActive mpMax μ)

section WeakDualityAndScreening

variable {R : Type u} [ArchimedeanField R]
public theorem pwqDataFitR_ofRat {n : Nat} (ch : PwqChannels n) (r : RVec n) :
    pwqDataFitR (R := R) ch (fun i => ofRat (r i)) = ofRat (pwqDataFit ch r) := by
  unfold pwqDataFitR pwqDataFit; rw [ofRat_finSum]
  exact finSumR_congr fun i => pwqPointLossR_ofRat _ _ _ _ (r i)
public theorem pwqDataFitDualR_ofRat {n : Nat} (y : RVec n) (ch : PwqChannels n) (θ : RVec n) :
    pwqDataFitDualR (R := R) y ch (fun i => ofRat (θ i)) = ofRat (pwqDataFitDual y ch θ) := by
  unfold pwqDataFitDualR pwqDataFitDual dotR dot
  rw [ofRat_sub, ofRat_finSum, ofRat_finSum]
  congr 1
  · exact finSumR_congr fun i => (ofRat_mul (y i) (θ i)).symm
  · exact finSumR_congr fun i => pwqPointConjR_ofRat _ _ (θ i)
public theorem pwqL0ObjR_ofRat (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (β : RVec P.p) :
    pwqL0ObjR (R := R) P ch lam0 (fun j => ofRat (β j)) = ofRat (pwqL0Obj P ch lam0 β) := by
  unfold pwqL0ObjR pwqL0Obj
  rw [ofRat_add, ← pwqDataFitR_ofRat (R := R) ch (P.res β), ofRat_finSum]
  congr 1
  · unfold pwqDataFitR; exact finSumR_congr fun i => by rw [P.resR_ofRat]
  · refine finSumR_congr fun j => ?_; rw [ofRat_add, P.penCoordR_ofRat]; congr 1
    by_cases h0 : β j = 0
    · simp [h0, ofRat_zero]
    · have h0R : ofRat (R := R) (β j) ≠ 0 := fun h => h0 (ofRat_eq_zero_iff.mp h)
      simp [h0, h0R]
private theorem pwqL0ObjR_rat_eq (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (β : RVec P.p) : pwqL0ObjR (R := Rat) P ch lam0 β = pwqL0Obj P ch lam0 β :=
  pwqL0ObjR_ofRat (R := Rat) P ch lam0 β
private theorem unified_dot_matVecR (P : UnifiedProb) (β : Fin P.p → R) (θ : RVec P.n) :
    dotR (P.matVecR β) (fun i => ofRat (θ i)) =
      finSumR (fun j : Fin P.p => β j * ofRat (P.xtVec θ j)) := by
  unfold dotR UnifiedProb.matVecR
  have h1 : finSumR (fun i => finSumR (fun j => ofRat (P.X i j) * β j) * ofRat (θ i)) =
      finSumR (fun i => finSumR (fun j => ofRat (P.X i j) * ofRat (θ i) * β j)) :=
    finSumR_congr fun i => by
      rw [mul_comm _ (ofRat (θ i)), ← finSumR_mul_left]
      exact finSumR_congr fun j => by ac_rfl
  rw [h1, finSumR_swap]; refine finSumR_congr fun j => ?_
  unfold UnifiedProb.xtVec UnifiedProb.col dot
  rw [ofRat_finSum, ← finSumR_mul_left]; exact finSumR_congr fun i => by rw [ofRat_mul]; ac_rfl

/-- **Data-Fit Fenchel Inequality (`[ArchimedeanField R]`):** -/
public theorem pwq_dataFit_fenchel_R (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (β : Fin P.p → R) (θ : Fin P.n → R)
    (hDual : ∀ i : Fin P.n, pwqDualFeasR (ch.dLo i) (ch.dHi i) (θ i)) :
    pwqDataFitDualR P.y ch θ ≤ pwqDataFitR ch (P.resR β) + dotR (P.matVecR β) θ := by
  have hsum : finSumR (fun i : Fin P.n =>
      θ i * P.resR β i - pwqPointConjR (ch.wPos i) (ch.wNeg i) (θ i)) ≤
      pwqDataFitR ch (P.resR β) :=
    finSumR_le fun i => pwq_fenchel_young_R (hValid i) (P.resR β i) (θ i) (hDual i)
  have hlin : finSumR (fun i : Fin P.n => θ i * P.resR β i) =
      dotR (fun i => ofRat (P.y i)) θ - dotR (P.matVecR β) θ := by
    unfold dotR UnifiedProb.resR; rw [← finSumR_sub]
    exact finSumR_congr fun i => by rw [af_mul_sub, mul_comm (θ i), mul_comm (θ i)]
  rw [finSumR_sub, hlin] at hsum; unfold pwqDataFitDualR
  have hrearr : dotR (fun i => ofRat (P.y i)) θ - dotR (P.matVecR β) θ -
        finSumR (fun i => pwqPointConjR (ch.wPos i) (ch.wNeg i) (θ i)) =
      (dotR (fun i => ofRat (P.y i)) θ -
        finSumR (fun i => pwqPointConjR (ch.wPos i) (ch.wNeg i) (θ i))) -
        dotR (P.matVecR β) θ := by simp only [sub_eq_add_neg]; ac_rfl
  rw [hrearr] at hsum; exact af_sub_le_iff.mp hsum

/-- **Data-Fit Fenchel Inequality (`ℚ`):** -/
public theorem pwq_dataFit_fenchel (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (β : RVec P.p) (θ : RVec P.n)
    (hDual : ∀ i : Fin P.n, pwqDualFeas (ch.dLo i) (ch.dHi i) (θ i)) :
    pwqDataFitDual P.y ch θ ≤ pwqDataFit ch (P.res β) + dot (P.matVec β) θ := by
  have h := pwq_dataFit_fenchel_R (R := Rat) P ch hValid β θ
    (fun i => (pwqDualFeasR_ofRat_iff (R := Rat) _ _ _).mpr (hDual i))
  have hD : pwqDataFitDualR (R := Rat) P.y ch θ = pwqDataFitDual P.y ch θ :=
    pwqDataFitDualR_ofRat (R := Rat) P.y ch θ
  have hF : pwqDataFitR (R := Rat) ch (P.resR β) = pwqDataFit ch (P.res β) := by
    have hres : P.resR (R := Rat) β = fun i => ofRat (R := Rat) (P.res β i) :=
      funext fun i => P.resR_ofRat (R := Rat) β i
    rw [hres]; exact pwqDataFitR_ofRat (R := Rat) ch (P.res β)
  rw [hD, hF] at h; exact h

/-- Lift any rational per-coordinate Fenchel bound on `UnifiedProb` to `[ArchimedeanField R]`. -/
public theorem unified_penCoordR_fenchel_of_rat (P : UnifiedProb) (j : Fin P.p) (v c : Rat)
    (hC : ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → v * z ≤ P.penCoord j z + c)
    {z : R} (hlo : loSatR (P.lo j) z) (hhi : hiSatR (P.hi j) z) :
    ofRat v * z ≤ P.penCoordR j z + ofRat c := by
  apply le_of_forall_pos_lt; intro ε hε
  let L0 : R := absR (ofRat v) + absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
    ofRat (P.rho j / 2) * (ofRat 2 * absR z + ofRat 1)
  have hρ2 : (0 : R) ≤ ofRat (P.rho j / 2) := ofRat_nonneg (rat_div_nonneg (P.hrho j) (by decide))
  have h2z : (0 : R) ≤ ofRat 2 * absR z + ofRat 1 :=
    af_an (mul_nonneg (le_of_lt ofRat_two_pos) (absR_nonneg z)) (le_of_lt zero_lt_one)
  have hL_pos : 0 < L0 + ofRat 1 :=
    af_add_pos_nn_pos (af_an (af_an (af_an (absR_nonneg _) (absR_nonneg _)) (absR_nonneg _))
      (mul_nonneg hρ2 h2z)) zero_lt_one
  let δ : R := minR (ofRat 1) (ε / (L0 + ofRat 1))
  have hδ_pos : 0 < δ := lt_minR zero_lt_one (div_pos hε hL_pos)
  rcases exists_rat_approx_in_box_opt (P.lo j) (P.hi j) z hlo hhi hδ_pos with ⟨q, hql, hqh, hqd⟩
  have hqd_le : absR (ofRat (R := R) q - z) ≤ δ := le_of_lt hqd
  have hfq := ofRat_le (R := R) (hC q hql hqh)
  rw [ofRat_mul, ofRat_add, ← P.penCoordR_ofRat] at hfq
  have hv_diff : ofRat v * z - ofRat v * ofRat q ≤ absR (ofRat v) * δ := by
    have h2 : absR (ofRat v * z - ofRat v * ofRat q) = absR (ofRat v) * absR (ofRat q - z) := by
      rw [show ofRat v * z - ofRat v * ofRat q = -(ofRat v * (ofRat q - z)) by
        rw [af_mul_sub, af_neg_sub], absR_neg, absR_mul]
    exact le_trans (h2 ▸ le_absR _) (mul_le_mul_of_nonneg_left hqd_le (absR_nonneg _))
  have hp_diff : P.penCoordR j (ofRat q) - P.penCoordR j z ≤
      (absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
        ofRat (P.rho j / 2) * (ofRat 2 * absR z + ofRat 1)) * δ := by
    unfold UnifiedProb.penCoordR; rw [af_sub_three, ← af_mul_sub, ← af_mul_sub, ← af_mul_sub,
      right_distrib, right_distrib, mul_assoc]
    have hsq_lip : absR (sqR (ofRat (R := R) q) - sqR z) ≤ (ofRat 2 * absR z + ofRat 1) * δ :=
      le_trans (sqR_sub_absR_le z (ofRat q))
        (le_trans (mul_le_mul_of_nonneg_right
            (add_le_add_left (le_trans hqd_le (minR_le_left _ _)) _) (absR_nonneg _))
          (mul_le_mul_of_nonneg_left hqd_le h2z))
    exact af_add_le
      (af_add_le
        (le_trans (by rw [← absR_mul]; exact le_absR _)
          (mul_le_mul_of_nonneg_left (le_trans (posPartR_sub_absR_le z (ofRat q)) hqd_le)
            (absR_nonneg _)))
        (le_trans (by rw [← absR_mul]; exact le_absR _)
          (mul_le_mul_of_nonneg_left (le_trans (negPartR_sub_absR_le z (ofRat q)) hqd_le)
            (absR_nonneg _))))
      (le_trans (mul_le_mul_of_nonneg_left (le_absR _) hρ2)
        (mul_le_mul_of_nonneg_left hsq_lip hρ2))
  have hLδ_lt : L0 * δ < ε := by
    have hLδ_le : (L0 + ofRat 1) * δ ≤ ε := by
      have h1 := mul_le_mul_of_nonneg_left (minR_le_right (ofRat 1) (ε / (L0 + ofRat 1)))
        (le_of_lt hL_pos)
      rwa [mul_comm (L0 + ofRat 1) (ε / (L0 + ofRat 1)), div_mul_cancel (af_ne_of_gt hL_pos)] at h1
    have hstep : L0 * δ + δ = (L0 + ofRat 1) * δ := by rw [right_distrib L0 (ofRat 1) δ, one_mul]
    have hlt := af_add_lt_l hδ_pos (L0 * δ); rw [add_zero, hstep] at hlt
    exact af_lt_of_lt_le hlt hLδ_le
  have htot : ofRat v * z ≤ P.penCoordR j z + ofRat c + L0 * δ := by
    have h2 := le_trans (af_sub_le_iff.mp hv_diff)
      (add_le_add_left (le_trans hfq (add_le_add_right (af_sub_le_iff.mp hp_diff) _)) _)
    have heq : absR (ofRat v) * δ +
        ((absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
          ofRat (P.rho j / 2) * (ofRat 2 * absR z + ofRat 1)) * δ +
          P.penCoordR j z + ofRat c) = P.penCoordR j z + ofRat c + L0 * δ := by
      dsimp only [L0]; simp only [right_distrib]; ac_rfl
    rwa [heq] at h2
  exact af_lt_of_le_lt htot (af_add_lt_l hLδ_lt _)
private theorem unified_penCoordR_zero (P : UnifiedProb) (j : Fin P.p) :
    P.penCoordR (R := R) j 0 = 0 := by
  have h := P.penCoordR_ofRat (R := R) j 0
  have hz : P.penCoord j 0 = 0 := by
    unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq
    simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]
  rwa [ofRat_zero, hz, ofRat_zero] at h
private theorem pwq_l0_cached_base_R {nMp : Nat} (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 C : Fin P.p → Rat) (ν : Fin P.p → PwqNodeState nMp) (mpActive : Fin nMp → Bool)
    (hValid : PwqValidChannels ch) (θ : RVec P.n)
    (hDual : ∀ i : Fin P.n, pwqDualFeas (ch.dLo i) (ch.dHi i) (θ i))
    (hC : PwqCoordConjBounds P θ ν C)
    {β : Fin P.p → R} (hβ : P.BoxFeasR β) (hcons : PwqNodeConsistentR ν mpActive β) :
    ofRat (R := R) (pwqDataFitDual P.y ch θ) -
      finSumR (fun j : Fin P.p => open Classical in if β j ≠ 0 then ofRat (C j - lam0 j) else 0) ≤
      pwqL0ObjR P ch lam0 β := by
  classical
  have hfit := pwq_dataFit_fenchel_R P ch hValid β (fun i => ofRat (θ i))
    (fun i => (pwqDualFeasR_ofRat_iff (R := R) _ _ _).mpr (hDual i))
  rw [pwqDataFitDualR_ofRat, unified_dot_matVecR] at hfit
  have hcoord : finSumR (fun j : Fin P.p => β j * ofRat (P.xtVec θ j)) -
      finSumR (fun j : Fin P.p =>
        P.penCoordR j (β j) + if β j = 0 then (0 : R) else ofRat (lam0 j)) ≤
      finSumR (fun j : Fin P.p => if β j ≠ 0 then ofRat (C j - lam0 j) else 0) := by
    rw [← finSumR_sub]; refine finSumR_le fun j => ?_
    by_cases hz : β j = 0
    · rw [hz, unified_penCoordR_zero P j]; simp [zero_mul, add_zero, af_sub_self, le_refl]
    · have hfc := unified_penCoordR_fenchel_of_rat P j (P.xtVec θ j) (C j)
        (hC j (fun h0 => hz (hcons.1 j h0))) (hβ j).1 (hβ j).2
      rw [mul_comm] at hfc
      simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte, ofRat_sub]
      apply af_sub_le_iff.mpr
      rwa [show ofRat (R := R) (C j) - ofRat (lam0 j) + (P.penCoordR j (β j) + ofRat (lam0 j)) =
          P.penCoordR j (β j) + ofRat (C j) by
        rw [sub_eq_add_neg,
          show ofRat (R := R) (C j) + -ofRat (lam0 j) + (P.penCoordR j (β j) + ofRat (lam0 j)) =
              P.penCoordR j (β j) + ofRat (C j) + (-ofRat (lam0 j) + ofRat (lam0 j)) by ac_rfl,
          neg_add_cancel, add_zero]]
  unfold pwqL0ObjR
  have h1 := af_sub_le hfit hcoord
  rwa [show pwqDataFitR ch (P.resR β) + finSumR (fun j => β j * ofRat (P.xtVec θ j)) -
      (finSumR (fun j => β j * ofRat (P.xtVec θ j)) -
        finSumR (fun j => P.penCoordR j (β j) + if β j = 0 then (0 : R) else ofRat (lam0 j))) =
      pwqDataFitR ch (P.resR β) +
        finSumR (fun j => P.penCoordR j (β j) + if β j = 0 then (0 : R) else ofRat (lam0 j)) by
    simp only [sub_eq_add_neg, af_neg_add, af_neg_neg]
    rw [show pwqDataFitR ch (P.resR β) + finSumR (fun j => β j * ofRat (P.xtVec θ j)) +
          (-finSumR (fun j => β j * ofRat (P.xtVec θ j)) +
            finSumR (fun j => P.penCoordR j (β j) + if β j = 0 then 0 else ofRat (lam0 j))) =
        pwqDataFitR ch (P.resR β) +
          finSumR (fun j => P.penCoordR j (β j) + if β j = 0 then 0 else ofRat (lam0 j)) +
          (finSumR (fun j => β j * ofRat (P.xtVec θ j)) +
            -finSumR (fun j => β j * ofRat (P.xtVec θ j))) by ac_rfl,
      add_neg_cancel, add_zero]] at h1
private theorem pwq_finSumR_partition {p nMp : Nat} (ν : Fin p → PwqNodeState nMp)
    (mpActive : Fin nMp → Bool) (hwf : PwqNodeWf ν mpActive) (f : Fin p → R)
    (hf0 : ∀ j, ν j = .fixed0 → f j = 0) (hf1 : ∀ j, ν j = .fixed1 → f j = 0) :
    finSumR f =
      finSumR (fun j : Fin p => if ν j = .undec then f j else 0) +
      finSumR (fun g : Fin nMp =>
        if mpActive g then finSumR (fun j : Fin p => if ν j = .mustPick g then f j else 0)
        else 0) := by
  have hmp : finSumR (fun g : Fin nMp =>
        if mpActive g then finSumR (fun j : Fin p => if ν j = .mustPick g then f j else 0) else 0) =
      finSumR (fun j : Fin p =>
        finSumR (fun g : Fin nMp => if mpActive g ∧ ν j = .mustPick g then f j else 0)) := by
    rw [finSumR_swap]; refine finSumR_congr fun g => ?_
    by_cases hg : mpActive g = true
    · simp only [hg, true_and, ↓reduceIte]
    · simp only [hg, Bool.false_eq_true, false_and, ↓reduceIte, finSumR_zero]
  rw [hmp, ← finSumR_add]; refine finSumR_congr fun j => ?_
  cases hs : ν j with
  | fixed0 =>
    rw [hf0 j hs, finSumR_congr (g := fun _ => (0 : R)) (fun _ => by simp), finSumR_zero]
    simp [add_zero]
  | fixed1 =>
    rw [hf1 j hs, finSumR_congr (g := fun _ => (0 : R)) (fun _ => by simp), finSumR_zero]
    simp [add_zero]
  | undec =>
    rw [finSumR_congr (g := fun _ => (0 : R)) (fun _ => by simp), finSumR_zero]; simp [add_zero]
  | mustPick g0 =>
    have hact := hwf j g0 hs
    rw [finSumR_congr (g := fun g => if g = g0 then f j else 0) (fun g => by
      by_cases hg : g = g0
      · subst hg; simp [hact]
      · have hne : g0 ≠ g := fun h => hg h.symm; simp [hg, hne]), finSumR_ite_eq]
    simp [zero_add]
private theorem pwq_mu_decomp_R {p nMp : Nat} (lam0 C : Fin p → Rat)
    (ν : Fin p → PwqNodeState nMp) (mpActive : Fin nMp → Bool)
    (hwf : PwqNodeWf ν mpActive) (K : Nat) {μ : Rat} (hμ : 0 ≤ μ)
    {β : Fin p → R} (hcons : PwqNodeConsistentR ν mpActive β) (hcard : supportSizeR β ≤ K) :
    let f : Fin p → R := open Classical in fun j =>
      if ν j = .fixed0 ∨ ν j = .fixed1 then 0
      else if β j ≠ 0 then ofRat (C j - lam0 j - μ) else 0
    finSumR (fun j : Fin p => open Classical in if β j ≠ 0 then ofRat (C j - lam0 j) else 0) ≤
      ofRat (pwqFixed1Excess ν lam0 C) + ofRat (((K - pwqFixed1Count ν : Nat) : Rat) * μ) +
      (finSumR (fun j : Fin p => if ν j = .undec then f j else 0) +
       finSumR (fun g : Fin nMp =>
         if mpActive g then finSumR (fun j : Fin p => if ν j = .mustPick g then f j else 0)
         else 0)) := by
  classical
  intro f
  let remPred : Fin p → Bool := fun j =>
    !(ν j == .fixed0) && !(ν j == .fixed1) && (if β j = 0 then false else true)
  have hrem_cnt : finCount remPred = supportSizeR β - pwqFixed1Count ν := by
    have hadd := finCount_add_disjoint (fun j : Fin p => ν j == .fixed1) remPred
      (fun j h1 => by dsimp only [remPred]; simp [h1])
    have hsupp : supportSizeR β = finCount (fun j : Fin p => (ν j == .fixed1) || remPred j) := by
      unfold supportSizeR; refine finCount_congr fun j => ?_; dsimp only [remPred]
      cases hs : ν j with
      | fixed0 => simp [hcons.1 j hs]
      | fixed1 => simp [hcons.2.1 j hs]
      | undec => by_cases hz : β j = 0 <;> simp [hz]
      | mustPick g => by_cases hz : β j = 0 <;> simp [hz]
    unfold pwqFixed1Count; rw [hsupp, hadd, Nat.add_sub_cancel_left]
  have hmu_le : ofRat (R := R) ((finCount remPred : Rat) * μ) ≤
      ofRat (((K - pwqFixed1Count ν : Nat) : Rat) * μ) :=
    ofRat_le (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (hrem_cnt ▸ Nat.sub_le_sub_right hcard _)) hμ)
  have hmu_sum : ofRat (R := R) ((finCount remPred : Rat) * μ) =
      finSumR (fun j : Fin p => if remPred j then ofRat μ else 0) := by
    rw [← finSum_ite_bool_const remPred μ, ofRat_finSum]
    exact finSumR_congr fun j => by cases remPred j <;> simp [ofRat_zero]
  have hsum_eq :
      finSumR (fun j : Fin p => open Classical in if β j ≠ 0 then ofRat (C j - lam0 j) else 0) =
      ofRat (pwqFixed1Excess ν lam0 C) + ofRat ((finCount remPred : Rat) * μ) + finSumR f := by
    unfold pwqFixed1Excess; rw [ofRat_finSum, hmu_sum, ← finSumR_add, ← finSumR_add]
    refine finSumR_congr fun j => ?_; dsimp only [f, remPred]
    by_cases h0 : ν j = .fixed0
    · simp [h0, hcons.1 j h0, ofRat_zero, add_zero]
    · by_cases h1 : ν j = .fixed1
      · simp [h1, hcons.2.1 j h1, add_zero]
      · by_cases hz : β j = 0
        · simp [h0, h1, hz, ofRat_zero, add_zero]
        · have hb0 : (ν j == .fixed0) = false := beq_false_of_ne h0
          have hb1 : (ν j == .fixed1) = false := beq_false_of_ne h1
          simp only [h0, h1, hb0, hb1, hz, ne_eq, not_false_eq_true, ↓reduceIte, or_self,
            Bool.not_false, Bool.and_self, ofRat_zero, zero_add, ofRat_sub]
          rw [add_comm (ofRat (R := R) μ), af_sub_add_cancel]
  rw [hsum_eq, pwq_finSumR_partition ν mpActive hwf f (fun j h0 => by dsimp only [f]; simp [h0])
    (fun j h1 => by dsimp only [f]; simp [h1])]
  exact add_le_add_right (add_le_add_left hmu_le _) _
private theorem pwq_std_mp_bound_R {p nMp : Nat} (lam0 C : Fin p → Rat)
    (ν : Fin p → PwqNodeState nMp) (mpActive : Fin nMp → Bool) (mpMax : Fin nMp → Rat)
    (μ : Rat) {β : Fin p → R} (hcons : PwqNodeConsistentR ν mpActive β)
    (hmp : PwqMpBounds lam0 C ν mpActive mpMax) :
    let f : Fin p → R := open Classical in fun j =>
      if ν j = .fixed0 ∨ ν j = .fixed1 then 0
      else if β j ≠ 0 then ofRat (C j - lam0 j - μ) else 0
    finSumR (fun g : Fin nMp =>
      if mpActive g then finSumR (fun j : Fin p => if ν j = .mustPick g then f j else 0) else 0) ≤
    ofRat (finSum (fun g : Fin nMp => if mpActive g then
      finSum (fun j : Fin p => if ν j = .mustPick g then max 0 (C j - lam0 j - μ) else 0) else 0)) -
    ofRat (pwqMustPickBonus mpActive mpMax μ) := by
  classical
  intro f; unfold pwqMustPickBonus
  rw [ofRat_finSum, ofRat_finSum, ← finSumR_sub]; refine finSumR_le fun g => ?_
  by_cases hg : mpActive g = true
  · simp only [hg, ↓reduceIte, ofRat_finSum]
    by_cases hlt : mpMax g < μ
    · obtain ⟨j0, hmp0, hnz0⟩ := hcons.2.2 g hg
      have hsum_le : finSumR (fun j : Fin p => if ν j = .mustPick g then f j else 0) ≤
          ofRat (mpMax g - μ) := by
        have h1 := finSumR_le (f := fun j => if ν j = .mustPick g then f j else 0)
          (g := fun j => if j = j0 then ofRat (mpMax g - μ) else 0) fun j => by
          by_cases hj : j = j0
          · subst hj; dsimp only [f]; simp only [hmp0, reduceCtorEq, or_self, hnz0, ne_eq,
              not_false_eq_true, ↓reduceIte]
            exact ofRat_le (r_sub_le (hmp g hg j hmp0) Rat.le_refl)
          · simp only [hj, ↓reduceIte]; by_cases hrj : ν j = .mustPick g
            · simp only [hrj, ↓reduceIte]; by_cases hz : β j = 0
              · dsimp only [f]; simp [hrj, hz, le_refl]
              · dsimp only [f]; simp only [hrj, reduceCtorEq, or_self, hz, ne_eq,
                  not_false_eq_true, ↓reduceIte]
                rw [← ofRat_zero (R := R)]
                exact ofRat_le (r_tr (r_sub_le (hmp g hg j hrj) Rat.le_refl)
                  (r_sub_np (r_le_of_lt hlt)))
            · simp [hrj, le_refl]
        rwa [finSumR_ite_eq] at h1
      have hnn : (0 : R) ≤ finSumR (fun j : Fin p =>
          ofRat (if ν j = .mustPick g then max 0 (C j - lam0 j - μ) else 0)) :=
        finSumR_nonneg fun j => by
          by_cases hrj : ν j = .mustPick g
          · simp only [hrj, ↓reduceIte]; exact ofRat_nonneg (r_max0_ge_l _)
          · simp [hrj, ofRat_zero, le_refl]
      rw [r_max0_eq_of_le (r_sub_nn (r_le_of_lt hlt))]
      have h1 := af_sub_le hnn (le_refl (ofRat (R := R) (μ - mpMax g)))
      rw [af_zero_sub, ← ofRat_neg, show -(μ - mpMax g) = mpMax g - μ by
        rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]] at h1
      exact le_trans hsum_le h1
    · rw [r_max0_eq_zero (r_sub_np (Rat.not_lt.mp hlt)), ofRat_zero, af_sub_zero]
      refine finSumR_le fun j => ?_; by_cases hrj : ν j = .mustPick g
      · simp only [hrj, ↓reduceIte]; by_cases hz : β j = 0
        · dsimp only [f]; simp [hrj, hz]; exact ofRat_nonneg (r_max0_ge_l _)
        · dsimp only [f]; simp only [hrj, reduceCtorEq, or_self, hz, ne_eq,
            not_false_eq_true, ↓reduceIte]; exact ofRat_le (r_max0_ge_r _)
      · simp [hrj, ofRat_zero, le_refl]
  · simp [hg, ofRat_zero, af_sub_self, le_refl]
private theorem pwq_comp_mp_bound_R {p nMp nComp : Nat} (compId : Fin p → Fin nComp)
    (lam0 C : Fin p → Rat) (ν : Fin p → PwqNodeState nMp) (mpActive : Fin nMp → Bool)
    (mpMax : Fin nMp → Rat) (μ : Rat) {β : Fin p → R}
    (hcwf : PwqNodeCompWf compId ν) (hcomp : CompDisjointFeasR compId β)
    (hcons : PwqNodeConsistentR ν mpActive β) (hmp : PwqMpBounds lam0 C ν mpActive mpMax) :
    let f : Fin p → R := open Classical in fun j =>
      if ν j = .fixed0 ∨ ν j = .fixed1 then 0
      else if β j ≠ 0 then ofRat (C j - lam0 j - μ) else 0
    finSumR (fun g : Fin nMp =>
      if mpActive g then finSumR (fun j : Fin p => if ν j = .mustPick g then f j else 0) else 0) ≤
    ofRat (finSum (fun g : Fin nMp => if mpActive g then max 0 (mpMax g - μ) else 0)) -
    ofRat (pwqMustPickBonus mpActive mpMax μ) := by
  classical
  intro f; unfold pwqMustPickBonus
  rw [ofRat_finSum, ofRat_finSum, ← finSumR_sub]; refine finSumR_le fun g => ?_
  by_cases hg : mpActive g = true
  · simp only [hg, ↓reduceIte]
    obtain ⟨j0, hmp0, hnz0⟩ := hcons.2.2 g hg
    have huniq : ∀ j : Fin p, ν j = .mustPick g → j ≠ j0 → β j = 0 := fun j hrj hne =>
      (hcomp j j0 hne (hcwf g j j0 hrj hmp0)).resolve_right hnz0
    rw [finSumR_congr (g := fun j => if j = j0 then f j0 else 0) (fun j => by
      by_cases hj : j = j0
      · subst hj; simp [hmp0]
      · simp only [hj, ↓reduceIte]; by_cases hrj : ν j = .mustPick g
        · dsimp only [f]; simp [hrj, huniq j hrj hj]
        · simp [hrj]), finSumR_ite_eq]
    dsimp only [f]; simp only [hmp0, reduceCtorEq, or_self, hnz0, ne_eq,
      not_false_eq_true, ↓reduceIte]
    rw [← ofRat_sub, r_max_sub_max]; exact ofRat_le (r_sub_le (hmp g hg j0 hmp0) Rat.le_refl)
  · simp [hg, ofRat_zero, af_sub_self, le_refl]
private theorem pwq_comp_undec_bound_R {p nMp nComp : Nat} (compId : Fin p → Fin nComp)
    (lam0 C : Fin p → Rat) (ν : Fin p → PwqNodeState nMp) (clG : Fin nComp → Rat) (μ : Rat)
    {β : Fin p → R} (hcomp : CompDisjointFeasR compId β)
    (hcl : ∀ c : Fin nComp, 0 ≤ clG c ∧
      ∀ j : Fin p, compId j = c → ν j = .undec → β j ≠ 0 → C j - lam0 j - μ ≤ clG c) :
    let f : Fin p → R := open Classical in fun j =>
      if ν j = .fixed0 ∨ ν j = .fixed1 then 0
      else if β j ≠ 0 then ofRat (C j - lam0 j - μ) else 0
    finSumR (fun j : Fin p => if ν j = .undec then f j else 0) ≤ ofRat (finSum clG) := by
  classical
  intro f
  have hpart : finSumR (fun j : Fin p => if ν j = .undec then f j else 0) =
      finSumR (fun c : Fin nComp =>
        finSumR (fun j : Fin p =>
          if compId j = c then (if ν j = .undec then f j else 0) else 0)) := by
    rw [finSumR_swap]; refine finSumR_congr fun j => ?_
    rw [finSumR_congr (g := fun c => if c = compId j then (if ν j = .undec then f j else 0) else 0)
      (fun c => by by_cases h : c = compId j <;> simp [h, eq_comm]), finSumR_ite_eq]
  rw [hpart, ofRat_finSum]; refine finSumR_le fun c => ?_
  by_cases hex : ∃ j0 : Fin p, compId j0 = c ∧ ν j0 = .undec ∧ β j0 ≠ 0
  · obtain ⟨j0, hcj0, hu0, hnz0⟩ := hex
    rw [finSumR_congr (g := fun j => if j = j0 then f j0 else 0) (fun j => by
      by_cases hj : j = j0
      · subst hj; simp [hcj0, hu0]
      · simp only [hj, ↓reduceIte]; by_cases hcj : compId j = c
        · dsimp only [f]; simp [hcj, (hcomp j j0 hj (hcj.trans hcj0.symm)).resolve_right hnz0]
        · simp [hcj]), finSumR_ite_eq]
    dsimp only [f]; simp only [hu0, reduceCtorEq, or_self, hnz0, ne_eq,
      not_false_eq_true, ↓reduceIte]
    exact ofRat_le ((hcl c).2 j0 hcj0 hu0 hnz0)
  · rw [finSumR_congr (g := fun _ => (0 : R)) (fun j => by
      by_cases hcj : compId j = c
      · by_cases hu : ν j = .undec
        · by_cases hnz : β j = 0
          · dsimp only [f]; simp [hcj, hu, hnz]
          · exact False.elim (hex ⟨j, hcj, hu, hnz⟩)
        · simp [hcj, hu]
      · simp [hcj]), finSumR_zero]
    exact ofRat_nonneg (hcl c).1
private theorem pwq_combine_dual_R {fit s f1 muK uSum mSum uCap mCap mpB obj : R}
    (hbase : fit - s ≤ obj) (hdec : s ≤ f1 + muK + (uSum + mSum))
    (hu : uSum ≤ uCap) (hm : mSum ≤ mCap - mpB) :
    fit - (f1 + muK + (uCap + mCap) - mpB) ≤ obj := by
  have h1 : uSum + mSum ≤ (uCap + mCap) - mpB := by
    have h := af_add_le hu hm; rwa [sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg] at h
  have h2 : s ≤ f1 + muK + (uCap + mCap) - mpB := by
    have h := le_trans hdec (add_le_add_left h1 _)
    rwa [sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg] at h
  exact le_trans (af_sub_le (le_refl fit) h2) hbase

section DualThms
variable {nMp nComp : Nat} (P : UnifiedProb) (ch : PwqChannels P.n) (compId : Fin P.p → Fin nComp)
variable (lam0 C : Fin P.p → Rat) (ν : Fin P.p → PwqNodeState nMp) (mpActive : Fin nMp → Bool)
variable (clG : Fin nComp → Rat) (mpMax : Fin nMp → Rat) (mode : CardMode) (θ : RVec P.n)
variable {μ P_cut G secHi : Rat}

/-- **Headline Theorem 3 (`[ArchimedeanField R]`, standard mode) — Full `PwqProb` Weak Duality:** -/
public theorem pwq_l0_weak_duality_R (hHyp : PwqDualHyp P ch lam0 C ν mpActive mpMax θ μ)
    {β : Fin P.p → R} (hβ : P.BoxFeasR β) (hcard : CardFeasR mode β)
    (hcons : PwqNodeConsistentR ν mpActive β) :
    ofRat (R := R) (pwqNodeDualBound P ch lam0 C ν mpActive mpMax mode.cap θ μ) ≤
      pwqL0ObjR P ch lam0 β := by
  classical
  rcases hHyp with ⟨hValid, hDual, hC, hwf, hμ, hmp⟩
  have hcap : supportSizeR β ≤ mode.cap := by
    cases mode with | atMost K => exact hcard | exact K => exact Nat.le_of_eq hcard
  have hundB : finSumR (fun j : Fin P.p => if ν j = .undec then
        (if ν j = .fixed0 ∨ ν j = .fixed1 then (0 : R)
         else if β j ≠ 0 then ofRat (C j - lam0 j - μ) else 0) else 0) ≤
      ofRat (finSum fun j : Fin P.p => if ν j = .undec then max 0 (C j - lam0 j - μ) else 0) := by
    rw [ofRat_finSum]; refine finSumR_le fun j => ?_
    by_cases hu : ν j = .undec
    · simp only [hu, reduceCtorEq, or_self, ↓reduceIte]
      by_cases hz : β j = 0
      · simp [hz]; exact ofRat_nonneg (r_max0_ge_l _)
      · simp [hz]; exact ofRat_le (r_max0_ge_r _)
    · simp [hu, ofRat_zero, le_refl]
  unfold pwqNodeDualBound pwqStdTopKExcess
  rw [ofRat_sub, ofRat_sub, ofRat_add, ofRat_add, ofRat_add]
  exact pwq_combine_dual_R (pwq_l0_cached_base_R P ch lam0 C ν mpActive hValid θ hDual hC hβ hcons)
    (pwq_mu_decomp_R (R := R) lam0 C ν mpActive hwf mode.cap hμ hcons hcap) hundB
    (pwq_std_mp_bound_R (R := R) lam0 C ν mpActive mpMax μ hcons hmp)

/-- **Headline Theorem 3 (`ℚ`, standard mode) — Full `PwqProb` Weak Duality:** -/
public theorem pwq_l0_weak_duality (hHyp : PwqDualHyp P ch lam0 C ν mpActive mpMax θ μ)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcard : CardFeas mode β)
    (hcons : PwqNodeConsistent ν mpActive β) :
    pwqNodeDualBound P ch lam0 C ν mpActive mpMax mode.cap θ μ ≤ pwqL0Obj P ch lam0 β := by
  rw [← pwqL0ObjR_rat_eq]
  exact pwq_l0_weak_duality_R (R := Rat) P ch lam0 C ν mpActive mpMax mode θ hHyp
    ((P.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ)
    ((L0BwenProb.cardFeasR_ofRat_iff (R := Rat) mode β).mpr hcard) hcons

/-- **Headline Theorem 3 (`[ArchimedeanField R]`, `COMP_DISTINCT`) — Weak Duality:** -/
public theorem pwq_l0_comp_weak_duality_R
    (hHyp : PwqCompDualHyp P ch compId lam0 C ν mpActive clG mpMax θ μ)
    {β : Fin P.p → R} (hβ : P.BoxFeasR β) (hcard : CardFeasR mode β)
    (hcomp : CompDisjointFeasR compId β) (hcons : PwqNodeConsistentR ν mpActive β) :
    ofRat (R := R) (pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax mode.cap θ μ) ≤
      pwqL0ObjR P ch lam0 β := by
  rcases hHyp with ⟨⟨hValid, hDual, hC, hwf, hμ, hmp⟩, hcwf, hcl⟩
  have hcap : supportSizeR β ≤ mode.cap := by
    cases mode with | atMost K => exact hcard | exact K => exact Nat.le_of_eq hcard
  unfold pwqCompNodeDualBound pwqCompTopKExcess
  rw [ofRat_sub, ofRat_sub, ofRat_add, ofRat_add, ofRat_add]
  exact pwq_combine_dual_R (pwq_l0_cached_base_R P ch lam0 C ν mpActive hValid θ hDual hC hβ hcons)
    (pwq_mu_decomp_R (R := R) lam0 C ν mpActive hwf mode.cap hμ hcons hcap)
    (pwq_comp_undec_bound_R (R := R) compId lam0 C ν clG μ hcomp
      (fun c => ⟨(hcl c).1, fun j hcj hu _ => (hcl c).2 j hcj hu⟩))
    (pwq_comp_mp_bound_R (R := R) compId lam0 C ν mpActive mpMax μ hcwf hcomp hcons hmp)

/-- **Headline Theorem 3 (`ℚ`, `COMP_DISTINCT`) — Weak Duality:** -/
public theorem pwq_l0_comp_weak_duality
    (hHyp : PwqCompDualHyp P ch compId lam0 C ν mpActive clG mpMax θ μ)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcard : CardFeas mode β)
    (hcomp : CompDisjointFeas compId β) (hcons : PwqNodeConsistent ν mpActive β) :
    pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax mode.cap θ μ ≤ pwqL0Obj P ch lam0 β := by
  rw [← pwqL0ObjR_rat_eq]
  exact pwq_l0_comp_weak_duality_R (R := Rat) P ch compId lam0 C ν mpActive clG mpMax mode θ hHyp
    ((P.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ)
    ((L0BwenProb.cardFeasR_ofRat_iff (R := Rat) mode β).mpr hcard) hcomp hcons

end DualThms

/-! ### Verified Safe Screening Under `pwqL0Obj` (`FIX0`, `FIX1`, `MP_COMP`, `MP_DOM0`) -/
private theorem pwq_contra_gap_R {uM dLo G δ : Rat} {obj : R}
    (hGap : uM - dLo ≤ G) (hU : obj ≤ ofRat uM) (hD : ofRat (dLo + δ) ≤ obj) (hscr : G < δ) :
    False := by
  have h2 : uM < dLo + δ := by
    have h := Rat.add_lt_add_right (c := dLo).mpr (r_le_lt hGap hscr)
    rwa [r_sub_add_cancel, Rat.add_comm δ dLo] at h
  exact af_not_le (ofRat_lt (R := R) h2) (le_trans hD hU)
private theorem pwqFixed1Count_set {p nMp : Nat} (ν : Fin p → PwqNodeState nMp) (j₀ : Fin p)
    (hu : ν j₀ = .undec) (s : PwqNodeState nMp) :
    pwqFixed1Count (setPwqState ν j₀ s) = pwqFixed1Count ν + (if s == .fixed1 then 1 else 0) := by
  unfold pwqFixed1Count
  rw [finCount_congr (g := fun j => if j = j₀ then (s == .fixed1) else (ν j == .fixed1))
    (fun j => by unfold setPwqState; by_cases hj : j = j₀ <;> simp [hj])]
  have hu' := finCount_update (fun j => ν j == .fixed1) j₀ (s == .fixed1)
  have hne : (ν j₀ == .fixed1) = false := by rw [hu]; rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hu'; exact hu'
private theorem pwq_fix1_budget_sub {K k1 : Nat} (hlt : k1 < K) :
    ((K - (k1 + 1) : Nat) : Rat) = ((K - k1 : Nat) : Rat) - 1 := by
  have hnat : K - (k1 + 1) + 1 = K - k1 := by
    rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)]
  have hc : (((K - (k1 + 1) + 1 : Nat) : Rat)) = ((K - k1 : Nat) : Rat) :=
    congrArg (fun n : Nat => (n : Rat)) hnat
  rw [Rat.natCast_add] at hc; change ((K - (k1 + 1) : Nat) : Rat) + 1 = _ at hc
  rw [← hc, r_add_sub_cancel]
private theorem pwqFixed1Excess_set_fixed1 {p nMp : Nat} (ν : Fin p → PwqNodeState nMp)
    (lam0 C : Fin p → Rat) (j₀ : Fin p) (hu : ν j₀ = .undec) :
    pwqFixed1Excess (setPwqState ν j₀ .fixed1) lam0 C =
      pwqFixed1Excess ν lam0 C + (C j₀ - lam0 j₀) := by
  unfold pwqFixed1Excess; rw [← finSum_ite_eq j₀ (C j₀ - lam0 j₀), ← finSum_add]
  refine finSum_congr fun j => ?_; unfold setPwqState
  by_cases hj : j = j₀
  · subst hj; simp [hu, Rat.zero_add]
  · simp [hj, Rat.add_zero]
private theorem pwq_set_undec_hyp {nMp : Nat} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 C : Fin P.p → Rat} {ν : Fin P.p → PwqNodeState nMp} {mpActive : Fin nMp → Bool}
    {mpMax : Fin nMp → Rat} {θ : RVec P.n} {μ : Rat}
    (hHyp : PwqDualHyp P ch lam0 C ν mpActive mpMax θ μ) {j₀ : Fin P.p} (hu : ν j₀ = .undec)
    (s : PwqNodeState nMp) (hs : ∀ g, s ≠ .mustPick g) :
    PwqDualHyp P ch lam0 C (setPwqState ν j₀ s) mpActive mpMax θ μ := by
  rcases hHyp with ⟨hV, hD, hC, hwf, hμ, hmp⟩
  refine ⟨hV, hD, fun j hne => hC j (fun h0 => hne (by
      have hj : j ≠ j₀ := fun h => by subst h; rw [hu] at h0; cases h0
      unfold setPwqState; simp [hj, h0])),
    fun j g hmj => ?_, hμ, fun g hg j hmj => ?_⟩
  · unfold setPwqState at hmj; by_cases hj : j = j₀
    · subst hj; simp only [↓reduceIte] at hmj; exact False.elim (hs g hmj)
    · simp only [hj, ↓reduceIte] at hmj; exact hwf j g hmj
  · unfold setPwqState at hmj; by_cases hj : j = j₀
    · subst hj; simp only [↓reduceIte] at hmj; exact False.elim (hs g hmj)
    · simp only [hj, ↓reduceIte] at hmj; exact hmp g hg j hmj
private theorem pwq_set_fixed1_consistent_R {p nMp : Nat} {ν : Fin p → PwqNodeState nMp}
    {mpActive : Fin nMp → Bool} {β : Fin p → R} (hcons : PwqNodeConsistentR ν mpActive β)
    {j₀ : Fin p} (hu : ν j₀ = .undec) (hnz : β j₀ ≠ 0) :
    PwqNodeConsistentR (setPwqState ν j₀ .fixed1) mpActive β := by
  refine ⟨fun j h0 => ?_, fun j h1 => ?_, fun g hg => ?_⟩
  · unfold setPwqState at h0; by_cases hj : j = j₀
    · subst hj; simp at h0
    · simp only [hj, ↓reduceIte] at h0; exact hcons.1 j h0
  · unfold setPwqState at h1; by_cases hj : j = j₀
    · subst hj; exact hnz
    · simp only [hj, ↓reduceIte] at h1; exact hcons.2.1 j h1
  · obtain ⟨j, hmj, hnzj⟩ := hcons.2.2 g hg
    have hne : j ≠ j₀ := fun h => by rw [h, hu] at hmj; cases hmj
    exact ⟨j, by unfold setPwqState; simp [hne, hmj], hnzj⟩
private theorem pwq_fixed1Count_lt_of_fix1_R {p nMp : Nat} {ν : Fin p → PwqNodeState nMp}
    {mpActive : Fin nMp → Bool} {mode : CardMode} {β : Fin p → R} {j₀ : Fin p}
    (hu : ν j₀ = .undec) (hcard : CardFeasR mode β)
    (hcons' : PwqNodeConsistentR (setPwqState ν j₀ .fixed1) mpActive β) :
    pwqFixed1Count ν < mode.cap := by
  classical
  have hcap : supportSizeR β ≤ mode.cap := by
    cases mode with | atMost K => exact hcard | exact K => exact Nat.le_of_eq hcard
  have hle : pwqFixed1Count (setPwqState ν j₀ .fixed1) ≤ supportSizeR β := by
    unfold pwqFixed1Count supportSizeR
    exact finCount_le fun j h1 => by simp [hcons'.2.1 j (beq_iff_eq.mp h1)]
  rw [pwqFixed1Count_set ν j₀ hu .fixed1] at hle
  exact Nat.lt_of_succ_le (Nat.le_trans hle hcap)

section ScreenThms
variable {nMp nComp : Nat} (P : UnifiedProb) (ch : PwqChannels P.n) (compId : Fin P.p → Fin nComp)
variable (lam0 C : Fin P.p → Rat) (ν : Fin P.p → PwqNodeState nMp) (mpActive : Fin nMp → Bool)
variable (clG : Fin nComp → Rat) (mpMax : Fin nMp → Rat) (mode : CardMode) (θ : RVec P.n)
variable {μ P_cut G secHi newCap : Rat}

/-- **Headline Theorem 4a (`[ArchimedeanField R]`, standard mode) — `FIX0` Safe Screening:** -/
public theorem pwq_l0_screen_fix0_sound_R (hHyp : PwqDualHyp P ch lam0 C ν mpActive mpMax θ μ)
    (hGap : P_cut - pwqNodeDualBound P ch lam0 C ν mpActive mpMax mode.cap θ μ ≤ G)
    {β : Fin P.p → R} (hβ : P.BoxFeasR β) (hcard : CardFeasR mode β)
    (hcons : PwqNodeConsistentR ν mpActive β) (hObj : pwqL0ObjR P ch lam0 β ≤ ofRat P_cut)
    (j₀ : Fin P.p) (hu : ν j₀ = .undec) (hscr : C j₀ + G < lam0 j₀ + μ) :
    β j₀ = 0 := Classical.byContradiction fun hnz => by
  let ν' := setPwqState ν j₀ .fixed1
  have hcons' := pwq_set_fixed1_consistent_R hcons hu hnz
  have hwd' := pwq_l0_weak_duality_R P ch lam0 C ν' mpActive mpMax mode θ
    (pwq_set_undec_hyp hHyp hu .fixed1 (fun _ h => by cases h)) hβ hcard hcons'
  have hltK := pwq_fixed1Count_lt_of_fix1_R hu hcard hcons'
  have hlift : pwqNodeDualBound P ch lam0 C ν mpActive mpMax mode.cap θ μ + (lam0 j₀ + μ - C j₀) ≤
      pwqNodeDualBound P ch lam0 C ν' mpActive mpMax mode.cap θ μ := by
    have hc1 : pwqFixed1Count ν' = pwqFixed1Count ν + 1 := by
      have h := pwqFixed1Count_set ν j₀ hu .fixed1; simp only [beq_self_eq_true, ↓reduceIte] at h
      exact h
    unfold pwqNodeDualBound
    rw [hc1, pwq_fix1_budget_sub hltK, r_sub_mul, Rat.one_mul,
      pwqFixed1Excess_set_fixed1 ν lam0 C j₀ hu]
    have htop : pwqStdTopKExcess ν' mpActive lam0 C μ ≤ pwqStdTopKExcess ν mpActive lam0 C μ := by
      unfold pwqStdTopKExcess; refine r_add_le (finSum_le fun j => ?_) (finSum_le fun g => ?_)
      · dsimp only [ν']; unfold setPwqState; by_cases hj : j = j₀
        · subst hj; simp [hu, r_max0_ge_l]
        · simp [hj]
      · by_cases hg : mpActive g = true
        · simp only [hg, ↓reduceIte]; refine finSum_le fun j => ?_
          dsimp only [ν']; unfold setPwqState; by_cases hj : j = j₀
          · subst hj; simp [hu]
          · simp [hj]
        · simp [hg]
    rw [show pwqDataFitDual P.y ch θ - (pwqFixed1Excess ν lam0 C +
          ((mode.cap - pwqFixed1Count ν : Nat) : Rat) * μ +
          pwqStdTopKExcess ν mpActive lam0 C μ - pwqMustPickBonus mpActive mpMax μ) +
        (lam0 j₀ + μ - C j₀) =
        pwqDataFitDual P.y ch θ -
          (pwqFixed1Excess ν lam0 C + (C j₀ - lam0 j₀) +
            (((mode.cap - pwqFixed1Count ν : Nat) : Rat) * μ - μ) +
            pwqStdTopKExcess ν mpActive lam0 C μ - pwqMustPickBonus mpActive mpMax μ) by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl]
    exact r_sub_le Rat.le_refl (r_sub_le (r_al htop) Rat.le_refl)
  have hscr' : G < lam0 j₀ + μ - C j₀ := by
    have h := Rat.add_lt_add_right (c := -C j₀).mpr hscr
    rwa [Rat.add_comm (C j₀), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
      ← Rat.sub_eq_add_neg] at h
  exact pwq_contra_gap_R hGap hObj (le_trans (ofRat_le hlift) hwd') hscr'

/-- **Headline Theorem 4a (`ℚ`, standard mode) — `FIX0` Safe Screening:** -/
public theorem pwq_l0_screen_fix0_sound (hHyp : PwqDualHyp P ch lam0 C ν mpActive mpMax θ μ)
    (hGap : P_cut - pwqNodeDualBound P ch lam0 C ν mpActive mpMax mode.cap θ μ ≤ G)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcard : CardFeas mode β)
    (hcons : PwqNodeConsistent ν mpActive β) (hObj : pwqL0Obj P ch lam0 β ≤ P_cut)
    (j₀ : Fin P.p) (hu : ν j₀ = .undec) (hscr : C j₀ + G < lam0 j₀ + μ) : β j₀ = 0 :=
  pwq_l0_screen_fix0_sound_R (R := Rat) P ch lam0 C ν mpActive mpMax mode θ hHyp hGap
    ((P.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ)
    ((L0BwenProb.cardFeasR_ofRat_iff (R := Rat) mode β).mpr hcard) hcons
    (by rw [pwqL0ObjR_rat_eq]; exact hObj) j₀ hu hscr

/-- **Headline Theorem 4a (`[ArchimedeanField R]`, `COMP_DISTINCT`) — `FIX0` Safe Screening:** -/
public theorem pwq_l0_comp_screen_fix0_sound_R
    (hHyp : PwqCompDualHyp P ch compId lam0 C ν mpActive clG mpMax θ μ)
    (hGap : P_cut - pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax mode.cap θ μ ≤ G)
    {β : Fin P.p → R} (hβ : P.BoxFeasR β) (hcard : CardFeasR mode β)
    (hcomp : CompDisjointFeasR compId β) (hcons : PwqNodeConsistentR ν mpActive β)
    (hObj : pwqL0ObjR P ch lam0 β ≤ ofRat P_cut)
    (j₀ : Fin P.p) (hu : ν j₀ = .undec) (hscr : C j₀ + G < lam0 j₀ + μ) :
    β j₀ = 0 := Classical.byContradiction fun hnz => by
  let ν' := setPwqState ν j₀ .fixed1
  have hcons' := pwq_set_fixed1_consistent_R hcons hu hnz
  have hHyp' : PwqCompDualHyp P ch compId lam0 C ν' mpActive clG mpMax θ μ :=
    ⟨pwq_set_undec_hyp hHyp.1 hu .fixed1 (fun _ h => by cases h),
     fun g j₁ j₂ h1 h2 => by
      dsimp only [ν'] at h1 h2; unfold setPwqState at h1 h2
      have hn1 : j₁ ≠ j₀ := fun h => by subst h; simp at h1
      have hn2 : j₂ ≠ j₀ := fun h => by subst h; simp at h2
      simp only [hn1, hn2, ↓reduceIte] at h1 h2; exact hHyp.2.1 g j₁ j₂ h1 h2,
     fun c => ⟨(hHyp.2.2 c).1, fun j hcj huj => by
      dsimp only [ν'] at huj; unfold setPwqState at huj
      have hnj : j ≠ j₀ := fun h => by subst h; simp at huj
      simp only [hnj, ↓reduceIte] at huj; exact (hHyp.2.2 c).2 j hcj huj⟩⟩
  have hwd' := pwq_l0_comp_weak_duality_R P ch compId lam0 C ν' mpActive clG mpMax mode θ
    hHyp' hβ hcard hcomp hcons'
  have hltK := pwq_fixed1Count_lt_of_fix1_R hu hcard hcons'
  have heq : pwqCompNodeDualBound P ch lam0 C ν' mpActive clG mpMax mode.cap θ μ =
      pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax mode.cap θ μ +
        (lam0 j₀ + μ - C j₀) := by
    have hc1 : pwqFixed1Count ν' = pwqFixed1Count ν + 1 := by
      have h := pwqFixed1Count_set ν j₀ hu .fixed1; simp only [beq_self_eq_true, ↓reduceIte] at h
      exact h
    unfold pwqCompNodeDualBound
    rw [hc1, pwq_fix1_budget_sub hltK, r_sub_mul, Rat.one_mul,
      pwqFixed1Excess_set_fixed1 ν lam0 C j₀ hu]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [heq] at hwd'
  have hscr' : G < lam0 j₀ + μ - C j₀ := by
    have h := Rat.add_lt_add_right (c := -C j₀).mpr hscr
    rwa [Rat.add_comm (C j₀), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
      ← Rat.sub_eq_add_neg] at h
  exact pwq_contra_gap_R hGap hObj hwd' hscr'

/-- **Headline Theorem 4a (`ℚ`, `COMP_DISTINCT`) — `FIX0` Safe Screening:** -/
public theorem pwq_l0_comp_screen_fix0_sound
    (hHyp : PwqCompDualHyp P ch compId lam0 C ν mpActive clG mpMax θ μ)
    (hGap : P_cut - pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax mode.cap θ μ ≤ G)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcard : CardFeas mode β)
    (hcomp : CompDisjointFeas compId β) (hcons : PwqNodeConsistent ν mpActive β)
    (hObj : pwqL0Obj P ch lam0 β ≤ P_cut)
    (j₀ : Fin P.p) (hu : ν j₀ = .undec) (hscr : C j₀ + G < lam0 j₀ + μ) : β j₀ = 0 :=
  pwq_l0_comp_screen_fix0_sound_R (R := Rat) P ch compId lam0 C ν mpActive clG mpMax mode θ hHyp
    hGap ((P.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ)
    ((L0BwenProb.cardFeasR_ofRat_iff (R := Rat) mode β).mpr hcard) hcomp hcons
    (by rw [pwqL0ObjR_rat_eq]; exact hObj) j₀ hu hscr

/-- **Headline Theorem 4b (`[ArchimedeanField R]`, standard mode) — `FIX1` Safe Screening:** -/
public theorem pwq_l0_screen_fix1_sound_R (hHyp : PwqDualHyp P ch lam0 C ν mpActive mpMax θ μ)
    (hGap : P_cut - pwqNodeDualBound P ch lam0 C ν mpActive mpMax mode.cap θ μ ≤ G)
    {β : Fin P.p → R} (hβ : P.BoxFeasR β) (hcard : CardFeasR mode β)
    (hcons : PwqNodeConsistentR ν mpActive β) (hObj : pwqL0ObjR P ch lam0 β ≤ ofRat P_cut)
    (j₀ : Fin P.p) (hu : ν j₀ = .undec) (hscr : lam0 j₀ + μ + G < C j₀) :
    β j₀ ≠ 0 := fun hz => by
  let ν' := setPwqState ν j₀ .fixed0
  have hcons' : PwqNodeConsistentR ν' mpActive β := by
    refine ⟨fun j h0 => ?_, fun j h1 => ?_, fun g hg => ?_⟩
    · dsimp only [ν'] at h0; unfold setPwqState at h0; by_cases hj : j = j₀
      · subst hj; exact hz
      · simp only [hj, ↓reduceIte] at h0; exact hcons.1 j h0
    · dsimp only [ν'] at h1; unfold setPwqState at h1; by_cases hj : j = j₀
      · subst hj; simp at h1
      · simp only [hj, ↓reduceIte] at h1; exact hcons.2.1 j h1
    · obtain ⟨j, hmj, hnzj⟩ := hcons.2.2 g hg
      have hne : j ≠ j₀ := fun h => by rw [h, hu] at hmj; cases hmj
      exact ⟨j, by dsimp only [ν']; unfold setPwqState; simp [hne, hmj], hnzj⟩
  have hwd' := pwq_l0_weak_duality_R P ch lam0 C ν' mpActive mpMax mode θ
    (pwq_set_undec_hyp hHyp hu .fixed0 (fun _ h => by cases h)) hβ hcard hcons'
  have hf1_eq : pwqFixed1Excess ν' lam0 C = pwqFixed1Excess ν lam0 C :=
    finSum_congr fun j => by
      dsimp only [ν']; unfold setPwqState; by_cases hj : j = j₀
      · subst hj; simp [hu]
      · simp [hj]
  have htop_diff : pwqStdTopKExcess ν mpActive lam0 C μ - pwqStdTopKExcess ν' mpActive lam0 C μ =
      max 0 (C j₀ - lam0 j₀ - μ) := by
    unfold pwqStdTopKExcess
    have hmp_eq : finSum (fun g : Fin nMp => if mpActive g then
          finSum (fun j => if ν' j = .mustPick g then max 0 (C j - lam0 j - μ) else 0) else 0) =
        finSum (fun g : Fin nMp => if mpActive g then
          finSum (fun j => if ν j = .mustPick g then max 0 (C j - lam0 j - μ) else 0) else 0) :=
      finSum_congr fun g => by
        by_cases hg : mpActive g = true
        · simp only [hg, ↓reduceIte]; refine finSum_congr fun j => ?_
          dsimp only [ν']; unfold setPwqState
          by_cases hj : j = j₀
          · subst hj; simp [hu]
          · simp [hj]
        · simp [hg]
    rw [hmp_eq]
    have hud : finSum (fun j => if ν j = .undec then max 0 (C j - lam0 j - μ) else 0) -
        finSum (fun j => if ν' j = .undec then max 0 (C j - lam0 j - μ) else 0) =
        max 0 (C j₀ - lam0 j₀ - μ) := by
      rw [← finSum_sub,
        finSum_congr (g := fun j => if j = j₀ then max 0 (C j₀ - lam0 j₀ - μ) else 0)
        (fun j => by
          dsimp only [ν']; unfold setPwqState; by_cases hj : j = j₀
          · subst hj; simp [hu, r_sub_zero]
          · simp [hj, Rat.sub_self]), finSum_ite_eq]
    rw [← hud]
    generalize finSum (fun j => if ν j = .undec then max 0 (C j - lam0 j - μ) else 0) = a
    generalize finSum (fun j => if ν' j = .undec then max 0 (C j - lam0 j - μ) else 0) = b
    generalize finSum (fun g : Fin nMp => if mpActive g then
      finSum (fun j => if ν j = .mustPick g then max 0 (C j - lam0 j - μ) else 0) else 0) = m
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    rw [show a + m + (-b + -m) = a + -b + (m + -m) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero]
  have hlift : pwqNodeDualBound P ch lam0 C ν' mpActive mpMax mode.cap θ μ =
      pwqNodeDualBound P ch lam0 C ν mpActive mpMax mode.cap θ μ + max 0 (C j₀ - lam0 j₀ - μ) := by
    unfold pwqNodeDualBound
    have hc0 : pwqFixed1Count ν' = pwqFixed1Count ν := by
      have h := pwqFixed1Count_set ν j₀ hu .fixed0
      have hf01 : (PwqNodeState.fixed0 (nMp := nMp) == .fixed1) = false := rfl
      simpa [hf01] using h
    rw [hc0, hf1_eq]; refine r_sub_replace_diff _ _ _ _ ?_; rw [← htop_diff]
    generalize pwqFixed1Excess ν lam0 C + ((mode.cap - pwqFixed1Count ν : Nat) : Rat) * μ = s1
    generalize pwqStdTopKExcess ν mpActive lam0 C μ = t1
    generalize pwqStdTopKExcess ν' mpActive lam0 C μ = t2
    generalize pwqMustPickBonus mpActive mpMax μ = b
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show s1 + t1 + -b + (-s1 + -t2 + b) = (t1 + -t2) + (s1 + -s1) + (-b + b) by ac_rfl,
      Rat.add_neg_cancel, Rat.neg_add_cancel, Rat.add_zero, Rat.add_zero]
  rw [hlift] at hwd'
  have hscr' : G < max 0 (C j₀ - lam0 j₀ - μ) := by
    have h1 : G < C j₀ - lam0 j₀ - μ := by
      have h := Rat.add_lt_add_right (c := -(lam0 j₀ + μ)).mpr hscr
      rwa [Rat.add_comm (lam0 j₀ + μ), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
        Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg] at h
    exact r_lt_le h1 (r_max0_ge_r _)
  exact pwq_contra_gap_R hGap hObj hwd' hscr'

/-- **Headline Theorem 4b (`ℚ`, standard mode) — `FIX1` Safe Screening:** -/
public theorem pwq_l0_screen_fix1_sound (hHyp : PwqDualHyp P ch lam0 C ν mpActive mpMax θ μ)
    (hGap : P_cut - pwqNodeDualBound P ch lam0 C ν mpActive mpMax mode.cap θ μ ≤ G)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcard : CardFeas mode β)
    (hcons : PwqNodeConsistent ν mpActive β) (hObj : pwqL0Obj P ch lam0 β ≤ P_cut)
    (j₀ : Fin P.p) (hu : ν j₀ = .undec) (hscr : lam0 j₀ + μ + G < C j₀) : β j₀ ≠ 0 :=
  pwq_l0_screen_fix1_sound_R (R := Rat) P ch lam0 C ν mpActive mpMax mode θ hHyp hGap
    ((P.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ)
    ((L0BwenProb.cardFeasR_ofRat_iff (R := Rat) mode β).mpr hcard) hcons
    (by rw [pwqL0ObjR_rat_eq]; exact hObj) j₀ hu hscr
private theorem pwq_comp_replace_clG_contra_R (cid : Fin nComp)
    (hHyp : PwqCompDualHyp P ch compId lam0 C ν mpActive clG mpMax θ μ)
    (hGap : P_cut - pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax mode.cap θ μ ≤ G)
    {β : Fin P.p → R} (hβ : P.BoxFeasR β) (hcard : CardFeasR mode β)
    (hcomp : CompDisjointFeasR compId β) (hcons : PwqNodeConsistentR ν mpActive β)
    (hObj : pwqL0ObjR P ch lam0 β ≤ ofRat P_cut) (hnew0 : 0 ≤ newCap)
    (hnew : ∀ j : Fin P.p, compId j = cid → ν j = .undec → β j ≠ 0 → C j - lam0 j - μ ≤ newCap)
    (hscr : G < clG cid - newCap) : False := by
  rcases hHyp with ⟨⟨hValid, hDual, hC, hwf, hμ, hmp⟩, hcwf, hcl⟩
  let clG' : Fin nComp → Rat := fun c => if c = cid then newCap else clG c
  have hcap : supportSizeR β ≤ mode.cap := by
    cases mode with | atMost K => exact hcard | exact K => exact Nat.le_of_eq hcard
  have hwd' : ofRat (R := R)
      (pwqCompNodeDualBound P ch lam0 C ν mpActive clG' mpMax mode.cap θ μ) ≤
      pwqL0ObjR P ch lam0 β := by
    unfold pwqCompNodeDualBound pwqCompTopKExcess
    rw [ofRat_sub, ofRat_sub, ofRat_add, ofRat_add, ofRat_add]
    exact pwq_combine_dual_R
      (pwq_l0_cached_base_R P ch lam0 C ν mpActive hValid θ hDual hC hβ hcons)
      (pwq_mu_decomp_R (R := R) lam0 C ν mpActive hwf mode.cap hμ hcons hcap)
      (pwq_comp_undec_bound_R (R := R) compId lam0 C ν clG' μ hcomp fun c => by
        dsimp only [clG']; by_cases hc : c = cid
        · subst hc; simp only [↓reduceIte]; exact ⟨hnew0, hnew⟩
        · simp only [hc, ↓reduceIte]; exact ⟨(hcl c).1, fun j hcj hu _ => (hcl c).2 j hcj hu⟩)
      (pwq_comp_mp_bound_R (R := R) compId lam0 C ν mpActive mpMax μ hcwf hcomp hcons hmp)
  have hclDiff : finSum clG - finSum clG' = clG cid - newCap := by
    rw [← finSum_sub, finSum_congr (g := fun c => if c = cid then clG cid - newCap else 0)
      (fun c => by dsimp only [clG']; by_cases hc : c = cid
                   · subst hc; simp
                   · simp [hc, Rat.sub_self]), finSum_ite_eq]
  have hlift : pwqCompNodeDualBound P ch lam0 C ν mpActive clG' mpMax mode.cap θ μ =
      pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax mode.cap θ μ + (clG cid - newCap) := by
    unfold pwqCompNodeDualBound pwqCompTopKExcess
    refine r_sub_replace_diff _ _ _ _ ?_
    rw [r_sub_four_cancel, hclDiff, Rat.sub_self, Rat.add_zero]
  rw [hlift] at hwd'; exact pwq_contra_gap_R hGap hObj hwd' hscr

/-- **Headline Theorem 4b (`[ArchimedeanField R]`, `COMP_DISTINCT`) — Intra-Cluster `FIX1`:** -/
public theorem pwq_l0_comp_screen_fix1_sound_R
    (hHyp : PwqCompDualHyp P ch compId lam0 C ν mpActive clG mpMax θ μ)
    (hGap : P_cut - pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax mode.cap θ μ ≤ G)
    {β : Fin P.p → R} (hβ : P.BoxFeasR β) (hcard : CardFeasR mode β)
    (hcomp : CompDisjointFeasR compId β) (hcons : PwqNodeConsistentR ν mpActive β)
    (hObj : pwqL0ObjR P ch lam0 β ≤ ofRat P_cut) (j₀ : Fin P.p) (hsec0 : 0 ≤ secHi)
    (hsec : ∀ j : Fin P.p, compId j = compId j₀ → ν j = .undec → j ≠ j₀ → C j - lam0 j - μ ≤ secHi)
    (hscr : G < clG (compId j₀) - secHi) :
    β j₀ ≠ 0 ∧ ∀ j : Fin P.p, compId j = compId j₀ → j ≠ j₀ → β j = 0 := by
  have hnz0 : β j₀ ≠ 0 := fun hz0 =>
    pwq_comp_replace_clG_contra_R P ch compId lam0 C ν mpActive clG mpMax mode θ (compId j₀)
      hHyp hGap hβ hcard hcomp hcons hObj hsec0
      (fun j hcj hu hnz => hsec j hcj hu fun heq => hnz (heq ▸ hz0)) hscr
  exact ⟨hnz0, fun j hcj hne => (hcomp j j₀ hne hcj).resolve_right hnz0⟩

/-- **Headline Theorem 4b (`ℚ`, `COMP_DISTINCT`) — Intra-Cluster `FIX1`:** -/
public theorem pwq_l0_comp_screen_fix1_sound
    (hHyp : PwqCompDualHyp P ch compId lam0 C ν mpActive clG mpMax θ μ)
    (hGap : P_cut - pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax mode.cap θ μ ≤ G)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcard : CardFeas mode β)
    (hcomp : CompDisjointFeas compId β) (hcons : PwqNodeConsistent ν mpActive β)
    (hObj : pwqL0Obj P ch lam0 β ≤ P_cut) (j₀ : Fin P.p) (hsec0 : 0 ≤ secHi)
    (hsec : ∀ j : Fin P.p, compId j = compId j₀ → ν j = .undec → j ≠ j₀ → C j - lam0 j - μ ≤ secHi)
    (hscr : G < clG (compId j₀) - secHi) :
    β j₀ ≠ 0 ∧ ∀ j : Fin P.p, compId j = compId j₀ → j ≠ j₀ → β j = 0 :=
  pwq_l0_comp_screen_fix1_sound_R (R := Rat) P ch compId lam0 C ν mpActive clG mpMax mode θ hHyp
    hGap ((P.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ)
    ((L0BwenProb.cardFeasR_ofRat_iff (R := Rat) mode β).mpr hcard) hcomp hcons
    (by rw [pwqL0ObjR_rat_eq]; exact hObj) j₀ hsec0 hsec hscr

/-- **Headline Theorem 4c (`[ArchimedeanField R]`, `MP_COMP` under `COMP_DISTINCT`):** -/
public theorem pwq_l0_screen_mp_comp_sound_R
    (hHyp : PwqCompDualHyp P ch compId lam0 C ν mpActive clG mpMax θ μ)
    (hGap : P_cut - pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax mode.cap θ μ ≤ G)
    {β : Fin P.p → R} (hβ : P.BoxFeasR β) (hcard : CardFeasR mode β)
    (hcomp : CompDisjointFeasR compId β) (hcons : PwqNodeConsistentR ν mpActive β)
    (hObj : pwqL0ObjR P ch lam0 β ≤ ofRat P_cut) (cid : Fin nComp) (hscr : G < clG cid) :
    ∃ j : Fin P.p, compId j = cid ∧ ν j = .undec ∧ β j ≠ 0 :=
  Classical.byContradiction fun hno =>
    pwq_comp_replace_clG_contra_R P ch compId lam0 C ν mpActive clG mpMax mode θ cid
      hHyp hGap hβ hcard hcomp hcons hObj Rat.le_refl
      (fun j hcj hu hnz => False.elim (hno ⟨j, hcj, hu, hnz⟩)) (by rwa [r_sub_zero])

/-- **Headline Theorem 4c (`ℚ`, `MP_COMP` under `COMP_DISTINCT`):** -/
public theorem pwq_l0_screen_mp_comp_sound
    (hHyp : PwqCompDualHyp P ch compId lam0 C ν mpActive clG mpMax θ μ)
    (hGap : P_cut - pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax mode.cap θ μ ≤ G)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcard : CardFeas mode β)
    (hcomp : CompDisjointFeas compId β) (hcons : PwqNodeConsistent ν mpActive β)
    (hObj : pwqL0Obj P ch lam0 β ≤ P_cut) (cid : Fin nComp) (hscr : G < clG cid) :
    ∃ j : Fin P.p, compId j = cid ∧ ν j = .undec ∧ β j ≠ 0 :=
  pwq_l0_screen_mp_comp_sound_R (R := Rat) P ch compId lam0 C ν mpActive clG mpMax mode θ hHyp
    hGap ((P.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ)
    ((L0BwenProb.cardFeasR_ofRat_iff (R := Rat) mode β).mpr hcard) hcomp hcons
    (by rw [pwqL0ObjR_rat_eq]; exact hObj) cid hscr

/-- **Headline Theorem 4d (`[ArchimedeanField R]`, `MP_DOM0` under `COMP_DISTINCT`):** -/
public theorem pwq_l0_screen_mp_dom0_sound_R
    (hHyp : PwqCompDualHyp P ch compId lam0 C ν mpActive clG mpMax θ μ)
    (hGap : P_cut - pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax mode.cap θ μ ≤ G)
    {β : Fin P.p → R} (hβ : P.BoxFeasR β) (hcard : CardFeasR mode β)
    (hcomp : CompDisjointFeasR compId β) (hcons : PwqNodeConsistentR ν mpActive β)
    (hObj : pwqL0ObjR P ch lam0 β ≤ ofRat P_cut)
    (g₀ : Fin nMp) (hg0 : mpActive g₀ = true) (j₀ : Fin P.p) (hmp0 : ν j₀ = .mustPick g₀)
    (hscr : G < mpMax g₀ - (C j₀ - lam0 j₀)) :
    β j₀ = 0 := Classical.byContradiction fun hnz0 => by
  classical
  rcases hHyp with ⟨⟨hValid, hDual, hC, hwf, hμ, hmp⟩, hcwf, hcl⟩
  let mpMax' : Fin nMp → Rat := fun g => if g = g₀ then C j₀ - lam0 j₀ else mpMax g
  have hcap : supportSizeR β ≤ mode.cap := by
    cases mode with | atMost K => exact hcard | exact K => exact Nat.le_of_eq hcard
  let f : Fin P.p → R := fun j =>
    if ν j = .fixed0 ∨ ν j = .fixed1 then 0
    else if β j ≠ 0 then ofRat (C j - lam0 j - μ) else 0
  have hmpB' : finSumR (fun g : Fin nMp =>
        if mpActive g then finSumR (fun j => if ν j = .mustPick g then f j else 0) else 0) ≤
      ofRat (finSum (fun g : Fin nMp => if mpActive g then max 0 (mpMax' g - μ) else 0)) -
      ofRat (pwqMustPickBonus mpActive mpMax' μ) := by
    unfold pwqMustPickBonus; rw [ofRat_finSum, ofRat_finSum, ← finSumR_sub]
    refine finSumR_le fun g => ?_; by_cases hg : mpActive g = true
    · simp only [hg, ↓reduceIte]; rw [← ofRat_sub, r_max_sub_max]
      have hpick : ∀ (j1 : Fin P.p), ν j1 = .mustPick g → β j1 ≠ 0 →
          finSumR (fun j => if ν j = .mustPick g then f j else 0) = ofRat (C j1 - lam0 j1 - μ) :=
        fun j1 hmj1 hnz1 => by
          rw [finSumR_congr (g := fun j => if j = j1 then f j1 else 0) (fun j => by
            by_cases hj : j = j1
            · subst hj; simp [hmj1]
            · simp only [hj, ↓reduceIte]; by_cases hrj : ν j = .mustPick g
              · dsimp only [f]
                simp [hrj, (hcomp j j1 hj (hcwf g j j1 hrj hmj1)).resolve_right hnz1]
              · simp [hrj]), finSumR_ite_eq]
          dsimp only [f]; simp [hmj1, hnz1]
      by_cases hgg : g = g₀
      · subst hgg; dsimp only [mpMax']; simp only [↓reduceIte]
        rw [hpick j₀ hmp0 hnz0]; exact le_refl _
      · dsimp only [mpMax']; simp only [hgg, ↓reduceIte]
        obtain ⟨j1, hmp1, hnz1⟩ := hcons.2.2 g hg
        rw [hpick j1 hmp1 hnz1]; exact ofRat_le (r_sub_le (hmp g hg j1 hmp1) Rat.le_refl)
    · simp [hg, ofRat_zero, af_sub_self, le_refl]
  have hwd' : ofRat (R := R)
      (pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax' mode.cap θ μ) ≤
      pwqL0ObjR P ch lam0 β := by
    unfold pwqCompNodeDualBound pwqCompTopKExcess
    rw [ofRat_sub, ofRat_sub, ofRat_add, ofRat_add, ofRat_add]
    exact pwq_combine_dual_R
      (pwq_l0_cached_base_R P ch lam0 C ν mpActive hValid θ hDual hC hβ hcons)
      (pwq_mu_decomp_R (R := R) lam0 C ν mpActive hwf mode.cap hμ hcons hcap)
      (pwq_comp_undec_bound_R (R := R) compId lam0 C ν clG μ hcomp
        (fun c => ⟨(hcl c).1, fun j hcj hu _ => (hcl c).2 j hcj hu⟩)) hmpB'
  have hmpDiff :
      (finSum (fun g : Fin nMp => if mpActive g then max 0 (mpMax g - μ) else 0) -
        pwqMustPickBonus mpActive mpMax μ) -
      (finSum (fun g : Fin nMp => if mpActive g then max 0 (mpMax' g - μ) else 0) -
        pwqMustPickBonus mpActive mpMax' μ) = mpMax g₀ - (C j₀ - lam0 j₀) := by
    unfold pwqMustPickBonus; rw [← finSum_sub, ← finSum_sub, ← finSum_sub]
    rw [finSum_congr (g := fun g => if g = g₀ then mpMax g₀ - (C j₀ - lam0 j₀) else 0) (fun g => by
      by_cases hg : mpActive g = true
      · simp only [hg, ↓reduceIte, r_max_sub_max]; dsimp only [mpMax']
        by_cases hgg : g = g₀
        · subst hgg; simp only [↓reduceIte]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show mpMax g + -μ + (-(C j₀) + lam0 j₀ + μ) =
                mpMax g + (-(C j₀) + lam0 j₀) + (-μ + μ) by ac_rfl,
            Rat.neg_add_cancel, Rat.add_zero]
        · simp [hgg, Rat.sub_self]
      · have hne : g ≠ g₀ := fun h => hg (h ▸ hg0)
        simp [hg, hne, Rat.sub_self]), finSum_ite_eq]
  have hlift : pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax' mode.cap θ μ =
      pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax mode.cap θ μ +
        (mpMax g₀ - (C j₀ - lam0 j₀)) := by
    unfold pwqCompNodeDualBound pwqCompTopKExcess
    refine r_sub_replace_diff _ _ _ _ ?_
    rw [r_sub_four_cancel, Rat.sub_self, Rat.zero_add, hmpDiff]
  rw [hlift] at hwd'; exact pwq_contra_gap_R hGap hObj hwd' hscr

/-- **Headline Theorem 4d (`ℚ`, `MP_DOM0` under `COMP_DISTINCT`):** -/
public theorem pwq_l0_screen_mp_dom0_sound
    (hHyp : PwqCompDualHyp P ch compId lam0 C ν mpActive clG mpMax θ μ)
    (hGap : P_cut - pwqCompNodeDualBound P ch lam0 C ν mpActive clG mpMax mode.cap θ μ ≤ G)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcard : CardFeas mode β)
    (hcomp : CompDisjointFeas compId β) (hcons : PwqNodeConsistent ν mpActive β)
    (hObj : pwqL0Obj P ch lam0 β ≤ P_cut)
    (g₀ : Fin nMp) (hg0 : mpActive g₀ = true) (j₀ : Fin P.p) (hmp0 : ν j₀ = .mustPick g₀)
    (hscr : G < mpMax g₀ - (C j₀ - lam0 j₀)) : β j₀ = 0 :=
  pwq_l0_screen_mp_dom0_sound_R (R := Rat) P ch compId lam0 C ν mpActive clG mpMax mode θ hHyp
    hGap ((P.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ)
    ((L0BwenProb.cardFeasR_ofRat_iff (R := Rat) mode β).mpr hcard) hcomp hcons
    (by rw [pwqL0ObjR_rat_eq]; exact hObj) g₀ hg0 j₀ hmp0 hscr

end ScreenThms

end WeakDualityAndScreening

/-! ## 3. Top-`M` Rashomon Pool Soundness & Universal `ℚ^p → R^p` Lifts -/

/-- Valid sorted pairwise-distinct Top-`M` pool for `pwqL0Obj` (reusing `TopMPool`). -/
@[expose] public def PwqTopMPoolValid (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (mode : CardMode) (M : Nat) (pool : TopMPool P.p) : Prop :=
  pool.len ≤ M ∧
  (∀ a : Nat, a < pool.len →
    P.BoxFeas (pool.beta a) ∧ CardFeas mode (pool.beta a) ∧
    pwqL0Obj P ch lam0 (pool.beta a) ≤ pool.pHi a) ∧
  (∀ a b : Nat, a < pool.len → b < pool.len → a ≠ b → ¬ suppEq (pool.beta a) (pool.beta b)) ∧
  (∀ a b : Nat, a ≤ b → b < pool.len → pool.pHi a ≤ pool.pHi b)
/-- 3-clause single-pass Top-`M` Rashomon invariant for `pwqL0Obj`. -/
@[expose] public def PwqTopMPoolInv (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (mode : CardMode) (M : Nat) (pool : TopMPool P.p) (tol : Rat)
    (stack : List (Fin P.p → NodeState)) : Prop :=
  PwqTopMPoolValid P ch lam0 mode M pool ∧
    ∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β →
      (∃ a : Nat, a < pool.len ∧ suppEq β (pool.beta a) ∧
        pool.pHi a - pwqL0Obj P ch lam0 β ≤ tol) ∨
      (∃ ν ∈ stack, Consistent ν β) ∨
      (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - pwqL0Obj P ch lam0 β ≤ tol)
/-- Valid Top-`M` pool for `pwqL0Obj` with minimum-effect non-degeneracy `MinEffectFeas δ_min`. -/
@[expose] public def PwqTopMMinEffectPoolValid (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) (mode : CardMode) (δ_min : Rat) (M : Nat) (pool : TopMPool P.p) : Prop :=
  PwqTopMPoolValid P ch lam0 mode M pool ∧
    ∀ a : Nat, a < pool.len → MinEffectFeas δ_min (pool.beta a)
/-- 3-clause single-pass minimum-effect Top-`M` Rashomon invariant for `pwqL0Obj`. -/
@[expose] public def PwqTopMMinEffectPoolInv (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) (mode : CardMode) (δ_min : Rat) (M : Nat) (pool : TopMPool P.p)
    (tol : Rat) (stack : List (Fin P.p → NodeState)) : Prop :=
  PwqTopMMinEffectPoolValid P ch lam0 mode δ_min M pool ∧
    ∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β → MinEffectFeas δ_min β →
      (∃ a : Nat, a < pool.len ∧ suppEq β (pool.beta a) ∧
        pool.pHi a - pwqL0Obj P ch lam0 β ≤ tol) ∨
      (∃ ν ∈ stack, Consistent ν β) ∨
      (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - pwqL0Obj P ch lam0 β ≤ tol)

section TopMRashomon
private theorem pwq_fin_pigeonhole_lt {M k : Nat} (hlt : k < M) (g : Fin M → Fin k) :
    ∃ i j : Fin M, i ≠ j ∧ g i = g j := by
  induction k generalizing M with
  | zero => exact Fin.elim0 (g ⟨0, hlt⟩)
  | succ k ih =>
    by_cases hex : ∃ i : Fin M, (g i).val = k
    · rcases hex with ⟨i0, hi0⟩
      by_cases hex2 : ∃ j : Fin M, j ≠ i0 ∧ (g j).val = k
      · rcases hex2 with ⟨j0, hjne, hj0⟩
        exact ⟨i0, j0, fun h => hjne h.symm, Fin.ext (hi0.trans hj0.symm)⟩
      · have hMpos : 1 ≤ M := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
        have hM2 : k < M - 1 := Nat.lt_of_succ_lt_succ ((Nat.sub_add_cancel hMpos).symm ▸ hlt)
        let skip : Fin (M - 1) → Fin M := fun t =>
          if ht : t.val < i0.val then ⟨t.val, Nat.lt_trans ht i0.isLt⟩
          else ⟨t.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ t.isLt)
            (Nat.le_of_eq (Nat.sub_add_cancel hMpos))⟩
        have hskip_ne : ∀ t : Fin (M - 1), skip t ≠ i0 := fun t heq => by
          dsimp only [skip] at heq; by_cases ht : t.val < i0.val
          · simp only [ht, ↓reduceDIte] at heq
            exact Nat.ne_of_lt ht (by simpa using congrArg Fin.val heq)
          · simp only [ht, ↓reduceDIte] at heq
            have hv : t.val + 1 = i0.val := by simpa using congrArg Fin.val heq
            exact Nat.not_lt.mpr (Nat.le_of_not_lt ht) (hv ▸ Nat.lt_succ_self t.val)
        have hskip_inj : ∀ t₁ t₂ : Fin (M - 1), skip t₁ = skip t₂ → t₁ = t₂ := fun t₁ t₂ heq => by
          dsimp only [skip] at heq
          by_cases h1 : t₁.val < i0.val <;> by_cases h2 : t₂.val < i0.val <;>
            simp only [h1, h2, ↓reduceDIte] at heq
          · exact Fin.ext (by simpa using congrArg Fin.val heq)
          · have hv : t₁.val = t₂.val + 1 := by simpa using congrArg Fin.val heq
            rw [hv] at h1; exact False.elim (h2 (Nat.lt_of_succ_lt h1))
          · have hv : t₁.val + 1 = t₂.val := by simpa using congrArg Fin.val heq
            rw [← hv] at h2; exact False.elim (h1 (Nat.lt_of_succ_lt h2))
          · exact Fin.ext (Nat.succ.inj (by simpa using congrArg Fin.val heq))
        let g' : Fin (M - 1) → Fin k := fun t =>
          ⟨(g (skip t)).val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (g (skip t)).isLt)
            (fun h => hex2 ⟨skip t, hskip_ne t, h⟩)⟩
        rcases ih hM2 g' with ⟨t₁, t₂, htne, hgeq⟩
        have hv := congrArg Fin.val hgeq
        exact ⟨skip t₁, skip t₂, fun h => htne (hskip_inj t₁ t₂ h), Fin.ext hv⟩
    · let g' : Fin M → Fin k := fun i =>
        ⟨(g i).val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (g i).isLt) (fun h => hex ⟨i, h⟩)⟩
      rcases ih (Nat.lt_trans (Nat.lt_succ_self k) hlt) g' with ⟨i, j, hij, hgeq⟩
      have hv := congrArg Fin.val hgeq
      exact ⟨i, j, hij, Fin.ext hv⟩
private theorem pwq_topm_empty_core {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p} {tol : Rat}
    (Extra : RVec P.p → Prop) (hval : PwqTopMPoolValid P ch lam0 mode M pool)
    (hcov : ∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β → Extra β →
      (∃ a : Nat, a < pool.len ∧ suppEq β (pool.beta a) ∧
        pool.pHi a - pwqL0Obj P ch lam0 β ≤ tol) ∨
      (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - pwqL0Obj P ch lam0 β ≤ tol)) :
    (∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β → Extra β →
      (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
      pool.len = M ∧ 0 < M ∧
        pool.pHi (M - 1) - pwqL0Obj P ch lam0 β ≤ tol ∧
        pwqL0Obj P ch lam0 (pool.beta (M - 1)) - pwqL0Obj P ch lam0 β ≤ tol) ∧
    (∀ a : Nat, a < pool.len → ∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β → Extra β →
      suppEq β (pool.beta a) →
      pool.pHi a - pwqL0Obj P ch lam0 β ≤ tol ∧
        pwqL0Obj P ch lam0 (pool.beta a) - pwqL0Obj P ch lam0 β ≤ tol) ∧
    (∀ f : Fin M → RVec P.p,
      (∀ i : Fin M, P.BoxFeas (f i) ∧ CardFeas mode (f i) ∧ Extra (f i)) →
      (∀ i j : Fin M, i ≠ j → ¬ suppEq (f i) (f j)) → pool.len = M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ hmode hex hnot
    rcases hcov β hβ hmode hex with ⟨a, ha, hs, _⟩ | ⟨hfull, hMpos, hcut⟩
    · exact False.elim (hnot a ha hs)
    · have hobj := (hval.2.1 (M - 1) (by rw [hfull]; exact Nat.sub_lt hMpos Nat.zero_lt_one)).2.2
      exact ⟨hfull, hMpos, hcut, r_sub_le_trans hobj Rat.le_refl hcut⟩
  · intro a ha β hβ hmode hex hsupp
    have hobj_a := (hval.2.1 a ha).2.2
    rcases hcov β hβ hmode hex with ⟨b, hb, hsb, hgap⟩ | ⟨hfull, hMpos, hcut⟩
    · have hab : a = b := Classical.byContradiction fun hne =>
        hval.2.2.1 a b ha hb hne (suppEq_trans (suppEq_symm hsupp) hsb)
      subst hab; exact ⟨hgap, r_sub_le_trans hobj_a Rat.le_refl hgap⟩
    · have hsort := hval.2.2.2 a (M - 1) (Nat.le_sub_one_of_lt (hfull ▸ ha))
        (by rw [hfull]; exact Nat.sub_lt hMpos Nat.zero_lt_one)
      have hgap := r_sub_le_trans hsort Rat.le_refl hcut
      exact ⟨hgap, r_sub_le_trans hobj_a Rat.le_refl hgap⟩
  · intro f hf hdistinct
    by_cases heq : pool.len = M
    · exact heq
    · exfalso
      have hlt : pool.len < M := Nat.lt_of_le_of_ne hval.1 heq
      have hmap : ∀ i : Fin M, ∃ a : Fin pool.len, suppEq (f i) (pool.beta a.val) := fun i => by
        rcases hcov (f i) (hf i).1 (hf i).2.1 (hf i).2.2 with ⟨a, ha, hs, _⟩ | ⟨hfull, _, _⟩
        · exact ⟨⟨a, ha⟩, hs⟩
        · exact absurd hfull heq
      let g : Fin M → Fin pool.len := fun i => Classical.choose (hmap i)
      have hg : ∀ i : Fin M, suppEq (f i) (pool.beta (g i).val) :=
        fun i => Classical.choose_spec (hmap i)
      rcases pwq_fin_pigeonhole_lt hlt g with ⟨i, j, hij, hgeq⟩
      have hfi := hg i; rw [hgeq] at hfi
      exact hdistinct i j hij (suppEq_trans hfi (suppEq_symm (hg j)))

/-- Initial empty pool + root stack satisfies `PwqTopMPoolInv`. -/
public theorem pwq_topm_init (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (mode : CardMode) (M : Nat) (tol : Rat) :
    PwqTopMPoolInv P ch lam0 mode M TopMPool.empty tol [fun _ => .undec] :=
  ⟨⟨Nat.zero_le M, fun _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ _ h => (by cases h)⟩,
   fun β _ _ => Or.inr (Or.inl ⟨fun _ => .undec, by simp, consistent_all_undec β⟩)⟩

/-- Top-`M` dual pruning under `pwqNodeDualBound` preserves `PwqTopMPoolInv`. -/
public theorem pwq_topm_prune {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 C : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p} {tol μ U_M : Rat}
    {ν : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hinv : PwqTopMPoolInv P ch lam0 mode M pool tol (ν :: rest))
    (hthresh : poolThreshold M pool = some U_M) (θ : RVec P.n)
    (hHyp : PwqDualHyp P ch lam0 C (fun j => (ν j).toPwq) (fun g : Fin 0 => Fin.elim0 g)
      (fun g : Fin 0 => Fin.elim0 g) θ μ)
    (hprune : U_M - pwqNodeDualBound P ch lam0 C (fun j => (ν j).toPwq)
      (fun g : Fin 0 => Fin.elim0 g) (fun g : Fin 0 => Fin.elim0 g) mode.cap θ μ ≤ tol) :
    PwqTopMPoolInv P ch lam0 mode M pool tol rest := by
  have ⟨hMpos, hge, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
  have hfull : pool.len = M := Nat.le_antisymm hinv.1.1 hge
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · have hcons' : PwqNodeConsistent (fun j => (b j).toPwq) (fun g : Fin 0 => Fin.elim0 g) β :=
        ⟨fun j h0 => (hcons j).1 (by cases hs : b j <;> simp [NodeState.toPwq, hs] at h0 ⊢),
         fun j h1 => (hcons j).2 (by cases hs : b j <;> simp [NodeState.toPwq, hs] at h1 ⊢),
         fun g => Fin.elim0 g⟩
      have hw := pwq_l0_weak_duality P ch lam0 C (fun j => (b j).toPwq)
        (fun g => Fin.elim0 g) (fun g => Fin.elim0 g) mode θ hHyp hβ hmode hcons'
      exact Or.inr (Or.inr ⟨hfull, hMpos, hUeq ▸ r_sub_le_trans Rat.le_refl hw hprune⟩)
    · exact Or.inr (Or.inl ⟨b, hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- **Headline Theorem 5a (`ℚ`) — Top-`M` Rashomon Pool Global Optimality & Completeness:** -/
public theorem pwq_topm_rashomon_sound {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {mode : CardMode} {M : Nat} {pool : TopMPool P.p} {tol : Rat}
    (hinv : PwqTopMPoolInv P ch lam0 mode M pool tol []) :
    PwqTopMPoolValid P ch lam0 mode M pool ∧
    (∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β →
      (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
      pool.len = M ∧ 0 < M ∧
        pool.pHi (M - 1) - pwqL0Obj P ch lam0 β ≤ tol ∧
        pwqL0Obj P ch lam0 (pool.beta (M - 1)) - pwqL0Obj P ch lam0 β ≤ tol) ∧
    (∀ a : Nat, a < pool.len → ∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β →
      suppEq β (pool.beta a) →
      pool.pHi a - pwqL0Obj P ch lam0 β ≤ tol ∧
        pwqL0Obj P ch lam0 (pool.beta a) - pwqL0Obj P ch lam0 β ≤ tol) ∧
    (∀ f : Fin M → RVec P.p,
      (∀ i : Fin M, P.BoxFeas (f i) ∧ CardFeas mode (f i)) →
      (∀ i j : Fin M, i ≠ j → ¬ suppEq (f i) (f j)) → pool.len = M) := by
  have hc := pwq_topm_empty_core (fun _ => True) hinv.1 fun β hβ hm _ => by
    rcases hinv.2 β hβ hm with h1 | ⟨_, hmem, _⟩ | h3
    · exact Or.inl h1
    · simp at hmem
    · exact Or.inr h3
  exact ⟨hinv.1, fun β hβ hm => hc.1 β hβ hm trivial,
    fun a ha β hβ hm => hc.2.1 a ha β hβ hm trivial,
    fun f hf => hc.2.2 f (fun i => ⟨(hf i).1, (hf i).2, trivial⟩)⟩

/-- **Headline Theorem 5b (`ℚ`) — Minimum-Effect Top-`M` Rashomon Optimality & Completeness:** -/
public theorem pwq_topm_min_effect_rashomon_sound {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {mode : CardMode} {δ_min : Rat} (hδ : 0 < δ_min)
    {M : Nat} {pool : TopMPool P.p} {tol : Rat}
    (hinv : PwqTopMMinEffectPoolInv P ch lam0 mode δ_min M pool tol []) :
    PwqTopMMinEffectPoolValid P ch lam0 mode δ_min M pool ∧
    (∀ a b : Nat, a < pool.len → b < pool.len → a ≠ b →
      ∃ j : Fin P.p, δ_min ≤ (pool.beta a j - pool.beta b j).abs) ∧
    (∀ a : Nat, a < pool.len →
      (supportCount (pool.beta a) : Rat) * δ_min ≤ l1Norm (pool.beta a) ∧
      (supportCount (pool.beta a) : Rat) * ratSq δ_min ≤ normSq (pool.beta a)) ∧
    (∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β → MinEffectFeas δ_min β →
      (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
      pool.len = M ∧ 0 < M ∧
        pool.pHi (M - 1) - pwqL0Obj P ch lam0 β ≤ tol ∧
        pwqL0Obj P ch lam0 (pool.beta (M - 1)) - pwqL0Obj P ch lam0 β ≤ tol) ∧
    (∀ a : Nat, a < pool.len →
      ∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β → MinEffectFeas δ_min β →
      suppEq β (pool.beta a) →
      pool.pHi a - pwqL0Obj P ch lam0 β ≤ tol ∧
        pwqL0Obj P ch lam0 (pool.beta a) - pwqL0Obj P ch lam0 β ≤ tol) ∧
    (∀ f : Fin M → RVec P.p,
      (∀ i : Fin M, P.BoxFeas (f i) ∧ CardFeas mode (f i) ∧ MinEffectFeas δ_min (f i)) →
      (∀ i j : Fin M, i ≠ j → ¬ suppEq (f i) (f j)) → pool.len = M) := by
  have hnd := l0_topm_nondeg_min_effect (p := P.p) hδ
  have hc := pwq_topm_empty_core (MinEffectFeas δ_min) hinv.1.1 fun β hβ hm hme => by
    rcases hinv.2 β hβ hm hme with h1 | ⟨_, hmem, _⟩ | h3
    · exact Or.inl h1
    · simp at hmem
    · exact Or.inr h3
  exact ⟨hinv.1, fun a b ha hb hne =>
      hnd.1 _ _ (hinv.1.2 a ha) (hinv.1.2 b hb) (hinv.1.1.2.2.1 a b ha hb hne),
    fun a ha => hnd.2 _ (hinv.1.2 a ha), hc.1, hc.2.1, hc.2.2⟩

end TopMRashomon

/-! ## 4. Nonnegative `PWQ` Primal-Sphere Bound Tightening (`OP_PWQ_OBBT`) -/

section PwqPrimalObbt

variable {R : Type u} [ArchimedeanField R]
private theorem finSumR_mul_finSumR {n : Nat} (a b : Fin n → R) :
    finSumR a * finSumR b = finSumR (fun i => finSumR (fun k => a i * b k)) := by
  rw [finSumR_congr (g := fun i => a i * finSumR b) (fun i => (finSumR_mul_left (a i) b))]
  rw [mul_comm, ← finSumR_mul_left]; exact finSumR_congr fun i => mul_comm _ _

/-- **Zero-`sqrt` Weighted Cauchy–Schwarz (`[ArchimedeanField R]`):**
For `w_i ≥ 0`, `(∑ w_i u_i v_i)^2 ≤ (∑ w_i u_i^2) * (∑ w_i v_i^2)` via Lagrange's identity
`∑_i ∑_k w_i w_k (u_i v_k - u_k v_i)^2 ≥ 0`. -/
public theorem weighted_cauchy_schwarz_sqR {n : Nat} (w u v : Fin n → R)
    (hw : ∀ i : Fin n, 0 ≤ w i) :
    sqR (finSumR fun i => w i * u i * v i) ≤
      (finSumR fun i => w i * sqR (u i)) * (finSumR fun i => w i * sqR (v i)) := by
  have hnn : (0 : R) ≤ finSumR (fun i => finSumR (fun k =>
      w i * w k * sqR (u i * v k - u k * v i))) :=
    finSumR_nonneg fun i => finSumR_nonneg fun k =>
      mul_nonneg (mul_nonneg (hw i) (hw k)) (sq_nonneg _)
  have hexp : ∀ i k : Fin n, w i * w k * sqR (u i * v k - u k * v i) =
      (w i * sqR (u i)) * (w k * sqR (v k)) + (w i * sqR (v i)) * (w k * sqR (u k)) -
        ofRat 2 * ((w i * u i * v i) * (w k * u k * v k)) := fun i k => by
    unfold sqR; rw [af_sub_mul, af_mul_sub, af_mul_sub, af_two_mul]
    simp only [sub_eq_add_neg, af_neg_add, af_neg_neg, left_distrib, mul_neg]; ac_rfl
  have hsum : finSumR (fun i => finSumR (fun k => w i * w k * sqR (u i * v k - u k * v i))) =
      ofRat 2 * ((finSumR fun i => w i * sqR (u i)) * (finSumR fun i => w i * sqR (v i)) -
        sqR (finSumR fun i => w i * u i * v i)) := by
    rw [finSumR_congr (fun i => finSumR_congr (fun k => hexp i k))]
    rw [finSumR_congr (fun i => finSumR_sub _ _), finSumR_sub,
      finSumR_congr (fun i => finSumR_add _ _), finSumR_add,
      ← finSumR_mul_finSumR, ← finSumR_mul_finSumR,
      finSumR_congr (fun i => finSumR_mul_left (ofRat 2) _), finSumR_mul_left,
      ← finSumR_mul_finSumR, af_mul_sub,
      af_two_mul ((finSumR fun i => w i * sqR (u i)) * finSumR fun i => w i * sqR (v i)),
      mul_comm (finSumR fun i => w i * sqR (v i)) (finSumR fun i => w i * sqR (u i))]
    unfold sqR; rfl
  rw [hsum] at hnn
  have hdiff : (0 : R) ≤ (finSumR fun i => w i * sqR (u i)) * (finSumR fun i => w i * sqR (v i)) -
      sqR (finSumR fun i => w i * u i * v i) := by
    have hm := mul_le_mul_of_nonneg_left hnn (le_of_lt (ofRat_half_pos (R := R)))
    rwa [mul_zero, ← mul_assoc, af_half_two, one_mul] at hm
  exact af_le_of_sub_nn hdiff

/-- **Negative-Residual Weighted Quadratic Energy Bound (`[ArchimedeanField R]`):**
When `∀ i, 0 < ch.wNeg i → ch.dLo i = none`, any `β` with `pwqL0ObjR P ch lam0 β ≤ P_cut`
satisfies `∑_i wNeg_i * [(X β)_i - y_i]_+^2 ≤ 2 * P_cut`. -/
public theorem pwq_neg_quad_energy_le_R (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (hValid : PwqValidChannels ch) (hUnbNeg : ∀ i : Fin P.n, 0 < ch.wNeg i → ch.dLo i = none)
    (hlam0 : ∀ j : Fin P.p, 0 ≤ lam0 j) {β : Fin P.p → R} {P_cut : R}
    (hObj : pwqL0ObjR P ch lam0 β ≤ P_cut) :
    finSumR (fun i : Fin P.n => ofRat (ch.wNeg i) * sqR (posPartR (P.matVecR β i - ofRat (P.y i))))
      ≤ ofRat 2 * P_cut := by
  classical
  have hpen_nn : (0 : R) ≤ finSumR (fun j : Fin P.p =>
      P.penCoordR j (β j) + if β j = 0 then (0 : R) else ofRat (lam0 j)) :=
    finSumR_nonneg fun j => by
      have hp : (0 : R) ≤ P.penCoordR j (β j) := by
        unfold UnifiedProb.penCoordR
        have hnp : (0 : R) ≤ negPartR (β j) := by
          rw [af_negPartR_eq_posPartR_neg]; exact af_posPartR_nn _
        exact af_an (af_an (mul_nonneg (ofRat_nonneg (P.hlamPos j)) (af_posPartR_nn _))
          (mul_nonneg (ofRat_nonneg (P.hlamNeg j)) hnp))
          (mul_nonneg (ofRat_nonneg (rat_div_nonneg (P.hrho j) (by decide))) (sq_nonneg _))
      have hl : (0 : R) ≤ if β j = 0 then (0 : R) else ofRat (lam0 j) := by
        split
        · exact le_refl 0
        · exact ofRat_nonneg (hlam0 j)
      exact af_an hp hl
  have hfit_le : pwqDataFitR ch (P.resR β) ≤ P_cut :=
    le_trans (af_le_add_r hpen_nn) hObj
  have hhalf : ofRat (1 / 2) * finSumR (fun i : Fin P.n =>
      ofRat (ch.wNeg i) * sqR (posPartR (P.matVecR β i - ofRat (P.y i)))) ≤
      pwqDataFitR ch (P.resR β) := by
    rw [← finSumR_mul_left]; unfold pwqDataFitR; refine finSumR_le fun i => ?_
    have hpos_eq : posPartR (P.matVecR β i - ofRat (P.y i)) = negPartR (P.resR β i) := by
      rw [af_negPartR_eq_posPartR_neg]; unfold UnifiedProb.resR; rw [af_neg_sub]
    rw [hpos_eq, ← mul_assoc]
    by_cases hr : 0 ≤ P.resR β i
    · have hnp0 : negPartR (P.resR β i) = 0 := by
        unfold negPartR; by_cases hle : P.resR β i ≤ 0
        · simp [le_antisymm hle hr, af_neg_zero]
        · simp [hle]
      rw [hnp0]; unfold sqR; simp only [mul_zero]; exact pwqPointLossR_nonneg (hValid i) _
    · have hrle : P.resR β i ≤ 0 := le_of_lt (af_lt_of_not_le hr)
      have hnp : negPartR (P.resR β i) = -P.resR β i := by unfold negPartR; simp [hrle]
      rw [hnp]; unfold pwqPointLossR pwqHalfLossR; simp only [hr, ↓reduceIte]
      by_cases hw0 : ch.wNeg i = 0
      · simp [hw0, ofRat_zero, mul_zero, zero_mul, le_refl]
      · have hwPos : 0 < ch.wNeg i := r_lt_of_not_le fun h => hw0 (Rat.le_antisymm h (hValid i).2.1)
        simp [hw0, hUnbNeg i hwPos, le_refl]
  have hm := mul_le_mul_of_nonneg_left (le_trans hhalf hfit_le) (le_of_lt (ofRat_two_pos (R := R)))
  rwa [← mul_assoc, af_two_half, one_mul] at hm

/-- Nonnegative `PWQ` primal-sphere OBBT problem hypotheses (`X ≥ 0`, `lam0 ≥ 0`, unbounded
negative-residual quadratics `wNeg i > 0 → dLo i = none`). -/
@[expose] public def PwqNonnegObbtHyp (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) : Prop :=
  PwqValidChannels ch ∧ (∀ i : Fin P.n, 0 < ch.wNeg i → ch.dLo i = none) ∧
  (∀ k : Fin P.p, 0 ≤ lam0 k) ∧ (∀ i k, 0 ≤ P.X i k)

/-- **General Nonnegative Witness `PWQ` Primal-Sphere `OBBT` (`[ArchimedeanField R]`):** -/
public theorem pwq_primal_obbt_witness_sound_R (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) (u : Fin P.n → R) (j : Fin P.p) {P_cut aLo aHi bHi rad : R}
    (hObbt : PwqNonnegObbtHyp P ch lam0) (hu : ∀ i, 0 ≤ u i)
    {β : Fin P.p → R} (hβnn : ∀ k, (0 : R) ≤ β k) (hObj : pwqL0ObjR P ch lam0 β ≤ P_cut)
    (haLoPos : 0 < aLo) (haLo : aLo ≤ finSumR fun i => ofRat (ch.wNeg i) * u i * ofRat (P.X i j))
    (haHi : finSumR (fun i => ofRat (ch.wNeg i) * sqR (u i)) ≤ aHi)
    (hbHi : finSumR (fun i => ofRat (ch.wNeg i) * u i * ofRat (P.y i)) ≤ bHi)
    (hrad0 : 0 ≤ rad) (hrad : ofRat 2 * P_cut * aHi ≤ sqR rad) : β j ≤ (bHi + rad) / aLo := by
  rcases hObbt with ⟨hValid, hUnbNeg, hlam0, hX⟩
  let e : Fin P.n → R := fun i => posPartR (P.matVecR β i - ofRat (P.y i))
  have he_en := pwq_neg_quad_energy_le_R P ch lam0 hValid hUnbNeg hlam0 hObj
  have hcs := weighted_cauchy_schwarz_sqR (fun i => ofRat (ch.wNeg i)) u e
    (fun i => ofRat_nonneg (hValid i).2.1)
  have hu2_nn : (0 : R) ≤ finSumR (fun i => ofRat (ch.wNeg i) * sqR (u i)) :=
    finSumR_nonneg fun i => mul_nonneg (ofRat_nonneg (hValid i).2.1) (sq_nonneg _)
  have he2_nn : (0 : R) ≤ finSumR (fun i => ofRat (ch.wNeg i) * sqR (e i)) :=
    finSumR_nonneg fun i => mul_nonneg (ofRat_nonneg (hValid i).2.1) (sq_nonneg _)
  have hdot_e : finSumR (fun i => ofRat (ch.wNeg i) * u i * e i) ≤ rad :=
    le_of_sqR_le hrad0 (le_trans hcs (le_trans (mul_le_mul_of_nonneg_right haHi he2_nn)
      (le_trans (mul_le_mul_of_nonneg_left he_en (le_trans hu2_nn haHi))
        (by rw [mul_comm aHi]; exact hrad))))
  have hsub_le : finSumR (fun i => ofRat (ch.wNeg i) * u i * P.matVecR β i) -
      finSumR (fun i => ofRat (ch.wNeg i) * u i * ofRat (P.y i)) ≤ rad := by
    rw [← finSumR_sub]; refine le_trans (finSumR_le fun i => ?_) hdot_e
    rw [← af_mul_sub]
    exact mul_le_mul_of_nonneg_left (af_le_posPartR _)
      (mul_nonneg (ofRat_nonneg (hValid i).2.1) (hu i))
  have huxβ : finSumR (fun i => ofRat (ch.wNeg i) * u i * P.matVecR β i) ≤ bHi + rad := by
    have h1 := af_sub_le_iff.mp hsub_le; rw [add_comm] at h1
    exact le_trans h1 (add_le_add_right hbHi rad)
  have hge : finSumR (fun i => ofRat (ch.wNeg i) * u i * ofRat (P.X i j)) * β j ≤
      finSumR (fun i => ofRat (ch.wNeg i) * u i * P.matVecR β i) := by
    rw [mul_comm, ← finSumR_mul_left]; refine finSumR_le fun i => ?_
    have hterm : ofRat (P.X i j) * β j ≤ P.matVecR β i :=
      finSumR_le_of_nonneg_single (fun k => mul_nonneg (ofRat_nonneg (hX i k)) (hβnn k)) j
    rw [show β j * (ofRat (ch.wNeg i) * u i * ofRat (P.X i j)) =
        (ofRat (ch.wNeg i) * u i) * (ofRat (P.X i j) * β j) by ac_rfl]
    exact mul_le_mul_of_nonneg_left hterm (mul_nonneg (ofRat_nonneg (hValid i).2.1) (hu i))
  exact (le_div_iff haLoPos).mpr (by
    rw [mul_comm]; exact le_trans (mul_le_mul_of_nonneg_right haLo (hβnn j)) (le_trans hge huxβ))

/-- **Headline Theorem 6 (`[ArchimedeanField R]`) — Nonnegative `PWQ` Primal-Sphere `OBBT`:** -/
public theorem pwq_primal_obbt_sound_R (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (j : Fin P.p) {P_cut aLo aHi bHi rad : R} (hObbt : PwqNonnegObbtHyp P ch lam0)
    {β : Fin P.p → R} (hβnn : ∀ k, (0 : R) ≤ β k) (hObj : pwqL0ObjR P ch lam0 β ≤ P_cut)
    (haLoPos : 0 < aLo) (haLo : aLo ≤ finSumR fun i => ofRat (ch.wNeg i) * sqR (ofRat (P.X i j)))
    (haHi : finSumR (fun i => ofRat (ch.wNeg i) * sqR (ofRat (P.X i j))) ≤ aHi)
    (hbHi : finSumR (fun i => ofRat (ch.wNeg i) * ofRat (P.X i j) * ofRat (P.y i)) ≤ bHi)
    (hrad0 : 0 ≤ rad) (hrad : ofRat 2 * P_cut * aHi ≤ sqR rad) : β j ≤ (bHi + rad) / aLo :=
  pwq_primal_obbt_witness_sound_R P ch lam0 (fun i => ofRat (P.X i j)) j hObbt
    (fun i => ofRat_nonneg (hObbt.2.2.2 i j)) hβnn hObj haLoPos
    (by rwa [finSumR_congr (g := fun i => ofRat (ch.wNeg i) * sqR (ofRat (P.X i j)))
      (fun i => by unfold sqR; ac_rfl)]) haHi hbHi hrad0 hrad

/-- **Headline Theorem 6 (`ℚ`) — Nonnegative `PWQ` Primal-Sphere `OBBT`:** -/
public theorem pwq_primal_obbt_sound (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (j : Fin P.p) {P_cut aLo aHi bHi rad : Rat} (hObbt : PwqNonnegObbtHyp P ch lam0)
    {β : RVec P.p} (hβnn : ∀ k, 0 ≤ β k) (hObj : pwqL0Obj P ch lam0 β ≤ P_cut)
    (haLoPos : 0 < aLo) (haLo : aLo ≤ finSum fun i => ch.wNeg i * ratSq (P.X i j))
    (haHi : finSum (fun i => ch.wNeg i * ratSq (P.X i j)) ≤ aHi)
    (hbHi : finSum (fun i => ch.wNeg i * P.X i j * P.y i) ≤ bHi)
    (hrad0 : 0 ≤ rad) (hrad : 2 * P_cut * aHi ≤ ratSq rad) : β j ≤ (bHi + rad) / aLo :=
  pwq_primal_obbt_sound_R (R := Rat) P ch lam0 j hObbt hβnn
    (by rw [pwqL0ObjR_rat_eq]; exact hObj) haLoPos haLo haHi hbHi hrad0 hrad

/-- Nonnegative-`y` (`max 0 (y_i)`) corollary of `pwq_primal_obbt_sound_R`. -/
public theorem pwq_primal_obbt_pos_y_sound_R (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) (j : Fin P.p) {P_cut aLo aHi bHi rad : R} (hObbt : PwqNonnegObbtHyp P ch lam0)
    {β : Fin P.p → R} (hβnn : ∀ k, (0 : R) ≤ β k) (hObj : pwqL0ObjR P ch lam0 β ≤ P_cut)
    (haLoPos : 0 < aLo) (haLo : aLo ≤ finSumR fun i => ofRat (ch.wNeg i) * sqR (ofRat (P.X i j)))
    (haHi : finSumR (fun i => ofRat (ch.wNeg i) * sqR (ofRat (P.X i j))) ≤ aHi)
    (hbHi : finSumR (fun i => ofRat (ch.wNeg i) * ofRat (P.X i j) * ofRat (max 0 (P.y i))) ≤ bHi)
    (hrad0 : 0 ≤ rad) (hrad : ofRat 2 * P_cut * aHi ≤ sqR rad) : β j ≤ (bHi + rad) / aLo :=
  pwq_primal_obbt_sound_R P ch lam0 j hObbt hβnn hObj haLoPos haLo haHi
    (le_trans (finSumR_le fun i => mul_le_mul_of_nonneg_left (ofRat_le (r_max0_ge_r (P.y i)))
      (mul_nonneg (ofRat_nonneg (hObbt.1 i).2.1) (ofRat_nonneg (hObbt.2.2.2 i j)))) hbHi)
    hrad0 hrad

end PwqPrimalObbt

/-! ## 5. Outward-Rounded `iv64` Bridge Lemmas -/

section Iv64Bridges

/-- Outward-rounded quadratic branch bound: valid unconditionally for ALL `u ≥ 0` and ALL `cap`
(`none` or `some d`), since `pwqHalfLoss w cap u ≤ (1/2) * w * u^2`. -/
public theorem iv64_pwq_half_quad_hi_sound {w u u2Hi wu2Hi qHi : Rat} (cap : Option Rat)
    (hw : 0 ≤ w) (hu2 : u * u ≤ u2Hi) (hwu2 : w * u2Hi ≤ wu2Hi) (hq : (1 / 2) * wu2Hi ≤ qHi) :
    pwqHalfLoss w cap u ≤ qHi := by
  have h1 : pwqHalfLoss w cap u ≤ (1 / 2) * (w * ratSq u) := by
    have h := pwqHalfLossR_le_quad (R := Rat) (cap := cap) (u := u) hw
    have heq : pwqHalfLossR (R := Rat) w cap u = pwqHalfLoss w cap u :=
      pwqHalfLossR_ofRat (R := Rat) w cap u
    rw [heq] at h; change pwqHalfLoss w cap u ≤ (1 / 2) * w * ratSq u at h
    rwa [Rat.mul_assoc] at h
  have h2 : w * ratSq u ≤ wu2Hi := r_tr (Rat.mul_le_mul_of_nonneg_left hu2 hw) hwu2
  have hhalf_nn : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
  exact r_tr h1 (r_tr (Rat.mul_le_mul_of_nonneg_left h2 hhalf_nn) hq)

/-- Outward-rounded linear Huber branch bound matching `f64_sub_hi(f64_mul_hi(d, u),
f64_div_lo(f64_mul_lo(d, d), f64_mul_hi(2.0, w)))`, valid whenever `d ≤ w * u`. -/
public theorem iv64_pwq_half_lin_hi_sound {w d u duHi d2Lo twoWHi corrLo linHi : Rat}
    (hw : 0 < w) (_hd : 0 ≤ d) (hge : d ≤ w * u)
    (hdu : d * u ≤ duHi) (hd2 : d2Lo ≤ d * d) (h2w : 2 * w ≤ twoWHi)
    (hcorr : corrLo ≤ d2Lo / twoWHi) (hlin : duHi - corrLo ≤ linHi) :
    pwqHalfLoss w (some d) u ≤ linHi := by
  have hwne := r_ne_of_gt hw
  have h2wPos : (0 : Rat) < 2 * w := rat_mul_pos (by decide) hw
  have h2wHiPos : (0 : Rat) < twoWHi := r_lt_le h2wPos h2w
  have hcorr_le : corrLo ≤ ratSq d / (2 * w) := by
    have h1 : d2Lo / twoWHi ≤ ratSq d / twoWHi :=
      rat_div_le_div_of_nonneg_right hd2 h2wHiPos
    have h2 : ratSq d / twoWHi ≤ ratSq d / (2 * w) := by
      have hinv := rat_one_div_le_one_div h2wPos h2w
      have hm := Rat.mul_le_mul_of_nonneg_left hinv (ratSq_nonneg d)
      rwa [show ratSq d * (1 / twoWHi) = ratSq d / twoWHi by
            rw [Rat.div_def, Rat.one_mul, ← Rat.div_def],
           show ratSq d * (1 / (2 * w)) = ratSq d / (2 * w) by
            rw [Rat.div_def, Rat.one_mul, ← Rat.div_def]] at hm
    exact r_tr hcorr (r_tr h1 h2)
  have hlin_bd : d * u - ratSq d / (2 * w) ≤ linHi :=
    r_tr (r_sub_le hdu hcorr_le) hlin
  unfold pwqHalfLoss; simp only [hwne, ↓reduceIte]
  by_cases hle : w * u ≤ d
  · have heq : w * u = d := Rat.le_antisymm hle hge
    have hq_eq : (1 / 2) * w * ratSq u = d * u - ratSq d / (2 * w) := by
      have h : (1 / 2) * w * ratSq u - (d * u - ratSq d / (2 * w)) = ratSq (w * u - d) / (2 * w) :=
        pwq_quad_sub_lin_eq (R := Rat) hwne d u
      rw [heq, Rat.sub_self, show ratSq 0 = 0 by unfold ratSq; exact Rat.zero_mul 0,
        show (0 : Rat) / (2 * w) = 0 by rw [Rat.div_def, Rat.zero_mul]] at h
      have h1 := congrArg (· + (d * u - ratSq d / (2 * w))) h
      rwa [r_sub_add_cancel, Rat.zero_add] at h1
    simp only [hle, ↓reduceIte, hq_eq]; exact hlin_bd
  · simp only [hle, ↓reduceIte]; exact hlin_bd

/-- **`iv64` Bridge 1 (`iv64_pwq_point_f_hi_sound`, matching `pwq1_point_f_hi`):**
Certifies outward-rounded endpoint-max enclosure of `pwqPointLoss` on any interval
`[f64ValRat rLoB, f64ValRat rHiB]`, covering positive/negative residuals, zero-weight censoring,
quadratic upper bounds, and Huber linear upper bounds. -/
public theorem iv64_pwq_point_f_hi_sound {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi)
    (rLoB rHiB fLoB fHiB : BitVec 64) {r : Rat}
    (hlo : f64ValRat rLoB ≤ r) (hhi : r ≤ f64ValRat rHiB)
    (hfLo : pwqPointLoss wp wn dLo dHi (f64ValRat rLoB) ≤ f64ValRat fLoB)
    (hfHi : pwqPointLoss wp wn dLo dHi (f64ValRat rHiB) ≤ f64ValRat fHiB) :
    pwqPointLoss wp wn dLo dHi r ≤ max (f64ValRat fLoB) (f64ValRat fHiB) :=
  r_tr (pwqPointLoss_interval_le hv hlo hhi)
    (r_max_le (r_tr hfLo (L0BwenProb.rat_max_ge_left _ _))
      (r_tr hfHi (L0BwenProb.rat_max_ge_right _ _)))

/-- **`iv64` Bridge 2 (`iv64_pwq_point_conj_hi_sound`):**
Directly certifies `f64_div_hi(f64_mul_hi(th, th), f64_mul_lo(2.0, w))` for `pwqPointConj`! -/
public theorem iv64_pwq_point_conj_hi_sound {wp wn : Rat} (hwp : 0 ≤ wp) (hwn : 0 ≤ wn)
    (thB sqHiB denLoB conjHiB : BitVec 64)
    (hPos : 0 < f64ValRat thB → wp ≠ 0 →
      f64ValRat thB * f64ValRat thB ≤ f64ValRat sqHiB ∧
      0 < f64ValRat denLoB ∧ f64ValRat denLoB ≤ 2 * wp ∧
      f64ValRat sqHiB / f64ValRat denLoB ≤ f64ValRat conjHiB)
    (hNeg : f64ValRat thB < 0 → wn ≠ 0 →
      f64ValRat thB * f64ValRat thB ≤ f64ValRat sqHiB ∧
      0 < f64ValRat denLoB ∧ f64ValRat denLoB ≤ 2 * wn ∧
      f64ValRat sqHiB / f64ValRat denLoB ≤ f64ValRat conjHiB)
    (hZero : (f64ValRat thB = 0 ∨ (0 < f64ValRat thB ∧ wp = 0) ∨ (f64ValRat thB < 0 ∧ wn = 0)) →
      0 ≤ f64ValRat conjHiB) :
    pwqPointConj wp wn (f64ValRat thB) ≤ f64ValRat conjHiB := by
  have hdiv_step : ∀ {w : Rat}, 0 < w →
      f64ValRat thB * f64ValRat thB ≤ f64ValRat sqHiB →
      0 < f64ValRat denLoB → f64ValRat denLoB ≤ 2 * w →
      f64ValRat sqHiB / f64ValRat denLoB ≤ f64ValRat conjHiB →
      ratSq (f64ValRat thB) / (2 * w) ≤ f64ValRat conjHiB := fun {w} hw hsq hd0 hdle hq => by
    have h2wPos : (0 : Rat) < 2 * w := rat_mul_pos (by decide) hw
    have h1 : ratSq (f64ValRat thB) / (2 * w) ≤ f64ValRat sqHiB / (2 * w) :=
      rat_div_le_div_of_nonneg_right hsq h2wPos
    have h2 : f64ValRat sqHiB / (2 * w) ≤ f64ValRat sqHiB / f64ValRat denLoB := by
      have hm := Rat.mul_le_mul_of_nonneg_left (rat_one_div_le_one_div hd0 hdle)
        (r_tr (ratSq_nonneg (f64ValRat thB)) hsq)
      rwa [show f64ValRat sqHiB * (1 / (2 * w)) = f64ValRat sqHiB / (2 * w) by
            rw [Rat.div_def, Rat.one_mul, ← Rat.div_def],
           show f64ValRat sqHiB * (1 / f64ValRat denLoB) = f64ValRat sqHiB / f64ValRat denLoB by
            rw [Rat.div_def, Rat.one_mul, ← Rat.div_def]] at hm
    exact r_tr h1 (r_tr h2 hq)
  unfold pwqPointConj
  by_cases hp : 0 < f64ValRat thB
  · simp only [hp, ↓reduceIte]; by_cases hw : wp = 0
    · simp only [hw, ↓reduceIte]; exact hZero (Or.inr (Or.inl ⟨hp, hw⟩))
    · simp only [hw, ↓reduceIte]
      rcases hPos hp hw with ⟨hsq, hd0, hdle, hq⟩
      exact hdiv_step (r_lt_of_not_le fun h => hw (Rat.le_antisymm h hwp)) hsq hd0 hdle hq
  · simp only [hp, ↓reduceIte]; by_cases hn : f64ValRat thB < 0
    · simp only [hn, ↓reduceIte]; by_cases hw : wn = 0
      · simp only [hw, ↓reduceIte]; exact hZero (Or.inr (Or.inr ⟨hn, hw⟩))
      · simp only [hw, ↓reduceIte]
        rcases hNeg hn hw with ⟨hsq, hd0, hdle, hq⟩
        exact hdiv_step (r_lt_of_not_le fun h => hw (Rat.le_antisymm h hwn)) hsq hd0 hdle hq
    · simp only [hn, ↓reduceIte]
      exact hZero (Or.inl (Rat.le_antisymm (Rat.not_lt.mp hp) (Rat.not_lt.mp hn)))

/-- Outward-rounded `iv64.h` arithmetic chain for `OP_PWQ_OBBT` on coordinate `j`. -/
@[expose] public def PwqIv64ObbtBounds (P : UnifiedProb) (ch : PwqChannels P.n) (j : Fin P.p)
    (aLoB aHiB bHiB pCutB twoPHiB radSqHiB radHiB numHiB hiNewB : BitVec 64) : Prop :=
  0 < f64ValRat aLoB ∧ f64ValRat aLoB ≤ finSum (fun i => ch.wNeg i * ratSq (P.X i j)) ∧
  finSum (fun i => ch.wNeg i * ratSq (P.X i j)) ≤ f64ValRat aHiB ∧
  finSum (fun i => ch.wNeg i * P.X i j * P.y i) ≤ f64ValRat bHiB ∧
  2 * f64ValRat pCutB ≤ f64ValRat twoPHiB ∧
  f64ValRat twoPHiB * f64ValRat aHiB ≤ f64ValRat radSqHiB ∧
  0 ≤ f64ValRat radHiB ∧ f64ValRat radSqHiB ≤ ratSq (f64ValRat radHiB) ∧
  f64ValRat bHiB + f64ValRat radHiB ≤ f64ValRat numHiB ∧
  f64ValRat numHiB / f64ValRat aLoB ≤ f64ValRat hiNewB

/-- **`iv64` Bridge 3 (`iv64_pwq_primal_obbt_sound_R`, matching `OP_PWQ_OBBT`):** -/
public theorem iv64_pwq_primal_obbt_sound_R {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p) (j : Fin P.p)
    (aLoB aHiB bHiB pCutB twoPHiB radSqHiB radHiB numHiB hiNewB : BitVec 64)
    (hObbt : PwqNonnegObbtHyp P ch lam0)
    (hBds : PwqIv64ObbtBounds P ch j aLoB aHiB bHiB pCutB twoPHiB radSqHiB radHiB numHiB hiNewB)
    {β : Fin P.p → R} (hβnn : ∀ k, (0 : R) ≤ β k)
    (hObj : pwqL0ObjR P ch lam0 β ≤ ofRat (f64ValRat pCutB)) :
    β j ≤ ofRat (f64ValRat hiNewB) := by
  rcases hBds with ⟨haLoPos, haLo, haHi, hbHi, h2P, hradSq, hrad0, hrad, hnum, hhiNew⟩
  have hrad_tot : 2 * f64ValRat pCutB * f64ValRat aHiB ≤ ratSq (f64ValRat radHiB) :=
    r_tr (Rat.mul_le_mul_of_nonneg_right h2P (r_tr (r_le_of_lt haLoPos) (r_tr haLo haHi)))
      (r_tr hradSq hrad)
  have hEqA : finSumR (fun i : Fin P.n => ofRat (R := R) (ch.wNeg i) * sqR (ofRat (P.X i j))) =
      ofRat (finSum fun i => ch.wNeg i * ratSq (P.X i j)) := by
    rw [ofRat_finSum]; exact finSumR_congr fun i => by rw [ofRat_mul, ofRat_sq]
  have hEqB : finSumR (fun i : Fin P.n =>
      ofRat (R := R) (ch.wNeg i) * ofRat (P.X i j) * ofRat (P.y i)) =
      ofRat (finSum fun i => ch.wNeg i * P.X i j * P.y i) := by
    rw [ofRat_finSum]; exact finSumR_congr fun i => by rw [ofRat_mul, ofRat_mul]
  have hbd := pwq_primal_obbt_sound_R P ch lam0 j hObbt hβnn hObj
    (ofRat_pos haLoPos) (hEqA ▸ ofRat_le haLo) (hEqA ▸ ofRat_le haHi) (hEqB ▸ ofRat_le hbHi)
    (ofRat_nonneg hrad0) (by rw [← ofRat_mul, ← ofRat_mul, ← ofRat_sq]; exact ofRat_le hrad_tot)
  have hstep : (ofRat (R := R) (f64ValRat bHiB) + ofRat (f64ValRat radHiB)) /
      ofRat (f64ValRat aLoB) ≤ ofRat (f64ValRat hiNewB) := by
    rw [← ofRat_add, ← ofRat_div _ _ (r_ne_of_gt haLoPos)]
    exact ofRat_le (r_tr (rat_div_le_div_of_nonneg_right hnum haLoPos) hhiNew)
  exact le_trans hbd hstep

/-- **`iv64` Bridge 3 (`iv64_pwq_primal_obbt_sound`, `ℚ`):** -/
public theorem iv64_pwq_primal_obbt_sound
    (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p) (j : Fin P.p)
    (aLoB aHiB bHiB pCutB twoPHiB radSqHiB radHiB numHiB hiNewB : BitVec 64)
    (hObbt : PwqNonnegObbtHyp P ch lam0)
    (hBds : PwqIv64ObbtBounds P ch j aLoB aHiB bHiB pCutB twoPHiB radSqHiB radHiB numHiB hiNewB)
    {β : RVec P.p} (hβnn : ∀ k, 0 ≤ β k) (hObj : pwqL0Obj P ch lam0 β ≤ f64ValRat pCutB) :
    β j ≤ f64ValRat hiNewB :=
  iv64_pwq_primal_obbt_sound_R (R := Rat) P ch lam0 j aLoB aHiB bHiB pCutB twoPHiB radSqHiB
    radHiB numHiB hiNewB hObbt hBds hβnn (by rw [pwqL0ObjR_rat_eq]; exact hObj)

end Iv64Bridges

/-! ## 6. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 pwqPointLossR_ofRat
#assert_std3 pwqPointConjR_ofRat
#assert_std3 pwqDualFeasR_ofRat_iff
#assert_std3 pwqPointLossR_zero
#assert_std3 pwqPointLoss_zero
#assert_std3 pwqPointConjR_nonneg
#assert_std3 pwqPointConj_nonneg
#assert_std3 pwqPointLossR_nonneg
#assert_std3 pwqPointLoss_nonneg
#assert_std3 pwqPointLossR_le_half_quad
#assert_std3 pwqPointLoss_le_half_quad
#assert_std3 pwq_fenchel_young_R
#assert_std3 pwq_fenchel_young
#assert_std3 pwqPointLossR_mono_nonneg
#assert_std3 pwqPointLoss_mono_nonneg
#assert_std3 pwqPointLossR_anti_nonpos
#assert_std3 pwqPointLoss_anti_nonpos
#assert_std3 pwqPointLossR_interval_le
#assert_std3 pwqPointLoss_interval_le
#assert_std3 pwqPointLoss_eq_half_sq
#assert_std3 pwqPointLoss_tobit_neg_zero
#assert_std3 pwqDualFeas_tobit_nonneg
#assert_std3 pwqDataFitR_ofRat
#assert_std3 pwqDataFitDualR_ofRat
#assert_std3 pwqL0ObjR_ofRat
#assert_std3 pwq_dataFit_fenchel_R
#assert_std3 pwq_dataFit_fenchel
#assert_std3 unified_penCoordR_fenchel_of_rat
#assert_std3 pwq_l0_weak_duality_R
#assert_std3 pwq_l0_weak_duality
#assert_std3 pwq_l0_comp_weak_duality_R
#assert_std3 pwq_l0_comp_weak_duality
#assert_std3 pwq_l0_screen_fix0_sound_R
#assert_std3 pwq_l0_screen_fix0_sound
#assert_std3 pwq_l0_comp_screen_fix0_sound_R
#assert_std3 pwq_l0_comp_screen_fix0_sound
#assert_std3 pwq_l0_screen_fix1_sound_R
#assert_std3 pwq_l0_screen_fix1_sound
#assert_std3 pwq_l0_comp_screen_fix1_sound_R
#assert_std3 pwq_l0_comp_screen_fix1_sound
#assert_std3 pwq_l0_screen_mp_comp_sound_R
#assert_std3 pwq_l0_screen_mp_comp_sound
#assert_std3 pwq_l0_screen_mp_dom0_sound_R
#assert_std3 pwq_l0_screen_mp_dom0_sound
#assert_std3 pwq_topm_init
#assert_std3 pwq_topm_prune
#assert_std3 pwq_topm_rashomon_sound
#assert_std3 pwq_topm_min_effect_rashomon_sound
#assert_std3 weighted_cauchy_schwarz_sqR
#assert_std3 pwq_neg_quad_energy_le_R
#assert_std3 pwq_primal_obbt_witness_sound_R
#assert_std3 pwq_primal_obbt_sound_R
#assert_std3 pwq_primal_obbt_sound
#assert_std3 pwq_primal_obbt_pos_y_sound_R
#assert_std3 iv64_pwq_half_quad_hi_sound
#assert_std3 iv64_pwq_half_lin_hi_sound
#assert_std3 iv64_pwq_point_f_hi_sound
#assert_std3 iv64_pwq_point_conj_hi_sound
#assert_std3 iv64_pwq_primal_obbt_sound_R
#assert_std3 iv64_pwq_primal_obbt_sound

end LeanQbe.T.Examples.NumOpt.Spec
