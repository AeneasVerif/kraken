/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardDuality
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.Spectral.VarProShift`: Tier-0 Specification for Opt-In `#6 VarPro` Shift (`SHF1`)

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) exact theory over `ℚ` and every
`[ArchimedeanField R]` for the verified opt-in Stage-2 1D wavelength-shift applier
(`bwen_varpro_shift_apply.h`):

1. **`SHF1` Wire Constants & `ShiftMode`**: exact 32-byte certificate and 64-byte output header
   constants (`LINEAR_CLAMP = 0`, `CATMULL_LIN_EXTRAP = 1`, `|δ| ≤ δ_max ≤ 4`).
2. **Exact Rational & `[ArchimedeanField R]` Shift Operator (`shiftOpVec` / `shiftOpVecR`)**:
   - `shiftOp_zero_id`: `shiftOpVec mode n 0 y = y`.
   - `catmullRom_reproduces_affineR`: affine baseline `c0 + c1 * i` maps identically to
     `c0 + c1 * (i + δ)` on ALL `n` rows (`n ≥ 2`) including boundaries!
   - `linearShift_preserves_nonneg_and_linfR`: `0 ≤ y_i ≤ B → 0 ≤ (T_δ y)_i ≤ B`!
   - `shiftOpVec_eq_mirrored`: exact palindromic sign-mirroring equivalence with the zero-`libm`,
     zero-rounding-in-`f` stencil in `bwen_shf_apply_vec`.
3. **Perturbation & Compositional Optimality-Transfer Theorems**:
   - `SameRegAndBox` + `half_normSqR_perturb_bound` + `varpro_shift_fit_err_boundR` (using
     `P_shifted.X = P.X`, so residual perturbation is independent of `β`!).
   - `varpro_shift_convex_transferR` & `varpro_shift_l0_topm_transferR`: lift Stage-2 `tol`-optimal
     convex / Top-`M` Rashomon certificates on `P_shifted` to `(tol + 2 * δ_shift)`-optimality on
     the exact shifted-spectrum objective `½ ‖T_{-δ} y - X β‖₂² + reg(β)` over every `R`.
   - `varpro_shift_strict_improvement_R`: certifies strict improvement over `δ = 0` when paired
     with an unshifted certified lower bound `P_lo(0)`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec.Spectral.VarProShift

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField

/-! ### 0. Pure-Kernel `Rat` / `Int` / `[ArchimedeanField R]` Micro-Kit -/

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
private local instance : Std.Associative (α := Int) (· + ·) := ⟨Int.add_assoc⟩
private local instance : Std.Commutative (α := Int) (· + ·) := ⟨Int.add_comm⟩

private theorem rn_add (a b c : Nat) (h : a + b = c) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) + @OfNat.ofNat Rat b (@Rat.instOfNat b) =
      @OfNat.ofNat Rat c (@Rat.instOfNat c) := by
  change ((a : Nat) : Rat) + ((b : Nat) : Rat) = ((c : Nat) : Rat)
  rw [← Rat.natCast_add, h]
private theorem rn_mul (a b c : Nat) (h : a * b = c) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) * @OfNat.ofNat Rat b (@Rat.instOfNat b) =
      @OfNat.ofNat Rat c (@Rat.instOfNat c) := by
  change ((a : Nat) : Rat) * ((b : Nat) : Rat) = ((c : Nat) : Rat)
  rw [← Rat.natCast_mul, h]
private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_lt_l {a b c : Rat} (h : a < b) : c + a < c + b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (Rat.add_le_add_left.mp hle)
private theorem r_add_lt_r {a b c : Rat} (h : a < b) : a + c < b + c :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (Rat.add_le_add_right.mp hle)
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_ar (c := -b) h; rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_sub_le_of_le_add {a b c : Rat} (h : a ≤ c + b) : a - b ≤ c := by
  have h1 := r_ar (c := -b) h
  rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide)]
private theorem r_two_mul (a : Rat) : (2 : Rat) * a = a + a := by
  rw [← rn_add 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_sq_one_sub (f : Rat) : (1 - f) * (1 - f) = 1 - 2 * f + f * f := by
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.one_mul, Rat.one_mul, Rat.mul_one]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show 1 + -f + (-f + f * f) = 1 + (-f + -f) + f * f by ac_rfl,
    ← Rat.neg_add, ← r_two_mul f]
private theorem r_cube_one_sub (f : Rat) :
    (1 - f) * (1 - f) * (1 - f) = 1 - 3 * f + 3 * f * f - f * f * f := by
  rw [r_sq_one_sub, r_mul_sub, Rat.mul_one, Rat.add_mul, r_sub_mul, Rat.one_mul]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show 1 + -(2 * f) + f * f + (-f + 2 * f * f + -(f * f * f)) =
      1 + (-(2 * f) + -f) + (f * f + 2 * f * f) + -(f * f * f) by ac_rfl,
    ← Rat.neg_add, show 2 * f + f = (2 + 1) * f by rw [Rat.add_mul, Rat.one_mul],
    rn_add 2 1 3 rfl, show f * f + 2 * f * f = (1 + 2) * (f * f) by
      rw [Rat.add_mul, Rat.one_mul, Rat.mul_assoc], rn_add 1 2 3 rfl]
  simp only [Rat.mul_assoc]

private theorem ar_neg_neg {R : Type u} [ArchimedeanField R] (a : R) : -(-a) = a :=
  add_left_cancel (c := -a) (by rw [add_neg_cancel, neg_add_cancel])
private theorem ar_neg_add {R : Type u} [ArchimedeanField R] (a b : R) : -(a + b) = -a + -b :=
  add_left_cancel (c := a + b) (by
    rw [add_neg_cancel, show a + b + (-a + -b) = (a + -a) + (b + -b) by ac_rfl,
      add_neg_cancel, add_neg_cancel, add_zero])
private theorem ar_neg_le_neg {R : Type u} [ArchimedeanField R] {a b : R} (h : a ≤ b) :
    -b ≤ -a := by
  have h1 := add_le_add_left h (-a + -b)
  rw [show -a + -b + a = -b + (a + -a) by ac_rfl,
    show -a + -b + b = -a + (b + -b) by ac_rfl,
    add_neg_cancel, add_neg_cancel, add_zero, add_zero] at h1
  exact h1
private theorem ar_add_le {R : Type u} [ArchimedeanField R] {a b c d : R}
    (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)
private theorem ar_sub_le {R : Type u} [ArchimedeanField R] {a b c d : R}
    (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact ar_add_le h1 (ar_neg_le_neg h2)
private theorem ar_mul_sub {R : Type u} [ArchimedeanField R] (a b c : R) :
    a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]
private theorem ar_sub_mul {R : Type u} [ArchimedeanField R] (a b c : R) :
    (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]
private theorem ar_ofRat_two_mul {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 2 * x = x + x := by
  have h2 : ofRat (R := R) 2 = ofRat 1 + ofRat 1 := by
    rw [← ofRat_add]; exact congrArg ofRat (rn_add 1 1 2 rfl).symm
  rw [h2, right_distrib, one_mul]
private theorem ar_ofRat_half_two {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := by
  rw [← ofRat_mul]; exact congrArg ofRat r_half_mul_two
private theorem ar_transfer_2delta {R : Type u} [ArchimedeanField R]
    {f1 f2 g1 g2 p1 p2 tol δ : R}
    (hopt : (f1 + p1) - (f2 + p2) ≤ tol)
    (he1 : -δ ≤ f1 - g1 ∧ f1 - g1 ≤ δ)
    (he2 : -δ ≤ f2 - g2 ∧ f2 - g2 ≤ δ) :
    (g1 + p1) - (g2 + p2) ≤ tol + ofRat 2 * δ := by
  have h1 : g1 - f1 ≤ δ := by
    have h := ar_neg_le_neg he1.1
    rwa [ar_neg_neg, sub_eq_add_neg, ar_neg_add, ar_neg_neg, add_comm, ← sub_eq_add_neg] at h
  have hre : (g1 + p1) - (g2 + p2) = ((f1 + p1) - (f2 + p2)) + ((g1 - f1) + (f2 - g2)) := by
    simp only [sub_eq_add_neg, ar_neg_add]
    rw [show f1 + p1 + (-f2 + -p2) + (g1 + -f1 + (f2 + -g2)) =
      g1 + p1 + (-g2 + -p2) + (f1 + -f1) + (-f2 + f2) by ac_rfl,
      add_neg_cancel, neg_add_cancel, add_zero, add_zero]
  rw [hre, ar_ofRat_two_mul]
  exact ar_add_le hopt (ar_add_le h1 he2.2)

/-! ## 1. `SHF1` Wire Constants & Shift Modes -/

/-- Supported 1D wavelength-shift interpolation modes matching `bwen_varpro_shift_apply.h`. -/
public inductive ShiftMode
  | linearClamp
  | catmullLinExtrap
  deriving DecidableEq, Repr, Inhabited

@[expose] public def decodeShiftMode (m : Nat) : Option ShiftMode :=
  match m with
  | 0 => some .linearClamp
  | 1 => some .catmullLinExtrap
  | _ => none

@[expose] public def shiftModeToNat : ShiftMode → Nat
  | .linearClamp => 0
  | .catmullLinExtrap => 1

@[expose] public def shf1WireMagic : BitVec 64 := 0x31464853#64
@[expose] public def shf1WireVersion : BitVec 64 := 1#64
@[expose] public def shf1HdrBytes : Nat := 32
@[expose] public def shf1OutHdrBytes : Nat := 64
@[expose] public def shf1MaxDelta : Rat := 4
@[expose] public def shf1MaxDim : Nat := bwenMaxDim

/-! ## 2. Exact Rational Floor, 4-Tap Stencil Weights, & Shift Operator -/

/-- Exact floor of a rational number (`Init`-only via `Int.ediv`, equal to floor for `den > 0`). -/
@[expose] public def ratFloor (q : Rat) : Int :=
  q.num / (q.den : Int)

public theorem ratFloor_bounds (q : Rat) :
    (ratFloor q : Rat) ≤ q ∧ q < (ratFloor q : Rat) + 1 := by
  have hdp : (0 : Int) < (q.den : Int) := Int.ofNat_lt.mpr q.den_pos
  have hdiv : (q.den : Int) * (q.num / (q.den : Int)) + q.num % (q.den : Int) = q.num :=
    Int.mul_ediv_add_emod q.num (q.den : Int)
  have hmod0 : 0 ≤ q.num % (q.den : Int) := Int.emod_nonneg q.num (Int.ne_of_gt hdp)
  have hmodLt : q.num % (q.den : Int) < (q.den : Int) := Int.emod_lt_of_pos q.num hdp
  have hloI : ratFloor q * (q.den : Int) ≤ q.num := by
    dsimp only [ratFloor]
    have h := Int.le_add_of_nonneg_right (a := (q.den : Int) * (q.num / (q.den : Int))) hmod0
    rwa [hdiv, Int.mul_comm] at h
  have hhiI : q.num < (ratFloor q + 1) * (q.den : Int) := by
    dsimp only [ratFloor]
    rw [Int.add_mul, Int.one_mul, Int.mul_comm (q.num / (q.den : Int))]
    conv => lhs; rw [← hdiv]
    exact Int.add_lt_add_left hmodLt _
  constructor
  · rw [Rat.le_iff]
    change (ratFloor q : Int) * (q.den : Int) ≤ q.num * ((1 : Nat) : Int)
    rwa [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
  · have hadd : ((ratFloor q : Rat) + 1) = ((ratFloor q + 1 : Int) : Rat) := by
      rw [Rat.intCast_add, Rat.intCast_one]
    rw [hadd, Rat.lt_iff]
    change q.num * ((1 : Nat) : Int) < (ratFloor q + 1) * (q.den : Int)
    rwa [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]

public theorem ratFloor_unique {q : Rat} {k : Int}
    (hlo : (k : Rat) ≤ q) (hhi : q < (k : Rat) + 1) : ratFloor q = k := by
  obtain ⟨h1, h2⟩ := ratFloor_bounds q
  have hlt1 : (ratFloor q : Rat) < (k : Rat) + 1 := r_le_lt h1 hhi
  have hlt2 : (k : Rat) < (ratFloor q : Rat) + 1 := r_le_lt hlo h2
  have hi1 : ratFloor q < k + 1 := by
    have : ((ratFloor q : Int) : Rat) < ((k + 1 : Int) : Rat) := by
      rwa [Rat.intCast_add, Rat.intCast_one]
    exact (Rat.intCast_lt_intCast).mp this
  have hi2 : k < ratFloor q + 1 := by
    have : ((k : Int) : Rat) < ((ratFloor q + 1 : Int) : Rat) := by
      rwa [Rat.intCast_add, Rat.intCast_one]
    exact (Rat.intCast_lt_intCast).mp this
  exact Int.le_antisymm (Int.le_of_lt_add_one hi1) (Int.le_of_lt_add_one hi2)

public theorem ratFloor_zero : ratFloor 0 = 0 :=
  ratFloor_unique Rat.le_refl (by
    rw [show ((0 : Int) : Rat) = 0 from rfl, Rat.zero_add]; decide)

/-- Exact 4-tap stencil weights for `mode` at fractional offset `f ∈ [0, 1)`. -/
@[expose] public def shfWeights (mode : ShiftMode) (f : Rat) : Fin 4 → Rat
  | ⟨0, _⟩ =>
      match mode with
      | .linearClamp => 0
      | .catmullLinExtrap => (1 / 2) * (-f + 2 * f * f - f * f * f)
  | ⟨1, _⟩ =>
      match mode with
      | .linearClamp => 1 - f
      | .catmullLinExtrap => (1 / 2) * (2 - 5 * f * f + 3 * f * f * f)
  | ⟨2, _⟩ =>
      match mode with
      | .linearClamp => f
      | .catmullLinExtrap => (1 / 2) * (f + 4 * f * f - 3 * f * f * f)
  | ⟨3, _⟩ =>
      match mode with
      | .linearClamp => 0
      | .catmullLinExtrap => (1 / 2) * (-f * f + f * f * f)

public theorem shfWeights_zero (mode : ShiftMode) :
    shfWeights mode 0 ⟨0, by decide⟩ = 0 ∧
    shfWeights mode 0 ⟨1, by decide⟩ = 1 ∧
    shfWeights mode 0 ⟨2, by decide⟩ = 0 ∧
    shfWeights mode 0 ⟨3, by decide⟩ = 0 := by
  cases mode
  · refine ⟨rfl, ?_, rfl, rfl⟩
    dsimp only [shfWeights]; rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [shfWeights]
    · simp only [Rat.neg_zero, Rat.mul_zero, Rat.add_zero, Rat.sub_self]
    · simp only [Rat.mul_zero, Rat.add_zero, Rat.sub_eq_add_neg, Rat.neg_zero, r_half_mul_two]
    · simp only [Rat.mul_zero, Rat.add_zero, Rat.sub_self]
    · simp only [Rat.neg_zero, Rat.add_zero, Rat.mul_zero]

public theorem shfWeights_sum_one (mode : ShiftMode) (f : Rat) :
    shfWeights mode f ⟨0, by decide⟩ + shfWeights mode f ⟨1, by decide⟩ +
      shfWeights mode f ⟨2, by decide⟩ + shfWeights mode f ⟨3, by decide⟩ = 1 := by
  cases mode
  · dsimp only [shfWeights]
    rw [Rat.zero_add, Rat.add_zero, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel,
      Rat.add_zero]
  · dsimp only [shfWeights]
    rw [← Rat.mul_add, ← Rat.mul_add, ← Rat.mul_add]
    have hnum : (-f + 2 * f * f - f * f * f) + (2 - 5 * f * f + 3 * f * f * f) +
        (f + 4 * f * f - 3 * f * f * f) + (-f * f + f * f * f) = 2 := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_mul]
      have h24 : 2 * f * f + 4 * f * f = 6 * f * f := by
        rw [show 2 * f * f + 4 * f * f = (2 + 4) * (f * f) by rw [Rat.add_mul]; ac_rfl,
          rn_add 2 4 6 rfl, Rat.mul_assoc]
      have h51 : -(5 * f * f) + -(f * f) = -(6 * f * f) := by
        rw [← Rat.neg_add, show 5 * f * f + f * f = (5 + 1) * (f * f) by
          rw [Rat.add_mul, Rat.one_mul, Rat.mul_assoc], rn_add 5 1 6 rfl, Rat.mul_assoc]
      rw [show -f + 2 * f * f + -(f * f * f) + (2 + -(5 * f * f) + 3 * f * f * f) +
            (f + 4 * f * f + -(3 * f * f * f)) + (-(f * f) + f * f * f) =
          2 + (-f + f) + ((2 * f * f + 4 * f * f) + (-(5 * f * f) + -(f * f))) +
            (-(f * f * f) + f * f * f) + (3 * f * f * f + -(3 * f * f * f)) by ac_rfl,
        h24, h51, Rat.neg_add_cancel, Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.neg_add_cancel,
        Rat.add_zero, Rat.add_zero, Rat.add_zero, Rat.add_zero]
    rw [hnum, r_half_mul_two]

public theorem shfWeights_first_moment (mode : ShiftMode) (f : Rat) :
    (-1 : Rat) * shfWeights mode f ⟨0, by decide⟩ +
      0 * shfWeights mode f ⟨1, by decide⟩ +
      1 * shfWeights mode f ⟨2, by decide⟩ +
      2 * shfWeights mode f ⟨3, by decide⟩ = f := by
  cases mode
  · dsimp only [shfWeights]; simp only [Rat.mul_zero, Rat.zero_mul, Rat.one_mul, Rat.zero_add,
      Rat.add_zero]
  · dsimp only [shfWeights]
    rw [Rat.zero_mul, Rat.add_zero, Rat.one_mul,
      show (-1 : Rat) * ((1 / 2) * (-f + 2 * f * f - f * f * f)) =
        (1 / 2) * -(-f + 2 * f * f - f * f * f) by
        rw [Rat.neg_mul, Rat.one_mul, Rat.mul_neg],
      show (2 : Rat) * ((1 / 2) * (-f * f + f * f * f)) =
        (1 / 2) * (2 * (-f * f + f * f * f)) by ac_rfl,
      ← Rat.mul_add, ← Rat.mul_add]
    have hnum : -(-f + 2 * f * f - f * f * f) + (f + 4 * f * f - 3 * f * f * f) +
        2 * (-f * f + f * f * f) = 2 * f := by
      rw [Rat.mul_add]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.neg_mul, Rat.mul_neg]
      have h22 : -(2 * f * f) + -(2 * (f * f)) = -(4 * f * f) := by
        rw [← Rat.neg_add, show 2 * f * f + 2 * (f * f) = (2 + 2) * (f * f) by
          rw [Rat.add_mul]; ac_rfl, rn_add 2 2 4 rfl, Rat.mul_assoc]
      have h12 : f * f * f + 2 * (f * f * f) = 3 * f * f * f := by
        rw [show f * f * f + 2 * (f * f * f) = (1 + 2) * (f * f * f) by
          rw [Rat.add_mul, Rat.one_mul], rn_add 1 2 3 rfl]
        simp only [Rat.mul_assoc]
      rw [show f + -(2 * f * f) + f * f * f + (f + 4 * f * f + -(3 * f * f * f)) +
            (-(2 * (f * f)) + 2 * (f * f * f)) =
          (f + f) + (4 * f * f + (-(2 * f * f) + -(2 * (f * f)))) +
            ((f * f * f + 2 * (f * f * f)) + -(3 * f * f * f)) by ac_rfl,
        h22, h12, Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero, ← r_two_mul]
    rw [hnum, ← Rat.mul_assoc, r_half_mul_two, Rat.one_mul]

/-- Exact palindromic symmetry of BOTH linear and Catmull-Rom 4-tap weights:
`w_t(1 - f) = w_{3 - t}(f)`. -/
public theorem shfWeights_palindromic (mode : ShiftMode) (f : Rat) (t : Fin 4) :
    shfWeights mode (1 - f) t =
      shfWeights mode f ⟨3 - t.val, Nat.lt_succ_of_le (Nat.sub_le 3 t.val)⟩ := by
  have h1m : 1 - (1 - f) = f := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show 1 + (-1 + f) = (1 + -1) + f by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
  cases mode
  · match t with
    | ⟨0, _⟩ | ⟨3, _⟩ => rfl
    | ⟨1, _⟩ => dsimp only [shfWeights]; exact h1m
    | ⟨2, _⟩ => rfl
  · match t with
    | ⟨0, _⟩ =>
      dsimp only [shfWeights]; congr 1
      rw [Rat.mul_assoc 2, r_cube_one_sub, r_sq_one_sub, Rat.mul_add, r_mul_sub, Rat.mul_one,
        ← Rat.mul_assoc 2, show (2 : Rat) * 2 = 4 from (Rat.natCast_mul 2 2).symm]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.neg_mul]
      have h1 : (-1 : Rat) + 2 + -1 = 0 := by
        rw [show (2 : Rat) = 1 + 1 from Rat.natCast_add 1 1,
          show (-1 : Rat) + (1 + 1) + -1 = (-1 + 1) + (1 + -1) by ac_rfl,
          Rat.neg_add_cancel, Rat.add_neg_cancel, Rat.add_zero]
      have h2 : f + -(4 * f) + 3 * f = 0 := by
        rw [show f + -(4 * f) + 3 * f = (1 + 3) * f + -(4 * f) by
          rw [Rat.add_mul, Rat.one_mul]; ac_rfl,
          show (1 : Rat) + 3 = 4 from (Rat.natCast_add 1 3).symm, Rat.add_neg_cancel]
      have h3 : 2 * (f * f) + -(3 * f * f) = -(f * f) := by
        rw [show 3 * f * f = 2 * (f * f) + f * f by
          rw [show (3 : Rat) = 2 + 1 from Rat.natCast_add 2 1, Rat.add_mul, Rat.one_mul,
            Rat.add_mul, Rat.mul_assoc],
          Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rw [show -1 + f + (2 + -(4 * f) + 2 * (f * f)) + (-1 + 3 * f + -(3 * f * f) + f * f * f) =
          ((-1 : Rat) + 2 + -1) + (f + -(4 * f) + 3 * f) + (2 * (f * f) + -(3 * f * f)) +
            f * f * f by ac_rfl,
        h1, h2, h3, Rat.zero_add, Rat.zero_add]
    | ⟨1, _⟩ =>
      dsimp only [shfWeights]; congr 1
      rw [Rat.mul_assoc 5, Rat.mul_assoc 3, Rat.mul_assoc 3, r_cube_one_sub, r_sq_one_sub,
        Rat.mul_add, r_mul_sub, Rat.mul_one, ← Rat.mul_assoc 5,
        show (5 : Rat) * 2 = 10 from (Rat.natCast_mul 5 2).symm,
        r_mul_sub, Rat.mul_add, r_mul_sub, Rat.mul_one, ← Rat.mul_assoc 3,
        show (3 : Rat) * 3 = 9 from (Rat.natCast_mul 3 3).symm, ← Rat.mul_assoc 3 (3 * f),
        ← Rat.mul_assoc 3 3, show (3 : Rat) * 3 = 9 from (Rat.natCast_mul 3 3).symm]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      have h0 : (2 : Rat) + -5 + 3 = 0 := by
        rw [show (2 : Rat) + -5 + 3 = (2 + 3) + -5 by ac_rfl,
          show (2 : Rat) + 3 = 5 from (Rat.natCast_add 2 3).symm, Rat.add_neg_cancel]
      have h1 : 10 * f + -(9 * f) = f := by
        rw [show (10 : Rat) = 9 + 1 from Rat.natCast_add 9 1, Rat.add_mul, Rat.one_mul,
          show 9 * f + f + -(9 * f) = f + (9 * f + -(9 * f)) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero]
      have h2 : -(5 * (f * f)) + 9 * f * f = 4 * f * f := by
        rw [show (9 : Rat) = 5 + 4 from Rat.natCast_add 5 4, Rat.add_mul, Rat.add_mul,
          Rat.mul_assoc 5,
          show -(5 * (f * f)) + (5 * (f * f) + 4 * f * f) =
            (-(5 * (f * f)) + 5 * (f * f)) + 4 * f * f by ac_rfl,
          Rat.neg_add_cancel, Rat.zero_add]
      rw [show 2 + (-5 + 10 * f + -(5 * (f * f))) +
            (3 + -(9 * f) + 9 * f * f + -(3 * (f * f * f))) =
          ((2 : Rat) + -5 + 3) + (10 * f + -(9 * f)) + (-(5 * (f * f)) + 9 * f * f) +
            -(3 * f * f * f) by ac_rfl,
        h0, h1, h2, Rat.zero_add]
    | ⟨2, _⟩ =>
      dsimp only [shfWeights]; congr 1
      rw [Rat.mul_assoc 4, Rat.mul_assoc 3, Rat.mul_assoc 3, r_cube_one_sub, r_sq_one_sub,
        Rat.mul_add, r_mul_sub, Rat.mul_one, ← Rat.mul_assoc 4,
        show (4 : Rat) * 2 = 8 from (Rat.natCast_mul 4 2).symm,
        r_mul_sub, Rat.mul_add, r_mul_sub, Rat.mul_one, ← Rat.mul_assoc 3,
        show (3 : Rat) * 3 = 9 from (Rat.natCast_mul 3 3).symm, ← Rat.mul_assoc 3 (3 * f),
        ← Rat.mul_assoc 3 3, show (3 : Rat) * 3 = 9 from (Rat.natCast_mul 3 3).symm]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      have h0 : (1 : Rat) + 4 + -3 = 2 := by
        rw [show (1 : Rat) + 4 = 5 from (Rat.natCast_add 1 4).symm,
          show (5 : Rat) = 2 + 3 from Rat.natCast_add 2 3, Rat.add_assoc, Rat.add_neg_cancel,
          Rat.add_zero]
      have h1 : -f + -(8 * f) + 9 * f = 0 := by
        rw [← Rat.neg_add, show f + 8 * f = (1 + 8) * f by rw [Rat.add_mul, Rat.one_mul],
          show (1 : Rat) + 8 = 9 from (Rat.natCast_add 1 8).symm, Rat.neg_add_cancel]
      have h2 : 4 * (f * f) + -(9 * f * f) = -(5 * f * f) := by
        rw [show (9 : Rat) = 4 + 5 from Rat.natCast_add 4 5, Rat.add_mul, Rat.add_mul,
          Rat.mul_assoc 4, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rw [show 1 + -f + (4 + -(8 * f) + 4 * (f * f)) +
            (-3 + 9 * f + -(9 * f * f) + 3 * (f * f * f)) =
          ((1 : Rat) + 4 + -3) + (-f + -(8 * f) + 9 * f) + (4 * (f * f) + -(9 * f * f)) +
            3 * f * f * f by ac_rfl,
        h0, h1, h2, Rat.add_zero]
    | ⟨3, _⟩ =>
      dsimp only [shfWeights]; congr 1
      rw [Rat.neg_mul, r_cube_one_sub, r_sq_one_sub]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      have h1 : 2 * f + -(3 * f) = -f := by
        rw [show (3 : Rat) = 2 + 1 from Rat.natCast_add 2 1, Rat.add_mul, Rat.one_mul,
          Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      have h2 : -(f * f) + 3 * f * f = 2 * f * f := by
        rw [show (3 : Rat) = 1 + 2 from Rat.natCast_add 1 2, Rat.add_mul, Rat.one_mul,
          Rat.add_mul, Rat.mul_assoc 2,
          show -(f * f) + (f * f + 2 * (f * f)) = (-(f * f) + f * f) + 2 * (f * f) by ac_rfl,
          Rat.neg_add_cancel, Rat.zero_add, ← Rat.mul_assoc]
      rw [show -1 + 2 * f + -(f * f) + (1 + -(3 * f) + 3 * f * f + -(f * f * f)) =
          ((-1 : Rat) + 1) + (2 * f + -(3 * f)) + (-(f * f) + 3 * f * f) + -(f * f * f) by ac_rfl,
        Rat.neg_add_cancel, Rat.zero_add, h1, h2]

public theorem shfWeights_linear_nonneg {f : Rat} (h0 : 0 ≤ f) (h1 : f ≤ 1) (t : Fin 4) :
    0 ≤ shfWeights .linearClamp f t := by
  match t with
  | ⟨0, _⟩ | ⟨3, _⟩ => exact Rat.le_refl
  | ⟨1, _⟩ => exact r_sub_nn h1
  | ⟨2, _⟩ => exact h0

/-- Clamped out-of-bounds lookup on `y : Fin n → R` (`n ≥ 1`). -/
@[expose] public def evalClampR {n : Nat} {R : Type u} [ArchimedeanField R]
    (hn : 0 < n) (y : Fin n → R) (idx : Int) : R :=
  if idx < 0 then y ⟨0, hn⟩
  else if hlt : idx.toNat < n then y ⟨idx.toNat, hlt⟩
  else y ⟨n - 1, Nat.sub_lt hn (by decide)⟩

/-- Linearly extrapolated out-of-bounds lookup on `y : Fin n → R` (`n ≥ 2`). -/
@[expose] public def evalLinExtrapR {n : Nat} {R : Type u} [ArchimedeanField R]
    (hn : 2 ≤ n) (y : Fin n → R) (idx : Int) : R :=
  if hge : 0 ≤ idx then
    if hlt : idx.toNat < n then y ⟨idx.toNat, hlt⟩
    else
      y ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hn) (by decide)⟩ +
        ofRat ((idx - ((n - 1 : Nat) : Int)) : Rat) *
          (y ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hn) (by decide)⟩ -
           y ⟨n - 2, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hn) (by decide)⟩)
  else
    y ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ +
      ofRat (idx : Rat) *
        (y ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩ - y ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩)

/-- Mode-dispatched boundary evaluation (`evalClampR` for `.linearClamp`,
`evalLinExtrapR` for `.catmullLinExtrap` when `n ≥ 2`). -/
@[expose] public def evalTapR {n : Nat} {R : Type u} [ArchimedeanField R]
    (mode : ShiftMode) (y : Fin n → R) (i : Fin n) (idx : Int) : R :=
  match mode with
  | .linearClamp => evalClampR (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) y idx
  | .catmullLinExtrap =>
      if h2 : 2 ≤ n then evalLinExtrapR h2 y idx else y i

/-- Exact 1D shift operator `T_δ` over any `[ArchimedeanField R]`:
`(T_δ y)_i = ∑_{t=0}^3 w_t(f) · evalTap(y, i + k + t - 1)` where `k = ⌊δ⌋`, `f = δ - k ∈ [0, 1)`. -/
@[expose] public def shiftOpVecR {R : Type u} [ArchimedeanField R]
    (mode : ShiftMode) (n : Nat) (δ : Rat) (y : Fin n → R) : Fin n → R :=
  let k : Int := ratFloor δ
  let f : Rat := δ - (k : Rat)
  let w := shfWeights mode f
  fun i =>
    ofRat (w ⟨0, by decide⟩) * evalTapR mode y i ((i.val : Int) + k - 1) +
    ofRat (w ⟨1, by decide⟩) * evalTapR mode y i ((i.val : Int) + k) +
    ofRat (w ⟨2, by decide⟩) * evalTapR mode y i ((i.val : Int) + k + 1) +
    ofRat (w ⟨3, by decide⟩) * evalTapR mode y i ((i.val : Int) + k + 2)

/-- Exact rational 1D shift operator `T_δ` matching `bwen_varpro_shift_apply.h` verbatim. -/
@[expose] public def shiftOpVec (mode : ShiftMode) (n : Nat) (δ : Rat) (y : RVec n) : RVec n :=
  shiftOpVecR mode n δ y

public theorem evalTapR_ofRat {n : Nat} {R : Type u} [ArchimedeanField R]
    (mode : ShiftMode) (y : RVec n) (i : Fin n) (idx : Int) :
    evalTapR mode (fun j => ofRat (R := R) (y j)) i idx = ofRat (evalTapR mode y i idx) := by
  cases mode with
  | linearClamp =>
    unfold evalTapR evalClampR
    by_cases hneg : idx < 0
    · simp only [hneg, ↓reduceIte]
    · simp only [hneg, ↓reduceIte]
      by_cases hlt : idx.toNat < n
      · simp only [hlt, ↓reduceDIte]
      · simp only [hlt, ↓reduceDIte]
  | catmullLinExtrap =>
    unfold evalTapR
    by_cases h2 : 2 ≤ n
    · simp only [h2, ↓reduceDIte]
      unfold evalLinExtrapR
      by_cases hge : 0 ≤ idx
      · simp only [hge, ↓reduceDIte]
        by_cases hlt : idx.toNat < n
        · simp only [hlt, ↓reduceDIte]
        · simp only [hlt, ↓reduceDIte, ofRat_add, ofRat_mul, ofRat_sub]; rfl
      · simp only [hge, ↓reduceDIte, ofRat_add, ofRat_mul, ofRat_sub]; rfl
    · simp only [h2, ↓reduceDIte]

public theorem shiftOpVecR_ofRat {R : Type u} [ArchimedeanField R]
    (mode : ShiftMode) (n : Nat) (δ : Rat) (y : RVec n) (i : Fin n) :
    shiftOpVecR mode n δ (fun j => ofRat (R := R) (y j)) i =
      ofRat (shiftOpVec mode n δ y i) := by
  unfold shiftOpVec shiftOpVecR
  simp only [evalTapR_ofRat, ofRat_add, ofRat_mul]
  rfl

private theorem evalTapR_in_bounds {n : Nat} {R : Type u} [ArchimedeanField R]
    (mode : ShiftMode) (y : Fin n → R) (i : Fin n) :
    evalTapR mode y i (i.val : Int) = y i := by
  have hge : (0 : Int) ≤ (i.val : Int) := Int.natCast_nonneg i.val
  have hlt : ((i.val : Int)).toNat < n := by simp [i.isLt]
  cases mode with
  | linearClamp =>
    unfold evalTapR evalClampR
    have hnot : ¬((i.val : Int) < 0) := Int.not_lt.mpr hge
    simp only [hnot, ↓reduceIte, hlt, ↓reduceDIte]
    rfl
  | catmullLinExtrap =>
    unfold evalTapR
    by_cases h2 : 2 ≤ n
    · simp only [h2, ↓reduceDIte]
      unfold evalLinExtrapR
      simp only [hge, ↓reduceDIte, hlt]
      rfl
    · simp only [h2, ↓reduceDIte]

/-- **Zero-Shift Exact Identity (`[ArchimedeanField R]`, `<= std3`):** `T_0 y = y`. -/
public theorem shiftOpR_zero_id {R : Type u} [ArchimedeanField R]
    (mode : ShiftMode) (n : Nat) (y : Fin n → R) :
    shiftOpVecR mode n 0 y = y := by
  funext i
  unfold shiftOpVecR
  rw [ratFloor_zero]
  have hf : (0 : Rat) - ((0 : Int) : Rat) = 0 := by
    rw [show ((0 : Int) : Rat) = 0 from rfl, Rat.sub_self]
  rw [hf]
  obtain ⟨hw0, hw1, hw2, hw3⟩ := shfWeights_zero mode
  rw [hw0, hw1, hw2, hw3, Int.add_zero, evalTapR_in_bounds mode y i]
  simp only [ofRat_zero, zero_mul, zero_add, one_mul, add_zero]

/-- **Zero-Shift Exact Identity (`ℚ`, `<= std3`):** `shiftOpVec mode n 0 y = y`. -/
public theorem shiftOp_zero_id (mode : ShiftMode) (n : Nat) (y : RVec n) :
    shiftOpVec mode n 0 y = y :=
  shiftOpR_zero_id (R := Rat) mode n y

private theorem evalLinExtrapR_affine {n : Nat} {R : Type u} [ArchimedeanField R]
    (hn : 2 ≤ n) (c0 c1 : R) (idx : Int) :
    evalLinExtrapR hn (fun k : Fin n => c0 + c1 * ofRat (k.val : Rat)) idx =
      c0 + c1 * ofRat (idx : Rat) := by
  unfold evalLinExtrapR
  by_cases hge : 0 ≤ idx
  · simp only [hge, ↓reduceDIte]
    by_cases hlt : idx.toNat < n
    · simp only [hlt, ↓reduceDIte]
      have hcast : ((idx.toNat : Nat) : Rat) = (idx : Rat) := by
        have : (idx.toNat : Int) = idx := Int.toNat_of_nonneg hge
        rw [← Rat.intCast_natCast, this]
      rw [hcast]
    · simp only [hlt, ↓reduceDIte]
      have h1 : ((n - 1 : Nat) : Rat) - ((n - 2 : Nat) : Rat) = 1 := by
        have hstep : (n - 1 : Nat) = (n - 2 : Nat) + 1 := by
          have h2 : n = (n - 2) + 2 := (Nat.sub_add_cancel hn).symm
          conv => lhs; rw [h2]
          rfl
        rw [hstep, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
          Rat.sub_eq_add_neg, Rat.add_comm _ 1, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      have hdiff : (c0 + c1 * ofRat ((n - 1 : Nat) : Rat)) -
          (c0 + c1 * ofRat ((n - 2 : Nat) : Rat)) = c1 := by
        have hsub : ofRat (R := R) ((n - 1 : Nat) : Rat) - ofRat ((n - 2 : Nat) : Rat) =
            ofRat 1 := by
          rw [← ofRat_sub, h1]
        have hre : (c0 + c1 * ofRat ((n - 1 : Nat) : Rat)) -
            (c0 + c1 * ofRat ((n - 2 : Nat) : Rat)) =
            c1 * (ofRat ((n - 1 : Nat) : Rat) - ofRat ((n - 2 : Nat) : Rat)) := by
          rw [ar_mul_sub]; simp only [sub_eq_add_neg, ar_neg_add]
          rw [show c0 + c1 * ofRat ((n - 1 : Nat) : Rat) +
                (-c0 + -(c1 * ofRat ((n - 2 : Nat) : Rat))) =
              c1 * ofRat ((n - 1 : Nat) : Rat) + -(c1 * ofRat ((n - 2 : Nat) : Rat)) +
                (c0 + -c0) by ac_rfl,
            add_neg_cancel, add_zero]
        rw [hre, hsub, mul_one]
      rw [hdiff, Rat.intCast_natCast, ofRat_sub, ar_sub_mul,
        mul_comm _ c1, mul_comm _ c1, add_assoc]
      congr 1
      rw [sub_eq_add_neg, show c1 * ofRat ((n - 1 : Nat) : Rat) +
          (c1 * ofRat (idx : Rat) + -(c1 * ofRat ((n - 1 : Nat) : Rat))) =
        c1 * ofRat (idx : Rat) +
          (c1 * ofRat ((n - 1 : Nat) : Rat) + -(c1 * ofRat ((n - 1 : Nat) : Rat))) by ac_rfl,
        add_neg_cancel, add_zero]
  · simp only [hge, ↓reduceDIte]
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h0, h1, ofRat_zero, mul_zero, add_zero, mul_one,
      sub_eq_add_neg, show c0 + c1 + -c0 = c1 + (c0 + -c0) by ac_rfl,
      add_neg_cancel, add_zero, mul_comm]

/-- **Exact Affine Baseline Reproduction (`<= std3`, `[ArchimedeanField R]`):**
Catmull-Rom with linear boundary extrapolation shifts ANY affine baseline `c0 + c1 * i`
to `c0 + c1 * (i + δ)` with ZERO distortion on ALL `n` rows (`n ≥ 2`)! -/
public theorem catmullRom_reproduces_affineR {n : Nat} {R : Type u} [ArchimedeanField R]
    (hn : 2 ≤ n) (δ : Rat) (c0 c1 : R) (i : Fin n) :
    shiftOpVecR .catmullLinExtrap n δ (fun k => c0 + c1 * ofRat (k.val : Rat)) i =
      c0 + c1 * (ofRat (i.val : Rat) + ofRat δ) := by
  unfold shiftOpVecR
  let k : Int := ratFloor δ
  let f : Rat := δ - (k : Rat)
  let w := shfWeights .catmullLinExtrap f
  have het : ∀ idx : Int,
      evalTapR .catmullLinExtrap (fun j : Fin n => c0 + c1 * ofRat (j.val : Rat)) i idx =
        c0 + c1 * ofRat (idx : Rat) := fun idx => by
    unfold evalTapR
    rw [dite_eq_left hn]
    exact evalLinExtrapR_affine hn c0 c1 idx
  change ofRat (w ⟨0, by decide⟩) * evalTapR .catmullLinExtrap _ i ((i.val : Int) + k - 1) +
    ofRat (w ⟨1, by decide⟩) * evalTapR .catmullLinExtrap _ i ((i.val : Int) + k) +
    ofRat (w ⟨2, by decide⟩) * evalTapR .catmullLinExtrap _ i ((i.val : Int) + k + 1) +
    ofRat (w ⟨3, by decide⟩) * evalTapR .catmullLinExtrap _ i ((i.val : Int) + k + 2) =
    c0 + c1 * (ofRat (i.val : Rat) + ofRat δ)
  rw [het, het, het, het]
  have hsum : ofRat (R := R) (w ⟨0, by decide⟩) + ofRat (w ⟨1, by decide⟩) +
      ofRat (w ⟨2, by decide⟩) + ofRat (w ⟨3, by decide⟩) = ofRat 1 := by
    rw [← ofRat_add, ← ofRat_add, ← ofRat_add]
    exact congrArg ofRat (shfWeights_sum_one .catmullLinExtrap f)
  have hmom : (-ofRat (R := R) 1) * ofRat (w ⟨0, by decide⟩) +
      ofRat (w ⟨2, by decide⟩) + ofRat 2 * ofRat (w ⟨3, by decide⟩) = ofRat f := by
    have h1 := congrArg (ofRat (R := R)) (shfWeights_first_moment .catmullLinExtrap f)
    simp only [ofRat_add, ofRat_mul, ofRat_neg, zero_mul, add_zero, one_mul] at h1
    exact h1
  have hc0 : (((i.val : Int) + k - 1 : Int) : Rat) = (i.val : Rat) + (k : Rat) - 1 := by
    rw [Rat.intCast_sub, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one]
  have hc1 : (((i.val : Int) + k : Int) : Rat) = (i.val : Rat) + (k : Rat) := by
    rw [Rat.intCast_add, Rat.intCast_natCast]
  have hc2 : (((i.val : Int) + k + 1 : Int) : Rat) = (i.val : Rat) + (k : Rat) + 1 := by
    rw [Rat.intCast_add, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one]
  have hc3 : (((i.val : Int) + k + 2 : Int) : Rat) = (i.val : Rat) + (k : Rat) + 2 := by
    rw [Rat.intCast_add, Rat.intCast_add, Rat.intCast_natCast]; rfl
  have hfδ : ofRat (R := R) (k : Rat) + ofRat f = ofRat δ := by
    rw [← ofRat_add]
    exact congrArg ofRat (by
      dsimp only [f]; rw [Rat.sub_eq_add_neg, Rat.add_comm δ, ← Rat.add_assoc,
        Rat.add_neg_cancel, Rat.zero_add])
  rw [hc0, hc1, hc2, hc3]
  simp only [ofRat_add, ofRat_sub]
  let base : R := c0 + c1 * (ofRat (i.val : Rat) + ofRat (k : Rat))
  have hlin :
      ofRat (w ⟨0, by decide⟩) * (c0 + c1 * (ofRat (i.val : Rat) + ofRat (k : Rat) - ofRat 1)) +
      ofRat (w ⟨1, by decide⟩) * base +
      ofRat (w ⟨2, by decide⟩) * (c0 + c1 * (ofRat (i.val : Rat) + ofRat (k : Rat) + ofRat 1)) +
      ofRat (w ⟨3, by decide⟩) * (c0 + c1 * (ofRat (i.val : Rat) + ofRat (k : Rat) + ofRat 2)) =
      (ofRat (w ⟨0, by decide⟩) + ofRat (w ⟨1, by decide⟩) +
        ofRat (w ⟨2, by decide⟩) + ofRat (w ⟨3, by decide⟩)) * base +
      c1 * ((-ofRat 1) * ofRat (w ⟨0, by decide⟩) + ofRat (w ⟨2, by decide⟩) +
        ofRat 2 * ofRat (w ⟨3, by decide⟩)) := by
    have h0 : c0 + c1 * (ofRat (i.val : Rat) + ofRat (k : Rat) - ofRat 1) = base + -c1 := by
      dsimp only [base]; rw [ar_mul_sub, mul_one, sub_eq_add_neg, add_assoc]
    have h2 : c0 + c1 * (ofRat (i.val : Rat) + ofRat (k : Rat) + ofRat 1) = base + c1 := by
      dsimp only [base]; rw [left_distrib, mul_one, add_assoc]
    have h3 : c0 + c1 * (ofRat (i.val : Rat) + ofRat (k : Rat) + ofRat 2) =
        base + c1 * ofRat 2 := by
      dsimp only [base]; rw [left_distrib, add_assoc]
    have hgen : ∀ (w0 w1 w2 w3 b : R),
        w0 * (b + -c1) + w1 * b + w2 * (b + c1) + w3 * (b + c1 * ofRat 2) =
        (w0 + w1 + w2 + w3) * b + c1 * ((-ofRat 1) * w0 + w2 + ofRat 2 * w3) := by
      intro w0 w1 w2 w3 b
      rw [left_distrib, left_distrib, left_distrib, mul_neg,
        right_distrib, right_distrib, right_distrib, left_distrib, left_distrib,
        neg_mul, one_mul, mul_neg]
      ac_rfl
    rw [h0, h2, h3]
    exact hgen _ _ _ _ base
  rw [hlin, hsum, hmom, one_mul]
  dsimp only [base]
  rw [add_assoc, ← left_distrib, add_assoc, hfδ]

/-- **Linear-Mode Nonnegativity & `ℓ_∞` Contraction (`<= std3`, `[ArchimedeanField R]`):**
Clamped linear shifting is an exact convex combination on every row, preserving `[0, B]`. -/
public theorem linearShift_preserves_nonneg_and_linfR {n : Nat} {R : Type u} [ArchimedeanField R]
    (δ : Rat) (y : Fin n → R) (hnn : ∀ i, 0 ≤ y i) {B : R} (hB : ∀ i, y i ≤ B) (i : Fin n) :
    0 ≤ shiftOpVecR .linearClamp n δ y i ∧ shiftOpVecR .linearClamp n δ y i ≤ B := by
  have hclamp : ∀ idx : Int,
      0 ≤ evalTapR .linearClamp y i idx ∧ evalTapR .linearClamp y i idx ≤ B := fun idx => by
    unfold evalTapR evalClampR
    by_cases hneg : idx < 0
    · simp only [hneg, ↓reduceIte]; exact ⟨hnn _, hB _⟩
    · simp only [hneg, ↓reduceIte]
      by_cases hlt : idx.toNat < n
      · simp only [hlt, ↓reduceDIte]; exact ⟨hnn _, hB _⟩
      · simp only [hlt, ↓reduceDIte]; exact ⟨hnn _, hB _⟩
  unfold shiftOpVecR
  let k : Int := ratFloor δ
  let f : Rat := δ - (k : Rat)
  obtain ⟨hlo, hhi⟩ := ratFloor_bounds δ
  have hf0 : 0 ≤ f := r_sub_nn hlo
  have hf1 : f ≤ 1 := r_sub_le_of_le_add (by rw [Rat.add_comm]; exact Rat.le_of_lt hhi)
  have h1mf0 : (0 : R) ≤ ofRat (1 - f) := ofRat_nonneg (r_sub_nn hf1)
  have hf0R : (0 : R) ≤ ofRat f := ofRat_nonneg hf0
  obtain ⟨hy1_0, hy1_B⟩ := hclamp ((i.val : Int) + k)
  obtain ⟨hy2_0, hy2_B⟩ := hclamp ((i.val : Int) + k + 1)
  have hsimpl : ofRat (R := R) (shfWeights .linearClamp f ⟨0, by decide⟩) *
        evalTapR .linearClamp y i ((i.val : Int) + k - 1) +
      ofRat (shfWeights .linearClamp f ⟨1, by decide⟩) *
        evalTapR .linearClamp y i ((i.val : Int) + k) +
      ofRat (shfWeights .linearClamp f ⟨2, by decide⟩) *
        evalTapR .linearClamp y i ((i.val : Int) + k + 1) +
      ofRat (shfWeights .linearClamp f ⟨3, by decide⟩) *
        evalTapR .linearClamp y i ((i.val : Int) + k + 2) =
      ofRat (1 - f) * evalTapR .linearClamp y i ((i.val : Int) + k) +
      ofRat f * evalTapR .linearClamp y i ((i.val : Int) + k + 1) := by
    dsimp only [shfWeights]; simp only [ofRat_zero, zero_mul, zero_add, add_zero]
  change 0 ≤ _ ∧ _ ≤ B
  rw [hsimpl]
  have hm1 : 0 ≤ ofRat (1 - f) * evalTapR .linearClamp y i ((i.val : Int) + k) :=
    mul_nonneg h1mf0 hy1_0
  have hm2 : 0 ≤ ofRat f * evalTapR .linearClamp y i ((i.val : Int) + k + 1) :=
    mul_nonneg hf0R hy2_0
  have hu1 : ofRat (1 - f) * evalTapR .linearClamp y i ((i.val : Int) + k) ≤ ofRat (1 - f) * B :=
    mul_le_mul_of_nonneg_left hy1_B h1mf0
  have hu2 : ofRat f * evalTapR .linearClamp y i ((i.val : Int) + k + 1) ≤ ofRat f * B :=
    mul_le_mul_of_nonneg_left hy2_B hf0R
  have hsumB : ofRat (R := R) (1 - f) * B + ofRat f * B = B := by
    rw [← right_distrib, ← ofRat_add]
    have h1f : (1 - f : Rat) + f = 1 := by
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    rw [h1f, one_mul]
  constructor
  · have h := ar_add_le hm1 hm2; rwa [zero_add] at h
  · have hle := ar_add_le hu1 hu2
    rwa [hsumB] at hle

/-- **Palindromic Sign-Mirroring Equivalence (`<= std3`):**
For any `s : Rat` and `neg = decide (s < 0)`, writing `a = if neg then -s else s`,
`m = ratFloor a`, `f = a - m ∈ [0, 1)`, the sign-mirrored 4-tap stencil matches `shiftOpVec`
identically (eliminating negative-shift subtraction rounding in `bwen_shf_apply_vec`)! -/
public theorem shiftOpVec_eq_mirrored (mode : ShiftMode) (n : Nat) (s : Rat) (y : RVec n)
    (i : Fin n) (neg : Bool) (m : Nat) (f : Rat)
    (hneg : neg = decide (s < 0))
    (ha : (if neg then -s else s) = (m : Rat) + f)
    (hf0 : 0 ≤ f) (hf1 : f < 1) :
    shiftOpVec mode n s y i =
      shfWeights mode f ⟨0, by decide⟩ *
        evalTapR mode y i
          (if neg then (i.val : Int) - (m : Int) + 1 else (i.val : Int) + (m : Int) - 1) +
      shfWeights mode f ⟨1, by decide⟩ *
        evalTapR mode y i
          (if neg then (i.val : Int) - (m : Int) else (i.val : Int) + (m : Int)) +
      shfWeights mode f ⟨2, by decide⟩ *
        evalTapR mode y i
          (if neg then (i.val : Int) - (m : Int) - 1 else (i.val : Int) + (m : Int) + 1) +
      shfWeights mode f ⟨3, by decide⟩ *
        evalTapR mode y i
          (if neg then (i.val : Int) - (m : Int) - 2 else (i.val : Int) + (m : Int) + 2) := by
  have _ := hneg
  unfold shiftOpVec shiftOpVecR
  cases neg with
  | false =>
    have hs : s = (m : Rat) + f := by simpa using ha
    have hk : ratFloor s = (m : Int) := by
      apply ratFloor_unique
      · rw [Rat.intCast_natCast, hs]
        have h := r_al (c := (m : Rat)) hf0; rwa [Rat.add_zero] at h
      · rw [Rat.intCast_natCast, hs]; exact r_add_lt_l hf1
    rw [hk]
    have hfeq : s - ((m : Int) : Rat) = f := by
      rw [Rat.intCast_natCast, hs, Rat.sub_eq_add_neg,
        show (m : Rat) + f + -(m : Rat) = f + ((m : Rat) + -(m : Rat)) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero]
    rw [hfeq]; rfl
  | true =>
    have hs : s = -((m : Rat) + f) := by
      have h1 : -s = (m : Rat) + f := by simpa using ha
      have h2 := congrArg Neg.neg h1; rwa [Rat.neg_neg] at h2
    by_cases hfzero : f = 0
    · subst hfzero
      have hs' : s = -(m : Rat) := by rw [hs, Rat.add_zero]
      have hk : ratFloor s = -(m : Int) := by
        apply ratFloor_unique
        · rw [Rat.intCast_neg, Rat.intCast_natCast, hs']; exact Rat.le_refl
        · rw [Rat.intCast_neg, Rat.intCast_natCast, hs']
          have h := r_add_lt_l (c := -(m : Rat)) (by decide : (0 : Rat) < 1)
          rwa [Rat.add_zero] at h
      rw [hk]
      have hfeq : s - ((-(m : Int) : Int) : Rat) = 0 := by
        rw [Rat.intCast_neg, Rat.intCast_natCast, hs', Rat.sub_self]
      rw [hfeq]
      obtain ⟨hw0, hw1, hw2, hw3⟩ := shfWeights_zero mode
      rw [hw0, hw1, hw2, hw3]
      have hidx : (i.val : Int) + -(m : Int) = (i.val : Int) - (m : Int) :=
        Int.sub_eq_add_neg.symm
      rw [hidx]
      change (0 : Rat) * _ + 1 * evalTapR mode y i ((i.val : Int) - (m : Int)) +
          0 * _ + 0 * _ =
        0 * _ + 1 * evalTapR mode y i ((i.val : Int) - (m : Int)) + 0 * _ + 0 * _
      simp only [Rat.zero_mul, Rat.zero_add, Rat.add_zero]
    · have hfpos : 0 < f := Rat.lt_of_le_of_ne hf0 (Ne.symm hfzero)
      have hk : ratFloor s = -((m : Int) + 1) := by
        apply ratFloor_unique
        · rw [Rat.intCast_neg, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one, hs]
          exact Rat.neg_le_neg (r_al (Rat.le_of_lt hf1))
        · rw [Rat.intCast_neg, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one, hs,
            Rat.neg_add, Rat.neg_add, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
          have hnegf : -f < 0 := by
            have h := r_add_lt_r (c := -f) hfpos
            rwa [Rat.zero_add, Rat.add_neg_cancel] at h
          have h := r_add_lt_l (c := -(m : Rat)) hnegf
          rwa [Rat.add_zero] at h
      rw [hk]
      have hfeq : s - ((-((m : Int) + 1) : Int) : Rat) = 1 - f := by
        rw [Rat.intCast_neg, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one, hs]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show -(m : Rat) + -f + ((m : Rat) + 1) =
          1 + -f + (-(m : Rat) + (m : Rat)) by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
      rw [hfeq]
      have hp0 := shfWeights_palindromic mode f ⟨0, by decide⟩
      have hp1 := shfWeights_palindromic mode f ⟨1, by decide⟩
      have hp2 := shfWeights_palindromic mode f ⟨2, by decide⟩
      have hp3 := shfWeights_palindromic mode f ⟨3, by decide⟩
      dsimp only at hp0 hp1 hp2 hp3
      rw [hp0, hp1, hp2, hp3]
      have hi0 : (i.val : Int) + -((m : Int) + 1) - 1 = (i.val : Int) - (m : Int) - 2 := by
        simp only [Int.sub_eq_add_neg, Int.neg_add]
        rw [show (i.val : Int) + (-(m : Int) + -1) + -1 =
          (i.val : Int) + -(m : Int) + (-1 + -1) by ac_rfl]; rfl
      have hi1 : (i.val : Int) + -((m : Int) + 1) = (i.val : Int) - (m : Int) - 1 := by
        simp only [Int.sub_eq_add_neg, Int.neg_add]; ac_rfl
      have hi2 : (i.val : Int) - (m : Int) - 1 + 1 = (i.val : Int) - (m : Int) := by
        rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero]
      have hi3 : (i.val : Int) - (m : Int) - 1 + 2 = (i.val : Int) - (m : Int) + 1 := by
        rw [Int.sub_eq_add_neg, Int.add_assoc, show (-1 : Int) + 2 = 1 by decide]
      rw [hi0, hi1, hi2, hi3]
      change shfWeights mode f ⟨3, by decide⟩ * evalTapR mode y i ((i.val : Int) - (m : Int) - 2) +
          shfWeights mode f ⟨2, by decide⟩ * evalTapR mode y i ((i.val : Int) - (m : Int) - 1) +
          shfWeights mode f ⟨1, by decide⟩ * evalTapR mode y i ((i.val : Int) - (m : Int)) +
          shfWeights mode f ⟨0, by decide⟩ * evalTapR mode y i ((i.val : Int) - (m : Int) + 1) =
        shfWeights mode f ⟨0, by decide⟩ * evalTapR mode y i ((i.val : Int) - (m : Int) + 1) +
          shfWeights mode f ⟨1, by decide⟩ * evalTapR mode y i ((i.val : Int) - (m : Int)) +
          shfWeights mode f ⟨2, by decide⟩ * evalTapR mode y i ((i.val : Int) - (m : Int) - 1) +
          shfWeights mode f ⟨3, by decide⟩ * evalTapR mode y i ((i.val : Int) - (m : Int) - 2)
      ac_rfl

/-! ## 3. `SameRegAndBox`, Perturbation Bound, & Shifted-Spectrum Objectives -/

/-- Two `UnifiedProb`s share identical feature dimension, regularizers, box bounds, and group
block structure (differing only in their data `(X, y)` vs `(X̃, ỹ)`). -/
public structure SameRegAndBox (P Ptilde : UnifiedProb) : Prop where
  hp : Ptilde.p = P.p
  hng : Ptilde.ng = P.ng
  hlamPos : ∀ j : Fin P.p, Ptilde.lamPos ⟨j.val, hp.symm ▸ j.isLt⟩ = P.lamPos j
  hlamNeg : ∀ j : Fin P.p, Ptilde.lamNeg ⟨j.val, hp.symm ▸ j.isLt⟩ = P.lamNeg j
  hrho : ∀ j : Fin P.p, Ptilde.rho ⟨j.val, hp.symm ▸ j.isLt⟩ = P.rho j
  hlo : ∀ j : Fin P.p, Ptilde.lo ⟨j.val, hp.symm ▸ j.isLt⟩ = P.lo j
  hhi : ∀ j : Fin P.p, Ptilde.hi ⟨j.val, hp.symm ▸ j.isLt⟩ = P.hi j
  hgPtr : ∀ k : Fin (P.effNg + 1),
    Ptilde.gPtr ⟨k.val, by dsimp only [UnifiedProb.effNg]; rw [hng]; exact k.isLt⟩ = P.gPtr k
  hgKind : ∀ g : Fin P.effNg,
    Ptilde.gKind ⟨g.val, by dsimp only [UnifiedProb.effNg]; rw [hng]; exact g.isLt⟩ = P.gKind g
  hgWeight : ∀ g : Fin P.effNg,
    Ptilde.gWeight ⟨g.val, by dsimp only [UnifiedProb.effNg]; rw [hng]; exact g.isLt⟩ = P.gWeight g

private theorem absR_le_of_sqR_le {R : Type u} [ArchimedeanField R] {a B : R}
    (hB : 0 ≤ B) (hsq : sqR a ≤ sqR B) : absR a ≤ B := by
  have hsq' : sqR (absR a) ≤ sqR B := by rw [absR_sq a]; exact hsq
  by_cases hle : absR a ≤ B
  · exact hle
  · exfalso
    have hgt : B < absR a := lt_iff_le_not_le.mpr ⟨(le_total _ _).resolve_left hle, hle⟩
    have hpos : 0 < absR a :=
      lt_iff_le_not_le.mpr ⟨le_trans hB (le_of_lt hgt),
        fun h0 => (lt_iff_le_not_le.mp hgt).2 (le_trans h0 hB)⟩
    have hlt : sqR B < sqR (absR a) := by
      unfold sqR
      have ha := mul_le_mul_of_nonneg_left (le_of_lt hgt) hB
      have hb := mul_lt_mul_of_pos_right hgt hpos
      exact lt_iff_le_not_le.mpr ⟨le_trans ha (le_of_lt hb),
        fun hba => (lt_iff_le_not_le.mp hb).2 (le_trans hba ha)⟩
    exact (lt_iff_le_not_le.mp hlt).2 hsq'

/-- **Residual Quadratic Perturbation Bound (`<= std3`, zero `sqrt`):**
If `‖u - v‖₂² ≤ δ²` (`0 ≤ δ`) and `‖v‖₂² ≤ B²` (`0 ≤ B`), then
`|½ ‖u‖₂² - ½ ‖v‖₂²| ≤ δ * B + ½ δ²` over EVERY `[ArchimedeanField R]`! -/
public theorem half_normSqR_perturb_bound {n : Nat} {R : Type u} [ArchimedeanField R]
    (u v : Fin n → R) {δ B : R} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hdiff : normSqR (fun i => u i - v i) ≤ sqR δ) (hv : normSqR v ≤ sqR B) :
    absR (ofRat (1 / 2) * normSqR u - ofRat (1 / 2) * normSqR v) ≤
      δ * B + ofRat (1 / 2) * sqR δ := by
  let d : Fin n → R := fun i => u i - v i
  have hdecomp : normSqR u - normSqR v = ofRat 2 * dotR d v + normSqR d := by
    unfold normSqR dotR sqR d
    rw [← finSumR_sub, ← finSumR_mul_left, ← finSumR_add]
    refine finSumR_congr fun i => ?_
    rw [ar_ofRat_two_mul, ar_sub_mul, ar_sub_mul, ar_mul_sub, ar_mul_sub]
    simp only [sub_eq_add_neg, ar_neg_add, ar_neg_neg]
    rw [show u i * v i + -(v i * v i) + (u i * v i + -(v i * v i)) +
          (u i * u i + -(u i * v i) + (-(v i * u i) + v i * v i)) =
        u i * u i + -(v i * v i) + (u i * v i + -(u i * v i)) +
          (u i * v i + -(u i * v i)) + (-(v i * v i) + v i * v i) by ac_rfl,
      add_neg_cancel, neg_add_cancel, add_zero, add_zero, add_zero]
  have hhalf : ofRat (1 / 2) * normSqR u - ofRat (1 / 2) * normSqR v =
      dotR d v + ofRat (1 / 2) * normSqR d := by
    rw [← ar_mul_sub, hdecomp, left_distrib, ← mul_assoc, ar_ofRat_half_two, one_mul]
  have hprod : normSqR d * normSqR v ≤ sqR (δ * B) := by
    have h1 : normSqR d * normSqR v ≤ sqR δ * sqR B :=
      le_trans (mul_le_mul_of_nonneg_right hdiff (normSqR_nonneg v))
        (mul_le_mul_of_nonneg_left hv (sqR_nonneg δ))
    have h2 : sqR δ * sqR B = sqR (δ * B) := by unfold sqR; ac_rfl
    exact h2 ▸ h1
  have hdot_le : absR (dotR d v) ≤ δ * B :=
    absR_le_of_sqR_le (mul_nonneg hδ hB) (le_trans (cauchy_schwarz_sqR d v) hprod)
  have htri : absR (dotR d v + ofRat (1 / 2) * normSqR d) ≤
      absR (dotR d v) + absR (ofRat (1 / 2) * normSqR d) := absR_triangle _ _
  have hd_abs : absR (ofRat (R := R) (1 / 2) * normSqR d) = ofRat (1 / 2) * normSqR d :=
    absR_of_nonneg (mul_nonneg (le_of_lt ofRat_half_pos) (normSqR_nonneg d))
  have hd_le : ofRat (R := R) (1 / 2) * normSqR d ≤ ofRat (1 / 2) * sqR δ :=
    mul_le_mul_of_nonneg_left hdiff (le_of_lt ofRat_half_pos)
  rw [hhalf]; exact le_trans htri (by rw [hd_abs]; exact ar_add_le hdot_le hd_le)

/-- Exact shifted-spectrum residual `T_{-δ} y - X β` over `[ArchimedeanField R]`. -/
@[expose] public def varProShiftedResR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (mode : ShiftMode) (δ : Rat) (β : Fin P.p → R) : Fin P.n → R :=
  fun i => ofRat (shiftOpVec mode P.n (-δ) P.y i) - finSumR (fun j => ofRat (P.X i j) * β j)

/-- Exact shifted-spectrum convex Tier-1/Tier-2 objective `½ ‖T_{-δ} y - X β‖₂² + reg(β)`
over `[ArchimedeanField R]`. -/
@[expose] public noncomputable def varProShiftedConvexObjR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (mode : ShiftMode) (δ : Rat)
    (β : Fin P.p → R) (s : Fin P.effNg → R) : R :=
  ofRat (1 / 2) * normSqR (varProShiftedResR P mode δ β) +
    finSumR (fun g : Fin P.effNg => P.blockPenR g β (s g))

/-- Exact `UnifiedProb + lam0` objective (unshifted) over `[ArchimedeanField R]`. -/
@[expose] public noncomputable def varProUnshiftedL0ObjR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) (β : Fin P.p → R) : R :=
  ofRat (1 / 2) * normSqR (P.resR β) +
    finSumR (fun j =>
      (open Classical in if β j = 0 then (0 : R) else ofRat (lam0 j)) +
        P.penCoordR j (β j))

/-- Exact shifted-spectrum `L0` objective `½ ‖T_{-δ} y - X β‖₂² + reg_L0(β)` over
`[ArchimedeanField R]`. -/
@[expose] public noncomputable def varProShiftedL0ObjR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) (mode : ShiftMode) (δ : Rat) (β : Fin P.p → R) : R :=
  ofRat (1 / 2) * normSqR (varProShiftedResR P mode δ β) +
    finSumR (fun j =>
      (open Classical in if β j = 0 then (0 : R) else ofRat (lam0 j)) +
        P.penCoordR j (β j))

public theorem varProShiftedL0ObjR_zero {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) (mode : ShiftMode) (β : Fin P.p → R) :
    varProShiftedL0ObjR P lam0 mode 0 β = varProUnshiftedL0ObjR P lam0 β := by
  unfold varProShiftedL0ObjR varProUnshiftedL0ObjR varProShiftedResR UnifiedProb.resR
    UnifiedProb.matVecR
  rw [Rat.neg_zero, shiftOp_zero_id]

private theorem finSumR_castV {a b : Nat} {R : Type u} [ArchimedeanField R]
    (h : a = b) (f : Fin b → R) :
    finSumR (fun i : Fin a => f ⟨i.val, h ▸ i.isLt⟩) = finSumR f := by
  subst h; rfl

private theorem rangeSumR_castV {a b : Nat} {R : Type u} [ArchimedeanField R]
    (h : a = b) (g0 g1 : Nat) (f : Fin b → R) :
    rangeSumR g0 g1 (fun i : Fin a => f ⟨i.val, h ▸ i.isLt⟩) = rangeSumR g0 g1 f := by
  subst h; rfl

public theorem sameRegAndBox_boxFeasR {R : Type u} [ArchimedeanField R]
    {P Ptilde : UnifiedProb} (h : SameRegAndBox P Ptilde) (β : Fin P.p → R) :
    Ptilde.BoxFeasR (fun j => β ⟨j.val, h.hp ▸ j.isLt⟩) ↔ P.BoxFeasR β := by
  unfold UnifiedProb.BoxFeasR
  constructor
  · intro hb j
    have h1 := hb ⟨j.val, h.hp.symm ▸ j.isLt⟩
    rw [h.hlo j, h.hhi j] at h1; exact h1
  · intro hb j
    have hj : j.val < P.p := h.hp ▸ j.isLt
    have h1 := hb ⟨j.val, hj⟩
    rw [h.hlo ⟨j.val, hj⟩, h.hhi ⟨j.val, hj⟩]; exact h1

public theorem sameRegAndBox_normBoundsR {R : Type u} [ArchimedeanField R]
    {P Ptilde : UnifiedProb} (h : SameRegAndBox P Ptilde)
    (β : Fin P.p → R) (s : Fin P.effNg → R) :
    Ptilde.NormBoundsR (fun j => β ⟨j.val, h.hp ▸ j.isLt⟩)
      (fun g => s ⟨g.val, by dsimp only [UnifiedProb.effNg] at g ⊢; rw [← h.hng]; exact g.isLt⟩) ↔
      P.NormBoundsR β s := by
  have heff : Ptilde.effNg = P.effNg := by dsimp only [UnifiedProb.effNg]; rw [h.hng]
  unfold UnifiedProb.NormBoundsR UnifiedProb.g0 UnifiedProb.g1
  constructor
  · intro hn g
    have hg' : g.val < Ptilde.effNg := heff.symm ▸ g.isLt
    have h1 := hn ⟨g.val, hg'⟩
    have hp0 : Ptilde.gPtr (Fin.castSucc ⟨g.val, hg'⟩) = P.gPtr g.castSucc := h.hgPtr g.castSucc
    have hp1 : Ptilde.gPtr (Fin.succ ⟨g.val, hg'⟩) = P.gPtr g.succ := h.hgPtr g.succ
    dsimp only at h1
    rw [hp0, hp1, rangeSumR_castV h.hp (f := fun j => sqR (β j))] at h1
    exact h1
  · intro hn g
    have hg' : g.val < P.effNg := heff ▸ g.isLt
    have h1 := hn ⟨g.val, hg'⟩
    have hp0 : Ptilde.gPtr g.castSucc = P.gPtr (Fin.castSucc ⟨g.val, hg'⟩) :=
      h.hgPtr (Fin.castSucc ⟨g.val, hg'⟩)
    have hp1 : Ptilde.gPtr g.succ = P.gPtr (Fin.succ ⟨g.val, hg'⟩) :=
      h.hgPtr (Fin.succ ⟨g.val, hg'⟩)
    dsimp only
    rw [hp0, hp1, rangeSumR_castV h.hp (f := fun j => sqR (β j))]
    exact h1

public theorem sameRegAndBox_pen_eq {R : Type u} [ArchimedeanField R]
    {P Ptilde : UnifiedProb} (h : SameRegAndBox P Ptilde)
    (β : Fin P.p → R) (s : Fin P.effNg → R) :
    finSumR (fun g : Fin Ptilde.effNg =>
      Ptilde.blockPenR g (fun j => β ⟨j.val, h.hp ▸ j.isLt⟩)
        (s ⟨g.val, by dsimp only [UnifiedProb.effNg] at g ⊢; rw [← h.hng]; exact g.isLt⟩)) =
      finSumR (fun g : Fin P.effNg => P.blockPenR g β (s g)) := by
  have heff : Ptilde.effNg = P.effNg := by dsimp only [UnifiedProb.effNg]; rw [h.hng]
  rw [← finSumR_castV heff (fun g : Fin P.effNg => P.blockPenR g β (s g))]
  refine finSumR_congr fun g => ?_
  have hg' : g.val < P.effNg := heff ▸ g.isLt
  let gP : Fin P.effNg := ⟨g.val, hg'⟩
  unfold UnifiedProb.blockPenR UnifiedProb.g0 UnifiedProb.g1 UnifiedProb.penCoordR
  have hp0 : Ptilde.gPtr g.castSucc = P.gPtr gP.castSucc := h.hgPtr gP.castSucc
  have hp1 : Ptilde.gPtr g.succ = P.gPtr gP.succ := h.hgPtr gP.succ
  have hk : Ptilde.gKind g = P.gKind gP := h.hgKind gP
  have hw : Ptilde.gWeight g = P.gWeight gP := h.hgWeight gP
  rw [hp0, hp1, hk, hw]
  have hbase : rangeSumR (P.gPtr gP.castSucc) (P.gPtr gP.succ)
      (fun j : Fin Ptilde.p =>
        ofRat (Ptilde.lamPos j) * posPartR (β ⟨j.val, h.hp ▸ j.isLt⟩) +
        ofRat (Ptilde.lamNeg j) * negPartR (β ⟨j.val, h.hp ▸ j.isLt⟩) +
        ofRat (Ptilde.rho j / 2) * sqR (β ⟨j.val, h.hp ▸ j.isLt⟩)) =
      rangeSumR (P.gPtr gP.castSucc) (P.gPtr gP.succ)
      (fun j : Fin P.p =>
        ofRat (P.lamPos j) * posPartR (β j) +
        ofRat (P.lamNeg j) * negPartR (β j) +
        ofRat (P.rho j / 2) * sqR (β j)) := by
    rw [← rangeSumR_castV h.hp]
    refine rangeSumR_congr fun j _ _ => ?_
    have hj' : j.val < P.p := h.hp ▸ j.isLt
    rw [h.hlamPos ⟨j.val, hj'⟩, h.hlamNeg ⟨j.val, hj'⟩, h.hrho ⟨j.val, hj'⟩]
  have habs : rangeSumR (P.gPtr gP.castSucc) (P.gPtr gP.succ)
      (fun j : Fin Ptilde.p => absR (β ⟨j.val, h.hp ▸ j.isLt⟩)) =
      rangeSumR (P.gPtr gP.castSucc) (P.gPtr gP.succ) (fun j : Fin P.p => absR (β j)) :=
    rangeSumR_castV h.hp _ _ (fun j : Fin P.p => absR (β j))
  rw [hbase, habs]

/-- **VarPro Shift Fit Perturbation Bound (`<= std3`, `[ArchimedeanField R]`):**
Because `P_shifted.X = P.X`, the residual error `r_approx(β) - r_exact(β) = y_out - T_{-δ} y`
is **independent of `β`**, yielding
`|½ ‖r_approx(β)‖₂² - ½ ‖r_exact(β)‖₂²| ≤ ε_y * R_r + ½ ε_y²`! -/
public theorem varpro_shift_fit_err_boundR {R : Type u} [ArchimedeanField R]
    (P Psh : UnifiedProb) (mode : ShiftMode) (δ : Rat)
    (hN : Psh.n = P.n) (hP : Psh.p = P.p)
    (hX : ∀ (i : Fin P.n) (j : Fin P.p),
      Psh.X ⟨i.val, hN.symm ▸ i.isLt⟩ ⟨j.val, hP.symm ▸ j.isLt⟩ = P.X i j)
    {εY : R} {Rr : R} (hεY : 0 ≤ εY) (hRr : 0 ≤ Rr)
    (hErrY : ofRat (R := R) (normSq (vecSub (fun i : Fin P.n => Psh.y ⟨i.val, hN.symm ▸ i.isLt⟩)
      (shiftOpVec mode P.n (-δ) P.y))) ≤ sqR εY)
    (β : Fin P.p → R)
    (hNormR : normSqR (varProShiftedResR P mode δ β) ≤ sqR Rr) :
    absR (ofRat (1 / 2) * normSqR (Psh.resR (fun j => β ⟨j.val, hP ▸ j.isLt⟩)) -
        ofRat (1 / 2) * normSqR (varProShiftedResR P mode δ β)) ≤
      εY * Rr + ofRat (1 / 2) * sqR εY := by
  let u : Fin P.n → R := fun i =>
    Psh.resR (fun j => β ⟨j.val, hP ▸ j.isLt⟩) ⟨i.val, hN.symm ▸ i.isLt⟩
  have huEq : normSqR (Psh.resR (fun j => β ⟨j.val, hP ▸ j.isLt⟩)) = normSqR u := by
    unfold normSqR u
    exact finSumR_castV hN (fun i : Fin P.n => sqR (Psh.resR (fun j => β ⟨j.val, hP ▸ j.isLt⟩)
      ⟨i.val, hN.symm ▸ i.isLt⟩))
  rw [huEq]
  have hdiffEq : ∀ i : Fin P.n,
      u i - varProShiftedResR P mode δ β i =
        ofRat (Psh.y ⟨i.val, hN.symm ▸ i.isLt⟩ - shiftOpVec mode P.n (-δ) P.y i) := fun i => by
    unfold u varProShiftedResR UnifiedProb.resR UnifiedProb.matVecR
    have hXsum : finSumR (fun j : Fin Psh.p =>
          ofRat (Psh.X ⟨i.val, hN.symm ▸ i.isLt⟩ j) * β ⟨j.val, hP ▸ j.isLt⟩) =
        finSumR (fun j : Fin P.p => ofRat (P.X i j) * β j) := by
      rw [← finSumR_castV hP]
      refine finSumR_congr fun j => ?_
      have hj : j.val < P.p := hP ▸ j.isLt
      rw [hX i ⟨j.val, hj⟩]
    rw [hXsum, ofRat_sub]
    simp only [sub_eq_add_neg, ar_neg_add, ar_neg_neg]
    rw [show ofRat (R := R) (Psh.y ⟨i.val, hN.symm ▸ i.isLt⟩) +
          -(finSumR fun j => ofRat (P.X i j) * β j) +
          (-ofRat (shiftOpVec mode P.n (-δ) P.y i) + finSumR fun j => ofRat (P.X i j) * β j) =
        ofRat (Psh.y ⟨i.val, hN.symm ▸ i.isLt⟩) + -ofRat (shiftOpVec mode P.n (-δ) P.y i) +
          (-(finSumR fun j => ofRat (P.X i j) * β j) +
            finSumR fun j => ofRat (P.X i j) * β j) by ac_rfl,
      neg_add_cancel, add_zero]
  have hdiffSq : normSqR (fun i => u i - varProShiftedResR P mode δ β i) ≤ sqR εY := by
    have hEq : normSqR (fun i => u i - varProShiftedResR P mode δ β i) =
        ofRat (normSq (vecSub (fun i : Fin P.n => Psh.y ⟨i.val, hN.symm ▸ i.isLt⟩)
          (shiftOpVec mode P.n (-δ) P.y))) := by
      unfold normSqR normSq vecSub sqR ratSq
      rw [ofRat_finSum]
      exact finSumR_congr fun i => by dsimp only; rw [hdiffEq i, ofRat_mul]
    rw [hEq]; exact hErrY
  exact half_normSqR_perturb_bound u (varProShiftedResR P mode δ β) hεY hRr hdiffSq hNormR

/-- **Tier-0 Convex Perturbation Transfer (`<= std3`, `[ArchimedeanField R]`):**
Lifts any convex `tol`-optimality certificate on `P_shifted` to `(tol + 2 * δHalf)`-optimality
on the exact shifted-spectrum objective `varProShiftedConvexObjR P mode δ` over EVERY `R`! -/
public theorem varpro_shift_convex_transferR {R : Type u} [ArchimedeanField R]
    (P Psh : UnifiedProb) (mode : ShiftMode) (δ : Rat) (hsame : SameRegAndBox P Psh)
    {βHat : Fin P.p → R} {sHat : Fin P.effNg → R} {tol δHalf : R}
    (hopt : ∀ (β' : Fin Psh.p → R) (s' : Fin Psh.effNg → R),
      Psh.BoxFeasR β' → Psh.NormBoundsR β' s' →
      Psh.objR (fun j => βHat ⟨j.val, hsame.hp ▸ j.isLt⟩)
        (fun g => sHat ⟨g.val, by
          dsimp only [UnifiedProb.effNg] at g ⊢; rw [← hsame.hng]; exact g.isLt⟩) -
        Psh.objR β' s' ≤ tol)
    (hfitErr : ∀ β : Fin P.p → R, P.BoxFeasR β →
      absR (ofRat (1 / 2) * normSqR (Psh.resR (fun j => β ⟨j.val, hsame.hp ▸ j.isLt⟩)) -
        ofRat (1 / 2) * normSqR (varProShiftedResR P mode δ β)) ≤ δHalf)
    (hβHat : P.BoxFeasR βHat) :
    ∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
      P.BoxFeasR β' → P.NormBoundsR β' s' →
      varProShiftedConvexObjR P mode δ βHat sHat -
        varProShiftedConvexObjR P mode δ β' s' ≤ tol + ofRat 2 * δHalf := by
  intro β' s' hβ' hs'
  have h1 := hopt (fun j => β' ⟨j.val, hsame.hp ▸ j.isLt⟩)
    (fun g => s' ⟨g.val, by
      dsimp only [UnifiedProb.effNg] at g ⊢; rw [← hsame.hng]; exact g.isLt⟩)
    ((sameRegAndBox_boxFeasR hsame β').mpr hβ')
    ((sameRegAndBox_normBoundsR hsame β' s').mpr hs')
  unfold UnifiedProb.objR at h1
  rw [sameRegAndBox_pen_eq hsame βHat sHat, sameRegAndBox_pen_eq hsame β' s'] at h1
  exact ar_transfer_2delta h1 (absR_le_iff.mp (hfitErr βHat hβHat))
    (absR_le_iff.mp (hfitErr β' hβ'))

/-- **Tier-0 Top-`M` `L0` Rashomon Perturbation Transfer (`<= std3`, `[ArchimedeanField R]`):**
Lifts any Top-`M` `tol`-optimality certificate on `P_shifted` to `(tol + 2 * δHalf)`-Top-`M`
Rashomon optimality on the exact shifted-spectrum objective `varProShiftedL0ObjR P lam0 mode δ`! -/
public theorem varpro_shift_l0_topm_transferR {R : Type u} [ArchimedeanField R]
    (P Psh : UnifiedProb) (lam0 : RVec P.p) (mode : ShiftMode) (δ : Rat)
    (hsame : SameRegAndBox P Psh)
    (Feas : (Fin P.p → R) → Prop) (poolLen poolM : Nat)
    (poolBeta : Nat → Fin P.p → R) {tol δHalf : R}
    (hpoolFeas : ∀ a : Nat, a < poolLen → Feas (poolBeta a))
    (hDom : ∀ β : Fin P.p → R, Feas β →
      (∀ a : Nat, a < poolLen → ¬ suppEqR β (poolBeta a)) →
      poolLen = poolM ∧ 0 < poolM ∧
        varProUnshiftedL0ObjR Psh (fun j => lam0 ⟨j.val, hsame.hp ▸ j.isLt⟩)
          (fun j => poolBeta (poolM - 1) ⟨j.val, hsame.hp ▸ j.isLt⟩) -
        varProUnshiftedL0ObjR Psh (fun j => lam0 ⟨j.val, hsame.hp ▸ j.isLt⟩)
          (fun j => β ⟨j.val, hsame.hp ▸ j.isLt⟩) ≤ tol)
    (hPerSupp : ∀ a : Nat, a < poolLen → ∀ β : Fin P.p → R, Feas β →
      suppEqR β (poolBeta a) →
      varProUnshiftedL0ObjR Psh (fun j => lam0 ⟨j.val, hsame.hp ▸ j.isLt⟩)
        (fun j => poolBeta a ⟨j.val, hsame.hp ▸ j.isLt⟩) -
      varProUnshiftedL0ObjR Psh (fun j => lam0 ⟨j.val, hsame.hp ▸ j.isLt⟩)
        (fun j => β ⟨j.val, hsame.hp ▸ j.isLt⟩) ≤ tol)
    (hfitErr : ∀ β : Fin P.p → R, Feas β →
      absR (ofRat (1 / 2) * normSqR (Psh.resR (fun j => β ⟨j.val, hsame.hp ▸ j.isLt⟩)) -
        ofRat (1 / 2) * normSqR (varProShiftedResR P mode δ β)) ≤ δHalf) :
    (∀ β : Fin P.p → R, Feas β →
      (∀ a : Nat, a < poolLen → ¬ suppEqR β (poolBeta a)) →
      poolLen = poolM ∧ 0 < poolM ∧
        varProShiftedL0ObjR P lam0 mode δ (poolBeta (poolM - 1)) -
          varProShiftedL0ObjR P lam0 mode δ β ≤ tol + ofRat 2 * δHalf) ∧
    (∀ a : Nat, a < poolLen → ∀ β : Fin P.p → R, Feas β →
      suppEqR β (poolBeta a) →
      varProShiftedL0ObjR P lam0 mode δ (poolBeta a) -
        varProShiftedL0ObjR P lam0 mode δ β ≤ tol + ofRat 2 * δHalf) := by
  have hPenEq : ∀ β : Fin P.p → R,
      finSumR (fun j : Fin Psh.p =>
        (open Classical in if β ⟨j.val, hsame.hp ▸ j.isLt⟩ = 0 then (0 : R)
          else ofRat (lam0 ⟨j.val, hsame.hp ▸ j.isLt⟩)) +
        Psh.penCoordR j (β ⟨j.val, hsame.hp ▸ j.isLt⟩)) =
      finSumR (fun j : Fin P.p =>
        (open Classical in if β j = 0 then (0 : R) else ofRat (lam0 j)) +
        P.penCoordR j (β j)) := fun β => by
    rw [← finSumR_castV hsame.hp]
    refine finSumR_congr fun j => ?_
    have hj' : j.val < P.p := hsame.hp ▸ j.isLt
    unfold UnifiedProb.penCoordR
    rw [hsame.hlamPos ⟨j.val, hj'⟩, hsame.hlamNeg ⟨j.val, hj'⟩, hsame.hrho ⟨j.val, hj'⟩]
  constructor
  · intro β hβ hnot
    obtain ⟨hpm, hpos, hle⟩ := hDom β hβ hnot
    refine ⟨hpm, hpos, ?_⟩
    unfold varProUnshiftedL0ObjR at hle
    rw [hPenEq (poolBeta (poolM - 1)), hPenEq β] at hle
    have hlt : poolM - 1 < poolLen := hpm.symm ▸ Nat.sub_lt hpos (by decide)
    exact ar_transfer_2delta hle (absR_le_iff.mp (hfitErr (poolBeta (poolM - 1)) (hpoolFeas _ hlt)))
      (absR_le_iff.mp (hfitErr β hβ))
  · intro a ha β hβ hsupp
    have hle := hPerSupp a ha β hβ hsupp
    unfold varProUnshiftedL0ObjR at hle
    rw [hPenEq (poolBeta a), hPenEq β] at hle
    exact ar_transfer_2delta hle (absR_le_iff.mp (hfitErr (poolBeta a) (hpoolFeas a ha)))
      (absR_le_iff.mp (hfitErr β hβ))

/-- **Certified Strict Improvement over `δ = 0` (`<= std3`, `[ArchimedeanField R]`):**
Whenever a certified shifted solution `βHat` satisfies `P_shifted.obj(βHat) ≤ pool_pHi_0`, the
shift perturbation satisfies `|fit_approx(βHat) - fit_exact(βHat)| ≤ δHalf`, an unshifted
certified lower bound `P_lo_0` lower-bounds `varProUnshiftedL0ObjR P lam0 β` across all feasible
`β`, AND `ofRat pool_pHi_0 + δHalf < P_lo_0`, the exact shifted-spectrum objective at `βHat` is
**strictly smaller** than the unshifted (`δ = 0`) objective at EVERY feasible `β ∈ R^p`! -/
public theorem varpro_shift_strict_improvement_R {R : Type u} [ArchimedeanField R]
    (P Psh : UnifiedProb) (lam0 : RVec P.p) (mode : ShiftMode) (δ : Rat)
    (hsame : SameRegAndBox P Psh)
    (Feas : (Fin P.p → R) → Prop) (βHat : Fin P.p → R)
    {poolPHi0 : Rat} {δHalf P_lo0 : R}
    (hUb : varProUnshiftedL0ObjR Psh (fun j => lam0 ⟨j.val, hsame.hp ▸ j.isLt⟩)
        (fun j => βHat ⟨j.val, hsame.hp ▸ j.isLt⟩) ≤ ofRat poolPHi0)
    (hFitErr : absR (ofRat (1 / 2) *
          normSqR (Psh.resR (fun j => βHat ⟨j.val, hsame.hp ▸ j.isLt⟩)) -
        ofRat (1 / 2) * normSqR (varProShiftedResR P mode δ βHat)) ≤ δHalf)
    (hUnshLb : ∀ β : Fin P.p → R, Feas β → P_lo0 ≤ varProUnshiftedL0ObjR P lam0 β)
    (hStrict : ofRat poolPHi0 + δHalf < P_lo0) :
    ∀ β : Fin P.p → R, Feas β →
      varProShiftedL0ObjR P lam0 mode δ βHat < varProUnshiftedL0ObjR P lam0 β := by
  have hPenEq :
      finSumR (fun j : Fin Psh.p =>
        (open Classical in if βHat ⟨j.val, hsame.hp ▸ j.isLt⟩ = 0 then (0 : R)
          else ofRat (lam0 ⟨j.val, hsame.hp ▸ j.isLt⟩)) +
        Psh.penCoordR j (βHat ⟨j.val, hsame.hp ▸ j.isLt⟩)) =
      finSumR (fun j : Fin P.p =>
        (open Classical in if βHat j = 0 then (0 : R) else ofRat (lam0 j)) +
        P.penCoordR j (βHat j)) := by
    rw [← finSumR_castV hsame.hp]
    refine finSumR_congr fun j => ?_
    have hj' : j.val < P.p := hsame.hp ▸ j.isLt
    unfold UnifiedProb.penCoordR
    rw [hsame.hlamPos ⟨j.val, hj'⟩, hsame.hlamNeg ⟨j.val, hj'⟩, hsame.hrho ⟨j.val, hj'⟩]
  unfold varProUnshiftedL0ObjR at hUb
  rw [hPenEq] at hUb
  have he := absR_le_iff.mp hFitErr
  have hShLe : varProShiftedL0ObjR P lam0 mode δ βHat ≤ ofRat poolPHi0 + δHalf := by
    unfold varProShiftedL0ObjR
    have hdiff : ofRat (1 / 2) * normSqR (varProShiftedResR P mode δ βHat) -
        ofRat (1 / 2) * normSqR (Psh.resR (fun j => βHat ⟨j.val, hsame.hp ▸ j.isLt⟩)) ≤ δHalf := by
      have h := ar_neg_le_neg he.1
      rwa [ar_neg_neg, sub_eq_add_neg, ar_neg_add, ar_neg_neg, add_comm, ← sub_eq_add_neg] at h
    have hcomb := ar_add_le hUb hdiff
    have hre : ofRat (1 / 2) * normSqR (Psh.resR (fun j => βHat ⟨j.val, hsame.hp ▸ j.isLt⟩)) +
        finSumR (fun j : Fin P.p =>
          (open Classical in if βHat j = 0 then (0 : R) else ofRat (lam0 j)) +
            P.penCoordR j (βHat j)) +
        (ofRat (1 / 2) * normSqR (varProShiftedResR P mode δ βHat) -
          ofRat (1 / 2) * normSqR (Psh.resR (fun j => βHat ⟨j.val, hsame.hp ▸ j.isLt⟩))) =
        ofRat (1 / 2) * normSqR (varProShiftedResR P mode δ βHat) +
        finSumR (fun j : Fin P.p =>
          (open Classical in if βHat j = 0 then (0 : R) else ofRat (lam0 j)) +
            P.penCoordR j (βHat j)) := by
      rw [sub_eq_add_neg,
        show ofRat (1 / 2) * normSqR (Psh.resR (fun j => βHat ⟨j.val, hsame.hp ▸ j.isLt⟩)) +
            finSumR (fun j : Fin P.p =>
              (open Classical in if βHat j = 0 then (0 : R) else ofRat (lam0 j)) +
                P.penCoordR j (βHat j)) +
            (ofRat (1 / 2) * normSqR (varProShiftedResR P mode δ βHat) +
              -(ofRat (1 / 2) * normSqR (Psh.resR (fun j => βHat ⟨j.val, hsame.hp ▸ j.isLt⟩)))) =
          ofRat (1 / 2) * normSqR (varProShiftedResR P mode δ βHat) +
            finSumR (fun j : Fin P.p =>
              (open Classical in if βHat j = 0 then (0 : R) else ofRat (lam0 j)) +
                P.penCoordR j (βHat j)) +
            (ofRat (1 / 2) * normSqR (Psh.resR (fun j => βHat ⟨j.val, hsame.hp ▸ j.isLt⟩)) +
              -(ofRat (1 / 2) *
                normSqR (Psh.resR (fun j => βHat ⟨j.val, hsame.hp ▸ j.isLt⟩)))) by ac_rfl,
        add_neg_cancel, add_zero]
    rwa [hre] at hcomb
  intro β hβ
  have hLb := hUnshLb β hβ
  have hlt1 : varProShiftedL0ObjR P lam0 mode δ βHat < P_lo0 := by
    exact lt_iff_le_not_le.mpr ⟨le_trans hShLe (le_of_lt hStrict),
      fun h => (lt_iff_le_not_le.mp hStrict).2 (le_trans h hShLe)⟩
  exact lt_iff_le_not_le.mpr ⟨le_trans (le_of_lt hlt1) hLb,
    fun h => (lt_iff_le_not_le.mp hlt1).2 (le_trans hLb h)⟩

#assert_std3 shiftOp_zero_id
#assert_std3 shiftOpR_zero_id
#assert_std3 catmullRom_reproduces_affineR
#assert_std3 linearShift_preserves_nonneg_and_linfR
#assert_std3 shiftOpVec_eq_mirrored
#assert_std3 half_normSqR_perturb_bound
#assert_std3 varpro_shift_fit_err_boundR
#assert_std3 varpro_shift_convex_transferR
#assert_std3 varpro_shift_l0_topm_transferR
#assert_std3 varpro_shift_strict_improvement_R

end LeanQbe.T.Examples.NumOpt.Spec.Spectral.VarProShift
