/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardDuality
import Init.Grind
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

/-! ### Private `Lean.Grind` Ordered-Ring Instances for `[ArchimedeanField R]` -/

private def powRV {R : Type u} [ArchimedeanField R] (a : R) : Nat → R
  | 0 => ofRat 1
  | n + 1 => powRV a n * a

private theorem archOfNatV_eq {R : Type u} [ArchimedeanField R] (n : Nat) :
    @OfNat.ofNat R n
      (match n with | 0 => inferInstance | k + 1 => ⟨ofRat ((k + 1 : Nat) : Rat)⟩) =
      ofRat (n : Rat) := by
  cases n with
  | zero => exact ofRat_zero.symm
  | succ _ => rfl

private instance (priority := low) instGrindCommRingV {R : Type u} [ArchimedeanField R] :
    Lean.Grind.CommRing R where
  ofNat := fun | 0 => inferInstance | n + 1 => ⟨ofRat ((n + 1 : Nat) : Rat)⟩
  natCast := ⟨fun n => ofRat (n : Rat)⟩
  intCast := ⟨fun z => ofRat (z : Rat)⟩
  npow := ⟨powRV⟩
  nsmul := ⟨fun n a => ofRat (n : Rat) * a⟩
  zsmul := ⟨fun z a => ofRat (z : Rat) * a⟩
  add_assoc := add_assoc; add_comm := add_comm; add_zero := add_zero
  neg_add_cancel := neg_add_cancel; sub_eq_add_neg := sub_eq_add_neg
  mul_assoc := mul_assoc; mul_comm := mul_comm; mul_one := mul_one; one_mul := one_mul
  left_distrib := left_distrib; right_distrib := right_distrib
  zero_mul := zero_mul; mul_zero := mul_zero; pow_zero _ := rfl; pow_succ _ _ := rfl
  ofNat_succ n := by
    change ofRat ((n + 1 : Nat) : Rat) =
      @OfNat.ofNat R n
        (match n with | 0 => inferInstance | k + 1 => ⟨ofRat ((k + 1 : Nat) : Rat)⟩)
        + ofRat ((1 : Nat) : Rat)
    rw [archOfNatV_eq n, Rat.natCast_add, ofRat_add]
  ofNat_eq_natCast n := archOfNatV_eq n
  intCast_neg i := by
    change ofRat ((-i : Int) : Rat) = -ofRat (i : Rat); rw [Rat.intCast_neg, ofRat_neg]
  neg_zsmul i a := by
    change ofRat ((-i : Int) : Rat) * a = -(ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, ofRat_neg, neg_mul]
  intCast_ofNat n := by
    rw [archOfNatV_eq n]
    change ofRat ((n : Int) : Rat) = ofRat (n : Rat)
    rw [Rat.intCast_natCast]

private instance (priority := low) instStdLinearOrderV {R : Type u} [ArchimedeanField R] :
    Std.IsLinearOrder R where
  le_refl := le_refl; le_trans _ _ _ := le_trans; le_antisymm _ _ := le_antisymm
  le_total := le_total

private instance (priority := low) instStdLawfulLTV {R : Type u} [ArchimedeanField R] :
    Std.LawfulOrderLT R where
  lt_iff _ _ := lt_iff_le_not_le

private instance (priority := low) instGrindOrderedAddV {R : Type u} [ArchimedeanField R] :
    Lean.Grind.OrderedAdd R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩

private instance (priority := low) instGrindOrderedRingV {R : Type u} [ArchimedeanField R] :
    Lean.Grind.OrderedRing R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩
  zero_lt_one := zero_lt_one
  mul_lt_mul_of_pos_left h hc := mul_lt_mul_of_pos_left h hc
  mul_lt_mul_of_pos_right h hc := mul_lt_mul_of_pos_right h hc

@[local grind =] private theorem ofRat_zero_grV {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) 0 = (0 : R) := ofRat_zero
@[local grind =] private theorem ofRat_one_mul_grV {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 1 * x = x := one_mul x
@[local grind =] private theorem mul_ofRat_one_grV {R : Type u} [ArchimedeanField R] (x : R) :
    x * ofRat (R := R) 1 = x := mul_one x
@[local grind =] private theorem ofRat_two_mul_grV {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 2 * x = x + x := by
  have h2 : ofRat (R := R) 2 = ofRat 1 + ofRat 1 := by
    rw [← ofRat_add]; exact congrArg ofRat (by grind)
  rw [h2, right_distrib, one_mul]
@[local grind =] private theorem mul_ofRat_two_grV {R : Type u} [ArchimedeanField R] (x : R) :
    x * ofRat (R := R) 2 = x + x := by rw [mul_comm, ofRat_two_mul_grV]
@[local grind =] private theorem ofRat_half_two_grV {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := by
  rw [← ofRat_mul]; exact congrArg ofRat (by grind)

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
  have hdp : (0 : Int) < (q.den : Int) := by have := q.den_pos; omega
  have hdiv : (q.den : Int) * (q.num / (q.den : Int)) + q.num % (q.den : Int) = q.num :=
    Int.mul_ediv_add_emod q.num (q.den : Int)
  have hmod0 : 0 ≤ q.num % (q.den : Int) := Int.emod_nonneg q.num (by omega)
  have hmodLt : q.num % (q.den : Int) < (q.den : Int) := Int.emod_lt_of_pos q.num hdp
  have hloI : ratFloor q * (q.den : Int) ≤ q.num := by
    dsimp only [ratFloor]; grind
  have hhiI : q.num < (ratFloor q + 1) * (q.den : Int) := by
    dsimp only [ratFloor]; grind
  constructor
  · rw [Rat.le_iff]
    change (ratFloor q : Int) * (q.den : Int) ≤ q.num * (1 : Nat)
    omega
  · have hadd : ((ratFloor q : Rat) + 1) = ((ratFloor q + 1 : Int) : Rat) := by
      rw [Rat.intCast_add, Rat.intCast_one]
    rw [hadd, Rat.lt_iff]
    change q.num * (1 : Nat) < (ratFloor q + 1) * (q.den : Int)
    omega

public theorem ratFloor_unique {q : Rat} {k : Int}
    (hlo : (k : Rat) ≤ q) (hhi : q < (k : Rat) + 1) : ratFloor q = k := by
  obtain ⟨h1, h2⟩ := ratFloor_bounds q
  have hlt1 : (ratFloor q : Rat) < (k : Rat) + 1 := by grind
  have hlt2 : (k : Rat) < (ratFloor q : Rat) + 1 := by grind
  have hi1 : ratFloor q < k + 1 := by
    have : ((ratFloor q : Int) : Rat) < ((k + 1 : Int) : Rat) := by
      rwa [Rat.intCast_add, Rat.intCast_one]
    exact (Rat.intCast_lt_intCast).mp this
  have hi2 : k < ratFloor q + 1 := by
    have : ((k : Int) : Rat) < ((ratFloor q + 1 : Int) : Rat) := by
      rwa [Rat.intCast_add, Rat.intCast_one]
    exact (Rat.intCast_lt_intCast).mp this
  omega

public theorem ratFloor_zero : ratFloor 0 = 0 :=
  ratFloor_unique (by grind) (by grind)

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
    shfWeights mode 0 ⟨0, by omega⟩ = 0 ∧
    shfWeights mode 0 ⟨1, by omega⟩ = 1 ∧
    shfWeights mode 0 ⟨2, by omega⟩ = 0 ∧
    shfWeights mode 0 ⟨3, by omega⟩ = 0 := by
  cases mode <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [shfWeights] <;> grind

public theorem shfWeights_sum_one (mode : ShiftMode) (f : Rat) :
    shfWeights mode f ⟨0, by omega⟩ + shfWeights mode f ⟨1, by omega⟩ +
      shfWeights mode f ⟨2, by omega⟩ + shfWeights mode f ⟨3, by omega⟩ = 1 := by
  cases mode <;> dsimp only [shfWeights] <;> grind

public theorem shfWeights_first_moment (mode : ShiftMode) (f : Rat) :
    (-1 : Rat) * shfWeights mode f ⟨0, by omega⟩ +
      0 * shfWeights mode f ⟨1, by omega⟩ +
      1 * shfWeights mode f ⟨2, by omega⟩ +
      2 * shfWeights mode f ⟨3, by omega⟩ = f := by
  cases mode <;> dsimp only [shfWeights] <;> grind

/-- Exact palindromic symmetry of BOTH linear and Catmull-Rom 4-tap weights:
`w_t(1 - f) = w_{3 - t}(f)`. -/
public theorem shfWeights_palindromic (mode : ShiftMode) (f : Rat) (t : Fin 4) :
    shfWeights mode (1 - f) t = shfWeights mode f ⟨3 - t.val, by omega⟩ := by
  cases mode <;>
    (match t with
     | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => dsimp only [shfWeights]; grind)

public theorem shfWeights_linear_nonneg {f : Rat} (h0 : 0 ≤ f) (h1 : f ≤ 1) (t : Fin 4) :
    0 ≤ shfWeights .linearClamp f t := by
  match t with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => dsimp only [shfWeights]; grind

/-- Clamped out-of-bounds lookup on `y : Fin n → R` (`n ≥ 1`). -/
@[expose] public def evalClampR {n : Nat} {R : Type u} [ArchimedeanField R]
    (hn : 0 < n) (y : Fin n → R) (idx : Int) : R :=
  if idx < 0 then y ⟨0, hn⟩
  else if hlt : idx.toNat < n then y ⟨idx.toNat, hlt⟩
  else y ⟨n - 1, by omega⟩

/-- Linearly extrapolated out-of-bounds lookup on `y : Fin n → R` (`n ≥ 2`). -/
@[expose] public def evalLinExtrapR {n : Nat} {R : Type u} [ArchimedeanField R]
    (hn : 2 ≤ n) (y : Fin n → R) (idx : Int) : R :=
  if hge : 0 ≤ idx then
    if hlt : idx.toNat < n then y ⟨idx.toNat, hlt⟩
    else
      y ⟨n - 1, by omega⟩ +
        ofRat ((idx - ((n - 1 : Nat) : Int)) : Rat) *
          (y ⟨n - 1, by omega⟩ - y ⟨n - 2, by omega⟩)
  else
    y ⟨0, by omega⟩ + ofRat (idx : Rat) * (y ⟨1, by omega⟩ - y ⟨0, by omega⟩)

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
    ofRat (w ⟨0, by omega⟩) * evalTapR mode y i ((i.val : Int) + k - 1) +
    ofRat (w ⟨1, by omega⟩) * evalTapR mode y i ((i.val : Int) + k) +
    ofRat (w ⟨2, by omega⟩) * evalTapR mode y i ((i.val : Int) + k + 1) +
    ofRat (w ⟨3, by omega⟩) * evalTapR mode y i ((i.val : Int) + k + 2)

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
    have hnot : ¬((i.val : Int) < 0) := by omega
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
  have hf : (0 : Rat) - ((0 : Int) : Rat) = 0 := by grind
  rw [hf]
  obtain ⟨hw0, hw1, hw2, hw3⟩ := shfWeights_zero mode
  rw [hw0, hw1, hw2, hw3, Int.add_zero, evalTapR_in_bounds mode y i]
  grind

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
        have : (n - 1 : Nat) = (n - 2 : Nat) + 1 := by omega
        rw [this, Rat.natCast_add]; grind
      have hdiff : (c0 + c1 * ofRat ((n - 1 : Nat) : Rat)) -
          (c0 + c1 * ofRat ((n - 2 : Nat) : Rat)) = c1 := by
        have hsub : ofRat (R := R) ((n - 1 : Nat) : Rat) - ofRat ((n - 2 : Nat) : Rat) =
            ofRat 1 := by
          rw [← ofRat_sub, h1]
        have : c1 * ofRat ((n - 1 : Nat) : Rat) - c1 * ofRat ((n - 2 : Nat) : Rat) =
            c1 * (ofRat ((n - 1 : Nat) : Rat) - ofRat ((n - 2 : Nat) : Rat)) := by grind
        grind
      rw [hdiff, Rat.intCast_natCast, ofRat_sub]
      grind
  · simp only [hge, ↓reduceDIte]
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h0, h1]
    grind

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
  change ofRat (w ⟨0, by omega⟩) * evalTapR .catmullLinExtrap _ i ((i.val : Int) + k - 1) +
    ofRat (w ⟨1, by omega⟩) * evalTapR .catmullLinExtrap _ i ((i.val : Int) + k) +
    ofRat (w ⟨2, by omega⟩) * evalTapR .catmullLinExtrap _ i ((i.val : Int) + k + 1) +
    ofRat (w ⟨3, by omega⟩) * evalTapR .catmullLinExtrap _ i ((i.val : Int) + k + 2) =
    c0 + c1 * (ofRat (i.val : Rat) + ofRat δ)
  rw [het, het, het, het]
  have hsum : ofRat (R := R) (w ⟨0, by omega⟩) + ofRat (w ⟨1, by omega⟩) +
      ofRat (w ⟨2, by omega⟩) + ofRat (w ⟨3, by omega⟩) = ofRat 1 := by
    rw [← ofRat_add, ← ofRat_add, ← ofRat_add]
    exact congrArg ofRat (shfWeights_sum_one .catmullLinExtrap f)
  have hmom : (-ofRat (R := R) 1) * ofRat (w ⟨0, by omega⟩) +
      ofRat (w ⟨2, by omega⟩) + ofRat 2 * ofRat (w ⟨3, by omega⟩) = ofRat f := by
    have h1 := congrArg (ofRat (R := R)) (shfWeights_first_moment .catmullLinExtrap f)
    simp only [ofRat_add, ofRat_mul, ofRat_neg, ofRat_zero] at h1
    grind
  have hc0 : (((i.val : Int) + k - 1 : Int) : Rat) = (i.val : Rat) + (k : Rat) - 1 := by
    rw [Rat.intCast_sub, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one]
  have hc1 : (((i.val : Int) + k : Int) : Rat) = (i.val : Rat) + (k : Rat) := by
    rw [Rat.intCast_add, Rat.intCast_natCast]
  have hc2 : (((i.val : Int) + k + 1 : Int) : Rat) = (i.val : Rat) + (k : Rat) + 1 := by
    rw [Rat.intCast_add, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one]
  have hc3 : (((i.val : Int) + k + 2 : Int) : Rat) = (i.val : Rat) + (k : Rat) + 2 := by
    rw [Rat.intCast_add, Rat.intCast_add, Rat.intCast_natCast]; rfl
  have hfδ : ofRat (R := R) (k : Rat) + ofRat f = ofRat δ := by
    rw [← ofRat_add]; exact congrArg ofRat (by dsimp only [f]; grind)
  rw [hc0, hc1, hc2, hc3]
  simp only [ofRat_add, ofRat_sub]
  have hlin :
      ofRat (w ⟨0, by omega⟩) * (c0 + c1 * (ofRat (i.val : Rat) + ofRat (k : Rat) - ofRat 1)) +
      ofRat (w ⟨1, by omega⟩) * (c0 + c1 * (ofRat (i.val : Rat) + ofRat (k : Rat))) +
      ofRat (w ⟨2, by omega⟩) * (c0 + c1 * (ofRat (i.val : Rat) + ofRat (k : Rat) + ofRat 1)) +
      ofRat (w ⟨3, by omega⟩) * (c0 + c1 * (ofRat (i.val : Rat) + ofRat (k : Rat) + ofRat 2)) =
      (ofRat (w ⟨0, by omega⟩) + ofRat (w ⟨1, by omega⟩) +
        ofRat (w ⟨2, by omega⟩) + ofRat (w ⟨3, by omega⟩)) *
          (c0 + c1 * (ofRat (i.val : Rat) + ofRat (k : Rat))) +
      c1 * ((-ofRat 1) * ofRat (w ⟨0, by omega⟩) + ofRat (w ⟨2, by omega⟩) +
        ofRat 2 * ofRat (w ⟨3, by omega⟩)) := by
    grind
  rw [hlin, hsum, hmom, one_mul]
  grind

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
  have hf0 : 0 ≤ f := by dsimp only [f, k]; grind
  have hf1 : f ≤ 1 := by dsimp only [f, k]; grind
  have h1mf0 : (0 : R) ≤ ofRat (1 - f) := ofRat_nonneg (by grind)
  have hf0R : (0 : R) ≤ ofRat f := ofRat_nonneg hf0
  obtain ⟨hy1_0, hy1_B⟩ := hclamp ((i.val : Int) + k)
  obtain ⟨hy2_0, hy2_B⟩ := hclamp ((i.val : Int) + k + 1)
  have hsimpl : ofRat (R := R) (shfWeights .linearClamp f ⟨0, by omega⟩) *
        evalTapR .linearClamp y i ((i.val : Int) + k - 1) +
      ofRat (shfWeights .linearClamp f ⟨1, by omega⟩) *
        evalTapR .linearClamp y i ((i.val : Int) + k) +
      ofRat (shfWeights .linearClamp f ⟨2, by omega⟩) *
        evalTapR .linearClamp y i ((i.val : Int) + k + 1) +
      ofRat (shfWeights .linearClamp f ⟨3, by omega⟩) *
        evalTapR .linearClamp y i ((i.val : Int) + k + 2) =
      ofRat (1 - f) * evalTapR .linearClamp y i ((i.val : Int) + k) +
      ofRat f * evalTapR .linearClamp y i ((i.val : Int) + k + 1) := by
    dsimp only [shfWeights]; grind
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
    have : (1 - f : Rat) + f = 1 := by grind
    rw [this, one_mul]
  constructor
  · grind
  · have hle := le_trans (add_le_add_right hu1 _) (add_le_add_left hu2 _)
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
      shfWeights mode f ⟨0, by omega⟩ *
        evalTapR mode y i
          (if neg then (i.val : Int) - (m : Int) + 1 else (i.val : Int) + (m : Int) - 1) +
      shfWeights mode f ⟨1, by omega⟩ *
        evalTapR mode y i
          (if neg then (i.val : Int) - (m : Int) else (i.val : Int) + (m : Int)) +
      shfWeights mode f ⟨2, by omega⟩ *
        evalTapR mode y i
          (if neg then (i.val : Int) - (m : Int) - 1 else (i.val : Int) + (m : Int) + 1) +
      shfWeights mode f ⟨3, by omega⟩ *
        evalTapR mode y i
          (if neg then (i.val : Int) - (m : Int) - 2 else (i.val : Int) + (m : Int) + 2) := by
  unfold shiftOpVec shiftOpVecR
  cases neg with
  | false =>
    have hs : s = (m : Rat) + f := by simpa using ha
    have hk : ratFloor s = (m : Int) := by
      apply ratFloor_unique
      · rw [Rat.intCast_natCast, hs]; grind
      · rw [Rat.intCast_natCast, hs]; grind
    rw [hk]
    have hfeq : s - ((m : Int) : Rat) = f := by rw [Rat.intCast_natCast, hs]; grind
    rw [hfeq]; rfl
  | true =>
    have hs : s = -((m : Rat) + f) := by
      have h1 : -s = (m : Rat) + f := by simpa using ha
      grind
    by_cases hfzero : f = 0
    · subst hfzero
      have hk : ratFloor s = -(m : Int) := by
        apply ratFloor_unique
        · rw [Rat.intCast_neg, Rat.intCast_natCast, hs]; grind
        · rw [Rat.intCast_neg, Rat.intCast_natCast, hs]; grind
      rw [hk]
      have hfeq : s - ((-(m : Int) : Int) : Rat) = 0 := by
        rw [Rat.intCast_neg, Rat.intCast_natCast, hs]; grind
      rw [hfeq]
      obtain ⟨hw0, hw1, hw2, hw3⟩ := shfWeights_zero mode
      rw [hw0, hw1, hw2, hw3]
      have hidx : (i.val : Int) + -(m : Int) = (i.val : Int) - (m : Int) := by omega
      rw [hidx]; grind
    · have hfpos : 0 < f := by grind
      have hk : ratFloor s = -((m : Int) + 1) := by
        apply ratFloor_unique
        · rw [Rat.intCast_neg, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one, hs]; grind
        · rw [Rat.intCast_neg, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one, hs]; grind
      rw [hk]
      have hfeq : s - ((-((m : Int) + 1) : Int) : Rat) = 1 - f := by
        rw [Rat.intCast_neg, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one, hs]; grind
      rw [hfeq]
      have hp0 := shfWeights_palindromic mode f ⟨0, by omega⟩
      have hp1 := shfWeights_palindromic mode f ⟨1, by omega⟩
      have hp2 := shfWeights_palindromic mode f ⟨2, by omega⟩
      have hp3 := shfWeights_palindromic mode f ⟨3, by omega⟩
      dsimp only at hp0 hp1 hp2 hp3
      rw [hp0, hp1, hp2, hp3]
      have hi0 : (i.val : Int) + -((m : Int) + 1) - 1 = (i.val : Int) - (m : Int) - 2 := by omega
      have hi1 : (i.val : Int) + -((m : Int) + 1) = (i.val : Int) - (m : Int) - 1 := by omega
      have hi2 : (i.val : Int) - (m : Int) - 1 + 1 = (i.val : Int) - (m : Int) := by omega
      have hi3 : (i.val : Int) - (m : Int) - 1 + 2 = (i.val : Int) - (m : Int) + 1 := by omega
      rw [hi0, hi1, hi2, hi3]
      change shfWeights mode f ⟨3, by omega⟩ * evalTapR mode y i ((i.val : Int) - (m : Int) - 2) +
          shfWeights mode f ⟨2, by omega⟩ * evalTapR mode y i ((i.val : Int) - (m : Int) - 1) +
          shfWeights mode f ⟨1, by omega⟩ * evalTapR mode y i ((i.val : Int) - (m : Int)) +
          shfWeights mode f ⟨0, by omega⟩ * evalTapR mode y i ((i.val : Int) - (m : Int) + 1) =
        shfWeights mode f ⟨0, by omega⟩ * evalTapR mode y i ((i.val : Int) - (m : Int) + 1) +
          shfWeights mode f ⟨1, by omega⟩ * evalTapR mode y i ((i.val : Int) - (m : Int)) +
          shfWeights mode f ⟨2, by omega⟩ * evalTapR mode y i ((i.val : Int) - (m : Int) - 1) +
          shfWeights mode f ⟨3, by omega⟩ * evalTapR mode y i ((i.val : Int) - (m : Int) - 2)
      grind

/-! ## 3. `SameRegAndBox`, Perturbation Bound, & Shifted-Spectrum Objectives -/

/-- Two `UnifiedProb`s share identical feature dimension, regularizers, box bounds, and group
block structure (differing only in their data `(X, y)` vs `(X̃, ỹ)`). -/
public structure SameRegAndBox (P Ptilde : UnifiedProb) : Prop where
  hp : Ptilde.p = P.p
  hng : Ptilde.ng = P.ng
  hlamPos : ∀ j : Fin P.p, Ptilde.lamPos ⟨j.val, by omega⟩ = P.lamPos j
  hlamNeg : ∀ j : Fin P.p, Ptilde.lamNeg ⟨j.val, by omega⟩ = P.lamNeg j
  hrho : ∀ j : Fin P.p, Ptilde.rho ⟨j.val, by omega⟩ = P.rho j
  hlo : ∀ j : Fin P.p, Ptilde.lo ⟨j.val, by omega⟩ = P.lo j
  hhi : ∀ j : Fin P.p, Ptilde.hi ⟨j.val, by omega⟩ = P.hi j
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
    exact finSumR_congr fun i => by grind
  have hhalf : ofRat (1 / 2) * normSqR u - ofRat (1 / 2) * normSqR v =
      dotR d v + ofRat (1 / 2) * normSqR d := by
    have h1 : ofRat (1 / 2) * normSqR u - ofRat (1 / 2) * normSqR v =
        ofRat (1 / 2) * (normSqR u - normSqR v) := by grind
    rw [h1, hdecomp, left_distrib, ← mul_assoc, ofRat_half_two_grV, one_mul]
  have hprod : normSqR d * normSqR v ≤ sqR (δ * B) := by
    have h1 : normSqR d * normSqR v ≤ sqR δ * sqR B :=
      le_trans (mul_le_mul_of_nonneg_right hdiff (normSqR_nonneg v))
        (mul_le_mul_of_nonneg_left hv (sqR_nonneg δ))
    have h2 : sqR δ * sqR B = sqR (δ * B) := by unfold sqR; grind
    exact h2 ▸ h1
  have hdot_le : absR (dotR d v) ≤ δ * B :=
    absR_le_of_sqR_le (mul_nonneg hδ hB) (le_trans (cauchy_schwarz_sqR d v) hprod)
  have htri : absR (dotR d v + ofRat (1 / 2) * normSqR d) ≤
      absR (dotR d v) + absR (ofRat (1 / 2) * normSqR d) := absR_triangle _ _
  have hd_abs : absR (ofRat (R := R) (1 / 2) * normSqR d) = ofRat (1 / 2) * normSqR d :=
    absR_of_nonneg (mul_nonneg (le_of_lt ofRat_half_pos) (normSqR_nonneg d))
  have hd_le : ofRat (R := R) (1 / 2) * normSqR d ≤ ofRat (1 / 2) * sqR δ :=
    mul_le_mul_of_nonneg_left hdiff (le_of_lt ofRat_half_pos)
  rw [hhalf]; exact le_trans htri (by rw [hd_abs]; grind)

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
  have hz : (-0 : Rat) = 0 := by grind
  rw [hz, shiftOp_zero_id]

private theorem finSumR_castV {a b : Nat} {R : Type u} [ArchimedeanField R]
    (h : a = b) (f : Fin b → R) :
    finSumR (fun i : Fin a => f ⟨i.val, by omega⟩) = finSumR f := by
  subst h; rfl

private theorem rangeSumR_castV {a b : Nat} {R : Type u} [ArchimedeanField R]
    (h : a = b) (g0 g1 : Nat) (f : Fin b → R) :
    rangeSumR g0 g1 (fun i : Fin a => f ⟨i.val, by omega⟩) = rangeSumR g0 g1 f := by
  subst h; rfl

public theorem sameRegAndBox_boxFeasR {R : Type u} [ArchimedeanField R]
    {P Ptilde : UnifiedProb} (h : SameRegAndBox P Ptilde) (β : Fin P.p → R) :
    Ptilde.BoxFeasR (fun j => β ⟨j.val, by have := h.hp; omega⟩) ↔ P.BoxFeasR β := by
  unfold UnifiedProb.BoxFeasR
  constructor
  · intro hb j
    have h1 := hb ⟨j.val, by have := h.hp; omega⟩
    rw [h.hlo j, h.hhi j] at h1; exact h1
  · intro hb j
    have hj : j.val < P.p := by have := h.hp; omega
    have h1 := hb ⟨j.val, hj⟩
    rw [h.hlo ⟨j.val, hj⟩, h.hhi ⟨j.val, hj⟩]; exact h1

public theorem sameRegAndBox_normBoundsR {R : Type u} [ArchimedeanField R]
    {P Ptilde : UnifiedProb} (h : SameRegAndBox P Ptilde)
    (β : Fin P.p → R) (s : Fin P.effNg → R) :
    Ptilde.NormBoundsR (fun j => β ⟨j.val, by have := h.hp; omega⟩)
      (fun g => s ⟨g.val, by dsimp only [UnifiedProb.effNg] at g ⊢; rw [← h.hng]; exact g.isLt⟩) ↔
      P.NormBoundsR β s := by
  have heff : Ptilde.effNg = P.effNg := by dsimp only [UnifiedProb.effNg]; rw [h.hng]
  unfold UnifiedProb.NormBoundsR UnifiedProb.g0 UnifiedProb.g1
  constructor
  · intro hn g
    have hg' : g.val < Ptilde.effNg := by omega
    have h1 := hn ⟨g.val, hg'⟩
    have hp0 : Ptilde.gPtr (Fin.castSucc ⟨g.val, hg'⟩) = P.gPtr g.castSucc := h.hgPtr g.castSucc
    have hp1 : Ptilde.gPtr (Fin.succ ⟨g.val, hg'⟩) = P.gPtr g.succ := h.hgPtr g.succ
    dsimp only at h1
    rw [hp0, hp1, rangeSumR_castV h.hp (f := fun j => sqR (β j))] at h1
    exact h1
  · intro hn g
    have hg' : g.val < P.effNg := by omega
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
      Ptilde.blockPenR g (fun j => β ⟨j.val, by have := h.hp; omega⟩)
        (s ⟨g.val, by dsimp only [UnifiedProb.effNg] at g ⊢; rw [← h.hng]; exact g.isLt⟩)) =
      finSumR (fun g : Fin P.effNg => P.blockPenR g β (s g)) := by
  have heff : Ptilde.effNg = P.effNg := by dsimp only [UnifiedProb.effNg]; rw [h.hng]
  rw [← finSumR_castV heff (fun g : Fin P.effNg => P.blockPenR g β (s g))]
  refine finSumR_congr fun g => ?_
  have hg' : g.val < P.effNg := by omega
  let gP : Fin P.effNg := ⟨g.val, hg'⟩
  unfold UnifiedProb.blockPenR UnifiedProb.g0 UnifiedProb.g1 UnifiedProb.penCoordR
  have hp0 : Ptilde.gPtr g.castSucc = P.gPtr gP.castSucc := h.hgPtr gP.castSucc
  have hp1 : Ptilde.gPtr g.succ = P.gPtr gP.succ := h.hgPtr gP.succ
  have hk : Ptilde.gKind g = P.gKind gP := h.hgKind gP
  have hw : Ptilde.gWeight g = P.gWeight gP := h.hgWeight gP
  rw [hp0, hp1, hk, hw]
  have hbase : rangeSumR (P.gPtr gP.castSucc) (P.gPtr gP.succ)
      (fun j : Fin Ptilde.p =>
        ofRat (Ptilde.lamPos j) * posPartR (β ⟨j.val, by have := h.hp; omega⟩) +
        ofRat (Ptilde.lamNeg j) * negPartR (β ⟨j.val, by have := h.hp; omega⟩) +
        ofRat (Ptilde.rho j / 2) * sqR (β ⟨j.val, by have := h.hp; omega⟩)) =
      rangeSumR (P.gPtr gP.castSucc) (P.gPtr gP.succ)
      (fun j : Fin P.p =>
        ofRat (P.lamPos j) * posPartR (β j) +
        ofRat (P.lamNeg j) * negPartR (β j) +
        ofRat (P.rho j / 2) * sqR (β j)) := by
    rw [← rangeSumR_castV h.hp]
    refine rangeSumR_congr fun j _ _ => ?_
    have hj' : j.val < P.p := by have := h.hp; omega
    rw [h.hlamPos ⟨j.val, hj'⟩, h.hlamNeg ⟨j.val, hj'⟩, h.hrho ⟨j.val, hj'⟩]
  have habs : rangeSumR (P.gPtr gP.castSucc) (P.gPtr gP.succ)
      (fun j : Fin Ptilde.p => absR (β ⟨j.val, by have := h.hp; omega⟩)) =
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
    (hX : ∀ (i : Fin P.n) (j : Fin P.p), Psh.X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = P.X i j)
    {εY : R} {Rr : R} (hεY : 0 ≤ εY) (hRr : 0 ≤ Rr)
    (hErrY : ofRat (R := R) (normSq (vecSub (fun i : Fin P.n => Psh.y ⟨i.val, by omega⟩)
      (shiftOpVec mode P.n (-δ) P.y))) ≤ sqR εY)
    (β : Fin P.p → R)
    (hNormR : normSqR (varProShiftedResR P mode δ β) ≤ sqR Rr) :
    absR (ofRat (1 / 2) * normSqR (Psh.resR (fun j => β ⟨j.val, by omega⟩)) -
        ofRat (1 / 2) * normSqR (varProShiftedResR P mode δ β)) ≤
      εY * Rr + ofRat (1 / 2) * sqR εY := by
  let u : Fin P.n → R := fun i => Psh.resR (fun j => β ⟨j.val, by omega⟩) ⟨i.val, by omega⟩
  have huEq : normSqR (Psh.resR (fun j => β ⟨j.val, by omega⟩)) = normSqR u := by
    unfold normSqR u
    exact finSumR_castV hN (fun i : Fin P.n => sqR (Psh.resR (fun j => β ⟨j.val, by omega⟩)
      ⟨i.val, by omega⟩))
  rw [huEq]
  have hdiffEq : ∀ i : Fin P.n,
      u i - varProShiftedResR P mode δ β i =
        ofRat (Psh.y ⟨i.val, by omega⟩ - shiftOpVec mode P.n (-δ) P.y i) := fun i => by
    unfold u varProShiftedResR UnifiedProb.resR UnifiedProb.matVecR
    have hXsum : finSumR (fun j : Fin Psh.p =>
          ofRat (Psh.X ⟨i.val, by omega⟩ j) * β ⟨j.val, by omega⟩) =
        finSumR (fun j : Fin P.p => ofRat (P.X i j) * β j) := by
      rw [← finSumR_castV hP]
      refine finSumR_congr fun j => ?_
      have hj : j.val < P.p := by omega
      rw [hX i ⟨j.val, hj⟩]
    rw [hXsum, ofRat_sub]; grind
  have hdiffSq : normSqR (fun i => u i - varProShiftedResR P mode δ β i) ≤ sqR εY := by
    have hEq : normSqR (fun i => u i - varProShiftedResR P mode δ β i) =
        ofRat (normSq (vecSub (fun i : Fin P.n => Psh.y ⟨i.val, by omega⟩)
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
      Psh.objR (fun j => βHat ⟨j.val, by have := hsame.hp; omega⟩)
        (fun g => sHat ⟨g.val, by
          dsimp only [UnifiedProb.effNg] at g ⊢; rw [← hsame.hng]; exact g.isLt⟩) -
        Psh.objR β' s' ≤ tol)
    (hfitErr : ∀ β : Fin P.p → R, P.BoxFeasR β →
      absR (ofRat (1 / 2) * normSqR (Psh.resR (fun j => β ⟨j.val, by have := hsame.hp; omega⟩)) -
        ofRat (1 / 2) * normSqR (varProShiftedResR P mode δ β)) ≤ δHalf)
    (hβHat : P.BoxFeasR βHat) :
    ∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
      P.BoxFeasR β' → P.NormBoundsR β' s' →
      varProShiftedConvexObjR P mode δ βHat sHat -
        varProShiftedConvexObjR P mode δ β' s' ≤ tol + ofRat 2 * δHalf := by
  intro β' s' hβ' hs'
  have h1 := hopt (fun j => β' ⟨j.val, by have := hsame.hp; omega⟩)
    (fun g => s' ⟨g.val, by
      dsimp only [UnifiedProb.effNg] at g ⊢; rw [← hsame.hng]; exact g.isLt⟩)
    ((sameRegAndBox_boxFeasR hsame β').mpr hβ')
    ((sameRegAndBox_normBoundsR hsame β' s').mpr hs')
  unfold UnifiedProb.objR at h1
  rw [sameRegAndBox_pen_eq hsame βHat sHat, sameRegAndBox_pen_eq hsame β' s'] at h1
  have he1 := absR_le_iff.mp (hfitErr βHat hβHat)
  have he2 := absR_le_iff.mp (hfitErr β' hβ')
  unfold varProShiftedConvexObjR
  grind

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
        varProUnshiftedL0ObjR Psh (fun j => lam0 ⟨j.val, by have := hsame.hp; omega⟩)
          (fun j => poolBeta (poolM - 1) ⟨j.val, by have := hsame.hp; omega⟩) -
        varProUnshiftedL0ObjR Psh (fun j => lam0 ⟨j.val, by have := hsame.hp; omega⟩)
          (fun j => β ⟨j.val, by have := hsame.hp; omega⟩) ≤ tol)
    (hPerSupp : ∀ a : Nat, a < poolLen → ∀ β : Fin P.p → R, Feas β →
      suppEqR β (poolBeta a) →
      varProUnshiftedL0ObjR Psh (fun j => lam0 ⟨j.val, by have := hsame.hp; omega⟩)
        (fun j => poolBeta a ⟨j.val, by have := hsame.hp; omega⟩) -
      varProUnshiftedL0ObjR Psh (fun j => lam0 ⟨j.val, by have := hsame.hp; omega⟩)
        (fun j => β ⟨j.val, by have := hsame.hp; omega⟩) ≤ tol)
    (hfitErr : ∀ β : Fin P.p → R, Feas β →
      absR (ofRat (1 / 2) * normSqR (Psh.resR (fun j => β ⟨j.val, by have := hsame.hp; omega⟩)) -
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
        (open Classical in if β ⟨j.val, by have := hsame.hp; omega⟩ = 0 then (0 : R)
          else ofRat (lam0 ⟨j.val, by have := hsame.hp; omega⟩)) +
        Psh.penCoordR j (β ⟨j.val, by have := hsame.hp; omega⟩)) =
      finSumR (fun j : Fin P.p =>
        (open Classical in if β j = 0 then (0 : R) else ofRat (lam0 j)) +
        P.penCoordR j (β j)) := fun β => by
    rw [← finSumR_castV hsame.hp]
    refine finSumR_congr fun j => ?_
    have hj' : j.val < P.p := by have := hsame.hp; omega
    unfold UnifiedProb.penCoordR
    rw [hsame.hlamPos ⟨j.val, hj'⟩, hsame.hlamNeg ⟨j.val, hj'⟩, hsame.hrho ⟨j.val, hj'⟩]
  constructor
  · intro β hβ hnot
    obtain ⟨hpm, hpos, hle⟩ := hDom β hβ hnot
    refine ⟨hpm, hpos, ?_⟩
    unfold varProUnshiftedL0ObjR at hle
    rw [hPenEq (poolBeta (poolM - 1)), hPenEq β] at hle
    have he1 := absR_le_iff.mp (hfitErr (poolBeta (poolM - 1)) (hpoolFeas _ (by omega)))
    have he2 := absR_le_iff.mp (hfitErr β hβ)
    unfold varProShiftedL0ObjR; grind
  · intro a ha β hβ hsupp
    have hle := hPerSupp a ha β hβ hsupp
    unfold varProUnshiftedL0ObjR at hle
    rw [hPenEq (poolBeta a), hPenEq β] at hle
    have he1 := absR_le_iff.mp (hfitErr (poolBeta a) (hpoolFeas a ha))
    have he2 := absR_le_iff.mp (hfitErr β hβ)
    unfold varProShiftedL0ObjR; grind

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
    (hUb : varProUnshiftedL0ObjR Psh (fun j => lam0 ⟨j.val, by have := hsame.hp; omega⟩)
        (fun j => βHat ⟨j.val, by have := hsame.hp; omega⟩) ≤ ofRat poolPHi0)
    (hFitErr : absR (ofRat (1 / 2) *
          normSqR (Psh.resR (fun j => βHat ⟨j.val, by have := hsame.hp; omega⟩)) -
        ofRat (1 / 2) * normSqR (varProShiftedResR P mode δ βHat)) ≤ δHalf)
    (hUnshLb : ∀ β : Fin P.p → R, Feas β → P_lo0 ≤ varProUnshiftedL0ObjR P lam0 β)
    (hStrict : ofRat poolPHi0 + δHalf < P_lo0) :
    ∀ β : Fin P.p → R, Feas β →
      varProShiftedL0ObjR P lam0 mode δ βHat < varProUnshiftedL0ObjR P lam0 β := by
  have hPenEq :
      finSumR (fun j : Fin Psh.p =>
        (open Classical in if βHat ⟨j.val, by have := hsame.hp; omega⟩ = 0 then (0 : R)
          else ofRat (lam0 ⟨j.val, by have := hsame.hp; omega⟩)) +
        Psh.penCoordR j (βHat ⟨j.val, by have := hsame.hp; omega⟩)) =
      finSumR (fun j : Fin P.p =>
        (open Classical in if βHat j = 0 then (0 : R) else ofRat (lam0 j)) +
        P.penCoordR j (βHat j)) := by
    rw [← finSumR_castV hsame.hp]
    refine finSumR_congr fun j => ?_
    have hj' : j.val < P.p := by have := hsame.hp; omega
    unfold UnifiedProb.penCoordR
    rw [hsame.hlamPos ⟨j.val, hj'⟩, hsame.hlamNeg ⟨j.val, hj'⟩, hsame.hrho ⟨j.val, hj'⟩]
  unfold varProUnshiftedL0ObjR at hUb
  rw [hPenEq] at hUb
  have he := absR_le_iff.mp hFitErr
  have hShLe : varProShiftedL0ObjR P lam0 mode δ βHat ≤ ofRat poolPHi0 + δHalf := by
    unfold varProShiftedL0ObjR; grind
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
