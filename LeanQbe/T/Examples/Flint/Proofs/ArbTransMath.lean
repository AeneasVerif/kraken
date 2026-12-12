/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Proofs.MagMath
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Examples.Flint.Proofs.RealTrans
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# Elementary Analysis & Transcendental Ball-Inclusion Math (`Flint/Proofs/ArbTransMath.lean`)

Zero-Mathlib elementary analysis and series-tail bounds supporting all `10` transcendental
functions in `Flint/Proofs/ArbTrans.lean` (`arb_atan_small`, `arb_atan`, `arb_const_pi`,
`arb_atanh_small`, `arb_const_log2`, `arb_mag_expm1_upper`, `arb_exp`, `arb_log`, `arb_sin_cos`,
`arb_atanh`) against `Flint/Ref/Real.lean`.

### Staging Notice (Elementary Analysis Bridge)
`Flint/Ref/Real.lean` declares `cLog2`, `cAtanHalf`, `cAtanhHalf`, `cPi`, `cExp`, `cSin`, `cCos`,
`cAtan`, `cLog`, and `cAtanh` as opaque `public def`s (without `@[expose]` or exported series
characterization theorems). Section 1 below isolates ONLY the minimal textbook analysis
characterization lemmas that require exposing `Ref/Real.lean`'s definitions; Sections 2–5 prove
every derived functional equation, Lipschitz bound, quadrant rotation, Machin identity, and
overflow-to-`+∞` lemma directly in `<= std3` with `0` `sorry`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

public section

/-- Pure copy of `Ref/Real`'s half-angle map `x ↦ x / (1 + √(1 + x^2))`. -/
@[expose] noncomputable def atanHalveRef (x : CReal) : CReal :=
  x / (1 + cSqrt (1 + x * x))

/-- `n`-fold iterated half-angle reduction. -/
@[expose] noncomputable def atanHalveIter (x : CReal) : Nat → CReal
  | 0 => x
  | n + 1 => atanHalveRef (atanHalveIter x n)

/-- Partial sum of `atan(m)` Taylor series `∑_{j=0}^{k-1} (-1)^j m^(2j+1) / (2j+1)`. -/
@[expose] def atanPartialSum (m : Rat) (k : Nat) : Rat :=
  ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * m ^ (2 * j + 1) /
    ((2 * j + 1 : Nat) : Rat)) k

/-- Partial sum of `atanh(m)` Taylor series `∑_{j=0}^{k-1} m^(2j+1) / (2j+1)`. -/
@[expose] def atanhPartialSum (m : Rat) (k : Nat) : Rat :=
  ratSum (fun j => m ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) k

/-- Partial sum of `exp(u)` Taylor series `∑_{i=0}^{j-1} u^i / i!`. -/
@[expose] def expPartialSum (u : Rat) (j : Nat) : Rat :=
  ratSum (fun i => u ^ i / (natFact i : Rat)) j

/-- Partial sum of `sin(u)` Taylor series `∑_{i=0}^{j-1} (-1)^i u^(2i+1) / (2i+1)!`. -/
@[expose] def sinPartialSum (u : Rat) (j : Nat) : Rat :=
  ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) * u ^ (2 * i + 1) /
    (natFact (2 * i + 1) : Rat)) j

/-- Partial sum of `cos(u)` Taylor series `∑_{i=0}^{j-1} (-1)^i u^(2i) / (2i)!`. -/
@[expose] def cosPartialSum (u : Rat) (j : Nat) : Rat :=
  ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) * u ^ (2 * i) /
    (natFact (2 * i) : Rat)) j

/-! ## 1. Core Analysis Primitives (Discharged from `Ref/Real.lean` via `Proofs/RealTrans.lean`) -/

private theorem realRefSpec_inst : RealRefSpec :=
  ⟨cLog2_approx,
   cAtanHalf_ofRat_approx,
   cAtanHalf_lip,
   cAtanhHalf_ofRat_approx,
   cAtanhHalf_lip,
   cExp_ofRat_approx,
   cExp_lip,
   cSin_ofRat_approx,
   cSin_lip,
   cCos_ofRat_approx,
   cCos_lip,
   cPi_def_eq,
   cAtan_def_eq,
   cLog_spec,
   cLog_of_nonpos,
   cAtanh_of_mem,
   cAtanh_of_not_mem⟩

theorem cAtanHalf_ofRat_tail_staged {m : Rat} (hm : m.abs ≤ 1 / 2) {k : Nat} (hk : 1 ≤ k) :
    CReal.ofRat (atanPartialSum m k - m.abs ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)) ≤
      cAtanHalf (CReal.ofRat m) ∧
    cAtanHalf (CReal.ofRat m) ≤
      CReal.ofRat (atanPartialSum m k + m.abs ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)) :=
  rt_cAtanHalf_ofRat_tail realRefSpec_inst hm hk

theorem cAtanhHalf_ofRat_tail_staged {m : Rat} (hm : m.abs ≤ 1 / 2) {k : Nat} (hk : 1 ≤ k) :
    let tail := m.abs * ((m * m) ^ k / (1 - m * m)) / ((2 * k + 1 : Nat) : Rat)
    CReal.ofRat (atanhPartialSum m k - tail) ≤ cAtanhHalf (CReal.ofRat m) ∧
    cAtanhHalf (CReal.ofRat m) ≤ CReal.ofRat (atanhPartialSum m k + tail) :=
  rt_cAtanhHalf_ofRat_tail realRefSpec_inst hm hk

theorem cExp_ofRat_tail_staged {u : Rat} (hu : u.abs < 1) {j : Nat} (hj : 1 ≤ j) :
    let tail := 2 * (u.abs ^ j / (natFact j : Rat))
    CReal.ofRat (expPartialSum u j - tail) ≤ cExp (CReal.ofRat u) ∧
    cExp (CReal.ofRat u) ≤ CReal.ofRat (expPartialSum u j + tail) :=
  rt_cExp_ofRat_tail realRefSpec_inst hu hj

theorem cSin_ofRat_tail_staged {u : Rat} (hu : u.abs < 1) {j : Nat} (hj : 1 ≤ j) :
    let tail := u.abs ^ (2 * j + 1) / (natFact (2 * j + 1) : Rat)
    CReal.ofRat (sinPartialSum u j - tail) ≤ cSin (CReal.ofRat u) ∧
    cSin (CReal.ofRat u) ≤ CReal.ofRat (sinPartialSum u j + tail) :=
  rt_cSin_ofRat_tail realRefSpec_inst hu hj

theorem cCos_ofRat_tail_staged {u : Rat} (hu : u.abs < 1) {j : Nat} (hj : 1 ≤ j) :
    let tail := u.abs ^ (2 * j) / (natFact (2 * j) : Rat)
    CReal.ofRat (cosPartialSum u j - tail) ≤ cCos (CReal.ofRat u) ∧
    cCos (CReal.ofRat u) ≤ CReal.ofRat (cosPartialSum u j + tail) :=
  rt_cCos_ofRat_tail realRefSpec_inst hu hj

theorem cExp_zero_staged : cExp 0 = 1 :=
  rt_cExp_zero realRefSpec_inst

theorem cExp_one_le_three_staged : cExp 1 ≤ CReal.ofRat 3 :=
  rt_cExp_one_le_three realRefSpec_inst

theorem cExp_ofRat_sub_one_le_geom_staged {r : Rat} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    cExp (CReal.ofRat r) - 1 ≤ CReal.ofRat (r / (1 - r)) :=
  rt_cExp_ofRat_sub_one_le_geom realRefSpec_inst hr0 hr1

theorem one_add_le_cExp_of_nonneg_staged {x : CReal} (hx : 0 ≤ x) : 1 + x ≤ cExp x :=
  rt_one_add_le_cExp_of_nonneg realRefSpec_inst hx

theorem cExp_add_staged (x y : CReal) : cExp (x + y) = cExp x * cExp y :=
  rt_cExp_add realRefSpec_inst x y

theorem cExp_cLog2_staged : cExp cLog2 = CReal.ofRat 2 :=
  rt_cExp_cLog2 realRefSpec_inst

theorem cExp_cLog_staged {x : CReal} (hx : (0 : CReal) < x) : cExp (cLog x) = x :=
  rt_cExp_cLog realRefSpec_inst hx

theorem cAtanh_eq_half_cLog_staged {x : CReal} (h1 : -(1 : CReal) < x) (h2 : x < 1) :
    cAtanh x = CReal.ofRat (1 / 2) * cLog ((1 + x) / (1 - x)) :=
  rt_cAtanh_eq_half_cLog realRefSpec_inst h1 h2

theorem cAtanh_ofRat_half_eq_staged {m : Rat} (hm : m.abs ≤ 1 / 2) :
    cAtanh (CReal.ofRat m) = cAtanhHalf (CReal.ofRat m) :=
  rt_cAtanh_ofRat_half_eq realRefSpec_inst hm

theorem cAtanh_lipschitz_staged {x y : CReal} {B r : Rat} (hB0 : 0 ≤ B) (hB1 : B < 1)
    (hr : 0 ≤ r)
    (hx : CReal.ofRat (-B) ≤ x ∧ x ≤ CReal.ofRat B)
    (hy : CReal.ofRat (-B) ≤ y ∧ y ≤ CReal.ofRat B)
    (hxy : CReal.ofRat (-r) ≤ x - y ∧ x - y ≤ CReal.ofRat r) :
    CReal.ofRat (-(r / (1 - B * B))) ≤ cAtanh x - cAtanh y ∧
    cAtanh x - cAtanh y ≤ CReal.ofRat (r / (1 - B * B)) :=
  rt_cAtanh_lipschitz realRefSpec_inst hB0 hB1 hr hx hy hxy

theorem cSin_cCos_add_staged (x y : CReal) :
    cSin (x + y) = cSin x * cCos y + cCos x * cSin y ∧
    cCos (x + y) = cCos x * cCos y - cSin x * cSin y :=
  rt_cSin_cCos_add realRefSpec_inst x y

theorem cSin_cCos_basic_staged (x : CReal) :
    cSin 0 = 0 ∧ cCos 0 = 1 ∧ cSin (-x) = -cSin x ∧ cCos (-x) = cCos x ∧
    (0 ≤ x → -x ≤ cSin x ∧ cSin x ≤ x) :=
  rt_cSin_cCos_basic realRefSpec_inst x

theorem cSin_cCos_half_pi_staged :
    cSin (CReal.ofRat (1 / 2) * cPi) = 1 ∧ cCos (CReal.ofRat (1 / 2) * cPi) = 0 :=
  rt_cSin_cCos_half_pi realRefSpec_inst

theorem cPi_def_staged :
    cPi = CReal.ofRat 16 * cAtanHalf (CReal.ofRat (1 / 5)) -
      CReal.ofRat 4 * cAtanHalf (CReal.ofRat (1 / 239)) :=
  realRefSpec_inst.cPi_def_eq

theorem cAtan_def_staged (x : CReal) :
    cAtan x = CReal.ofRat 4 * cAtanHalf (atanHalveRef (atanHalveRef x)) :=
  realRefSpec_inst.cAtan_def_eq x

theorem cAtanHalf_halve_staged {u : CReal}
    (h1 : CReal.ofRat (-(1 / 2)) ≤ u) (h2 : u ≤ CReal.ofRat (1 / 2)) :
    CReal.ofRat 2 * cAtanHalf (atanHalveRef u) = cAtanHalf u :=
  rt_cAtanHalf_halve realRefSpec_inst h1 h2

theorem cAtan_lipschitz_staged {x y : CReal} {r : Rat} (hr : 0 ≤ r)
    (hxy : CReal.ofRat (-r) ≤ x - y ∧ x - y ≤ CReal.ofRat r) :
    CReal.ofRat (-r) ≤ cAtan x - cAtan y ∧ cAtan x - cAtan y ≤ CReal.ofRat r :=
  rt_cAtan_lipschitz realRefSpec_inst hr hxy

/-! ## 2. Zero-`sorry` Reusable Analysis Tools (`creal_const_of_quad_inc`, `leibniz_series_rem`) -/

private theorem ratSum_pair_nonneg (a : Nat → Rat) (hanti : ∀ j, a (j + 1) ≤ a j)
    (hnn : ∀ j, 0 ≤ a j) : ∀ m k : Nat,
    0 ≤ ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a (k + i)) m ∧
    ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a (k + i)) m ≤ a k := by
  intro m
  induction m with
  | zero => intro k; simp [ratSum]; exact hnn k
  | succ n ih =>
    intro k
    have hstep : ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a (k + i)) (n + 1) =
        a k - ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a ((k + 1) + i)) n := by
      clear ih
      induction n with
      | zero => simp [ratSum]; grind
      | succ r ihr =>
        have h1 : ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a (k + i)) (r + 2) =
            ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a (k + i)) (r + 1) +
            (if (r + 1) % 2 = 0 then (1 : Rat) else -1) * a (k + (r + 1)) := rfl
        have h2 : ratSum (fun i =>
          (if i % 2 = 0 then (1 : Rat) else -1) * a ((k + 1) + i)) (r + 1) =
            ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a ((k + 1) + i)) r +
            (if r % 2 = 0 then (1 : Rat) else -1) * a ((k + 1) + r) := rfl
        rw [h1, h2, ihr]
        have hpar : ((r + 1) % 2 = 0) ↔ ¬ (r % 2 = 0) := by omega
        have hidx : k + (r + 1) = k + 1 + r := by omega
        rw [hidx]
        by_cases hr : r % 2 = 0
        · simp only [hr, hpar, not_true_eq_false, ↓reduceIte]; grind
        · simp only [hr, hpar, not_false_eq_true, ↓reduceIte]; grind
    rw [hstep]
    obtain ⟨h1, h2⟩ := ih (k + 1)
    have hle := hanti k
    grind

/-- Exact rational Leibniz alternating-series tail bound for any non-increasing non-negative
sequence `a : Nat → Rat`. -/
theorem leibniz_ratSum_rem (a : Nat → Rat) (hanti : ∀ j, a (j + 1) ≤ a j) (hnn : ∀ j, 0 ≤ a j)
    {k N : Nat} (hkN : k ≤ N) :
    (ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) N -
      ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) k).abs ≤ a k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkN
  have hshift :
      ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) (k + m) -
        ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) k =
      (if k % 2 = 1 then (-1 : Rat) else 1) *
        ratSum (fun i => (if i % 2 = 0 then (1 : Rat) else -1) * a (k + i)) m := by
    clear hkN
    induction m with
    | zero => simp [ratSum]; grind
    | succ r ih =>
      rw [Nat.add_succ, ratSum, ratSum, Rat.mul_add, ← ih]
      have hsign : (if (k + r) % 2 = 1 then (-1 : Rat) else 1) =
          (if k % 2 = 1 then (-1 : Rat) else 1) * (if r % 2 = 0 then (1 : Rat) else -1) := by
        by_cases hk : k % 2 = 1 <;> by_cases hr : r % 2 = 0
        · have : (k + r) % 2 = 1 := by omega
          simp [hk, hr, this]
        · have : ¬ (k + r) % 2 = 1 := by omega
          simp [hk, hr, this]; grind
        · have : ¬ (k + r) % 2 = 1 := by omega
          simp [hk, hr, this]
        · have : (k + r) % 2 = 1 := by omega
          simp [hk, hr, this]
      rw [hsign]; grind
  rw [hshift]
  obtain ⟨h0, hle⟩ := ratSum_pair_nonneg a hanti hnn m k
  by_cases hk : k % 2 = 1
  · simp only [hk, ↓reduceIte]
    have hneg : ∀ q : Rat, ((-1 : Rat) * q).abs = q.abs := fun q => by
      have : (-1 : Rat) * q = -q := by grind
      rw [this, Rat.abs_neg]
    rw [hneg, Rat.abs_of_nonneg h0]; exact hle
  · simp only [hk, ↓reduceIte, Rat.one_mul, Rat.abs_of_nonneg h0]; exact hle

/-- Zero-Mathlib Euler-telescoping constancy lemma: if `|F b - F a| ≤ C * (b - a)^2` on `[lo, hi]`,
then `F x = F lo` for all rational `x ∈ [lo, hi]`. -/
theorem creal_const_of_quad_inc {F : CReal → CReal} {lo hi C : Rat}
    (hC : 0 ≤ C)
    (hstep : ∀ a b : Rat, lo ≤ a → a ≤ b → b ≤ hi →
      CReal.ofRat (-(C * (b - a) * (b - a))) ≤ F (CReal.ofRat b) - F (CReal.ofRat a) ∧
      F (CReal.ofRat b) - F (CReal.ofRat a) ≤ CReal.ofRat (C * (b - a) * (b - a)))
    {x : Rat} (hx1 : lo ≤ x) (hx2 : x ≤ hi) :
    F (CReal.ofRat x) = F (CReal.ofRat lo) := by
  have hdx : 0 ≤ x - lo := by grind
  have h2powPos : ∀ n : Nat, (0 : Rat) < (2 : Rat) ^ n := fun n => by
    induction n with
    | zero => decide
    | succ k ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih (by decide)
  have hinvPos : ∀ n : Nat, (0 : Rat) < (1 : Rat) / (2 : Rat) ^ n := fun n => by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (h2powPos n)
  have h2inv : ∀ n : Nat, (2 : Rat) ^ n * ((1 : Rat) / (2 : Rat) ^ n) = 1 := fun n => by
    rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt (h2powPos n))]
  have hpowN : ∀ n : Nat, ∀ k : Nat, k ≤ 2 ^ n →
      let h := (x - lo) * ((1 : Rat) / (2 : Rat) ^ n)
      CReal.ofRat (-((k : Rat) * (C * h * h))) ≤
        F (CReal.ofRat (lo + (k : Rat) * h)) - F (CReal.ofRat lo) ∧
      F (CReal.ofRat (lo + (k : Rat) * h)) - F (CReal.ofRat lo) ≤
        CReal.ofRat ((k : Rat) * (C * h * h)) := by
    intro n k hk
    induction k with
    | zero =>
      have h0 : ((0 : Nat) : Rat) = 0 := rfl
      dsimp only; rw [h0, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.neg_zero,
        CReal.sub_self, CReal.ofRat_zero]
      exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩
    | succ j ih =>
      obtain ⟨ihLo, ihHi⟩ := ih (by omega)
      dsimp only at ihLo ihHi ⊢
      let h := (x - lo) * ((1 : Rat) / (2 : Rat) ^ n)
      have hhNn : 0 ≤ h := Rat.mul_nonneg hdx (Rat.le_of_lt (hinvPos n))
      have haLo : lo ≤ lo + (j : Rat) * h := by
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) hhNn; grind
      have h1r : ((1 : Nat) : Rat) = 1 := rfl
      have hab : lo + (j : Rat) * h ≤ lo + ((j + 1 : Nat) : Rat) * h := by
        rw [Rat.natCast_add, h1r, Rat.add_mul, Rat.one_mul]; grind
      have hbHi : lo + ((j + 1 : Nat) : Rat) * h ≤ hi := by
        have hle1 : ((j + 1 : Nat) : Rat) * ((1 : Rat) / (2 : Rat) ^ n) ≤ 1 := by
          have h1 : ((j + 1 : Nat) : Rat) ≤ (2 : Rat) ^ n := by
            have := Rat.natCast_le_natCast.mpr hk
            rwa [Rat.natCast_pow, show ((2 : Nat) : Rat) = (2 : Rat) from rfl] at this
          have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (hinvPos n))
          rwa [h2inv n] at h2
        have hmul := Rat.mul_le_mul_of_nonneg_left hle1 hdx
        have heq : ((j + 1 : Nat) : Rat) * h =
            (x - lo) * (((j + 1 : Nat) : Rat) * ((1 : Rat) / (2 : Rat) ^ n)) := by
          dsimp only [h]; grind
        rw [heq]; grind
      have hdiff : (lo + ((j + 1 : Nat) : Rat) * h) - (lo + (j : Rat) * h) = h := by
        rw [Rat.natCast_add, h1r, Rat.add_mul, Rat.one_mul]; grind
      obtain ⟨hsLo, hsHi⟩ := hstep _ _ haLo hab hbHi
      rw [hdiff] at hsLo hsHi
      have hcast : ((j + 1 : Nat) : Rat) * (C * h * h) =
          (j : Rat) * (C * h * h) + (C * h * h) := by
        rw [Rat.natCast_add, h1r]; grind
      rw [hcast]
      have hloAdd := CReal.le_trans (CReal.add_le_add_right _ ihLo) (CReal.add_le_add_left _ hsLo)
      have hhiAdd := CReal.le_trans (CReal.add_le_add_right _ ihHi) (CReal.add_le_add_left _ hsHi)
      rw [← CReal.ofRat_add] at hloAdd hhiAdd
      have hnegAdd : -((j : Rat) * (C * h * h)) + -(C * h * h) =
          -((j : Rat) * (C * h * h) + C * h * h) := by grind
      rw [hnegAdd] at hloAdd
      exact ⟨by grind, by grind⟩
  have h1 : F (CReal.ofRat x) ≤ F (CReal.ofRat lo) := by
    refine CReal.le_of_forall_add_twoPowInv (C := C * (x - lo) * (x - lo))
      (Rat.mul_nonneg (Rat.mul_nonneg hC hdx) hdx) fun n => ?_
    obtain ⟨_, hhi⟩ := hpowN n (2 ^ n) (Nat.le_refl _)
    have h2n : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ n := by
      rw [Rat.natCast_pow]; rfl
    have hxEq : lo + ((2 ^ n : Nat) : Rat) * ((x - lo) * ((1 : Rat) / (2 : Rat) ^ n)) = x := by
      rw [h2n]
      have : (2 : Rat) ^ n * ((x - lo) * ((1 : Rat) / (2 : Rat) ^ n)) =
          (x - lo) * ((2 : Rat) ^ n * ((1 : Rat) / (2 : Rat) ^ n)) := by grind
      rw [this, h2inv n]; grind
    have hboundEq : ((2 ^ n : Nat) : Rat) *
        (C * ((x - lo) * ((1 : Rat) / (2 : Rat) ^ n)) *
          ((x - lo) * ((1 : Rat) / (2 : Rat) ^ n))) =
        C * (x - lo) * (x - lo) * ((1 : Rat) / (2 : Rat) ^ n) := by
      rw [h2n]
      have : (2 : Rat) ^ n *
          (C * ((x - lo) * ((1 : Rat) / (2 : Rat) ^ n)) *
            ((x - lo) * ((1 : Rat) / (2 : Rat) ^ n))) =
          ((2 : Rat) ^ n * ((1 : Rat) / (2 : Rat) ^ n)) *
            (C * (x - lo) * (x - lo) * ((1 : Rat) / (2 : Rat) ^ n)) := by grind
      rw [this, h2inv n, Rat.one_mul]
    rw [hxEq, hboundEq] at hhi
    change F (CReal.ofRat x) ≤ F (CReal.ofRat lo) +
      CReal.ofRat (C * (x - lo) * (x - lo) * ((1 : Rat) / (2 : Rat) ^ n))
    grind
  have h2 : F (CReal.ofRat lo) ≤ F (CReal.ofRat x) := by
    refine CReal.le_of_forall_add_twoPowInv (C := C * (x - lo) * (x - lo))
      (Rat.mul_nonneg (Rat.mul_nonneg hC hdx) hdx) fun n => ?_
    obtain ⟨hlo, _⟩ := hpowN n (2 ^ n) (Nat.le_refl _)
    have h2n : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ n := by
      rw [Rat.natCast_pow]; rfl
    have hxEq : lo + ((2 ^ n : Nat) : Rat) * ((x - lo) * ((1 : Rat) / (2 : Rat) ^ n)) = x := by
      rw [h2n]
      have : (2 : Rat) ^ n * ((x - lo) * ((1 : Rat) / (2 : Rat) ^ n)) =
          (x - lo) * ((2 : Rat) ^ n * ((1 : Rat) / (2 : Rat) ^ n)) := by grind
      rw [this, h2inv n]; grind
    have hboundEq : ((2 ^ n : Nat) : Rat) *
        (C * ((x - lo) * ((1 : Rat) / (2 : Rat) ^ n)) *
          ((x - lo) * ((1 : Rat) / (2 : Rat) ^ n))) =
        C * (x - lo) * (x - lo) * ((1 : Rat) / (2 : Rat) ^ n) := by
      rw [h2n]
      have : (2 : Rat) ^ n *
          (C * ((x - lo) * ((1 : Rat) / (2 : Rat) ^ n)) *
            ((x - lo) * ((1 : Rat) / (2 : Rat) ^ n))) =
          ((2 : Rat) ^ n * ((1 : Rat) / (2 : Rat) ^ n)) *
            (C * (x - lo) * (x - lo) * ((1 : Rat) / (2 : Rat) ^ n)) := by grind
      rw [this, h2inv n, Rat.one_mul]
    rw [hxEq, hboundEq] at hlo
    change F (CReal.ofRat lo) ≤ F (CReal.ofRat x) +
      CReal.ofRat (C * (x - lo) * (x - lo) * ((1 : Rat) / (2 : Rat) ^ n))
    grind
  exact CReal.le_antisymm h1 h2

/-! ## 3. Derived `cExp`, `cLog`, & `cAtanh` Soundness Lemmas (0 `sorry`) -/

theorem cExp_zero : cExp 0 = 1 := cExp_zero_staged

theorem cExp_add (x y : CReal) : cExp (x + y) = cExp x * cExp y := cExp_add_staged x y

theorem cExp_pos (x : CReal) : (0 : CReal) < cExp x := by
  have hsq : cExp x = cExp (CReal.ofRat (1 / 2) * x) * cExp (CReal.ofRat (1 / 2) * x) := by
    rw [← cExp_add]; congr 1; grind
  have hnn : 0 ≤ cExp x := by rw [hsq]; exact CReal.sq_nonneg _
  refine ⟨hnn, fun h0 => ?_⟩
  have h1 : cExp x * cExp (-x) = 1 := by
    rw [← cExp_add, CReal.add_neg_cancel, cExp_zero]
  rw [← h0, CReal.zero_mul] at h1
  exact CReal.one_ne_zero h1.symm

theorem cExp_neg (x : CReal) : cExp (-x) = (cExp x)⁻¹ := by
  have h1 : cExp x * cExp (-x) = 1 := by rw [← cExp_add, CReal.add_neg_cancel, cExp_zero]
  have hne : cExp x ≠ 0 := (cExp_pos x).2.symm
  grind

theorem cExp_mono {x y : CReal} (h : x ≤ y) : cExp x ≤ cExp y := by
  have hge : 1 ≤ cExp (y - x) := by
    have := one_add_le_cExp_of_nonneg_staged (show 0 ≤ y - x by grind); grind
  have heq : cExp y = cExp x * cExp (y - x) := by rw [← cExp_add]; congr 1; grind
  rw [heq]
  have := CReal.mul_le_mul_of_nonneg_left hge (cExp_pos x).1
  rwa [CReal.mul_one] at this

theorem cExp_strictMono {x y : CReal} (h : x < y) : cExp x < cExp y := by
  have hgt : 1 < cExp (y - x) := by
    have := one_add_le_cExp_of_nonneg_staged (show 0 ≤ y - x by grind); grind
  have heq : cExp y = cExp x * cExp (y - x) := by rw [← cExp_add]; congr 1; grind
  rw [heq]
  have := CReal.mul_lt_mul_of_pos_left hgt (cExp_pos x)
  rwa [CReal.mul_one] at this

theorem cExp_inj {x y : CReal} (h : cExp x = cExp y) : x = y := by
  rcases CReal.le_total x y with hle | hge
  · by_cases heq : x = y; · exact heq
    · exfalso; have := cExp_strictMono ⟨hle, heq⟩; grind
  · by_cases heq : y = x; · exact heq.symm
    · exfalso; have := cExp_strictMono ⟨hge, heq⟩; grind

theorem cExp_nat_mul (n : Nat) (x : CReal) :
    cExp (CReal.ofRat (n : Rat) * x) = CReal.pow (cExp x) n := by
  induction n with
  | zero =>
    have h0 : CReal.ofRat ((0 : Nat) : Rat) = 0 := rfl
    rw [h0, CReal.zero_mul, cExp_zero]; rfl
  | succ k ih =>
    have h1r : ((1 : Nat) : Rat) = 1 := rfl
    have heq : CReal.ofRat ((k + 1 : Nat) : Rat) * x = x + CReal.ofRat (k : Rat) * x := by
      rw [Rat.natCast_add, h1r]; grind
    rw [heq, cExp_add, ih]; rfl

theorem cExp_ofRat_sub_one_le_geom {r : Rat} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    cExp (CReal.ofRat r) - 1 ≤ CReal.ofRat (r / (1 - r)) :=
  cExp_ofRat_sub_one_le_geom_staged hr0 hr1

private theorem creal_ofRat_pow (q : Rat) (n : Nat) :
    CReal.pow (CReal.ofRat q) n = CReal.ofRat (q ^ n) := by
  induction n with
  | zero => rw [Rat.pow_zero]; exact CReal.ofRat_one.symm
  | succ k ih =>
    change CReal.ofRat q * CReal.pow (CReal.ofRat q) k = CReal.ofRat (q ^ (k + 1))
    rw [ih, ← CReal.ofRat_mul, Rat.pow_succ, Rat.mul_comm]

theorem cExp_ofRat_sub_one_le_pow3 {r : Rat} {c : Nat} (_hr0 : 0 ≤ r) (hrc : r ≤ (c : Rat)) :
    cExp (CReal.ofRat r) - 1 ≤ CReal.ofRat ((3 : Rat) ^ c) := by
  have h1 : cExp (CReal.ofRat r) ≤ cExp (CReal.ofRat (c : Rat)) :=
    cExp_mono ((CReal.ofRat_le_iff _ _).mpr hrc)
  have h2 : cExp (CReal.ofRat (c : Rat)) = CReal.pow (cExp 1) c := by
    simpa [CReal.mul_one] using cExp_nat_mul c 1
  have h3 : ∀ k : Nat, CReal.pow (cExp 1) k ≤ CReal.pow (CReal.ofRat 3) k := fun k => by
    induction k with
    | zero => exact CReal.le_refl _
    | succ m ih =>
      change cExp 1 * CReal.pow (cExp 1) m ≤ CReal.ofRat 3 * CReal.pow (CReal.ofRat 3) m
      have hnn : (0 : CReal) ≤ CReal.pow (cExp 1) m := by
        have hk := cExp_nat_mul m 1; rw [CReal.mul_one] at hk; rw [← hk]; exact (cExp_pos _).1
      exact CReal.le_trans (CReal.mul_le_mul_of_nonneg_right cExp_one_le_three_staged hnn)
        (CReal.mul_le_mul_of_nonneg_left ih ((CReal.ofRat_le_iff 0 3).mpr (by grind)))
  have h3c : CReal.pow (cExp 1) c ≤ CReal.ofRat ((3 : Rat) ^ c) := by
    rw [← creal_ofRat_pow]; exact h3 c
  grind

theorem cExp_int_mul_cLog2 (k : Int) :
    cExp (CReal.ofRat (k : Rat) * cLog2) = CReal.ofRat (dyadicVal 1 k) := by
  rw [dyadicVal_eq_mul_zpow, Rat.intCast_one, Rat.one_mul]
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Rat.intCast_natCast, Rat.zpow_natCast]
    rw [cExp_nat_mul, cExp_cLog2_staged, creal_ofRat_pow]
  | negSucc n =>
    have heq : (Int.negSucc n : Rat) = -((n + 1 : Nat) : Rat) := by
      have h1 : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
      rw [h1, Rat.intCast_neg, Rat.intCast_natCast]
    rw [heq, CReal.ofRat_neg, CReal.neg_mul, cExp_neg, cExp_nat_mul, cExp_cLog2_staged,
      creal_ofRat_pow, ← CReal.ofRat_inv]
    rfl

theorem cExp_mul_pow2_int (k : Int) (r : CReal) :
    cExp (CReal.ofRat (k : Rat) * cLog2 + r) = cExp r * CReal.ofRat (dyadicVal 1 k) := by
  rw [cExp_add, cExp_int_mul_cLog2, CReal.mul_comm]

theorem cExp_lipschitz_rel {x y : CReal} {r e : Rat} (hr : 0 ≤ r)
    (he : cExp (CReal.ofRat r) - 1 ≤ CReal.ofRat e)
    (hxy : CReal.ofRat (-r) ≤ y - x ∧ y - x ≤ CReal.ofRat r) :
    -(cExp x * CReal.ofRat e) ≤ cExp y - cExp x ∧
    cExp y - cExp x ≤ cExp x * CReal.ofRat e := by
  have hxPos := (cExp_pos x).1
  have hfac : cExp y - cExp x = cExp x * (cExp (y - x) - 1) := by
    have : cExp y = cExp x * cExp (y - x) := by rw [← cExp_add]; congr 1; grind
    grind
  rw [hfac]
  constructor
  · have h1 : cExp (x - y) ≤ cExp (CReal.ofRat r) := cExp_mono (by grind)
    have h2 : cExp (y - x) * cExp (x - y) = 1 := by
      rw [← cExp_add, show (y - x) + (x - y) = 0 by grind, cExp_zero]
    have h3 : 1 - cExp (y - x) ≤ CReal.ofRat e := by
      rcases CReal.le_total 0 (y - x) with hge | hle
      · have hge1 : 1 ≤ cExp (y - x) := by
          have := one_add_le_cExp_of_nonneg_staged hge; grind
        have heNn : (0 : CReal) ≤ CReal.ofRat e := by
          have := one_add_le_cExp_of_nonneg_staged ((CReal.ofRat_le_iff 0 _).mpr hr); grind
        grind
      · have hle1 : cExp (y - x) ≤ 1 := by
          have := cExp_mono hle; rwa [cExp_zero] at this
        have hstep : 1 - cExp (y - x) = cExp (y - x) * (cExp (x - y) - 1) := by grind
        rw [hstep]
        have hnn : 0 ≤ cExp (x - y) - 1 := by
          have := one_add_le_cExp_of_nonneg_staged (show 0 ≤ x - y by grind); grind
        have hmul := CReal.mul_le_mul_of_nonneg_right hle1 hnn
        rw [CReal.one_mul] at hmul; grind
    have := CReal.mul_le_mul_of_nonneg_left (show -CReal.ofRat e ≤ cExp (y - x) - 1 by grind) hxPos
    grind
  · have h1 : cExp (y - x) - 1 ≤ CReal.ofRat e := by
      have := cExp_mono hxy.2; grind
    exact CReal.mul_le_mul_of_nonneg_left h1 hxPos

theorem cLog_mul {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    cLog (a * b) = cLog a + cLog b := by
  apply cExp_inj
  have hab : (0 : CReal) < a * b := by
    have := CReal.mul_lt_mul_of_pos_left hb ha; rwa [CReal.mul_zero] at this
  rw [cExp_cLog_staged hab, cExp_add, cExp_cLog_staged ha, cExp_cLog_staged hb]

theorem cLog_two : cLog (CReal.ofRat 2) = cLog2 := by
  apply cExp_inj
  rw [cExp_cLog_staged (by grind), cExp_cLog2_staged]

theorem cLog_one : cLog 1 = 0 := by
  apply cExp_inj
  rw [cExp_cLog_staged CReal.zero_lt_one, cExp_zero]

theorem cLog_inv {a : CReal} (ha : (0 : CReal) < a) : cLog a⁻¹ = -cLog a := by
  have hinv : (0 : CReal) < a⁻¹ := by
    rcases CReal.le_total 0 a⁻¹ with hle | hge
    · refine ⟨hle, fun h0 => ?_⟩
      have := CReal.mul_inv_cancel ha.2.symm; rw [← h0, CReal.mul_zero] at this
      exact CReal.one_ne_zero this.symm
    · exfalso; have := CReal.mul_le_mul_of_nonneg_left hge ha.1
      rw [CReal.mul_inv_cancel ha.2.symm, CReal.mul_zero] at this
      have := CReal.zero_lt_one; grind
  have h := cLog_mul ha hinv
  rw [CReal.mul_inv_cancel ha.2.symm, cLog_one] at h; grind

theorem cLog_div {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    cLog (a / b) = cLog a - cLog b := by
  have hinv : (0 : CReal) < b⁻¹ := by
    rcases CReal.le_total 0 b⁻¹ with hle | hge
    · refine ⟨hle, fun h0 => ?_⟩
      have := CReal.mul_inv_cancel hb.2.symm; rw [← h0, CReal.mul_zero] at this
      exact CReal.one_ne_zero this.symm
    · exfalso; have := CReal.mul_le_mul_of_nonneg_left hge hb.1
      rw [CReal.mul_inv_cancel hb.2.symm, CReal.mul_zero] at this
      have := CReal.zero_lt_one; grind
  rw [CReal.div_eq_mul_inv, cLog_mul ha hinv, cLog_inv hb]; grind

theorem cLog_mono {a b : CReal} (ha : (0 : CReal) < a) (hab : a ≤ b) : cLog a ≤ cLog b := by
  have hb : (0 : CReal) < b := by grind
  rcases CReal.le_total (cLog a) (cLog b) with h | h
  · exact h
  · by_cases heq : cLog b = cLog a
    · rw [heq]; exact CReal.le_refl _
    · exfalso
      have hlt := cExp_strictMono ⟨h, heq⟩
      rw [cExp_cLog_staged hb, cExp_cLog_staged ha] at hlt; grind

theorem cLog_mul_pow2_eq {x : CReal} (hx : (0 : CReal) < x) (k : Int) :
    let y := x * CReal.ofRat (dyadicVal 1 (-k))
    cLog x = CReal.ofRat 2 * cAtanh ((y - 1) / (y + 1)) + CReal.ofRat (k : Rat) * cLog2 := by
  dsimp only
  let y := x * CReal.ofRat (dyadicVal 1 (-k))
  have h2pos : (0 : CReal) < CReal.ofRat (dyadicVal 1 (-k)) :=
    (CReal.ofRat_lt_iff 0 _).mpr (dyadicVal_pos (by omega) _)
  have hyPos : (0 : CReal) < y := by
    have := CReal.mul_lt_mul_of_pos_left h2pos hx; rwa [CReal.mul_zero] at this
  have huLo : -(1 : CReal) < (y - 1) / (y + 1) := by
    have hd : (0 : CReal) < y + 1 := by grind
    have h1 : (y - 1) / (y + 1) + 1 = (CReal.ofRat 2 * y) / (y + 1) := by grind
    have h2 : (0 : CReal) < (CReal.ofRat 2 * y) / (y + 1) := by
      rw [CReal.div_eq_mul_inv]
      have hinv : (0 : CReal) < (y + 1)⁻¹ := by
        rcases CReal.le_total 0 (y + 1)⁻¹ with hle | hge
        · refine ⟨hle, fun h0 => ?_⟩
          have := CReal.mul_inv_cancel hd.2.symm; rw [← h0, CReal.mul_zero] at this
          exact CReal.one_ne_zero this.symm
        · exfalso; have := CReal.mul_le_mul_of_nonneg_left hge hd.1
          rw [CReal.mul_inv_cancel hd.2.symm, CReal.mul_zero] at this
          have := CReal.zero_lt_one; grind
      have hnum : (0 : CReal) < CReal.ofRat 2 * y := by
        have h := CReal.mul_lt_mul_of_pos_left hyPos ((CReal.ofRat_lt_iff 0 2).mpr (by grind))
        rwa [CReal.mul_zero] at h
      have := CReal.mul_lt_mul_of_pos_left hinv hnum; rwa [CReal.mul_zero] at this
    grind
  have huHi : (y - 1) / (y + 1) < 1 := by
    have hd : (0 : CReal) < y + 1 := by grind
    have h1 : 1 - (y - 1) / (y + 1) = CReal.ofRat 2 / (y + 1) := by grind
    have h2 : (0 : CReal) < CReal.ofRat 2 / (y + 1) := by
      rw [CReal.div_eq_mul_inv]
      have hinv : (0 : CReal) < (y + 1)⁻¹ := by
        rcases CReal.le_total 0 (y + 1)⁻¹ with hle | hge
        · refine ⟨hle, fun h0 => ?_⟩
          have := CReal.mul_inv_cancel hd.2.symm; rw [← h0, CReal.mul_zero] at this
          exact CReal.one_ne_zero this.symm
        · exfalso; have := CReal.mul_le_mul_of_nonneg_left hge hd.1
          rw [CReal.mul_inv_cancel hd.2.symm, CReal.mul_zero] at this
          have := CReal.zero_lt_one; grind
      have := CReal.mul_lt_mul_of_pos_left hinv (show (0 : CReal) < CReal.ofRat 2 by grind)
      rwa [CReal.mul_zero] at this
    grind
  rw [cAtanh_eq_half_cLog_staged huLo huHi]
  have hquot : (1 + (y - 1) / (y + 1)) / (1 - (y - 1) / (y + 1)) = y := by
    have hd : y + 1 ≠ 0 := by grind
    grind
  rw [hquot]
  have h2h : CReal.ofRat 2 * (CReal.ofRat (1 / 2) * cLog y) = cLog y := by grind
  rw [h2h]
  apply cExp_inj
  rw [cExp_cLog_staged hx, cExp_add, cExp_cLog_staged hyPos, cExp_int_mul_cLog2]
  dsimp only [y]
  rw [CReal.mul_assoc, ← CReal.ofRat_mul, dyadicVal_mul, Int.mul_one, Int.add_left_neg,
    dyadicVal_one_zero, CReal.ofRat_one, CReal.mul_one]

theorem cLog_lipschitz_rel {x m : CReal} {rad rho : Rat}
    (hm : (0 : CReal) < m) (hrad : 0 ≤ rad) (hrho1 : rho < 1)
    (hrho : CReal.ofRat rad ≤ m * CReal.ofRat rho)
    (hxm : CReal.ofRat (-rad) ≤ x - m ∧ x - m ≤ CReal.ofRat rad) :
    CReal.ofRat (-(rho / (1 - rho))) ≤ cLog x - cLog m ∧
    cLog x - cLog m ≤ CReal.ofRat (rho / (1 - rho)) := by
  have hrhoNn : 0 ≤ rho := by
    by_cases h : 0 ≤ rho; · exact h
    · exfalso
      have hneg : m * CReal.ofRat rho < 0 := by
        have hlt : CReal.ofRat rho < 0 := (CReal.ofRat_lt_iff rho 0).mpr (by grind)
        have := CReal.mul_lt_mul_of_pos_left hlt hm
        rwa [CReal.mul_zero] at this
      have : (0 : CReal) ≤ CReal.ofRat rad := (CReal.ofRat_le_iff 0 _).mpr hrad
      grind
  have h1mrPos : 0 < 1 - rho := by grind
  have hstep1 : 1 - CReal.ofRat rho ≤ x / m ∧ x / m ≤ 1 + CReal.ofRat rho := by
    have hminv : (0 : CReal) < m⁻¹ := by
      rcases CReal.le_total 0 m⁻¹ with hle | hge
      · refine ⟨hle, fun h0 => ?_⟩
        have := CReal.mul_inv_cancel hm.2.symm; rw [← h0, CReal.mul_zero] at this
        exact CReal.one_ne_zero this.symm
      · exfalso; have := CReal.mul_le_mul_of_nonneg_left hge hm.1
        rw [CReal.mul_inv_cancel hm.2.symm, CReal.mul_zero] at this
        have := CReal.zero_lt_one; grind
    have hlo1 : m * (1 - CReal.ofRat rho) ≤ x := by grind
    have hhi1 : x ≤ m * (1 + CReal.ofRat rho) := by grind
    have hL := CReal.mul_le_mul_of_nonneg_right hlo1 hminv.1
    have hR := CReal.mul_le_mul_of_nonneg_right hhi1 hminv.1
    have hmNe : m ≠ 0 := hm.2.symm
    have he1 : m * (1 - CReal.ofRat rho) * m⁻¹ = 1 - CReal.ofRat rho := by grind
    have he2 : m * (1 + CReal.ofRat rho) * m⁻¹ = 1 + CReal.ofRat rho := by grind
    rw [he1] at hL; rw [he2] at hR; rw [CReal.div_eq_mul_inv]; exact ⟨hL, hR⟩
  have h1mrPosR : (0 : CReal) < 1 - CReal.ofRat rho := by
    rw [← CReal.ofRat_one, ← CReal.ofRat_sub]; exact (CReal.ofRat_lt_iff 0 _).mpr h1mrPos
  have hxPos : (0 : CReal) < x := by
    have h1 : (0 : CReal) < m * (1 - CReal.ofRat rho) := by
      have h := CReal.mul_lt_mul_of_pos_left h1mrPosR hm; rwa [CReal.mul_zero] at h
    grind
  rw [← cLog_div hxPos hm]
  have hqPos : (0 : CReal) < x / m := by grind
  have hexpGe : 1 / (1 - CReal.ofRat rho) ≤ cExp (CReal.ofRat (rho / (1 - rho))) := by
    have hnn : 0 ≤ CReal.ofRat (rho / (1 - rho)) :=
      (CReal.ofRat_le_iff 0 _).mpr (by
        rw [Rat.div_def]; exact Rat.mul_nonneg hrhoNn (Rat.le_of_lt (Rat.inv_pos.mpr h1mrPos)))
    have h1 := one_add_le_cExp_of_nonneg_staged hnn
    have heq : 1 + CReal.ofRat (rho / (1 - rho)) = 1 / (1 - CReal.ofRat rho) := by
      have hne : 1 - CReal.ofRat rho ≠ 0 := by grind
      rw [CReal.ofRat_div]; grind
    rwa [heq] at h1
  constructor
  · have hlo : cExp (CReal.ofRat (-(rho / (1 - rho)))) ≤ 1 - CReal.ofRat rho := by
      rw [CReal.ofRat_neg, cExp_neg]
      have hpos1 : (0 : CReal) < 1 - CReal.ofRat rho := by grind
      have hpos2 : (0 : CReal) < cExp (CReal.ofRat (rho / (1 - rho))) := cExp_pos _
      have hinv := CReal.mul_le_mul_of_nonneg_left hexpGe hpos1.1
      have hc : (1 - CReal.ofRat rho) * (1 / (1 - CReal.ofRat rho)) = 1 := by
        have hne : 1 - CReal.ofRat rho ≠ 0 := hpos1.2.symm; grind
      rw [hc] at hinv
      have hposInv : (0 : CReal) < (cExp (CReal.ofRat (rho / (1 - rho))))⁻¹ := by
        rcases CReal.le_total 0 (cExp (CReal.ofRat (rho / (1 - rho))))⁻¹ with hle | hge
        · refine ⟨hle, fun h0 => ?_⟩
          have := CReal.mul_inv_cancel hpos2.2.symm; rw [← h0, CReal.mul_zero] at this
          exact CReal.one_ne_zero this.symm
        · exfalso; have := CReal.mul_le_mul_of_nonneg_left hge hpos2.1
          rw [CReal.mul_inv_cancel hpos2.2.symm, CReal.mul_zero] at this
          have := CReal.zero_lt_one; grind
      have h2 := CReal.mul_le_mul_of_nonneg_right hinv hposInv.1
      rw [CReal.one_mul, CReal.mul_assoc, CReal.mul_inv_cancel hpos2.2.symm, CReal.mul_one] at h2
      exact h2
    have hlog := cLog_mono (cExp_pos _) (CReal.le_trans hlo hstep1.1)
    have hcan : cLog (cExp (CReal.ofRat (-(rho / (1 - rho))))) = CReal.ofRat (-(rho / (1 - rho))) :=
      by
      apply cExp_inj; rw [cExp_cLog_staged (cExp_pos _)]
    rwa [hcan] at hlog
  · have hhi : 1 + CReal.ofRat rho ≤ 1 / (1 - CReal.ofRat rho) := by
      have hpos1 : (0 : CReal) < 1 - CReal.ofRat rho := by grind
      have hprod : (1 + CReal.ofRat rho) * (1 - CReal.ofRat rho) ≤ 1 := by
        have : 0 ≤ CReal.ofRat rho * CReal.ofRat rho := CReal.sq_nonneg _; grind
      have hposInv : (0 : CReal) < (1 - CReal.ofRat rho)⁻¹ := by
        rcases CReal.le_total 0 (1 - CReal.ofRat rho)⁻¹ with hle | hge
        · refine ⟨hle, fun h0 => ?_⟩
          have := CReal.mul_inv_cancel hpos1.2.symm; rw [← h0, CReal.mul_zero] at this
          exact CReal.one_ne_zero this.symm
        · exfalso; have := CReal.mul_le_mul_of_nonneg_left hge hpos1.1
          rw [CReal.mul_inv_cancel hpos1.2.symm, CReal.mul_zero] at this
          have := CReal.zero_lt_one; grind
      have h2 := CReal.mul_le_mul_of_nonneg_right hprod hposInv.1
      rw [CReal.one_mul, CReal.mul_assoc, CReal.mul_inv_cancel hpos1.2.symm, CReal.mul_one] at h2
      rw [CReal.div_eq_mul_inv, CReal.one_mul]; exact h2
    have hlog := cLog_mono hqPos (CReal.le_trans hstep1.2 (CReal.le_trans hhi hexpGe))
    have hcan : cLog (cExp (CReal.ofRat (rho / (1 - rho)))) = CReal.ofRat (rho / (1 - rho)) := by
      apply cExp_inj; rw [cExp_cLog_staged (cExp_pos _)]
    rwa [hcan] at hlog

theorem cAtanh_zero : cAtanh 0 = 0 := by
  rw [cAtanh_eq_half_cLog_staged (by grind) CReal.zero_lt_one]
  have h1 : ((1 : CReal) + 0) / (1 - 0) = 1 := by grind
  rw [h1, cLog_one, CReal.mul_zero]

theorem cLog2_atanh_machin :
    cLog2 = CReal.ofRat 18 * cAtanh (CReal.ofRat (1 / 26)) -
      CReal.ofRat 2 * cAtanh (CReal.ofRat (1 / 4801)) +
      CReal.ofRat 8 * cAtanh (CReal.ofRat (1 / 8749)) := by
  have hb : ∀ q : Rat, -1 < q → q < 1 → -(1 : CReal) < CReal.ofRat q ∧ CReal.ofRat q < 1 :=
    fun q h1 h2 =>
      ⟨by rw [← CReal.ofRat_one, ← CReal.ofRat_neg]; exact (CReal.ofRat_lt_iff _ _).mpr h1,
      by rw [← CReal.ofRat_one]; exact (CReal.ofRat_lt_iff _ _).mpr h2⟩
  rw [cAtanh_eq_half_cLog_staged (hb _ (by grind) (by grind)).1 (hb _ (by grind) (by grind)).2,
    cAtanh_eq_half_cLog_staged (hb _ (by grind) (by grind)).1 (hb _ (by grind) (by grind)).2,
    cAtanh_eq_half_cLog_staged (hb _ (by grind) (by grind)).1 (hb _ (by grind) (by grind)).2]
  have h1 : (1 + CReal.ofRat (1 / 26)) / (1 - CReal.ofRat (1 / 26)) = CReal.ofRat (27 / 25) := by
    grind
  have h2 : (1 + CReal.ofRat (1 / 4801)) / (1 - CReal.ofRat (1 / 4801)) =
      CReal.ofRat (2401 / 2400) := by grind
  have h3 : (1 + CReal.ofRat (1 / 8749)) / (1 - CReal.ofRat (1 / 8749)) =
      CReal.ofRat (4375 / 4374) := by grind
  rw [h1, h2, h3]
  apply cExp_inj
  rw [cExp_cLog2_staged]
  have hrew :
      CReal.ofRat 18 * (CReal.ofRat (1 / 2) * cLog (CReal.ofRat (27 / 25))) -
        CReal.ofRat 2 * (CReal.ofRat (1 / 2) * cLog (CReal.ofRat (2401 / 2400))) +
        CReal.ofRat 8 * (CReal.ofRat (1 / 2) * cLog (CReal.ofRat (4375 / 4374))) =
      CReal.ofRat ((9 : Nat) : Rat) * cLog (CReal.ofRat (27 / 25)) +
        (-cLog (CReal.ofRat (2401 / 2400)) +
          CReal.ofRat ((4 : Nat) : Rat) * cLog (CReal.ofRat (4375 / 4374))) := by grind
  rw [hrew, cExp_add, cExp_add, cExp_neg, cExp_nat_mul 9, cExp_nat_mul 4,
    cExp_cLog_staged ((CReal.ofRat_lt_iff 0 _).mpr (by grind)),
    cExp_cLog_staged ((CReal.ofRat_lt_iff 0 _).mpr (by grind)),
    cExp_cLog_staged ((CReal.ofRat_lt_iff 0 _).mpr (by grind))]
  rw [creal_ofRat_pow, creal_ofRat_pow, ← CReal.ofRat_inv, ← CReal.ofRat_mul, ← CReal.ofRat_mul]
  congr 1; grind

theorem atanh_dom_of_quot_pos {x : CReal} (hne : 1 - x ≠ 0)
    (hpos : (0 : CReal) < (1 + x) / (1 - x)) : -(1 : CReal) < x ∧ x < 1 := by
  rcases CReal.le_total 0 (1 - x) with hge | hle
  · have hd : (0 : CReal) < 1 - x := ⟨hge, hne.symm⟩
    have hmul := CReal.mul_lt_mul_of_pos_right hpos hd
    rw [CReal.zero_mul, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hne,
      CReal.mul_one] at hmul
    grind
  · have hd : (0 : CReal) < -(1 - x) := by grind
    have hmul := CReal.mul_lt_mul_of_pos_right hpos hd
    rw [CReal.zero_mul] at hmul
    have heq : (1 + x) / (1 - x) * -(1 - x) = -(1 + x) := by grind
    rw [heq] at hmul; grind

/-! ## 4. Derived `cAtan`, `cPi`, `cSin`, & `cCos` Soundness Lemmas (0 `sorry`) -/

theorem cAtan_ofRat_half_eq {m : Rat} (hm : m.abs ≤ 1 / 2) :
    cAtan (CReal.ofRat m) = cAtanHalf (CReal.ofRat m) := by
  have hmBnd : CReal.ofRat (-(1 / 2)) ≤ CReal.ofRat m ∧ CReal.ofRat m ≤ CReal.ofRat (1 / 2) := by
    constructor <;> (rw [CReal.ofRat_le_iff]; unfold Rat.abs at hm; split at hm <;> grind)
  have hhalveBnd : ∀ u : CReal, CReal.ofRat (-(1 / 2)) ≤ u → u ≤ CReal.ofRat (1 / 2) →
      CReal.ofRat (-(1 / 2)) ≤ atanHalveRef u ∧ atanHalveRef u ≤ CReal.ofRat (1 / 2) := by
    intro u h1 h2
    unfold atanHalveRef
    have hsq : 1 ≤ 1 + u * u := by have := CReal.sq_nonneg u; grind
    have hrt : 1 ≤ cSqrt (1 + u * u) := by
      rcases CReal.le_total 1 (cSqrt (1 + u * u)) with h | h
      · exact h
      · have hnn := cSqrt_nonneg (1 + u * u)
        have hmul := CReal.mul_le_mul_of_nonneg_left h hnn
        have hmul2 := CReal.mul_le_mul_of_nonneg_right h (by grind : (0 : CReal) ≤ 1)
        rw [cSqrt_mul_self (by grind)] at hmul
        have hlt : 1 + u * u ≤ 1 := CReal.le_trans hmul (by simpa [CReal.mul_one] using hmul2)
        have heq : cSqrt (1 + u * u) = 1 := by
          have : 1 + u * u = 1 := CReal.le_antisymm hlt hsq
          have hsq1 : cSqrt (1 + u * u) * cSqrt (1 + u * u) = 1 * 1 := by
            rw [cSqrt_mul_self (by grind), this, CReal.mul_one]
          exact CReal.eq_of_sq_eq hnn (by grind) hsq1
        rw [heq]; exact CReal.le_refl 1
    have hden : CReal.ofRat 2 ≤ 1 + cSqrt (1 + u * u) := by
      have h2eq : CReal.ofRat 2 = (1 : CReal) + 1 := by
        rw [← CReal.ofRat_one, ← CReal.ofRat_add]; congr 1; grind
      rw [h2eq]; exact CReal.add_le_add_left 1 hrt
    have hdenPos : (0 : CReal) < 1 + cSqrt (1 + u * u) := by
      have h2pos : (0 : CReal) < CReal.ofRat 2 := (CReal.ofRat_lt_iff 0 2).mpr (by grind)
      exact ⟨CReal.le_trans h2pos.1 hden, fun h0 => h2pos.2 (CReal.le_antisymm h2pos.1 (h0 ▸ hden))⟩
    have hinvPos : (0 : CReal) < (1 + cSqrt (1 + u * u))⁻¹ := by
      rcases CReal.le_total 0 (1 + cSqrt (1 + u * u))⁻¹ with hle | hge
      · refine ⟨hle, fun h0 => ?_⟩
        have := CReal.mul_inv_cancel hdenPos.2.symm; rw [← h0, CReal.mul_zero] at this
        exact CReal.one_ne_zero this.symm
      · exfalso; have := CReal.mul_le_mul_of_nonneg_left hge hdenPos.1
        rw [CReal.mul_inv_cancel hdenPos.2.symm, CReal.mul_zero] at this
        have := CReal.zero_lt_one; grind
    have hhalfNnQ : (0 : Rat) ≤ 1 / 2 := by grind
    have hlo : (-(CReal.ofRat (1 / 2))) * (1 + cSqrt (1 + u * u)) ≤ u := by
      have h12 : CReal.ofRat (1 / 2) * CReal.ofRat 2 = 1 := by
        rw [← CReal.ofRat_mul]; have : (1 / 2 : Rat) * 2 = 1 := by grind
        rw [this, CReal.ofRat_one]
      have hge1 : 1 ≤ CReal.ofRat (1 / 2) * (1 + cSqrt (1 + u * u)) := by
        have := CReal.mul_le_mul_of_nonneg_left hden ((CReal.ofRat_le_iff 0 _).mpr hhalfNnQ)
        rwa [h12] at this
      have hhalfLe1 : CReal.ofRat (-(1 : Rat)) ≤ CReal.ofRat (-(1 / 2)) :=
        (CReal.ofRat_le_iff _ _).mpr (by grind)
      have := CReal.neg_le_neg hge1
      rw [← CReal.neg_mul] at this
      have : CReal.ofRat (-1) = (-1 : CReal) := by rw [CReal.ofRat_neg, CReal.ofRat_one]
      grind
    have hhi : u ≤ CReal.ofRat (1 / 2) * (1 + cSqrt (1 + u * u)) := by
      have h12 : CReal.ofRat (1 / 2) * CReal.ofRat 2 = 1 := by
        rw [← CReal.ofRat_mul]; have : (1 / 2 : Rat) * 2 = 1 := by grind
        rw [this, CReal.ofRat_one]
      have hge1 : 1 ≤ CReal.ofRat (1 / 2) * (1 + cSqrt (1 + u * u)) := by
        have := CReal.mul_le_mul_of_nonneg_left hden ((CReal.ofRat_le_iff 0 _).mpr hhalfNnQ)
        rwa [h12] at this
      have hhalfLe1 : CReal.ofRat (1 / 2) ≤ (1 : CReal) := by
        rw [← CReal.ofRat_one]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
      exact CReal.le_trans h2 (CReal.le_trans hhalfLe1 hge1)
    have hL := CReal.mul_le_mul_of_nonneg_right hlo hinvPos.1
    have hR := CReal.mul_le_mul_of_nonneg_right hhi hinvPos.1
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hdenPos.2.symm, CReal.mul_one,
      ← CReal.div_eq_mul_inv] at hL hR
    have : -(CReal.ofRat (1 / 2)) = CReal.ofRat (-(1 / 2)) := by rw [CReal.ofRat_neg]
    rw [this] at hL; exact ⟨hL, hR⟩
  obtain ⟨h1, h2⟩ := hhalveBnd (CReal.ofRat m) hmBnd.1 hmBnd.2
  rw [cAtan_def_staged]
  have hstep1 := cAtanHalf_halve_staged h1 h2
  have hstep2 := cAtanHalf_halve_staged hmBnd.1 hmBnd.2
  have h4 : CReal.ofRat 4 * cAtanHalf (atanHalveRef (atanHalveRef (CReal.ofRat m))) =
      CReal.ofRat 2 * (CReal.ofRat 2 * cAtanHalf (atanHalveRef (atanHalveRef (CReal.ofRat m)))) :=
        by
    grind
  rw [h4, hstep1, hstep2]

theorem cAtan_zero : cAtan 0 = 0 := by
  have h0 : CReal.ofRat 0 = (0 : CReal) := rfl
  have habs0 : (0 : Rat).abs ≤ 1 / 2 := by rw [Rat.abs_zero]; grind
  rw [← h0, cAtan_ofRat_half_eq habs0]
  have h1 : ∀ k : Nat, 1 ≤ k →
      CReal.ofRat (-((0 : Rat) ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat))) ≤
        cAtanHalf (CReal.ofRat 0) ∧
      cAtanHalf (CReal.ofRat 0) ≤
        CReal.ofRat ((0 : Rat) ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)) := by
    intro k hk
    have ht := cAtanHalf_ofRat_tail_staged (m := 0) habs0 hk
    have hs0 : atanPartialSum 0 k = 0 := by
      unfold atanPartialSum
      clear ht hk
      induction k with
      | zero => rfl
      | succ j ih =>
        rw [ratSum, ih, Rat.zero_add, Rat.pow_succ, Rat.mul_zero, Rat.mul_zero, Rat.div_def,
          Rat.zero_mul]
    rw [hs0, Rat.abs_zero] at ht
    have hzs : (0 : Rat) - (0 : Rat) ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat) =
        -((0 : Rat) ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)) := by grind
    rw [hzs, Rat.zero_add] at ht; exact ht
  have ht1 := h1 1 (Nat.le_refl 1)
  have hpow0 : (0 : Rat) ^ 3 / ((3 : Nat) : Rat) = 0 := by
    rw [Rat.pow_succ, Rat.mul_zero, Rat.div_def, Rat.zero_mul]
  rw [hpow0, Rat.neg_zero] at ht1
  exact CReal.le_antisymm ht1.2 ht1.1

theorem cAtan_halve (x : CReal) : cAtan x = CReal.ofRat 2 * cAtan (atanHalveRef x) := by
  rw [cAtan_def_staged x, cAtan_def_staged (atanHalveRef x)]
  -- Show `|atanHalveRef (atanHalveRef x)| <= 1/2` for all `x : CReal`
  have h1 : CReal.ofRat (-1) ≤ atanHalveRef x ∧ atanHalveRef x ≤ CReal.ofRat 1 := by
    unfold atanHalveRef
    have hnn := cSqrt_nonneg (1 + x * x)
    have hgeAbs : -x ≤ cSqrt (1 + x * x) ∧ x ≤ cSqrt (1 + x * x) := by
      have hsq : x * x ≤ cSqrt (1 + x * x) * cSqrt (1 + x * x) := by
        rw [cSqrt_mul_self (by have := CReal.sq_nonneg x; grind)]; grind
      constructor
      · rcases CReal.le_total (-x) (cSqrt (1 + x * x)) with h | h
        · exact h
        · exfalso
          have hlt : cSqrt (1 + x * x) < -x := ⟨h, fun heq => by
            have := congrArg (fun t => t * t) heq
            rw [cSqrt_mul_self (by have := CReal.sq_nonneg x; grind)] at this; grind⟩
          have h1 := CReal.mul_le_mul_of_nonneg_right h hnn
          have h2 := CReal.mul_lt_mul_of_pos_left hlt (by grind : (0 : CReal) < -x)
          have h3 : cSqrt (1 + x * x) * cSqrt (1 + x * x) < (-x) * (-x) := by grind
          rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at h3; grind
      · rcases CReal.le_total x (cSqrt (1 + x * x)) with h | h
        · exact h
        · exfalso
          have hlt : cSqrt (1 + x * x) < x := ⟨h, fun heq => by
            have := congrArg (fun t => t * t) heq
            rw [cSqrt_mul_self (by have := CReal.sq_nonneg x; grind)] at this; grind⟩
          have h1 := CReal.mul_le_mul_of_nonneg_right h hnn
          have h2 := CReal.mul_lt_mul_of_pos_left hlt (by grind : (0 : CReal) < x)
          grind
    have hdenPos : (0 : CReal) < 1 + cSqrt (1 + x * x) := by grind
    have hinvPos : (0 : CReal) < (1 + cSqrt (1 + x * x))⁻¹ := by
      rcases CReal.le_total 0 (1 + cSqrt (1 + x * x))⁻¹ with hle | hge
      · refine ⟨hle, fun h0 => ?_⟩
        have := CReal.mul_inv_cancel hdenPos.2.symm; rw [← h0, CReal.mul_zero] at this
        exact CReal.one_ne_zero this.symm
      · exfalso; have := CReal.mul_le_mul_of_nonneg_left hge hdenPos.1
        rw [CReal.mul_inv_cancel hdenPos.2.symm, CReal.mul_zero] at this
        have := CReal.zero_lt_one; grind
    have hL := CReal.mul_le_mul_of_nonneg_right
      (show -(1 + cSqrt (1 + x * x)) ≤ x by grind) hinvPos.1
    have hR := CReal.mul_le_mul_of_nonneg_right
      (show x ≤ 1 + cSqrt (1 + x * x) by grind) hinvPos.1
    rw [CReal.neg_mul, CReal.mul_inv_cancel hdenPos.2.symm, ← CReal.div_eq_mul_inv] at hL
    rw [CReal.mul_inv_cancel hdenPos.2.symm, ← CReal.div_eq_mul_inv] at hR
    have hn1 : (-1 : CReal) = CReal.ofRat (-1) := by rw [CReal.ofRat_neg, CReal.ofRat_one]
    have hp1 : (1 : CReal) = CReal.ofRat 1 := by rw [CReal.ofRat_one]
    rw [hn1] at hL; rw [hp1] at hR; exact ⟨hL, hR⟩
  have h2 : CReal.ofRat (-(1 / 2)) ≤ atanHalveRef (atanHalveRef x) ∧
      atanHalveRef (atanHalveRef x) ≤ CReal.ofRat (1 / 2) := by
    let u := atanHalveRef x
    change CReal.ofRat (-(1 / 2)) ≤ atanHalveRef u ∧ atanHalveRef u ≤ CReal.ofRat (1 / 2)
    unfold atanHalveRef
    have hnn := cSqrt_nonneg (1 + u * u)
    have hrt : 1 ≤ cSqrt (1 + u * u) := by
      rcases CReal.le_total 1 (cSqrt (1 + u * u)) with h | h
      · exact h
      · have hmul := CReal.mul_le_mul_of_nonneg_left h hnn
        have hmul2 := CReal.mul_le_mul_of_nonneg_right h (by grind : (0 : CReal) ≤ 1)
        rw [cSqrt_mul_self (by have := CReal.sq_nonneg u; grind), CReal.mul_one] at hmul
        rw [CReal.mul_one, CReal.mul_one] at hmul2
        have hsq1 : 1 + u * u = 1 := CReal.le_antisymm (CReal.le_trans hmul hmul2)
          (by have := CReal.sq_nonneg u; grind)
        have heq := CReal.eq_of_sq_eq hnn CReal.zero_lt_one.1
          (by rw [cSqrt_mul_self (by have := CReal.sq_nonneg u; grind), hsq1, CReal.mul_one])
        rw [heq]; exact CReal.le_refl 1
    have hden : CReal.ofRat 2 ≤ 1 + cSqrt (1 + u * u) := by
      have h2eq : CReal.ofRat 2 = (1 : CReal) + 1 := by
        rw [← CReal.ofRat_one, ← CReal.ofRat_add]; congr 1; grind
      rw [h2eq]; exact CReal.add_le_add_left 1 hrt
    have hdenPos : (0 : CReal) < 1 + cSqrt (1 + u * u) := by
      have h2pos : (0 : CReal) < CReal.ofRat 2 := (CReal.ofRat_lt_iff 0 2).mpr (by grind)
      exact ⟨CReal.le_trans h2pos.1 hden, fun h0 => h2pos.2 (CReal.le_antisymm h2pos.1 (h0 ▸ hden))⟩
    have hinvPos : (0 : CReal) < (1 + cSqrt (1 + u * u))⁻¹ := by
      rcases CReal.le_total 0 (1 + cSqrt (1 + u * u))⁻¹ with hle | hge
      · refine ⟨hle, fun h0 => ?_⟩
        have := CReal.mul_inv_cancel hdenPos.2.symm; rw [← h0, CReal.mul_zero] at this
        exact CReal.one_ne_zero this.symm
      · exfalso; have := CReal.mul_le_mul_of_nonneg_left hge hdenPos.1
        rw [CReal.mul_inv_cancel hdenPos.2.symm, CReal.mul_zero] at this
        have := CReal.zero_lt_one; grind
    have h12 : CReal.ofRat (1 / 2) * CReal.ofRat 2 = 1 := by
      rw [← CReal.ofRat_mul]; have : (1 / 2 : Rat) * 2 = 1 := by grind
      rw [this, CReal.ofRat_one]
    have hhalfNnQ : (0 : Rat) ≤ 1 / 2 := by grind
    have hge1 : 1 ≤ CReal.ofRat (1 / 2) * (1 + cSqrt (1 + u * u)) := by
      have := CReal.mul_le_mul_of_nonneg_left hden ((CReal.ofRat_le_iff 0 _).mpr hhalfNnQ)
      rwa [h12] at this
    have hL := CReal.mul_le_mul_of_nonneg_right
      (show -(CReal.ofRat (1 / 2)) * (1 + cSqrt (1 + u * u)) ≤ u by
        have h1' := CReal.neg_le_neg hge1; rw [← CReal.neg_mul] at h1'
        have : CReal.ofRat (-1) = (-1 : CReal) := by rw [CReal.ofRat_neg, CReal.ofRat_one]
        exact CReal.le_trans h1' (this ▸ h1.1)) hinvPos.1
    have hR := CReal.mul_le_mul_of_nonneg_right
      (show u ≤ CReal.ofRat (1 / 2) * (1 + cSqrt (1 + u * u)) by
        have : CReal.ofRat 1 = (1 : CReal) := CReal.ofRat_one
        exact CReal.le_trans (this ▸ h1.2) hge1) hinvPos.1
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hdenPos.2.symm, CReal.mul_one,
      ← CReal.div_eq_mul_inv] at hL hR
    have : -(CReal.ofRat (1 / 2)) = CReal.ofRat (-(1 / 2)) := by rw [CReal.ofRat_neg]
    rw [this] at hL; exact ⟨hL, hR⟩
  have hh := cAtanHalf_halve_staged h2.1 h2.2
  have hmul :
    CReal.ofRat 2 * (CReal.ofRat 4 * cAtanHalf (atanHalveRef (atanHalveRef (atanHalveRef x)))) =
      CReal.ofRat 4 * (CReal.ofRat 2 * cAtanHalf (atanHalveRef (atanHalveRef (atanHalveRef x)))) :=
        by
    grind
  rw [hmul, hh]

theorem cAtan_halve_iter (x : CReal) (h : Nat) :
    cAtan x = cAtan (atanHalveIter x h) * CReal.ofRat (dyadicVal 1 (h : Int)) := by
  induction h with
  | zero =>
    change cAtan x = cAtan x * CReal.ofRat (dyadicVal 1 0)
    rw [dyadicVal_one_zero, CReal.ofRat_one, CReal.mul_one]
  | succ n ih =>
    rw [ih, cAtan_halve (atanHalveIter x n), atanHalveIter]
    have h2 : dyadicVal 1 ((n + 1 : Nat) : Int) = 2 * dyadicVal 1 (n : Int) := by
      rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, Rat.intCast_one, Rat.one_mul, Rat.one_mul,
        Rat.zpow_natCast, Rat.zpow_natCast, Rat.pow_succ, Rat.mul_comm]
    rw [h2, CReal.ofRat_mul]; grind

theorem cPi_machin :
    cPi = CReal.ofRat 16 * cAtan (CReal.ofRat (1 / 5)) -
      CReal.ofRat 4 * cAtan (CReal.ofRat (1 / 239)) := by
  have h15 : (1 / 5 : Rat).abs ≤ 1 / 2 := by rw [Rat.abs_of_nonneg (by grind)]; grind
  have h239 : (1 / 239 : Rat).abs ≤ 1 / 2 := by rw [Rat.abs_of_nonneg (by grind)]; grind
  rw [cPi_def_staged, cAtan_ofRat_half_eq h15, cAtan_ofRat_half_eq h239]

theorem cSin_sq_add_cCos_sq (x : CReal) : cSin x * cSin x + cCos x * cCos x = 1 := by
  have hadd := (cSin_cCos_add_staged x (-x)).2
  have hbas := cSin_cCos_basic_staged x
  rw [CReal.add_neg_cancel, hbas.2.1, hbas.2.2.1, hbas.2.2.2.1] at hadd
  grind

private theorem creal_abs_le_one_of_sq_le_one {t : CReal} (hsq : t * t ≤ 1) :
    CReal.ofRat (-1) ≤ t ∧ t ≤ CReal.ofRat 1 := by
  have hge1 : ∀ u : CReal, u * u ≤ 1 → u ≤ 1 := fun u hu => by
    rcases CReal.le_total u 1 with h | h
    · exact h
    · by_cases heq : u = 1
      · rw [heq]; exact CReal.le_refl 1
      · exfalso
        have hgt : 1 < u := ⟨h, fun h0 => heq h0.symm⟩
        have hupos : (0 : CReal) < u :=
          ⟨CReal.le_trans CReal.zero_lt_one.1 hgt.1,
            fun h0 => CReal.zero_lt_one.2 (CReal.le_antisymm CReal.zero_lt_one.1 (h0 ▸ hgt.1))⟩
        have h1 := CReal.mul_lt_mul_of_pos_left hgt hupos
        rw [CReal.mul_one] at h1
        have h2 : 1 < u * u :=
          ⟨CReal.le_trans hgt.1 h1.1, fun h0 => hgt.2 (CReal.le_antisymm hgt.1 (h0 ▸ h1.1))⟩
        grind
  have hp := hge1 t hsq
  have hn := hge1 (-t) (by rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]; exact hsq)
  have hlo : CReal.ofRat (-1) ≤ t := by
    have := CReal.neg_le_neg hn; rw [CReal.neg_neg, ← CReal.ofRat_one, ← CReal.ofRat_neg] at this
    exact this
  exact ⟨hlo, by rwa [CReal.ofRat_one]⟩

theorem cSin_bounds (x : CReal) : CReal.ofRat (-1) ≤ cSin x ∧ cSin x ≤ CReal.ofRat 1 :=
  creal_abs_le_one_of_sq_le_one (by
    have := cSin_sq_add_cCos_sq x; have := CReal.sq_nonneg (cCos x); grind)

theorem cCos_bounds (x : CReal) : CReal.ofRat (-1) ≤ cCos x ∧ cCos x ≤ CReal.ofRat 1 :=
  creal_abs_le_one_of_sq_le_one (by
    have := cSin_sq_add_cCos_sq x; have := CReal.sq_nonneg (cSin x); grind)

private theorem creal_abs_mul_le_of_le_one {u v B : CReal} (hB : 0 ≤ B)
    (hu : CReal.ofRat (-1) ≤ u ∧ u ≤ CReal.ofRat 1) (hv : -B ≤ v ∧ v ≤ B) :
    -B ≤ u * v ∧ u * v ≤ B := by
  have h1 : -1 ≤ u ∧ u ≤ 1 := by
    rw [CReal.ofRat_neg, CReal.ofRat_one] at hu; exact hu
  rcases CReal.le_total 0 u with hu0 | hu0
  · have hA := CReal.mul_le_mul_of_nonneg_left hv.1 hu0
    have hC := CReal.mul_le_mul_of_nonneg_left hv.2 hu0
    have hD := CReal.mul_le_mul_of_nonneg_right h1.2 hB
    rw [CReal.one_mul] at hD; rw [CReal.mul_neg] at hA
    exact ⟨CReal.le_trans (CReal.neg_le_neg hD) hA, CReal.le_trans hC hD⟩
  · have hnu0 : 0 ≤ -u := by grind
    have hnu1 : -u ≤ 1 := by grind
    have hA := CReal.mul_le_mul_of_nonneg_left hv.1 hnu0
    have hC := CReal.mul_le_mul_of_nonneg_left hv.2 hnu0
    have hD := CReal.mul_le_mul_of_nonneg_right hnu1 hB
    rw [CReal.one_mul] at hD
    have hA' : u * v ≤ -u * B := by
      have h1' := CReal.neg_le_neg hA
      rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, CReal.neg_mul, CReal.neg_neg] at h1'
      rwa [← CReal.neg_mul] at h1'
    have hC' : -B ≤ u * v := by
      have h1' := CReal.neg_le_neg (CReal.le_trans hC hD)
      rw [CReal.neg_mul, CReal.neg_neg] at h1'; exact h1'
    exact ⟨hC', CReal.le_trans hA' hD⟩

theorem cSin_lipschitz {x y : CReal} {r : Rat} (hr : 0 ≤ r)
    (hxy : CReal.ofRat (-r) ≤ x - y ∧ x - y ≤ CReal.ofRat r) :
    CReal.ofRat (-r) ≤ cSin x - cSin y ∧ cSin x - cSin y ≤ CReal.ofRat r := by
  let a := CReal.ofRat (1 / 2) * (x + y)
  let b := CReal.ofRat (1 / 2) * (x - y)
  have h1 := (cSin_cCos_add_staged a b).1
  have h2 := (cSin_cCos_add_staged a (-b)).1
  have hbn := cSin_cCos_basic_staged b
  have hsum : a + b = x := by dsimp only [a, b]; grind
  have hdif : a + -b = y := by dsimp only [a, b]; grind
  rw [hsum] at h1; rw [hdif, hbn.2.2.1, hbn.2.2.2.1] at h2
  have hprod : cSin x - cSin y = CReal.ofRat 2 * (cCos a * cSin b) := by grind
  have hhalfNn : (0 : CReal) ≤ CReal.ofRat (1 / 2) := (CReal.ofRat_le_iff 0 _).mpr (by grind)
  have hbBnd : -(CReal.ofRat (1 / 2) * CReal.ofRat r) ≤ b ∧
    b ≤ CReal.ofRat (1 / 2) * CReal.ofRat r := by
    have hL := CReal.mul_le_mul_of_nonneg_left hxy.1 hhalfNn
    have hR := CReal.mul_le_mul_of_nonneg_left hxy.2 hhalfNn
    rw [CReal.ofRat_neg, CReal.mul_neg] at hL; exact ⟨hL, hR⟩
  have hsinB : -(CReal.ofRat (1 / 2) * CReal.ofRat r) ≤ cSin b ∧
      cSin b ≤ CReal.ofRat (1 / 2) * CReal.ofRat r := by
    rcases CReal.le_total 0 b with hb0 | hb0
    · have h := (cSin_cCos_basic_staged b).2.2.2.2 hb0
      exact ⟨CReal.le_trans (CReal.neg_le_neg hbBnd.2) h.1, CReal.le_trans h.2 hbBnd.2⟩
    · have h := (cSin_cCos_basic_staged (-b)).2.2.2.2 (by grind)
      rw [hbn.2.2.1] at h
      have hnb : -b ≤ CReal.ofRat (1 / 2) * CReal.ofRat r := by
        have := CReal.neg_le_neg hbBnd.1; rwa [CReal.neg_neg] at this
      exact ⟨by have := CReal.neg_le_neg (CReal.le_trans h.2 hnb); rwa [CReal.neg_neg] at this,
        by have h1 := CReal.neg_le_neg (CReal.le_trans (CReal.neg_le_neg hnb) h.1)
           rwa [CReal.neg_neg, CReal.neg_neg] at h1⟩
  have hBnn : (0 : CReal) ≤ CReal.ofRat (1 / 2) * CReal.ofRat r :=
    CReal.mul_nonneg hhalfNn ((CReal.ofRat_le_iff 0 _).mpr hr)
  have hmul := creal_abs_mul_le_of_le_one hBnn (cCos_bounds a) hsinB
  have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by grind)
  have hL := CReal.mul_le_mul_of_nonneg_left hmul.1 h2nn
  have hR := CReal.mul_le_mul_of_nonneg_left hmul.2 h2nn
  have h2half : CReal.ofRat 2 * (CReal.ofRat (1 / 2) * CReal.ofRat r) = CReal.ofRat r := by
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, show (2 : Rat) * (1 / 2 : Rat) = 1 by grind,
      CReal.ofRat_one, CReal.one_mul]
  rw [CReal.mul_neg, h2half, ← CReal.ofRat_neg] at hL; rw [h2half] at hR
  rw [hprod]; exact ⟨hL, hR⟩

theorem cCos_lipschitz {x y : CReal} {r : Rat} (hr : 0 ≤ r)
    (hxy : CReal.ofRat (-r) ≤ x - y ∧ x - y ≤ CReal.ofRat r) :
    CReal.ofRat (-r) ≤ cCos x - cCos y ∧ cCos x - cCos y ≤ CReal.ofRat r := by
  let a := CReal.ofRat (1 / 2) * (x + y)
  let b := CReal.ofRat (1 / 2) * (x - y)
  have h1 := (cSin_cCos_add_staged a b).2
  have h2 := (cSin_cCos_add_staged a (-b)).2
  have hbn := cSin_cCos_basic_staged b
  have hsum : a + b = x := by dsimp only [a, b]; grind
  have hdif : a + -b = y := by dsimp only [a, b]; grind
  rw [hsum] at h1; rw [hdif, hbn.2.2.1, hbn.2.2.2.1] at h2
  have hprod : cCos x - cCos y = -(CReal.ofRat 2 * (cSin a * cSin b)) := by grind
  have hhalfNn : (0 : CReal) ≤ CReal.ofRat (1 / 2) := (CReal.ofRat_le_iff 0 _).mpr (by grind)
  have hbBnd : -(CReal.ofRat (1 / 2) * CReal.ofRat r) ≤ b ∧
    b ≤ CReal.ofRat (1 / 2) * CReal.ofRat r := by
    have hL := CReal.mul_le_mul_of_nonneg_left hxy.1 hhalfNn
    have hR := CReal.mul_le_mul_of_nonneg_left hxy.2 hhalfNn
    rw [CReal.ofRat_neg, CReal.mul_neg] at hL; exact ⟨hL, hR⟩
  have hsinB : -(CReal.ofRat (1 / 2) * CReal.ofRat r) ≤ cSin b ∧
      cSin b ≤ CReal.ofRat (1 / 2) * CReal.ofRat r := by
    rcases CReal.le_total 0 b with hb0 | hb0
    · have h := (cSin_cCos_basic_staged b).2.2.2.2 hb0
      exact ⟨CReal.le_trans (CReal.neg_le_neg hbBnd.2) h.1, CReal.le_trans h.2 hbBnd.2⟩
    · have h := (cSin_cCos_basic_staged (-b)).2.2.2.2 (by grind)
      rw [hbn.2.2.1] at h
      have hnb : -b ≤ CReal.ofRat (1 / 2) * CReal.ofRat r := by
        have := CReal.neg_le_neg hbBnd.1; rwa [CReal.neg_neg] at this
      exact ⟨by have := CReal.neg_le_neg (CReal.le_trans h.2 hnb); rwa [CReal.neg_neg] at this,
        by have h1 := CReal.neg_le_neg (CReal.le_trans (CReal.neg_le_neg hnb) h.1)
           rwa [CReal.neg_neg, CReal.neg_neg] at h1⟩
  have hBnn : (0 : CReal) ≤ CReal.ofRat (1 / 2) * CReal.ofRat r :=
    CReal.mul_nonneg hhalfNn ((CReal.ofRat_le_iff 0 _).mpr hr)
  have hmul := creal_abs_mul_le_of_le_one hBnn (cSin_bounds a) hsinB
  have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by grind)
  have hL := CReal.mul_le_mul_of_nonneg_left hmul.1 h2nn
  have hR := CReal.mul_le_mul_of_nonneg_left hmul.2 h2nn
  have h2half : CReal.ofRat 2 * (CReal.ofRat (1 / 2) * CReal.ofRat r) = CReal.ofRat r := by
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, show (2 : Rat) * (1 / 2 : Rat) = 1 by grind,
      CReal.ofRat_one, CReal.one_mul]
  rw [CReal.mul_neg, h2half] at hL; rw [h2half] at hR
  rw [hprod]
  exact ⟨by have := CReal.neg_le_neg hR; rwa [← CReal.ofRat_neg] at this,
    by have := CReal.neg_le_neg hL; rwa [CReal.neg_neg] at this⟩

theorem cSin_cCos_add_half_pi (r : CReal) :
    cSin (r + CReal.ofRat (1 / 2) * cPi) = cCos r ∧
    cCos (r + CReal.ofRat (1 / 2) * cPi) = -cSin r := by
  obtain ⟨hs, hc⟩ := cSin_cCos_add_staged r (CReal.ofRat (1 / 2) * cPi)
  obtain ⟨h1, h0⟩ := cSin_cCos_half_pi_staged
  rw [h1, h0] at hs hc; exact ⟨by grind, by grind⟩

theorem cSin_cCos_sub_half_pi (r : CReal) :
    cSin (r - CReal.ofRat (1 / 2) * cPi) = -cCos r ∧
    cCos (r - CReal.ofRat (1 / 2) * cPi) = cSin r := by
  have h := cSin_cCos_add_half_pi (r - CReal.ofRat (1 / 2) * cPi)
  have heq : r - CReal.ofRat (1 / 2) * cPi + CReal.ofRat (1 / 2) * cPi = r := by grind
  rw [heq] at h; exact ⟨by grind, by grind⟩

theorem cSin_cCos_quadrant (r : CReal) (k : Int) :
    let q := k.emod 4
    let θ := r + CReal.ofRat (k : Rat) * (CReal.ofRat (1 / 2) * cPi)
    (q = 0 → cSin θ = cSin r ∧ cCos θ = cCos r) ∧
    (q = 1 → cSin θ = cCos r ∧ cCos θ = -cSin r) ∧
    (q = 2 → cSin θ = -cSin r ∧ cCos θ = -cCos r) ∧
    (q = 3 → cSin θ = -cCos r ∧ cCos θ = cSin r) := by
  let pih := CReal.ofRat (1 / 2) * cPi
  have hstep : ∀ n : Nat,
      (n % 4 = 0 → cSin (r + CReal.ofRat (n : Rat) * pih) = cSin r ∧
        cCos (r + CReal.ofRat (n : Rat) * pih) = cCos r) ∧
      (n % 4 = 1 → cSin (r + CReal.ofRat (n : Rat) * pih) = cCos r ∧
        cCos (r + CReal.ofRat (n : Rat) * pih) = -cSin r) ∧
      (n % 4 = 2 → cSin (r + CReal.ofRat (n : Rat) * pih) = -cSin r ∧
        cCos (r + CReal.ofRat (n : Rat) * pih) = -cCos r) ∧
      (n % 4 = 3 → cSin (r + CReal.ofRat (n : Rat) * pih) = -cCos r ∧
        cCos (r + CReal.ofRat (n : Rat) * pih) = cSin r) := by
    intro n; induction n with
    | zero =>
      have h0 : CReal.ofRat ((0 : Nat) : Rat) = 0 := rfl
      rw [h0, CReal.zero_mul, CReal.add_zero]; exact ⟨fun _ => ⟨rfl, rfl⟩,
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    | succ m ih =>
      have h1r : ((1 : Nat) : Rat) = 1 := rfl
      have heq : r + CReal.ofRat ((m + 1 : Nat) : Rat) * pih =
          (r + CReal.ofRat (m : Rat) * pih) + pih := by
        rw [Rat.natCast_add, h1r]; grind
      rw [heq]
      obtain ⟨hs, hc⟩ := cSin_cCos_add_half_pi (r + CReal.ofRat (m : Rat) * pih)
      rw [hs, hc]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b⟩ := ih.2.2.2 (by omega); exact ⟨b, by rw [a, CReal.neg_neg]⟩
      · obtain ⟨a, b⟩ := ih.1 (by omega); exact ⟨b, by rw [a]⟩
      · obtain ⟨a, b⟩ := ih.2.1 (by omega); exact ⟨b, by rw [a]⟩
      · obtain ⟨a, b⟩ := ih.2.2.1 (by omega); exact ⟨b, by rw [a, CReal.neg_neg]⟩
  have hnegStep : ∀ n : Nat,
      (n % 4 = 0 → cSin (r - CReal.ofRat (n : Rat) * pih) = cSin r ∧
        cCos (r - CReal.ofRat (n : Rat) * pih) = cCos r) ∧
      (n % 4 = 1 → cSin (r - CReal.ofRat (n : Rat) * pih) = -cCos r ∧
        cCos (r - CReal.ofRat (n : Rat) * pih) = cSin r) ∧
      (n % 4 = 2 → cSin (r - CReal.ofRat (n : Rat) * pih) = -cSin r ∧
        cCos (r - CReal.ofRat (n : Rat) * pih) = -cCos r) ∧
      (n % 4 = 3 → cSin (r - CReal.ofRat (n : Rat) * pih) = cCos r ∧
        cCos (r - CReal.ofRat (n : Rat) * pih) = -cSin r) := by
    intro n; induction n with
    | zero =>
      have h0 : CReal.ofRat ((0 : Nat) : Rat) = 0 := rfl
      rw [h0, CReal.zero_mul, CReal.sub_zero]; exact ⟨fun _ => ⟨rfl, rfl⟩,
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    | succ m ih =>
      have h1r : ((1 : Nat) : Rat) = 1 := rfl
      have heq : r - CReal.ofRat ((m + 1 : Nat) : Rat) * pih =
          (r - CReal.ofRat (m : Rat) * pih) - pih := by
        rw [Rat.natCast_add, h1r]; grind
      rw [heq]
      obtain ⟨hs, hc⟩ := cSin_cCos_sub_half_pi (r - CReal.ofRat (m : Rat) * pih)
      rw [hs, hc]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b⟩ := ih.2.2.2 (by omega); exact ⟨by rw [b, CReal.neg_neg], a⟩
      · obtain ⟨a, b⟩ := ih.1 (by omega); exact ⟨by rw [b], a⟩
      · obtain ⟨a, b⟩ := ih.2.1 (by omega); exact ⟨by rw [b], a⟩
      · obtain ⟨a, b⟩ := ih.2.2.1 (by omega); exact ⟨by rw [b, CReal.neg_neg], a⟩
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Rat.intCast_natCast]
    have h0 := hstep n
    have hm : Int.emod (n : Int) 4 = ((n % 4 : Nat) : Int) := by
      change (n : Int) % 4 = ((n % 4 : Nat) : Int); omega
    rw [hm]
    refine ⟨fun h => h0.1 (by omega), fun h => h0.2.1 (by omega),
      fun h => h0.2.2.1 (by omega), fun h => h0.2.2.2 (by omega)⟩
  | negSucc n =>
    have hns : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    have heq : r + CReal.ofRat (Int.negSucc n : Rat) * pih =
        r - CReal.ofRat ((n + 1 : Nat) : Rat) * pih := by
      have h1 : (Int.negSucc n : Rat) = -((n + 1 : Nat) : Rat) := by
        rw [hns, Rat.intCast_neg, Rat.intCast_natCast]
      rw [h1, CReal.ofRat_neg]; grind
    have h0 := hnegStep (n + 1)
    have hmod : Int.emod (Int.negSucc n) 4 = (4 - ((n + 1) % 4 : Int)) % 4 := by
      change (Int.negSucc n) % 4 = (4 - ((n + 1) % 4 : Int)) % 4
      rw [hns]; omega
    dsimp only; rw [heq, hmod]
    refine ⟨fun h => h0.1 (by omega), fun h => h0.2.2.2 (by omega),
      fun h => h0.2.2.1 (by omega), fun h => h0.2.1 (by omega)⟩

/-! ## 5. Extreme-Magnitude Taylor Overflow Lemmas (`|u| >= 2^(2^58 - 1)` -> `tb = +inf`) -/

private theorem natFact_le_pow (n : Nat) : natFact n ≤ n ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [natFact, Nat.pow_succ, Nat.mul_comm _ (k + 1)]
    exact Nat.mul_le_mul_left (k + 1)
      (Nat.le_trans ih (Nat.pow_le_pow_left (Nat.le_succ k) k))

private theorem natFact_succ_le_pow (j : Nat) : natFact (j + 1) ≤ (j + 1) ^ j := by
  induction j with
  | zero => decide
  | succ r ihr =>
    rw [natFact, Nat.pow_succ, Nat.mul_comm _ (r + 2)]
    exact Nat.mul_le_mul_left (r + 2)
      (Nat.le_trans ihr (Nat.pow_le_pow_left (by omega) r))

theorem taylor_term_ge_expBound {u : Rat} {m : Nat}
    (hu : dyadicVal 1 (magExpBound - 1) ≤ u.abs) (hm2 : 2 ≤ m) (hmHi : m ≤ 2 ^ 30) :
    dyadicVal 1 magExpBound ≤ u.abs ^ m / (natFact m : Rat) := by
  have h2mLeU : (2 : Rat) * (m : Rat) ≤ u.abs := by
    have h1 : (2 : Rat) * (m : Rat) ≤ dyadicVal 1 31 := by
      have hd31 : dyadicVal 1 31 = (2 : Rat) * ((2 ^ 30 : Nat) : Rat) := by
        rw [dyadicVal_eq_mul_zpow, Rat.intCast_one, Rat.one_mul,
          show (31 : Int) = ((31 : Nat) : Int) from rfl, Rat.zpow_natCast, Rat.natCast_pow]
        change (2 : Rat) ^ 31 = 2 * (2 : Rat) ^ 30
        rw [Rat.pow_succ, Rat.mul_comm]
      rw [hd31]
      exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hmHi) (by grind)
    have h2 : dyadicVal 1 31 ≤ dyadicVal 1 (magExpBound - 1) :=
      dyadicVal_mono_exp (by omega) (by unfold magExpBound; omega)
    exact Rat.le_trans (Rat.le_trans h1 h2) hu
  have hmLeU : (m : Rat) ≤ u.abs := by grind
  have hfactLe : (2 : Rat) * (natFact m : Rat) ≤ u.abs ^ (m - 1) := by
    have h1 : natFact m ≤ m ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        exact natFact_succ_le_pow k
    have h2 : (natFact m : Rat) ≤ (m : Rat) ^ (m - 1) := by
      simpa [Rat.natCast_pow] using Rat.natCast_le_natCast.mpr h1
    have hpowSplit : (m : Rat) ^ (m - 1) = (m : Rat) * (m : Rat) ^ (m - 2) := by
      have heq : m - 1 = (m - 2) + 1 := by omega
      conv => lhs; rw [heq, Rat.pow_succ, Rat.mul_comm]
    have hpowU : u.abs ^ (m - 1) = u.abs * u.abs ^ (m - 2) := by
      have heq : m - 1 = (m - 2) + 1 := by omega
      conv => lhs; rw [heq, Rat.pow_succ, Rat.mul_comm]
    have h3 : (m : Rat) ^ (m - 2) ≤ u.abs ^ (m - 2) := by
      clear h1 h2 hpowSplit hpowU
      induction (m - 2) with
      | zero => rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
      | succ k ih =>
        rw [Rat.pow_succ, Rat.pow_succ]
        exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih Rat.natCast_nonneg)
          (Rat.mul_le_mul_of_nonneg_left hmLeU (Rat.pow_nonneg Rat.abs_nonneg))
    have h4 : (2 : Rat) * (m : Rat) ^ (m - 1) ≤ u.abs ^ (m - 1) := by
      rw [hpowSplit, hpowU, ← Rat.mul_assoc]
      exact Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_right h2mLeU (Rat.pow_nonneg Rat.natCast_nonneg))
        (Rat.mul_le_mul_of_nonneg_left h3 Rat.abs_nonneg)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2 (by grind)) h4
  have hfactPos : (0 : Rat) < (natFact m : Rat) := by
    have : ∀ k, 0 < natFact k := by
      intro k; induction k with
      | zero => decide
      | succ r ihr => exact Nat.mul_pos (Nat.succ_pos r) ihr
    exact Rat.natCast_pos.mpr (this m)
  have hpowEq : u.abs ^ m = u.abs * u.abs ^ (m - 1) := by
    have hmEq : m = (m - 1) + 1 := by omega
    conv => lhs; rw [hmEq, Rat.pow_succ, Rat.mul_comm]
  have hmul := Rat.mul_le_mul_of_nonneg_left hfactLe (Rat.abs_nonneg (x := u))
  rw [← hpowEq] at hmul
  have hdiv := Rat.mul_le_mul_of_nonneg_right hmul (Rat.le_of_lt (Rat.inv_pos.mpr hfactPos))
  rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hfactPos),
    Rat.mul_one, ← Rat.div_def] at hdiv
  have h2u : dyadicVal 1 magExpBound ≤ u.abs * 2 := by
    have h1 : dyadicVal 1 magExpBound = dyadicVal 1 (magExpBound - 1) * 2 := by
      rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, Rat.intCast_one, Rat.one_mul, Rat.one_mul]
      have hadd := Rat.zpow_add (q := (2 : Rat)) (by decide) (magExpBound - 1) 1
      rw [show magExpBound - 1 + 1 = magExpBound by omega] at hadd
      rw [hadd]; rfl
    rw [h1]; exact Rat.mul_le_mul_of_nonneg_right hu (by grind)
  exact Rat.le_trans h2u (by simpa [Rat.mul_comm] using hdiv)

end

end LeanQbe.T.Examples.Flint.Proofs
