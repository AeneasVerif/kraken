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

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance : Std.Associative (α := CReal) (· + ·) := ⟨CReal.add_assoc⟩
private local instance : Std.Commutative (α := CReal) (· + ·) := ⟨CReal.add_comm⟩
private local instance : Std.Associative (α := CReal) (· * ·) := ⟨CReal.mul_assoc⟩
private local instance : Std.Commutative (α := CReal) (· * ·) := ⟨CReal.mul_comm⟩

private theorem r_nat_pos {n : Nat} (h : Nat.ble 1 n = true) : (0 : Rat) < (n : Rat) :=
  Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nat_ne {n : Nat} (h : Nat.ble 1 n = true) : (n : Rat) ≠ 0 :=
  Rat.ne_of_gt (r_nat_pos h)
private theorem r_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel (1 : Rat) (by decide); rwa [Rat.one_mul] at h
private theorem r_div_one (a : Rat) : a / 1 = a := by rw [Rat.div_def, r_inv_one, Rat.mul_one]
private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_qpos (a b : Nat) (ha : Nat.ble 1 a = true) (hb : Nat.ble 1 b = true) :
    (0 : Rat) < OfNat.ofNat a / OfNat.ofNat b := by
  change (0 : Rat) < (a : Rat) / (b : Rat); rw [Rat.div_def]
  exact Rat.mul_pos (r_nat_pos ha) (Rat.inv_pos.mpr (r_nat_pos hb))
private theorem r_qle (a b c d : Nat) (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : Nat.ble (a * d) (c * b) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  have h1 : (a : Rat) * (d : Rat) ≤ (c : Rat) * (b : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
  have h2 := Rat.mul_le_mul_of_nonneg_right h1
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (r_nat_pos hb)))
      (Rat.le_of_lt (Rat.inv_pos.mpr (r_nat_pos hd))))
  rw [Rat.div_def, Rat.div_def]
  rwa [show (a : Rat) * (d : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) =
        (a : Rat) * (b : Rat)⁻¹ * ((d : Rat) * (d : Rat)⁻¹) by ac_rfl,
    Rat.mul_inv_cancel _ (r_nat_ne hd), Rat.mul_one,
    show (c : Rat) * (b : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) =
        (c : Rat) * (d : Rat)⁻¹ * ((b : Rat) * (b : Rat)⁻¹) by ac_rfl,
    Rat.mul_inv_cancel _ (r_nat_ne hb), Rat.mul_one] at h2
private theorem r_qlt (a b c d : Nat) (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : Nat.ble (a * d + 1) (c * b) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b < OfNat.ofNat c / OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) < (c : Rat) / (d : Rat)
  have h1 : (a : Rat) * (d : Rat) < (c : Rat) * (b : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul]
    exact Rat.natCast_lt_natCast.mpr (Nat.le_of_ble_eq_true h)
  have h2 := Rat.mul_lt_mul_of_pos_right h1
    (Rat.mul_pos (Rat.inv_pos.mpr (r_nat_pos hb)) (Rat.inv_pos.mpr (r_nat_pos hd)))
  rw [Rat.div_def, Rat.div_def]
  rwa [show (a : Rat) * (d : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) =
        (a : Rat) * (b : Rat)⁻¹ * ((d : Rat) * (d : Rat)⁻¹) by ac_rfl,
    Rat.mul_inv_cancel _ (r_nat_ne hd), Rat.mul_one,
    show (c : Rat) * (b : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) =
        (c : Rat) * (d : Rat)⁻¹ * ((b : Rat) * (b : Rat)⁻¹) by ac_rfl,
    Rat.mul_inv_cancel _ (r_nat_ne hb), Rat.mul_one] at h2
private theorem r_qeq (a b c d : Nat) (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : (a * d == c * b) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat d :=
  Rat.le_antisymm
    (r_qle a b c d hb hd (by rw [beq_iff_eq.mp h]; exact Nat.ble_eq.mpr (Nat.le_refl _)))
    (r_qle c d a b hd hb (by rw [beq_iff_eq.mp h]; exact Nat.ble_eq.mpr (Nat.le_refl _)))
private theorem r_qmul_n (a b c d : Nat) (hb : Nat.ble 1 b = true) (h : (a * c == d * b) = true) :
    (OfNat.ofNat (α := Rat) a / OfNat.ofNat b) * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, show (a : Rat) * (b : Rat)⁻¹ * (c : Rat) = ((a * c : Nat) : Rat) / (b : Rat) by
      rw [Rat.div_def, Rat.natCast_mul]; ac_rfl]
  have h1 := r_qeq (a * c) b d 1 hb rfl (by simpa [Nat.mul_one] using h)
  rwa [r_div_one] at h1
private theorem r_sub_pos {a b : Rat} (h : a < b) : 0 < b - a := by
  have h1 := Rat.add_lt_add_right (c := -a).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_half_nn : (0 : Rat) ≤ 1 / 2 := Rat.le_of_lt (r_qpos 1 2 rfl rfl)
private theorem r_two_mul_half : (2 : Rat) * (1 / 2) = 1 :=
  Rat.mul_comm 2 (1 / 2) ▸ r_qmul_n 1 2 2 1 rfl rfl
private theorem r_machin_frac (n p q : Nat) (hn : Nat.ble 1 n = true) (hq : Nat.ble 1 q = true)
    (hp : ((n + 1) * q == p * (n - 1)) = true) (hn2 : Nat.ble 2 n = true) :
    (1 + CReal.ofRat (1 / OfNat.ofNat n)) / (1 - CReal.ofRat (1 / OfNat.ofNat n)) =
      CReal.ofRat (OfNat.ofNat p / OfNat.ofNat q) := by
  have hnm1 : Nat.ble 1 (n - 1) = true := Nat.ble_eq.mpr
    (Nat.le_sub_of_add_le (Nat.le_of_ble_eq_true hn2))
  have h1p : (1 : Rat) + 1 / (n : Rat) = ((n + 1 : Nat) : Rat) / (n : Rat) := by
    rw [Rat.natCast_add, Rat.div_def, Rat.div_def, Rat.add_mul, Rat.mul_inv_cancel _ (r_nat_ne hn)]
    rfl
  have h1m : (1 : Rat) - 1 / (n : Rat) = ((n - 1 : Nat) : Rat) / (n : Rat) := by
    have hns : (n : Rat) = ((n - 1 : Nat) : Rat) + 1 := by
      have h1 : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.le_of_ble_eq_true hn)
      conv => lhs; rw [← h1, Rat.natCast_add, Rat.natCast_ofNat]
    rw [Rat.sub_eq_add_neg, Rat.div_def, Rat.div_def, Rat.one_mul,
      ← Rat.mul_inv_cancel (n : Rat) (r_nat_ne hn), hns, Rat.add_mul, Rat.one_mul,
      Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  have hdiv : (((n + 1 : Nat) : Rat) / (n : Rat)) / (((n - 1 : Nat) : Rat) / (n : Rat)) =
      ((n + 1 : Nat) : Rat) / ((n - 1 : Nat) : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv,
      show ((n + 1 : Nat) : Rat) * (n : Rat)⁻¹ * ((n : Rat) * ((n - 1 : Nat) : Rat)⁻¹) =
        ((n + 1 : Nat) : Rat) * ((n - 1 : Nat) : Rat)⁻¹ * ((n : Rat)⁻¹ * (n : Rat)) by ac_rfl,
      Rat.inv_mul_cancel _ (r_nat_ne hn), Rat.mul_one]
  rw [← CReal.ofRat_one, ← CReal.ofRat_add, ← CReal.ofRat_sub, ← CReal.ofRat_div]
  congr 1; change (1 + 1 / (n : Rat)) / (1 - 1 / (n : Rat)) = _
  rw [h1p, h1m, hdiv]; exact r_qeq (n + 1) (n - 1) p q hnm1 hq hp
private theorem cr_neg_nonneg {a : CReal} (h : a ≤ 0) : 0 ≤ -a :=
  CReal.neg_zero ▸ CReal.neg_le_neg h
private theorem cr_neg_pos {a : CReal} (h : a < 0) : (0 : CReal) < -a :=
  ⟨cr_neg_nonneg h.1, fun h0 => h.2 (Eq.symm (by
    have h1 := congrArg Neg.neg h0; rwa [CReal.neg_zero, CReal.neg_neg] at h1))⟩
private theorem cr_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)
private theorem cr_sub_le_sub {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; exact cr_add_le h1 (CReal.neg_le_neg h2)
private theorem cr_sub_pos {a b : CReal} (h : a < b) : (0 : CReal) < b - a :=
  ⟨CReal.sub_nonneg_iff.mpr h.1, fun h0 => h.2 (CReal.sub_eq_zero_iff.mp h0.symm).symm⟩
private theorem cr_lt_of_lt_of_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun heq => h1.2 (CReal.le_antisymm h1.1 (heq ▸ h2))⟩
private theorem cr_lt_of_le_of_lt {a b c : CReal} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨CReal.le_trans h1 h2.1, fun heq => h2.2 (CReal.le_antisymm h2.1 (heq ▸ h1))⟩
private theorem cr_lt_of_sub_pos {a b : CReal} (h : (0 : CReal) < b - a) : a < b :=
  ⟨CReal.sub_nonneg_iff.mp h.1, fun heq => h.2 (by rw [heq, CReal.sub_self])⟩
private theorem cr_two_mul (x : CReal) : CReal.ofRat 2 * x = x + x := by
  rw [← r_nadd 1 1 2 rfl, CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul, CReal.one_mul]
private theorem cr_two_mul_half (x : CReal) : CReal.ofRat 2 * (CReal.ofRat (1 / 2) * x) = x := by
  rw [← CReal.mul_assoc, ← CReal.ofRat_mul, r_two_mul_half, CReal.ofRat_one, CReal.one_mul]
private theorem cr_sub_add_cancel (a b : CReal) : a - b + b = a := by
  rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]
private theorem cr_add_sub_cancel (a b : CReal) : a + (b - a) = b := by
  rw [CReal.add_comm, cr_sub_add_cancel]

/-- Exact rational Leibniz alternating-series tail bound for any non-increasing non-negative
sequence `a : Nat → Rat`. -/
theorem leibniz_ratSum_rem (a : Nat → Rat) (hanti : ∀ j, a (j + 1) ≤ a j) (hnn : ∀ j, 0 ≤ a j)
    {k N : Nat} (hkN : k ≤ N) :
    (ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) N -
      ratSum (fun j => (if j % 2 = 1 then (-1 : Rat) else 1) * a j) k).abs ≤ a k :=
  rt_leibniz_ratSum_rem a hanti hnn hkN

/-- Zero-Mathlib Euler-telescoping constancy lemma: if `|F b - F a| ≤ C * (b - a)^2` on `[lo, hi]`,
then `F x = F lo` for all rational `x ∈ [lo, hi]`. -/
theorem creal_const_of_quad_inc {F : CReal → CReal} {lo hi C : Rat}
    (hC : 0 ≤ C)
    (hstep : ∀ a b : Rat, lo ≤ a → a ≤ b → b ≤ hi →
      CReal.ofRat (-(C * (b - a) * (b - a))) ≤ F (CReal.ofRat b) - F (CReal.ofRat a) ∧
      F (CReal.ofRat b) - F (CReal.ofRat a) ≤ CReal.ofRat (C * (b - a) * (b - a)))
    {x : Rat} (hx1 : lo ≤ x) (hx2 : x ≤ hi) :
    F (CReal.ofRat x) = F (CReal.ofRat lo) :=
  rt_const_of_quad_inc hC hstep hx1 hx2

/-! ## 3. Derived `cExp`, `cLog`, & `cAtanh` Soundness Lemmas (0 `sorry`) -/

theorem cExp_zero : cExp 0 = 1 := cExp_zero_staged
theorem cExp_add (x y : CReal) : cExp (x + y) = cExp x * cExp y := cExp_add_staged x y
theorem cExp_pos (x : CReal) : (0 : CReal) < cExp x := rt_cExp_pos realRefSpec_inst x
theorem cExp_neg (x : CReal) : cExp (-x) = (cExp x)⁻¹ := rt_cExp_neg realRefSpec_inst x
theorem cExp_mono {x y : CReal} (h : x ≤ y) : cExp x ≤ cExp y := rt_cExp_mono realRefSpec_inst h
theorem cExp_strictMono {x y : CReal} (h : x < y) : cExp x < cExp y :=
  rt_cExp_strictMono realRefSpec_inst h
theorem cExp_inj {x y : CReal} (h : cExp x = cExp y) : x = y := rt_cExp_inj realRefSpec_inst h
theorem cExp_nat_mul (n : Nat) (x : CReal) :
    cExp (CReal.ofRat (n : Rat) * x) = CReal.pow (cExp x) n :=
  rt_cExp_nat_mul realRefSpec_inst n x
theorem cExp_ofRat_sub_one_le_geom {r : Rat} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    cExp (CReal.ofRat r) - 1 ≤ CReal.ofRat (r / (1 - r)) :=
  cExp_ofRat_sub_one_le_geom_staged hr0 hr1

private theorem creal_ofRat_pow (q : Rat) (n : Nat) :
    CReal.pow (CReal.ofRat q) n = CReal.ofRat (q ^ n) := (CReal.ofRat_pow q n).symm

theorem cExp_ofRat_sub_one_le_pow3 {r : Rat} {c : Nat} (_hr0 : 0 ≤ r) (hrc : r ≤ (c : Rat)) :
    cExp (CReal.ofRat r) - 1 ≤ CReal.ofRat ((3 : Rat) ^ c) := by
  have h1 : cExp (CReal.ofRat r) ≤ cExp (CReal.ofRat (c : Rat)) :=
    cExp_mono ((CReal.ofRat_le_iff _ _).mpr hrc)
  have h2 := rt_cExp_nat_le_pow3 realRefSpec_inst c
  have hsub : cExp (CReal.ofRat r) - 1 ≤ cExp (CReal.ofRat r) := by
    have h := cr_sub_le_sub (CReal.le_refl (cExp (CReal.ofRat r))) CReal.zero_lt_one.1
    rwa [CReal.sub_zero] at h
  exact CReal.le_trans hsub (CReal.le_trans h1 h2)

theorem cExp_int_mul_cLog2 (k : Int) :
    cExp (CReal.ofRat (k : Rat) * cLog2) = CReal.ofRat (dyadicVal 1 k) := by
  rw [dyadicVal_eq_mul_zpow, Rat.intCast_one, Rat.one_mul]
  exact rt_cExp_int_mul_cLog2 realRefSpec_inst k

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
    rw [CReal.mul_sub, CReal.mul_one, ← cExp_add, cr_add_sub_cancel]
  rw [hfac]
  constructor
  · have hxy_neg : x - y ≤ CReal.ofRat r := by
      have h := CReal.neg_le_neg hxy.1
      rwa [CReal.ofRat_neg, CReal.neg_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
        CReal.add_comm, ← CReal.sub_eq_add_neg] at h
    have h1 : cExp (x - y) ≤ cExp (CReal.ofRat r) := cExp_mono hxy_neg
    have h2 : cExp (y - x) * cExp (x - y) = 1 := by
      rw [← cExp_add, show (y - x) + (x - y) = 0 by
        rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
          show y + -x + (x + -y) = (y + -y) + (-x + x) by ac_rfl,
          CReal.add_neg_cancel, CReal.neg_add_cancel, CReal.add_zero], cExp_zero]
    have h3 : 1 - cExp (y - x) ≤ CReal.ofRat e := by
      rcases CReal.le_total 0 (y - x) with hge | hle
      · have hge1 : 1 ≤ cExp (y - x) :=
          CReal.le_trans (by have h := CReal.add_le_add_left 1 hge; rwa [CReal.add_zero] at h)
            (one_add_le_cExp_of_nonneg_staged hge)
        have heNn : (0 : CReal) ≤ CReal.ofRat e := by
          have hr1 := one_add_le_cExp_of_nonneg_staged ((CReal.ofRat_le_iff 0 _).mpr hr)
          have hr2 := CReal.add_le_add_right (-1) hr1
          rw [CReal.add_comm 1, CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
            ← CReal.sub_eq_add_neg] at hr2
          exact CReal.le_trans ((CReal.ofRat_le_iff 0 _).mpr hr) (CReal.le_trans hr2 he)
        have hnp : 1 - cExp (y - x) ≤ 0 := by
          have h := CReal.add_le_add_left 1 (CReal.neg_le_neg hge1)
          rwa [CReal.add_neg_cancel, ← CReal.sub_eq_add_neg] at h
        exact CReal.le_trans hnp heNn
      · have hle1 : cExp (y - x) ≤ 1 := by have := cExp_mono hle; rwa [cExp_zero] at this
        have hstep : 1 - cExp (y - x) = cExp (y - x) * (cExp (x - y) - 1) := by
          rw [CReal.mul_sub, h2, CReal.mul_one]
        rw [hstep]
        have hxy0 : 0 ≤ x - y := by
          have h := CReal.neg_le_neg hle
          rwa [CReal.neg_zero, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm,
            ← CReal.sub_eq_add_neg] at h
        have hnn : 0 ≤ cExp (x - y) - 1 := CReal.sub_nonneg_iff.mpr (CReal.le_trans
          (by have h := CReal.add_le_add_left 1 hxy0; rwa [CReal.add_zero] at h)
          (one_add_le_cExp_of_nonneg_staged hxy0))
        have hmul := CReal.mul_le_mul_of_nonneg_right hle1 hnn; rw [CReal.one_mul] at hmul
        exact CReal.le_trans hmul
          (CReal.le_trans (cr_sub_le_sub h1 (CReal.le_refl 1)) he)
    have h4 : -CReal.ofRat e ≤ cExp (y - x) - 1 := by
      have h := CReal.neg_le_neg h3
      rwa [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm,
        ← CReal.sub_eq_add_neg] at h
    have h5 := CReal.mul_le_mul_of_nonneg_left h4 hxPos
    rwa [CReal.mul_neg] at h5
  · exact CReal.mul_le_mul_of_nonneg_left
      (CReal.le_trans (cr_sub_le_sub (cExp_mono hxy.2) (CReal.le_refl 1)) he) hxPos

theorem cLog_mul {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    cLog (a * b) = cLog a + cLog b := rt_cLog_mul realRefSpec_inst ha hb
theorem cLog_two : cLog (CReal.ofRat 2) = cLog2 := rt_cLog_two realRefSpec_inst
theorem cLog_one : cLog 1 = 0 := rt_cLog_one realRefSpec_inst
theorem cLog_inv {a : CReal} (ha : (0 : CReal) < a) : cLog a⁻¹ = -cLog a :=
  rt_cLog_inv realRefSpec_inst ha
theorem cLog_div {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    cLog (a / b) = cLog a - cLog b := rt_cLog_div realRefSpec_inst ha hb
theorem cLog_mono {a b : CReal} (ha : (0 : CReal) < a) (hab : a ≤ b) : cLog a ≤ cLog b :=
  rt_cLog_mono realRefSpec_inst ha hab

theorem cLog_mul_pow2_eq {x : CReal} (hx : (0 : CReal) < x) (k : Int) :
    let y := x * CReal.ofRat (dyadicVal 1 (-k))
    cLog x = CReal.ofRat 2 * cAtanh ((y - 1) / (y + 1)) + CReal.ofRat (k : Rat) * cLog2 := by
  dsimp only
  let y := x * CReal.ofRat (dyadicVal 1 (-k))
  have h2pos : (0 : CReal) < CReal.ofRat (dyadicVal 1 (-k)) :=
    (CReal.ofRat_lt_iff 0 _).mpr (dyadicVal_pos (by decide) _)
  have hyPos : (0 : CReal) < y := by
    have := CReal.mul_lt_mul_of_pos_left h2pos hx; rwa [CReal.mul_zero] at this
  have hd : (0 : CReal) < y + 1 :=
    cr_lt_of_lt_of_le CReal.zero_lt_one (by
      have h := CReal.add_le_add_right 1 hyPos.1; rwa [CReal.zero_add] at h)
  have hdNe : y + 1 ≠ 0 := hd.2.symm
  have hinv := rt_creal_inv_pos hd
  have hnum : 1 + (y - 1) / (y + 1) = (CReal.ofRat 2 * y) * (y + 1)⁻¹ := by
    rw [CReal.div_eq_mul_inv]
    conv => lhs; arg 1; rw [← CReal.mul_inv_cancel hdNe]
    rw [← CReal.add_mul, cr_two_mul, CReal.sub_eq_add_neg,
      show y + 1 + (y + -1) = (y + y) + (1 + -1) by ac_rfl, CReal.add_neg_cancel, CReal.add_zero]
  have hden : 1 - (y - 1) / (y + 1) = CReal.ofRat 2 * (y + 1)⁻¹ := by
    rw [CReal.div_eq_mul_inv]
    conv => lhs; arg 1; rw [← CReal.mul_inv_cancel hdNe]
    rw [← CReal.sub_mul, cr_two_mul, CReal.sub_eq_add_neg (y + 1), CReal.sub_eq_add_neg y,
      CReal.neg_add, CReal.neg_neg, show y + 1 + (-y + 1) = (1 + 1) + (y + -y) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero, CReal.add_mul, CReal.one_mul]
  have huLo : -(1 : CReal) < (y - 1) / (y + 1) := by
    have hnumPos : (0 : CReal) < CReal.ofRat 2 * y := by
      have h := CReal.mul_lt_mul_of_pos_left hyPos ((CReal.ofRat_lt_iff 0 2).mpr (by decide))
      rwa [CReal.mul_zero] at h
    have h2 : (0 : CReal) < (y - 1) / (y + 1) + 1 := by
      rw [CReal.add_comm, hnum]
      have h := CReal.mul_lt_mul_of_pos_left hinv hnumPos; rwa [CReal.mul_zero] at h
    exact cr_lt_of_sub_pos (by rwa [CReal.sub_eq_add_neg, CReal.neg_neg])
  have huHi : (y - 1) / (y + 1) < 1 := by
    have h2 : (0 : CReal) < 1 - (y - 1) / (y + 1) := by
      rw [hden]
      have h := CReal.mul_lt_mul_of_pos_left hinv ((CReal.ofRat_lt_iff 0 2).mpr (by decide))
      rwa [CReal.mul_zero] at h
    exact cr_lt_of_sub_pos h2
  rw [cAtanh_eq_half_cLog_staged huLo huHi]
  have hquot : (1 + (y - 1) / (y + 1)) / (1 - (y - 1) / (y + 1)) = y := by
    have hdenNe : CReal.ofRat 2 * (y + 1)⁻¹ ≠ 0 := fun h0 => by
      rcases CReal.mul_eq_zero_iff.mp h0 with h20 | hi0
      · exact (by decide : (2 : Rat) ≠ 0) (CReal.ofRat_inj.mp h20)
      · exact hinv.2 hi0.symm
    rw [hnum, hden, CReal.div_eq_mul_inv,
      show CReal.ofRat 2 * y * (y + 1)⁻¹ * (CReal.ofRat 2 * (y + 1)⁻¹)⁻¹ =
        y * (CReal.ofRat 2 * (y + 1)⁻¹ * (CReal.ofRat 2 * (y + 1)⁻¹)⁻¹) by ac_rfl,
      CReal.mul_inv_cancel hdenNe, CReal.mul_one]
  rw [hquot, cr_two_mul_half]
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
        have hlt : CReal.ofRat rho < 0 := (CReal.ofRat_lt_iff rho 0).mpr (Rat.not_le.mp h)
        have := CReal.mul_lt_mul_of_pos_left hlt hm; rwa [CReal.mul_zero] at this
      have h0 : (0 : CReal) ≤ m * CReal.ofRat rho :=
        CReal.le_trans ((CReal.ofRat_le_iff 0 _).mpr hrad) hrho
      exact hneg.2 (CReal.le_antisymm hneg.1 h0)
  have h1mrPos : 0 < 1 - rho := r_sub_pos hrho1
  have hstep1 : 1 - CReal.ofRat rho ≤ x / m ∧ x / m ≤ 1 + CReal.ofRat rho := by
    have hminv := rt_creal_inv_pos hm
    have hlo1 : m * (1 - CReal.ofRat rho) ≤ x := by
      have h1 := CReal.add_le_add_right m hxm.1
      rw [cr_sub_add_cancel, CReal.ofRat_neg] at h1
      have h2 := cr_add_le (CReal.neg_le_neg hrho) (CReal.le_refl m)
      rw [show -(m * CReal.ofRat rho) + m = m * (1 - CReal.ofRat rho) by
        rw [CReal.mul_sub, CReal.mul_one, CReal.sub_eq_add_neg, CReal.add_comm]] at h2
      exact CReal.le_trans h2 h1
    have hhi1 : x ≤ m * (1 + CReal.ofRat rho) := by
      have h1 := CReal.add_le_add_right m hxm.2; rw [cr_sub_add_cancel] at h1
      have h2 := cr_add_le hrho (CReal.le_refl m)
      rw [show m * CReal.ofRat rho + m = m * (1 + CReal.ofRat rho) by
        rw [CReal.mul_add, CReal.mul_one, CReal.add_comm]] at h2
      exact CReal.le_trans h1 h2
    have hL := CReal.mul_le_mul_of_nonneg_right hlo1 hminv.1
    have hR := CReal.mul_le_mul_of_nonneg_right hhi1 hminv.1
    have hmNe : m ≠ 0 := hm.2.symm
    have he : ∀ t : CReal, m * t * m⁻¹ = t := fun t => by
      rw [show m * t * m⁻¹ = t * (m * m⁻¹) by ac_rfl, CReal.mul_inv_cancel hmNe, CReal.mul_one]
    rw [he] at hL hR; rw [CReal.div_eq_mul_inv]; exact ⟨hL, hR⟩
  have h1mrPosR : (0 : CReal) < 1 - CReal.ofRat rho := by
    rw [← CReal.ofRat_one, ← CReal.ofRat_sub]; exact (CReal.ofRat_lt_iff 0 _).mpr h1mrPos
  have h1mrNe : 1 - CReal.ofRat rho ≠ 0 := h1mrPosR.2.symm
  have hxPos : (0 : CReal) < x := by
    have h1 : (0 : CReal) < m * (1 - CReal.ofRat rho) := by
      have h := CReal.mul_lt_mul_of_pos_left h1mrPosR hm; rwa [CReal.mul_zero] at h
    have hle : m * (1 - CReal.ofRat rho) ≤ x := by
      have h := CReal.mul_le_mul_of_nonneg_left hstep1.1 hm.1
      rwa [CReal.div_eq_mul_inv, show m * (x * m⁻¹) = x * (m * m⁻¹) by ac_rfl,
        CReal.mul_inv_cancel hm.2.symm, CReal.mul_one] at h
    exact cr_lt_of_lt_of_le h1 hle
  rw [← cLog_div hxPos hm]
  have hqPos : (0 : CReal) < x / m := cr_lt_of_lt_of_le h1mrPosR hstep1.1
  have hexpGe : 1 / (1 - CReal.ofRat rho) ≤ cExp (CReal.ofRat (rho / (1 - rho))) := by
    have hnn : 0 ≤ CReal.ofRat (rho / (1 - rho)) :=
      (CReal.ofRat_le_iff 0 _).mpr (by
        rw [Rat.div_def]; exact Rat.mul_nonneg hrhoNn (Rat.le_of_lt (Rat.inv_pos.mpr h1mrPos)))
    have h1 := one_add_le_cExp_of_nonneg_staged hnn
    have heq : 1 + CReal.ofRat (rho / (1 - rho)) = 1 / (1 - CReal.ofRat rho) := by
      rw [CReal.ofRat_div, CReal.ofRat_sub, CReal.ofRat_one, CReal.div_eq_mul_inv,
        CReal.div_eq_mul_inv, CReal.one_mul]
      conv => lhs; arg 1; rw [← CReal.mul_inv_cancel h1mrNe]
      rw [← CReal.add_mul, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel,
        CReal.add_zero, CReal.one_mul]
    rwa [heq] at h1
  constructor
  · have hlo : cExp (CReal.ofRat (-(rho / (1 - rho)))) ≤ 1 - CReal.ofRat rho := by
      rw [CReal.ofRat_neg, cExp_neg]
      have hpos2 : (0 : CReal) < cExp (CReal.ofRat (rho / (1 - rho))) := cExp_pos _
      have hinv := CReal.mul_le_mul_of_nonneg_left hexpGe h1mrPosR.1
      rw [CReal.div_eq_mul_inv, CReal.one_mul, CReal.mul_inv_cancel h1mrNe] at hinv
      have h2 := CReal.mul_le_mul_of_nonneg_right hinv (rt_creal_inv_pos hpos2).1
      rwa [CReal.one_mul, CReal.mul_assoc, CReal.mul_inv_cancel hpos2.2.symm, CReal.mul_one] at h2
    have hlog := cLog_mono (cExp_pos _) (CReal.le_trans hlo hstep1.1)
    rwa [rt_cLog_cExp realRefSpec_inst] at hlog
  · have hhi : 1 + CReal.ofRat rho ≤ 1 / (1 - CReal.ofRat rho) := by
      have hprod : (1 + CReal.ofRat rho) * (1 - CReal.ofRat rho) ≤ 1 := by
        have hsq : (1 + CReal.ofRat rho) * (1 - CReal.ofRat rho) =
            1 - CReal.ofRat rho * CReal.ofRat rho := by
          rw [CReal.add_mul, CReal.mul_sub, CReal.mul_sub, CReal.one_mul, CReal.one_mul,
            CReal.mul_one, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
            show 1 + -CReal.ofRat rho + (CReal.ofRat rho + -(CReal.ofRat rho * CReal.ofRat rho)) =
              1 + -(CReal.ofRat rho * CReal.ofRat rho) + (-CReal.ofRat rho + CReal.ofRat rho)
              by ac_rfl, CReal.neg_add_cancel, CReal.add_zero]
        rw [hsq]
        have h := cr_sub_le_sub (CReal.le_refl (1 : CReal)) (CReal.sq_nonneg (CReal.ofRat rho))
        rwa [CReal.sub_zero] at h
      have h2 := CReal.mul_le_mul_of_nonneg_right hprod (rt_creal_inv_pos h1mrPosR).1
      rw [CReal.one_mul, CReal.mul_assoc, CReal.mul_inv_cancel h1mrNe, CReal.mul_one] at h2
      rwa [CReal.div_eq_mul_inv, CReal.one_mul]
    have hlog := cLog_mono hqPos (CReal.le_trans hstep1.2 (CReal.le_trans hhi hexpGe))
    rwa [rt_cLog_cExp realRefSpec_inst] at hlog

theorem cAtanh_zero : cAtanh 0 = 0 := by
  have h1 : -(1 : CReal) < 0 := by
    rw [← CReal.ofRat_one, ← CReal.ofRat_neg, ← CReal.ofRat_zero]
    exact (CReal.ofRat_lt_iff _ _).mpr (by decide)
  rw [cAtanh_eq_half_cLog_staged h1 CReal.zero_lt_one, CReal.add_zero, CReal.sub_zero,
    CReal.div_eq_mul_inv, CReal.mul_inv_cancel CReal.one_ne_zero, cLog_one, CReal.mul_zero]

theorem cLog2_atanh_machin :
    cLog2 = CReal.ofRat 18 * cAtanh (CReal.ofRat (1 / 26)) -
      CReal.ofRat 2 * cAtanh (CReal.ofRat (1 / 4801)) +
      CReal.ofRat 8 * cAtanh (CReal.ofRat (1 / 8749)) := by
  have hb : ∀ n : Nat, Nat.ble 2 n = true →
      -(1 : CReal) < CReal.ofRat (1 / OfNat.ofNat n) ∧
      CReal.ofRat (1 / OfNat.ofNat n) < 1 := fun n hn => by
    have hpos : (0 : Rat) < 1 / OfNat.ofNat n :=
      r_qpos 1 n rfl (Nat.ble_eq.mpr (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_of_ble_eq_true hn)))
    have hlt1 : (1 : Rat) / OfNat.ofNat n < 1 := by
      have h := r_qlt 1 n 1 1
        (Nat.ble_eq.mpr (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_of_ble_eq_true hn))) rfl
        (by simpa [Nat.mul_one, Nat.one_mul] using hn)
      rwa [r_div_one] at h
    refine ⟨?_, ?_⟩
    · rw [← CReal.ofRat_one, ← CReal.ofRat_neg]
      exact (CReal.ofRat_lt_iff _ _).mpr
        (Rat.lt_of_le_of_ne (Rat.le_trans (by decide : (-1 : Rat) ≤ 0) (Rat.le_of_lt hpos))
          fun heq => Rat.not_le.mpr hpos (heq ▸ (by decide : (-1 : Rat) ≤ 0)))
    · rw [← CReal.ofRat_one]; exact (CReal.ofRat_lt_iff _ _).mpr hlt1
  rw [cAtanh_eq_half_cLog_staged (hb 26 rfl).1 (hb 26 rfl).2,
    cAtanh_eq_half_cLog_staged (hb 4801 rfl).1 (hb 4801 rfl).2,
    cAtanh_eq_half_cLog_staged (hb 8749 rfl).1 (hb 8749 rfl).2,
    r_machin_frac 26 27 25 rfl rfl rfl rfl,
    r_machin_frac 4801 2401 2400 rfl rfl rfl rfl,
    r_machin_frac 8749 4375 4374 rfl rfl rfl rfl]
  apply cExp_inj
  rw [cExp_cLog2_staged]
  have hrew :
      CReal.ofRat 18 * (CReal.ofRat (1 / 2) * cLog (CReal.ofRat (27 / 25))) -
        CReal.ofRat 2 * (CReal.ofRat (1 / 2) * cLog (CReal.ofRat (2401 / 2400))) +
        CReal.ofRat 8 * (CReal.ofRat (1 / 2) * cLog (CReal.ofRat (4375 / 4374))) =
      CReal.ofRat ((9 : Nat) : Rat) * cLog (CReal.ofRat (27 / 25)) +
        (-cLog (CReal.ofRat (2401 / 2400)) +
          CReal.ofRat ((4 : Nat) : Rat) * cLog (CReal.ofRat (4375 / 4374))) := by
    rw [← CReal.mul_assoc, ← CReal.mul_assoc, ← CReal.mul_assoc,
      ← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_mul,
      Rat.mul_comm 18, r_qmul_n 1 2 18 9 rfl rfl,
      Rat.mul_comm 2, r_qmul_n 1 2 2 1 rfl rfl,
      Rat.mul_comm 8, r_qmul_n 1 2 8 4 rfl rfl,
      CReal.ofRat_one, CReal.one_mul, CReal.sub_eq_add_neg, CReal.add_assoc]; rfl
  rw [hrew, cExp_add, cExp_add, cExp_neg, cExp_nat_mul 9, cExp_nat_mul 4,
    cExp_cLog_staged ((CReal.ofRat_lt_iff 0 _).mpr (r_qpos 27 25 rfl rfl)),
    cExp_cLog_staged ((CReal.ofRat_lt_iff 0 _).mpr (r_qpos 2401 2400 rfl rfl)),
    cExp_cLog_staged ((CReal.ofRat_lt_iff 0 _).mpr (r_qpos 4375 4374 rfl rfl))]
  rw [creal_ofRat_pow, creal_ofRat_pow, ← CReal.ofRat_inv, ← CReal.ofRat_mul, ← CReal.ofRat_mul]
  congr 1
  have hpow : ∀ a b n : Nat, (OfNat.ofNat (α := Rat) a / OfNat.ofNat b) ^ n =
      ((a ^ n : Nat) : Rat) / ((b ^ n : Nat) : Rat) := fun a b n => by
    change ((a : Rat) / (b : Rat)) ^ n = _
    induction n with
    | zero => rw [Rat.pow_zero, Nat.pow_zero, Nat.pow_zero]; exact (r_div_one 1).symm
    | succ k ih =>
      rw [Rat.pow_succ, ih, Nat.pow_succ, Nat.pow_succ, Rat.natCast_mul, Rat.natCast_mul,
        Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; ac_rfl
  rw [hpow 27 25 9, hpow 4375 4374 4]
  have hinv : (2401 / 2400 : Rat)⁻¹ = 2400 / 2401 := by
    apply Rat.inv_eq_of_mul_eq_one
    rw [Rat.div_def, Rat.div_def, show (2401 : Rat) * 2400⁻¹ * (2400 * 2401⁻¹) =
      ((2401 : Rat) * 2401⁻¹) * (2400⁻¹ * 2400) by ac_rfl,
      Rat.mul_inv_cancel 2401 (by decide), Rat.inv_mul_cancel 2400 (by decide), Rat.mul_one]
  rw [hinv, Rat.div_def, Rat.div_def, Rat.div_def,
    show ((27 ^ 9 : Nat) : Rat) * ((25 ^ 9 : Nat) : Rat)⁻¹ *
      ((2400 : Rat) * 2401⁻¹ * (((4375 ^ 4 : Nat) : Rat) * ((4374 ^ 4 : Nat) : Rat)⁻¹)) =
      (((27 ^ 9 * 2400 * 4375 ^ 4 : Nat) : Rat) / ((25 ^ 9 * 2401 * 4374 ^ 4 : Nat) : Rat)) by
      simp only [Rat.natCast_mul, Rat.natCast_ofNat, Rat.div_def, Rat.inv_mul_rev]; ac_rfl]
  have heq := r_qeq (27 ^ 9 * 2400 * 4375 ^ 4) (25 ^ 9 * 2401 * 4374 ^ 4) 2 1 rfl rfl rfl
  rw [r_div_one] at heq; exact heq.symm

theorem atanh_dom_of_quot_pos {x : CReal} (hne : 1 - x ≠ 0)
    (hpos : (0 : CReal) < (1 + x) / (1 - x)) : -(1 : CReal) < x ∧ x < 1 := by
  rcases CReal.le_total 0 (1 - x) with hge | hle
  · have hd : (0 : CReal) < 1 - x := ⟨hge, hne.symm⟩
    have hmul := CReal.mul_lt_mul_of_pos_right hpos hd
    rw [CReal.zero_mul, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hne,
      CReal.mul_one] at hmul
    exact ⟨cr_lt_of_sub_pos (by rwa [CReal.sub_eq_add_neg, CReal.neg_neg, CReal.add_comm]),
           cr_lt_of_sub_pos hd⟩
  · have hd : (0 : CReal) < -(1 - x) := cr_neg_pos ⟨hle, hne⟩
    have hmul := CReal.mul_lt_mul_of_pos_right hpos hd
    rw [CReal.zero_mul, CReal.mul_neg, CReal.div_eq_mul_inv, CReal.mul_assoc,
      CReal.inv_mul_cancel hne, CReal.mul_one] at hmul
    have hlt1 : (1 : CReal) < x := cr_lt_of_sub_pos (by
      rwa [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm,
        ← CReal.sub_eq_add_neg] at hd)
    have hlt2 : x < -1 := cr_lt_of_sub_pos (by
      rwa [CReal.neg_add, ← CReal.sub_eq_add_neg] at hmul)
    have hlt := cr_lt_of_lt_of_le hlt1 hlt2.1
    have hbad : (1 : CReal) < -1 := hlt
    have hge0 := CReal.le_trans (CReal.neg_le_neg CReal.zero_lt_one.1 |>
      fun h => CReal.neg_zero ▸ h) CReal.zero_lt_one.1
    exact absurd (CReal.le_antisymm hbad.1 hge0) hbad.2

/-! ## 4. Derived `cAtan`, `cPi`, `cSin`, & `cCos` Soundness Lemmas (0 `sorry`) -/

private theorem cr_four_eq_two_mul_two (t : CReal) :
    CReal.ofRat 4 * t = CReal.ofRat 2 * (CReal.ofRat 2 * t) := by
  have h4 : (4 : Rat) = 2 * 2 := by
    change ((4 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat); rw [← Rat.natCast_mul]
  rw [h4, CReal.ofRat_mul, CReal.mul_assoc]

theorem cAtan_ofRat_half_eq {m : Rat} (hm : m.abs ≤ 1 / 2) :
    cAtan (CReal.ofRat m) = cAtanHalf (CReal.ofRat m) := by
  have hmb := rt_rat_abs_le_iff.mp hm
  have hmBnd : CReal.ofRat (-(1 / 2)) ≤ CReal.ofRat m ∧ CReal.ofRat m ≤ CReal.ofRat (1 / 2) :=
    ⟨(CReal.ofRat_le_iff _ _).mpr hmb.1, (CReal.ofRat_le_iff _ _).mpr hmb.2⟩
  have h12 : (1 / 2 : Rat) ≤ 1 := by
    have h := r_qle 1 2 1 1 rfl rfl rfl; rwa [r_div_one] at h
  have hunit : CReal.ofRat (-1) ≤ CReal.ofRat m ∧ CReal.ofRat m ≤ CReal.ofRat 1 :=
    ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (Rat.neg_le_neg h12)) hmBnd.1,
     CReal.le_trans hmBnd.2 ((CReal.ofRat_le_iff _ _).mpr h12)⟩
  obtain ⟨h1, h2⟩ := rt_atanHalve_unit_le_half hunit.1 hunit.2
  have h1' : CReal.ofRat (-(1 / 2)) ≤ atanHalveRef (CReal.ofRat m) := h1
  have h2' : atanHalveRef (CReal.ofRat m) ≤ CReal.ofRat (1 / 2) := h2
  rw [cAtan_def_staged, cr_four_eq_two_mul_two,
    cAtanHalf_halve_staged h1' h2', cAtanHalf_halve_staged hmBnd.1 hmBnd.2]

theorem cAtan_zero : cAtan 0 = 0 := rt_cAtan_zero realRefSpec_inst

theorem cAtan_halve (x : CReal) : cAtan x = CReal.ofRat 2 * cAtan (atanHalveRef x) := by
  rw [cAtan_def_staged x, cAtan_def_staged (atanHalveRef x)]
  obtain ⟨h1l, h1u⟩ := rt_atanHalve_abs_le_one x
  obtain ⟨h2l, h2u⟩ := rt_atanHalve_unit_le_half h1l h1u
  have h2l' : CReal.ofRat (-(1 / 2)) ≤ atanHalveRef (atanHalveRef x) := h2l
  have h2u' : atanHalveRef (atanHalveRef x) ≤ CReal.ofRat (1 / 2) := h2u
  have hh := cAtanHalf_halve_staged h2l' h2u'
  have hmul :
    CReal.ofRat 2 * (CReal.ofRat 4 * cAtanHalf (atanHalveRef (atanHalveRef (atanHalveRef x)))) =
      CReal.ofRat 4 * (CReal.ofRat 2 * cAtanHalf (atanHalveRef (atanHalveRef (atanHalveRef x)))) :=
    by ac_rfl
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
    rw [h2, CReal.ofRat_mul]; ac_rfl

theorem cPi_machin :
    cPi = CReal.ofRat 16 * cAtan (CReal.ofRat (1 / 5)) -
      CReal.ofRat 4 * cAtan (CReal.ofRat (1 / 239)) := by
  have h15 : (1 / 5 : Rat).abs ≤ 1 / 2 := by
    rw [Rat.abs_of_nonneg (Rat.le_of_lt (r_qpos 1 5 rfl rfl))]; exact r_qle 1 5 1 2 rfl rfl rfl
  have h239 : (1 / 239 : Rat).abs ≤ 1 / 2 := by
    rw [Rat.abs_of_nonneg (Rat.le_of_lt (r_qpos 1 239 rfl rfl))]
    exact r_qle 1 239 1 2 rfl rfl rfl
  rw [cPi_def_staged, cAtan_ofRat_half_eq h15, cAtan_ofRat_half_eq h239]

theorem cSin_sq_add_cCos_sq (x : CReal) : cSin x * cSin x + cCos x * cCos x = 1 :=
  rt_cSin_sq_add_cCos_sq realRefSpec_inst x
theorem cSin_bounds (x : CReal) : CReal.ofRat (-1) ≤ cSin x ∧ cSin x ≤ CReal.ofRat 1 :=
  rt_cSin_bounds realRefSpec_inst x
theorem cCos_bounds (x : CReal) : CReal.ofRat (-1) ≤ cCos x ∧ cCos x ≤ CReal.ofRat 1 :=
  rt_cCos_bounds realRefSpec_inst x

private theorem creal_abs_mul_le_of_le_one {u v B : CReal} (_hB : 0 ≤ B)
    (hu : CReal.ofRat (-1) ≤ u ∧ u ≤ CReal.ofRat 1) (hv : -B ≤ v ∧ v ≤ B) :
    -B ≤ u * v ∧ u * v ≤ B := by
  have h1 : -1 ≤ u ∧ u ≤ 1 := by
    rw [CReal.ofRat_neg, CReal.ofRat_one] at hu; exact hu
  have hm := rt_creal_mul_abs_bound h1 hv
  rwa [CReal.one_mul] at hm

private theorem cSin_half_diff_bound {x y : CReal} {r : Rat} (_hr : 0 ≤ r)
    (hxy : CReal.ofRat (-r) ≤ x - y ∧ x - y ≤ CReal.ofRat r) :
    -(CReal.ofRat (1 / 2) * CReal.ofRat r) ≤ cSin (CReal.ofRat (1 / 2) * (x - y)) ∧
    cSin (CReal.ofRat (1 / 2) * (x - y)) ≤ CReal.ofRat (1 / 2) * CReal.ofRat r := by
  let b := CReal.ofRat (1 / 2) * (x - y)
  have hbn := cSin_cCos_basic_staged b
  have hhalfNn : (0 : CReal) ≤ CReal.ofRat (1 / 2) := (CReal.ofRat_le_iff 0 _).mpr r_half_nn
  have hbBnd : -(CReal.ofRat (1 / 2) * CReal.ofRat r) ≤ b ∧
    b ≤ CReal.ofRat (1 / 2) * CReal.ofRat r := by
    have hL := CReal.mul_le_mul_of_nonneg_left hxy.1 hhalfNn
    have hR := CReal.mul_le_mul_of_nonneg_left hxy.2 hhalfNn
    rw [CReal.ofRat_neg, CReal.mul_neg] at hL; exact ⟨hL, hR⟩
  rcases CReal.le_total 0 b with hb0 | hb0
  · have h := (cSin_cCos_basic_staged b).2.2.2.2 hb0
    exact ⟨CReal.le_trans (CReal.neg_le_neg hbBnd.2) h.1, CReal.le_trans h.2 hbBnd.2⟩
  · have h := (cSin_cCos_basic_staged (-b)).2.2.2.2 (cr_neg_nonneg hb0)
    rw [hbn.2.2.1] at h
    have hnb : -b ≤ CReal.ofRat (1 / 2) * CReal.ofRat r := by
      have := CReal.neg_le_neg hbBnd.1; rwa [CReal.neg_neg] at this
    exact ⟨by have := CReal.neg_le_neg (CReal.le_trans h.2 hnb); rwa [CReal.neg_neg] at this,
      by have h1 := CReal.neg_le_neg (CReal.le_trans (CReal.neg_le_neg hnb) h.1)
         rwa [CReal.neg_neg, CReal.neg_neg] at h1⟩

private theorem cr_half_sum_diff (x y : CReal) :
    CReal.ofRat (1 / 2) * (x + y) + CReal.ofRat (1 / 2) * (x - y) = x ∧
    CReal.ofRat (1 / 2) * (x + y) + -(CReal.ofRat (1 / 2) * (x - y)) = y := by
  constructor
  · rw [← CReal.mul_add, CReal.sub_eq_add_neg,
      show x + y + (x + -y) = (x + x) + (y + -y) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero, ← cr_two_mul, ← CReal.mul_assoc,
      ← CReal.ofRat_mul, r_qmul_n 1 2 2 1 rfl rfl, CReal.ofRat_one, CReal.one_mul]
  · rw [← CReal.mul_neg, ← CReal.mul_add, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
      show x + y + (-x + y) = (y + y) + (x + -x) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero, ← cr_two_mul, ← CReal.mul_assoc,
      ← CReal.ofRat_mul, r_qmul_n 1 2 2 1 rfl rfl, CReal.ofRat_one, CReal.one_mul]

theorem cSin_lipschitz {x y : CReal} {r : Rat} (hr : 0 ≤ r)
    (hxy : CReal.ofRat (-r) ≤ x - y ∧ x - y ≤ CReal.ofRat r) :
    CReal.ofRat (-r) ≤ cSin x - cSin y ∧ cSin x - cSin y ≤ CReal.ofRat r := by
  let a := CReal.ofRat (1 / 2) * (x + y)
  let b := CReal.ofRat (1 / 2) * (x - y)
  have h1 := (cSin_cCos_add_staged a b).1
  have h2 := (cSin_cCos_add_staged a (-b)).1
  have hbn := cSin_cCos_basic_staged b
  rw [(cr_half_sum_diff x y).1] at h1
  rw [(cr_half_sum_diff x y).2, hbn.2.2.1, hbn.2.2.2.1] at h2
  have hprod : cSin x - cSin y = CReal.ofRat 2 * (cCos a * cSin b) := by
    rw [h1, h2, CReal.mul_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, cr_two_mul,
      show cSin a * cCos b + cCos a * cSin b + (-(cSin a * cCos b) + cCos a * cSin b) =
        cCos a * cSin b + cCos a * cSin b + (cSin a * cCos b + -(cSin a * cCos b)) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero]
  have hBnn : (0 : CReal) ≤ CReal.ofRat (1 / 2) * CReal.ofRat r :=
    CReal.mul_nonneg ((CReal.ofRat_le_iff 0 _).mpr r_half_nn) ((CReal.ofRat_le_iff 0 _).mpr hr)
  have hmul := creal_abs_mul_le_of_le_one hBnn (cCos_bounds a) (cSin_half_diff_bound hr hxy)
  have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
  have hL := CReal.mul_le_mul_of_nonneg_left hmul.1 h2nn
  have hR := CReal.mul_le_mul_of_nonneg_left hmul.2 h2nn
  rw [CReal.mul_neg, cr_two_mul_half, ← CReal.ofRat_neg] at hL; rw [cr_two_mul_half] at hR
  rw [hprod]; exact ⟨hL, hR⟩

theorem cCos_lipschitz {x y : CReal} {r : Rat} (hr : 0 ≤ r)
    (hxy : CReal.ofRat (-r) ≤ x - y ∧ x - y ≤ CReal.ofRat r) :
    CReal.ofRat (-r) ≤ cCos x - cCos y ∧ cCos x - cCos y ≤ CReal.ofRat r := by
  let a := CReal.ofRat (1 / 2) * (x + y)
  let b := CReal.ofRat (1 / 2) * (x - y)
  have h1 := (cSin_cCos_add_staged a b).2
  have h2 := (cSin_cCos_add_staged a (-b)).2
  have hbn := cSin_cCos_basic_staged b
  rw [(cr_half_sum_diff x y).1] at h1
  rw [(cr_half_sum_diff x y).2, hbn.2.2.1, hbn.2.2.2.1] at h2
  have hprod : cCos x - cCos y = -(CReal.ofRat 2 * (cSin a * cSin b)) := by
    rw [h1, h2, CReal.mul_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
      CReal.neg_neg, CReal.neg_add, cr_two_mul, CReal.neg_add,
      show cCos a * cCos b + -(cSin a * cSin b) + (-(cCos a * cCos b) + -(cSin a * cSin b)) =
        -(cSin a * cSin b) + -(cSin a * cSin b) + (cCos a * cCos b + -(cCos a * cCos b))
        by ac_rfl, CReal.add_neg_cancel, CReal.add_zero]
  have hBnn : (0 : CReal) ≤ CReal.ofRat (1 / 2) * CReal.ofRat r :=
    CReal.mul_nonneg ((CReal.ofRat_le_iff 0 _).mpr r_half_nn) ((CReal.ofRat_le_iff 0 _).mpr hr)
  have hmul := creal_abs_mul_le_of_le_one hBnn (cSin_bounds a) (cSin_half_diff_bound hr hxy)
  have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
  have hL := CReal.mul_le_mul_of_nonneg_left hmul.1 h2nn
  have hR := CReal.mul_le_mul_of_nonneg_left hmul.2 h2nn
  rw [CReal.mul_neg, cr_two_mul_half] at hL; rw [cr_two_mul_half] at hR
  rw [hprod]
  exact ⟨by have := CReal.neg_le_neg hR; rwa [← CReal.ofRat_neg] at this,
    by have := CReal.neg_le_neg hL; rwa [CReal.neg_neg] at this⟩

theorem cSin_cCos_add_half_pi (r : CReal) :
    cSin (r + CReal.ofRat (1 / 2) * cPi) = cCos r ∧
    cCos (r + CReal.ofRat (1 / 2) * cPi) = -cSin r := by
  obtain ⟨hs, hc⟩ := cSin_cCos_add_staged r (CReal.ofRat (1 / 2) * cPi)
  obtain ⟨h1, h0⟩ := cSin_cCos_half_pi_staged
  rw [h1, h0, CReal.mul_zero, CReal.mul_one, CReal.zero_add] at hs
  rw [h1, h0, CReal.mul_zero, CReal.mul_one, CReal.zero_sub] at hc
  exact ⟨hs, hc⟩

theorem cSin_cCos_sub_half_pi (r : CReal) :
    cSin (r - CReal.ofRat (1 / 2) * cPi) = -cCos r ∧
    cCos (r - CReal.ofRat (1 / 2) * cPi) = cSin r := by
  have h := cSin_cCos_add_half_pi (r - CReal.ofRat (1 / 2) * cPi)
  rw [cr_sub_add_cancel] at h
  exact ⟨Eq.symm (by have h2 := congrArg Neg.neg h.2; rwa [CReal.neg_neg] at h2), h.1.symm⟩

private theorem nat_mod4_step {m r : Nat} (h : (m + 1) % 4 = r) :
    m % 4 = (r + 3) % 4 := by
  have hlt := Nat.mod_lt m (by decide : 0 < 4)
  rw [Nat.add_mod] at h
  cases hm : m % 4 with
  | zero => rw [hm] at h; subst h; decide
  | succ a =>
    cases a with
    | zero => rw [hm] at h; subst h; decide
    | succ b =>
      cases b with
      | zero => rw [hm] at h; subst h; decide
      | succ c =>
        cases c with
        | zero => rw [hm] at h; subst h; decide
        | succ d => exact absurd (hm ▸ hlt) (Nat.not_lt_of_ge (Nat.le_add_left 4 d))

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
        rw [Rat.natCast_add, h1r, CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul,
          CReal.one_mul, CReal.add_assoc]
      rw [heq]
      obtain ⟨hs, hc⟩ := cSin_cCos_add_half_pi (r + CReal.ofRat (m : Rat) * pih)
      rw [hs, hc]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b⟩ := ih.2.2.2 (nat_mod4_step h); exact ⟨b, by rw [a, CReal.neg_neg]⟩
      · obtain ⟨a, b⟩ := ih.1 (nat_mod4_step h); exact ⟨b, by rw [a]⟩
      · obtain ⟨a, b⟩ := ih.2.1 (nat_mod4_step h); exact ⟨b, by rw [a]⟩
      · obtain ⟨a, b⟩ := ih.2.2.1 (nat_mod4_step h); exact ⟨b, by rw [a, CReal.neg_neg]⟩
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
        rw [Rat.natCast_add, h1r, CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul,
          CReal.one_mul, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
          CReal.neg_add, CReal.add_assoc]
      rw [heq]
      obtain ⟨hs, hc⟩ := cSin_cCos_sub_half_pi (r - CReal.ofRat (m : Rat) * pih)
      rw [hs, hc]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b⟩ := ih.2.2.2 (nat_mod4_step h); exact ⟨by rw [b, CReal.neg_neg], a⟩
      · obtain ⟨a, b⟩ := ih.1 (nat_mod4_step h); exact ⟨by rw [b], a⟩
      · obtain ⟨a, b⟩ := ih.2.1 (nat_mod4_step h); exact ⟨by rw [b], a⟩
      · obtain ⟨a, b⟩ := ih.2.2.1 (nat_mod4_step h); exact ⟨by rw [b, CReal.neg_neg], a⟩
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Rat.intCast_natCast]
    have h0 := hstep n
    have hm : Int.emod (n : Int) 4 = ((n % 4 : Nat) : Int) := (Int.natCast_emod n 4).symm
    rw [hm]
    refine ⟨fun h => h0.1 (Int.ofNat.inj h), fun h => h0.2.1 (Int.ofNat.inj h),
      fun h => h0.2.2.1 (Int.ofNat.inj h), fun h => h0.2.2.2 (Int.ofNat.inj h)⟩
  | negSucc n =>
    have hns : Int.negSucc n = -((n + 1 : Nat) : Int) := (Int.neg_ofNat_succ n).symm
    have heq : r + CReal.ofRat (Int.negSucc n : Rat) * pih =
        r - CReal.ofRat ((n + 1 : Nat) : Rat) * pih := by
      have h1 : (Int.negSucc n : Rat) = -((n + 1 : Nat) : Rat) := by
        rw [hns, Rat.intCast_neg, Rat.intCast_natCast]
      rw [h1, CReal.ofRat_neg, CReal.neg_mul, ← CReal.sub_eq_add_neg]
    have h0 := hnegStep (n + 1)
    have hmod : Int.emod (Int.negSucc n) 4 = (4 - (((n + 1) % 4 : Nat) : Int)) % 4 := by
      change (Int.negSucc n) % 4 = _
      have hdiv : (n + 1 : Nat) = 4 * ((n + 1) / 4) + (n + 1) % 4 :=
        (Nat.div_add_mod (n + 1) 4).symm
      rw [hns]; conv => lhs; arg 1; rw [hdiv]
      rw [Int.natCast_add, Int.natCast_mul, Int.neg_add, Int.neg_mul_eq_mul_neg,
        show ((4 : Nat) : Int) = 4 from rfl, Int.mul_add_emod_self_left]
      have hlt := Nat.mod_lt (n + 1) (by decide : 0 < 4)
      cases hm : (n + 1) % 4 with
      | zero => decide
      | succ a =>
        cases a with
        | zero => decide
        | succ b =>
          cases b with
          | zero => decide
          | succ c =>
            cases c with
            | zero => decide
            | succ d => exact absurd (hm ▸ hlt) (Nat.not_lt_of_ge (Nat.le_add_left 4 d))
    dsimp only; rw [heq, hmod]
    have hlt := Nat.mod_lt (n + 1) (by decide : 0 < 4)
    cases hm : (n + 1) % 4 with
    | zero =>
      refine ⟨fun _ => h0.1 hm, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    | succ a =>
      cases a with
      | zero =>
        refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun _ => h0.2.1 hm⟩
      | succ b =>
        cases b with
        | zero =>
          refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
            fun _ => h0.2.2.1 hm, fun h => absurd h (by decide)⟩
        | succ c =>
          cases c with
          | zero =>
            refine ⟨fun h => absurd h (by decide), fun _ => h0.2.2.2 hm,
              fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
          | succ d => exact absurd (hm ▸ hlt) (Nat.not_lt_of_ge (Nat.le_add_left 4 d))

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
      (Nat.le_trans ihr (Nat.pow_le_pow_left (Nat.le_succ (r + 1)) r))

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
      exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hmHi) (by decide)
    have h2 : dyadicVal 1 31 ≤ dyadicVal 1 (magExpBound - 1) :=
      dyadicVal_mono_exp (by decide) (by unfold magExpBound; decide)
    exact Rat.le_trans (Rat.le_trans h1 h2) hu
  have hmLeU : (m : Rat) ≤ u.abs := by
    have h := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 2)
      (Rat.natCast_nonneg (a := m))
    rw [Rat.one_mul] at h; exact Rat.le_trans h h2mLeU
  have hfactLe : (2 : Rat) * (natFact m : Rat) ≤ u.abs ^ (m - 1) := by
    have h1 : natFact m ≤ m ^ (m - 1) := by
      cases m with
      | zero => exact absurd hm2 (by decide)
      | succ k => simp only [Nat.add_sub_cancel]; exact natFact_succ_le_pow k
    have h2 : (natFact m : Rat) ≤ (m : Rat) ^ (m - 1) := by
      simpa [Rat.natCast_pow] using Rat.natCast_le_natCast.mpr h1
    have hmeq : m - 1 = (m - 2) + 1 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm2
      rw [Nat.add_sub_cancel_left, show 2 + d - 1 = d + 1 from
        Nat.add_comm 2 d ▸ Nat.add_sub_assoc (by decide : 1 ≤ 2) d]
    have hpowSplit : (m : Rat) ^ (m - 1) = (m : Rat) * (m : Rat) ^ (m - 2) := by
      conv => lhs; rw [hmeq, Rat.pow_succ, Rat.mul_comm]
    have hpowU : u.abs ^ (m - 1) = u.abs * u.abs ^ (m - 2) := by
      conv => lhs; rw [hmeq, Rat.pow_succ, Rat.mul_comm]
    have h3 : (m : Rat) ^ (m - 2) ≤ u.abs ^ (m - 2) := by
      clear h1 h2 hmeq hpowSplit hpowU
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
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2 (by decide)) h4
  have hfactPos : (0 : Rat) < (natFact m : Rat) := rt_natFact_rat_pos m
  have hpowEq : u.abs ^ m = u.abs * u.abs ^ (m - 1) := by
    have hmEq : m = (m - 1) + 1 :=
      (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hm2)).symm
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
      rw [Int.sub_add_cancel] at hadd; rw [hadd]; rfl
    rw [h1]; exact Rat.mul_le_mul_of_nonneg_right hu (by decide)
  exact Rat.le_trans h2u (by simpa [Rat.mul_comm] using hdiv)

end

end LeanQbe.T.Examples.Flint.Proofs
