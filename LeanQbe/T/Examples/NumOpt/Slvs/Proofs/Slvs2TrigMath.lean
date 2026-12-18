/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.NumOpt.Slvs.Ref.Slvs2
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.CRealMat
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.KrawczykMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealTrans
import LeanQbe.T.Examples.Flint.Proofs.RealTransTrig
import LeanQbe.T.Examples.Flint.Proofs.RealTransAtan
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2TrigMath`: Constructive `CReal` Trig Analysis, MVT, & 2-Point Slopes

Zero-Mathlib (`<= std3`, `0` `sorry`, zero Brouwer topology) formal analysis over `Flint.Ref.CReal`
covering all 4 `SLVS2` transcendental opcodes (`SIN=9`, `COS=10`, `ASIN=11`, `ACOS=12`):

1. **Global 1-Lipschitz & Quadratic Derivative Bounds (`cSin`, `cCos`)**:
   - `cSin_lip_one`, `cCos_lip_one`, `cSin_quad_deriv`, `cCos_quad_deriv`.
2. **1D Bisection IVT & Mean Value Theorem on `CReal`**:
   - `cReal_ivt_lip`, `cReal_mvt_of_quad_deriv`, `cSin_mvt`, `cCos_mvt`.
3. **Principal Inverse Trig (`cAsin`, `cAcos`) Identities, Monotonicity, & MVT on `(-1, 1)`**:
   - `cSin_cAsin`, `cCos_cAsin`, `cAsin_bounds`, `cAsin_strictMono`, `cAsin_mono`,
   - `cCos_cAcos`, `cSin_cAcos`, `cAcos_bounds`, `cAcos_strictAnti`, `cAcos_anti`,
   - `cAsin_mvt`, `cAcos_mvt` (direct inversion of `cSin_mvt` via `rt_cSin_strictMono_half_pi`).
4. **Exact 2-Point Trig Slopes & `KrawIv` Chain-Rule Interval-Slope Enclosures**:
   - `slopeSin_*`, `slopeCos_*`, `slopeAsin_*`, `slopeAcos_*`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec

/-! ## 0. Pure-Kernel `Rat` / `CReal` Micro-Kit -/

private local instance : Std.Associative (α := CReal) (· + ·) := ⟨CReal.add_assoc⟩
private local instance : Std.Commutative (α := CReal) (· + ·) := ⟨CReal.add_comm⟩
private local instance : Std.Associative (α := CReal) (· * ·) := ⟨CReal.mul_assoc⟩
private local instance : Std.Commutative (α := CReal) (· * ·) := ⟨CReal.mul_comm⟩

private theorem r_half_pos : (0 : Rat) < 1 / 2 := by
  rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (by decide)
private theorem r_two_mul_half : (2 : Rat) * (1 / 2) = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel 2 (by decide)]
private theorem r_half_add_half : (1 / 2 : Rat) + 1 / 2 = 1 := by
  have h2 : (1 : Rat) + 1 = 2 := by
    change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat); rw [← Rat.natCast_add]
  rw [Rat.div_def, ← Rat.add_mul, h2, Rat.mul_inv_cancel 2 (by decide)]
private theorem r_half_lt_one : (1 / 2 : Rat) < 1 := by
  have h := Rat.add_lt_add_left (c := (1 / 2 : Rat)) |>.mpr r_half_pos
  rwa [Rat.add_zero, r_half_add_half] at h
private theorem r_one_add_two : (1 : Rat) + 2 = 3 := by
  change ((1 : Nat) : Rat) + ((2 : Nat) : Rat) = ((3 : Nat) : Rat); rw [← Rat.natCast_add]

private theorem c_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)
private theorem c_le_of_add_le_r {a b c : CReal} (h : a + c ≤ b + c) : a ≤ b := by
  have h1 := CReal.add_le_add_right (-c) h
  rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
    CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h1
private theorem c_le_of_add_le_l {a b c : CReal} (h : c + a ≤ c + b) : a ≤ b := by
  rw [CReal.add_comm c a, CReal.add_comm c b] at h; exact c_le_of_add_le_r h
private theorem c_sub_le {a b c d : CReal} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; exact c_add_le h1 (CReal.neg_le_neg h2)
private theorem c_lt_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun heq => h1.2 (CReal.le_antisymm h1.1 (heq ▸ h2))⟩
private theorem c_le_lt {a b c : CReal} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨CReal.le_trans h1 h2.1, fun heq => h2.2 (CReal.le_antisymm h2.1 (heq ▸ h1))⟩
private theorem c_lt_tr {a b c : CReal} (h1 : a < b) (h2 : b < c) : a < c := c_lt_le h1 h2.1
private theorem c_not_le_of_lt {a b : CReal} (h : a < b) : ¬(b ≤ a) :=
  fun hba => h.2 (CReal.le_antisymm h.1 hba)
private theorem c_neg_nn {a : CReal} (h : a ≤ 0) : (0 : CReal) ≤ -a := by
  have h1 := CReal.neg_le_neg h; rwa [CReal.neg_zero] at h1
private theorem c_neg_nonpos {a : CReal} (h : 0 ≤ a) : -a ≤ (0 : CReal) := by
  have h1 := CReal.neg_le_neg h; rwa [CReal.neg_zero] at h1
private theorem c_neg_lt_neg {a b : CReal} (h : a < b) : -b < -a :=
  ⟨CReal.neg_le_neg h.1, fun heq => by
    have h1 := congrArg Neg.neg heq
    rw [CReal.neg_neg, CReal.neg_neg] at h1
    exact h.2 h1.symm⟩
private theorem c_add_lt_r {a b : CReal} (c : CReal) (h : a < b) : a + c < b + c :=
  ⟨CReal.add_le_add_right c h.1, fun heq => h.2 (by
    have h1 := congrArg (· + -c) heq
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h1)⟩
private theorem c_add_lt_l {a b : CReal} (c : CReal) (h : a < b) : c + a < c + b := by
  rw [CReal.add_comm c a, CReal.add_comm c b]; exact c_add_lt_r c h
private theorem c_sub_pos {a b : CReal} (h : a < b) : (0 : CReal) < b - a := by
  have h1 := c_add_lt_r (-a) h
  rwa [CReal.add_neg_cancel, ← CReal.sub_eq_add_neg] at h1
private theorem c_lt_of_sub_pos {a b : CReal} (h : (0 : CReal) < b - a) : a < b := by
  have h1 := c_add_lt_r a h
  rwa [CReal.zero_add, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel,
    CReal.add_zero] at h1
private theorem c_sub_lt_sub_l {a b c : CReal} (h : b < c) : a - c < a - b := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; exact c_add_lt_l a (c_neg_lt_neg h)
private theorem c_sub_add_cancel (a b : CReal) : a - b + b = a := by
  rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]
private theorem c_neg_sub (a b : CReal) : -(a - b) = b - a := by
  rw [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg]
private theorem c_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  rcases CReal.le_total 0 a⁻¹ with hle | hge
  · refine ⟨hle, fun h0 => ?_⟩
    have hc := CReal.mul_inv_cancel ha.2.symm
    rw [← h0, CReal.mul_zero] at hc
    exact CReal.one_ne_zero hc.symm
  · exfalso
    have h1 := CReal.mul_le_mul_of_nonneg_left hge ha.1
    rw [CReal.mul_zero, CReal.mul_inv_cancel ha.2.symm] at h1
    exact c_not_le_of_lt CReal.zero_lt_one h1
private theorem c_half_add_half (x : CReal) :
    CReal.ofRat (1 / 2) * x + CReal.ofRat (1 / 2) * x = x := by
  rw [← CReal.add_mul, ← CReal.ofRat_add, r_half_add_half, CReal.ofRat_one, CReal.one_mul]
private theorem c_two_mul_half : CReal.ofRat 2 * CReal.ofRat (1 / 2) = 1 := by
  rw [← CReal.ofRat_mul, r_two_mul_half, CReal.ofRat_one]
private theorem c_two_mul (x : CReal) : CReal.ofRat 2 * x = x + x := by
  have h2 : CReal.ofRat 2 = 1 + 1 := by
    rw [← CReal.ofRat_one, ← CReal.ofRat_add]
    exact congrArg CReal.ofRat (by
      change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add])
  rw [h2, CReal.add_mul, CReal.one_mul]
private theorem c_one_add_two_mul (x : CReal) : x + CReal.ofRat 2 * x = CReal.ofRat 3 * x := by
  conv => lhs; arg 1; rw [← CReal.one_mul x, ← CReal.ofRat_one]
  rw [← CReal.add_mul, ← CReal.ofRat_add, r_one_add_two]

/-! ## 1. Auxiliary `cAbs`, `cSin`, `cCos` Lipschitz & Quadratic Increment Bounds -/

private theorem local_cAbs_of_nonneg {x : CReal} (hx : (0 : CReal) ≤ x) : cAbs x = x := by
  apply CReal.le_antisymm
  · exact cAbs_le_iff.mpr ⟨CReal.le_trans (c_neg_nonpos hx) hx, CReal.le_refl x⟩
  · exact (cAbs_le_iff.mp (CReal.le_refl (cAbs x))).2

private theorem local_cAbs_of_nonpos {x : CReal} (hx : x ≤ (0 : CReal)) : cAbs x = -x := by
  apply CReal.le_antisymm
  · refine cAbs_le_iff.mpr ⟨?_, CReal.le_trans hx (c_neg_nn hx)⟩
    rw [CReal.neg_neg]; exact CReal.le_refl x
  · have h := CReal.neg_le_neg (cAbs_le_iff.mp (CReal.le_refl (cAbs x))).1
    rwa [CReal.neg_neg] at h

private theorem local_cAbs_neg (x : CReal) : cAbs (-x) = cAbs x := by
  rcases CReal.le_total 0 x with h | h
  · rw [local_cAbs_of_nonneg h, local_cAbs_of_nonpos (c_neg_nonpos h), CReal.neg_neg]
  · rw [local_cAbs_of_nonpos h, local_cAbs_of_nonneg (c_neg_nn h)]

private theorem local_cAbs_add_le (x y : CReal) : cAbs (x + y) ≤ cAbs x + cAbs y := by
  have hx := cAbs_le_iff.mp (CReal.le_refl (cAbs x))
  have hy := cAbs_le_iff.mp (CReal.le_refl (cAbs y))
  exact cAbs_le_iff.mpr ⟨by rw [CReal.neg_add]; exact c_add_le hx.1 hy.1, c_add_le hx.2 hy.2⟩

private theorem cAbs_cSin_le_one (x : CReal) : cAbs (cSin x) ≤ 1 := by
  have hb := rt_cSin_bounds realRefSpec x
  rw [CReal.ofRat_neg, CReal.ofRat_one] at hb
  exact cAbs_le_iff.mpr hb

private theorem cAbs_cCos_le_one (x : CReal) : cAbs (cCos x) ≤ 1 := by
  have hb := rt_cCos_bounds realRefSpec x
  rw [CReal.ofRat_neg, CReal.ofRat_one] at hb
  exact cAbs_le_iff.mpr hb

private theorem cAbs_cSin_le_cAbs (x : CReal) : cAbs (cSin x) ≤ cAbs x := by
  rcases CReal.le_total 0 x with hx | hx
  · rw [local_cAbs_of_nonneg hx, cAbs_le_iff]
    exact rt_cSin_abs_le realRefSpec hx
  · have hnx : 0 ≤ -x := c_neg_nn hx
    have h := rt_cSin_abs_le realRefSpec hnx
    rw [rt_cSin_neg realRefSpec] at h
    rw [local_cAbs_of_nonpos hx, cAbs_le_iff]
    have h1 := CReal.neg_le_neg h.2
    have h2 := CReal.neg_le_neg h.1
    rw [CReal.neg_neg, CReal.neg_neg] at h1 h2
    rw [CReal.neg_neg]
    exact ⟨h1, h2⟩

private theorem half_mid_add (x y : CReal) :
    CReal.ofRat (1 / 2) * (x + y) + CReal.ofRat (1 / 2) * (x - y) = x := by
  rw [← CReal.mul_add, CReal.sub_eq_add_neg,
    show x + y + (x + -y) = (x + x) + (y + -y) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero, CReal.mul_add, c_half_add_half]

private theorem half_mid_sub (x y : CReal) :
    CReal.ofRat (1 / 2) * (x + y) + -(CReal.ofRat (1 / 2) * (x - y)) = y := by
  rw [← CReal.mul_neg, ← CReal.mul_add, c_neg_sub, CReal.sub_eq_add_neg,
    show x + y + (y + -x) = (y + y) + (x + -x) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero, CReal.mul_add, c_half_add_half]

public section

/-- `cSin` is globally 1-Lipschitz on `CReal`. -/
theorem cSin_lip_one (x y : CReal) : cAbs (cSin x - cSin y) ≤ cAbs (x - y) := by
  let m := CReal.ofRat (1 / 2) * (x + y)
  let d := CReal.ofRat (1 / 2) * (x - y)
  have h1 := (rt_cSin_cCos_add realRefSpec m d).1
  have h2 := (rt_cSin_cCos_add realRefSpec m (-d)).1
  rw [half_mid_add x y] at h1
  rw [half_mid_sub x y, rt_cSin_neg realRefSpec, rt_cCos_neg realRefSpec] at h2
  have hsub : cSin x - cSin y = CReal.ofRat 2 * cCos m * cSin d := by
    rw [h1, h2, CReal.mul_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
      show cSin m * cCos d + cCos m * cSin d + (-(cSin m * cCos d) + cCos m * cSin d) =
        (cCos m * cSin d + cCos m * cSin d) + (cSin m * cCos d + -(cSin m * cCos d)) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero, ← c_two_mul, CReal.mul_assoc]
  rw [hsub, cAbs_mul, cAbs_mul]
  have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
  have h2abs : cAbs (CReal.ofRat 2) = CReal.ofRat 2 := local_cAbs_of_nonneg h2nn
  have hcos : cAbs (cCos m) ≤ 1 := cAbs_cCos_le_one m
  have hsin : cAbs (cSin d) ≤ cAbs d := cAbs_cSin_le_cAbs d
  have hstep1 : CReal.ofRat 2 * cAbs (cCos m) ≤ CReal.ofRat 2 := by
    have := CReal.mul_le_mul_of_nonneg_left hcos h2nn
    rwa [CReal.mul_one] at this
  have hstep2 : CReal.ofRat 2 * cAbs (cCos m) * cAbs (cSin d) ≤ CReal.ofRat 2 * cAbs d :=
    CReal.le_trans
      (CReal.mul_le_mul_of_nonneg_right hstep1 (cAbs_nonneg _))
      (CReal.mul_le_mul_of_nonneg_left hsin h2nn)
  have hd_eq : CReal.ofRat 2 * cAbs d = cAbs (x - y) := by
    dsimp only [d]
    rw [cAbs_mul,
      local_cAbs_of_nonneg ((CReal.ofRat_le_iff 0 (1 / 2)).mpr (Rat.le_of_lt r_half_pos)),
      ← CReal.mul_assoc, c_two_mul_half, CReal.one_mul]
  rw [h2abs]
  exact hd_eq ▸ hstep2

/-- `cCos` is globally 1-Lipschitz on `CReal`. -/
theorem cCos_lip_one (x y : CReal) : cAbs (cCos x - cCos y) ≤ cAbs (x - y) := by
  let m := CReal.ofRat (1 / 2) * (x + y)
  let d := CReal.ofRat (1 / 2) * (x - y)
  have h1 := (rt_cSin_cCos_add realRefSpec m d).2
  have h2 := (rt_cSin_cCos_add realRefSpec m (-d)).2
  rw [half_mid_add x y] at h1
  rw [half_mid_sub x y, rt_cSin_neg realRefSpec, rt_cCos_neg realRefSpec] at h2
  have hsub : cCos x - cCos y = -(CReal.ofRat 2 * cSin m * cSin d) := by
    rw [h1, h2, CReal.mul_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
      CReal.sub_eq_add_neg, CReal.neg_neg, CReal.neg_add,
      show cCos m * cCos d + -(cSin m * cSin d) + (-(cCos m * cCos d) + -(cSin m * cSin d)) =
        (-(cSin m * cSin d) + -(cSin m * cSin d)) + (cCos m * cCos d + -(cCos m * cCos d)) by
          ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero, ← CReal.neg_add, ← c_two_mul, CReal.mul_assoc]
  rw [hsub, local_cAbs_neg, cAbs_mul, cAbs_mul]
  have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
  have h2abs : cAbs (CReal.ofRat 2) = CReal.ofRat 2 := local_cAbs_of_nonneg h2nn
  have hsinm : cAbs (cSin m) ≤ 1 := cAbs_cSin_le_one m
  have hsind : cAbs (cSin d) ≤ cAbs d := cAbs_cSin_le_cAbs d
  have hstep1 : CReal.ofRat 2 * cAbs (cSin m) ≤ CReal.ofRat 2 := by
    have := CReal.mul_le_mul_of_nonneg_left hsinm h2nn
    rwa [CReal.mul_one] at this
  have hstep2 : CReal.ofRat 2 * cAbs (cSin m) * cAbs (cSin d) ≤ CReal.ofRat 2 * cAbs d :=
    CReal.le_trans
      (CReal.mul_le_mul_of_nonneg_right hstep1 (cAbs_nonneg _))
      (CReal.mul_le_mul_of_nonneg_left hsind h2nn)
  have hd_eq : CReal.ofRat 2 * cAbs d = cAbs (x - y) := by
    dsimp only [d]
    rw [cAbs_mul,
      local_cAbs_of_nonneg ((CReal.ofRat_le_iff 0 (1 / 2)).mpr (Rat.le_of_lt r_half_pos)),
      ← CReal.mul_assoc, c_two_mul_half, CReal.one_mul]
  rw [h2abs]
  exact hd_eq ▸ hstep2

/-- Uniform quadratic remainder bound for `d/dt (cSin t) = cCos t`. -/
theorem cSin_quad_deriv (t h : CReal) :
    cAbs ((cSin (t + h) - cSin t) - cCos t * h) ≤ CReal.ofRat 3 * (h * h) := by
  have hadd := (rt_cSin_cCos_add realRefSpec t h).1
  have hsplit : (cSin (t + h) - cSin t) - cCos t * h =
      cSin t * (cCos h - 1) + cCos t * (cSin h - h) := by
    rw [hadd, CReal.mul_sub, CReal.mul_one, CReal.mul_sub]
    simp only [CReal.sub_eq_add_neg]; ac_rfl
  rw [hsplit]
  have htri := local_cAbs_add_le (cSin t * (cCos h - 1)) (cCos t * (cSin h - h))
  rw [cAbs_mul, cAbs_mul] at htri
  have h1 : cAbs (cCos h - 1) ≤ h * h := cAbs_le_iff.mpr (rt_cCos_sub_one_quad realRefSpec h)
  have h2 : cAbs (cSin h - h) ≤ CReal.ofRat 2 * (h * h) :=
    cAbs_le_iff.mpr (rt_cSin_sub_self_quad realRefSpec h)
  have hb1 : cAbs (cSin t) * cAbs (cCos h - 1) ≤ h * h := by
    have ha := CReal.mul_le_mul_of_nonneg_right (cAbs_cSin_le_one t) (cAbs_nonneg (cCos h - 1))
    rw [CReal.one_mul] at ha
    exact CReal.le_trans ha h1
  have hb2 : cAbs (cCos t) * cAbs (cSin h - h) ≤ CReal.ofRat 2 * (h * h) := by
    have ha := CReal.mul_le_mul_of_nonneg_right (cAbs_cCos_le_one t) (cAbs_nonneg (cSin h - h))
    rw [CReal.one_mul] at ha
    exact CReal.le_trans ha h2
  exact CReal.le_trans htri (c_one_add_two_mul (h * h) ▸ c_add_le hb1 hb2)

/-- Uniform quadratic remainder bound for `d/dt (cCos t) = -cSin t`. -/
theorem cCos_quad_deriv (t h : CReal) :
    cAbs ((cCos (t + h) - cCos t) - (-cSin t) * h) ≤ CReal.ofRat 3 * (h * h) := by
  have hadd := (rt_cSin_cCos_add realRefSpec t h).2
  have hsplit : (cCos (t + h) - cCos t) - (-cSin t) * h =
      cCos t * (cCos h - 1) + (-cSin t) * (cSin h - h) := by
    rw [hadd, CReal.mul_sub, CReal.mul_one, CReal.mul_sub, CReal.neg_mul, CReal.neg_mul]
    simp only [CReal.sub_eq_add_neg, CReal.neg_neg]; ac_rfl
  rw [hsplit]
  have htri := local_cAbs_add_le (cCos t * (cCos h - 1)) ((-cSin t) * (cSin h - h))
  rw [cAbs_mul, cAbs_mul, local_cAbs_neg] at htri
  have h1 : cAbs (cCos h - 1) ≤ h * h := cAbs_le_iff.mpr (rt_cCos_sub_one_quad realRefSpec h)
  have h2 : cAbs (cSin h - h) ≤ CReal.ofRat 2 * (h * h) :=
    cAbs_le_iff.mpr (rt_cSin_sub_self_quad realRefSpec h)
  have hb1 : cAbs (cCos t) * cAbs (cCos h - 1) ≤ h * h := by
    have ha := CReal.mul_le_mul_of_nonneg_right (cAbs_cCos_le_one t) (cAbs_nonneg (cCos h - 1))
    rw [CReal.one_mul] at ha
    exact CReal.le_trans ha h1
  have hb2 : cAbs (cSin t) * cAbs (cSin h - h) ≤ CReal.ofRat 2 * (h * h) := by
    have ha := CReal.mul_le_mul_of_nonneg_right (cAbs_cSin_le_one t) (cAbs_nonneg (cSin h - h))
    rw [CReal.one_mul] at ha
    exact CReal.le_trans ha h2
  exact CReal.le_trans htri (c_one_add_two_mul (h * h) ▸ c_add_le hb1 hb2)

end

/-! ## 2. 1D Bisection IVT & Mean Value Theorem over `CReal` (Zero Mathlib) -/

private theorem half_pos : (0 : CReal) < CReal.ofRat (1 / 2) :=
  (CReal.ofRat_lt_iff 0 (1 / 2)).mpr r_half_pos

private theorem half_lt_one : CReal.ofRat (1 / 2) < 1 :=
  (CReal.ofRat_lt_iff (1 / 2) 1).mpr r_half_lt_one

private theorem cPow_half_eq_twoPowInv (n : Nat) :
    cPow (CReal.ofRat (1 / 2)) n = CReal.ofRat (twoPowInv n) := by
  induction n with
  | zero =>
    change (1 : CReal) = CReal.ofRat (twoPowInv 0)
    rw [rt_twoPowInv_zero, CReal.ofRat_one]
  | succ k ih =>
    change CReal.ofRat (1 / 2) * cPow (CReal.ofRat (1 / 2)) k = CReal.ofRat (twoPowInv (k + 1))
    rw [ih, ← CReal.ofRat_mul, rt_twoPowInv_succ]; congr 1
    rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]

private theorem cPow_half_nonneg (n : Nat) : (0 : CReal) ≤ cPow (CReal.ofRat (1 / 2)) n := by
  rw [cPow_half_eq_twoPowInv]; exact (CReal.ofRat_le_iff 0 _).mpr (rt_twoPowInv_nonneg n)

private theorem cPow_half_tendsto_zero :
    CRealTendsto (fun n => cPow (CReal.ofRat (1 / 2)) n) 0 := by
  intro ε hε
  obtain ⟨B, _, _, hB⟩ := rt_creal_exists_nat_bound ε⁻¹
  refine ⟨B, fun n hn => ?_⟩
  rw [CReal.sub_zero, local_cAbs_of_nonneg (cPow_half_nonneg n), cPow_half_eq_twoPowInv]
  have h1 : twoPowInv n ≤ twoPowInv B := rt_twoPowInv_anti hn
  have h2 : CReal.ofRat (twoPowInv B) ≤ ε := by
    have hltNat : B < 2 ^ B := rt_nat_lt_two_pow B
    have hBl : (B : Rat) ≤ ((2 ^ B : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_of_lt hltNat)
    have h2pow : ((2 ^ B : Nat) : Rat) = (2 : Rat) ^ B := by rw [Rat.natCast_pow]; rfl
    have hB2 : CReal.ofRat (B : Rat) ≤ CReal.ofRat ((2 : Rat) ^ B) :=
      (CReal.ofRat_le_iff _ _).mpr (h2pow ▸ hBl)
    have hinvLe : ε⁻¹ ≤ CReal.ofRat ((2 : Rat) ^ B) := CReal.le_trans hB hB2
    have hm := CReal.mul_le_mul_of_nonneg_left hinvLe hε.1
    rw [CReal.mul_inv_cancel hε.2.symm] at hm
    have hinv2 : (0 : CReal) < CReal.ofRat (twoPowInv B) :=
      (CReal.ofRat_lt_iff 0 _).mpr (rt_twoPowInv_pos B)
    have hm2 := CReal.mul_le_mul_of_nonneg_right hm hinv2.1
    have hcan : CReal.ofRat ((2 : Rat) ^ B) * CReal.ofRat (twoPowInv B) = 1 := by
      rw [← CReal.ofRat_mul]
      have := rt_twoPowInv_mul_pow B 0
      rw [Nat.zero_add, rt_twoPowInv_zero] at this
      rw [this, CReal.ofRat_one]
    rw [CReal.one_mul, CReal.mul_assoc, hcan, CReal.mul_one] at hm2
    exact hm2
  exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h1) h2

private theorem tendsto_of_lip {g : CReal → CReal} {L : CReal} (hL : (0 : CReal) ≤ L)
    (hLip : ∀ x y : CReal, cAbs (g x - g y) ≤ L * cAbs (x - y))
    {u : Nat → CReal} {ξ : CReal} (hu : CRealTendsto u ξ) :
    CRealTendsto (fun n => g (u n)) (g ξ) := by
  intro ε hε
  let M : CReal := L + 1
  have hMpos : (0 : CReal) < M :=
    c_le_lt hL (by have h := c_add_lt_l L CReal.zero_lt_one; rwa [CReal.add_zero] at h)
  have hinvPos : (0 : CReal) < M⁻¹ := c_inv_pos hMpos
  have hδ : (0 : CReal) < ε / M := by
    rw [CReal.div_eq_mul_inv]
    have h := CReal.mul_lt_mul_of_pos_right hε hinvPos
    rwa [CReal.zero_mul] at h
  obtain ⟨N, hN⟩ := hu (ε / M) hδ
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hLip (u n) ξ
  have h2 := CReal.mul_le_mul_of_nonneg_left (hN n hn) hL
  have hLM : L ≤ M := by
    have h := CReal.add_le_add_left L CReal.zero_lt_one.1; rwa [CReal.add_zero] at h
  have h3 := CReal.mul_le_mul_of_nonneg_right hLM hδ.1
  have hcan : M * (ε / M) = ε := by
    rw [CReal.div_eq_mul_inv, CReal.mul_comm ε M⁻¹, ← CReal.mul_assoc,
      CReal.mul_inv_cancel hMpos.2.symm, CReal.one_mul]
  rw [hcan] at h3
  exact CReal.le_trans h1 (CReal.le_trans h2 h3)

private theorem tendsto_of_cAbs_le_geom {x : Nat → CReal} {L C : CReal}
    (hC : (0 : CReal) ≤ C)
    (hbd : ∀ n : Nat, cAbs (x n - L) ≤ C * cPow (CReal.ofRat (1 / 2)) n) :
    CRealTendsto x L := by
  intro ε hε
  let M : CReal := C + 1
  have hMpos : (0 : CReal) < M :=
    c_le_lt hC (by have h := c_add_lt_l C CReal.zero_lt_one; rwa [CReal.add_zero] at h)
  have hinvPos : (0 : CReal) < M⁻¹ := c_inv_pos hMpos
  have hδ : (0 : CReal) < ε / M := by
    rw [CReal.div_eq_mul_inv]
    have h := CReal.mul_lt_mul_of_pos_right hε hinvPos
    rwa [CReal.zero_mul] at h
  obtain ⟨N, hN⟩ := cPow_half_tendsto_zero (ε / M) hδ
  refine ⟨N, fun n hn => ?_⟩
  have hpnn := cPow_half_nonneg n
  have hCM : C ≤ M := by
    have h := CReal.add_le_add_left C CReal.zero_lt_one.1; rwa [CReal.add_zero] at h
  have h1 := CReal.mul_le_mul_of_nonneg_right hCM hpnn
  have hpn : cPow (CReal.ofRat (1 / 2)) n ≤ ε / M := by
    have h := hN n hn
    rwa [CReal.sub_zero, local_cAbs_of_nonneg hpnn] at h
  have h2 := CReal.mul_le_mul_of_nonneg_left hpn hMpos.1
  have hcan : M * (ε / M) = ε := by
    rw [CReal.div_eq_mul_inv, CReal.mul_comm ε M⁻¹, ← CReal.mul_assoc,
      CReal.mul_inv_cancel hMpos.2.symm, CReal.one_mul]
  rw [hcan] at h2
  exact CReal.le_trans (hbd n) (CReal.le_trans h1 h2)

private theorem tendsto_le_const {x : Nat → CReal} {L c : CReal}
    (hle : ∀ n, x n ≤ c) (hx : CRealTendsto x L) : L ≤ c := by
  apply CReal.le_of_forall_add_twoPowInv (C := 1) (by decide)
  intro k
  have hpos : (0 : CReal) < CReal.ofRat (twoPowInv k) :=
    (CReal.ofRat_lt_iff 0 _).mpr (rt_twoPowInv_pos k)
  obtain ⟨N, hN⟩ := hx (CReal.ofRat (twoPowInv k)) hpos
  have ha := cAbs_le_iff.mp (hN N (Nat.le_refl N))
  have hc := hle N
  rw [Rat.one_mul]
  have h1 := CReal.add_le_add_right L ha.1
  rw [c_sub_add_cancel] at h1
  have h2 := CReal.add_le_add_left (CReal.ofRat (twoPowInv k)) (CReal.le_trans h1 hc)
  rw [← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add, CReal.add_comm] at h2
  exact h2

private theorem const_le_tendsto {x : Nat → CReal} {L c : CReal}
    (hle : ∀ n, c ≤ x n) (hx : CRealTendsto x L) : c ≤ L := by
  apply CReal.le_of_forall_add_twoPowInv (C := 1) (by decide)
  intro k
  have hpos : (0 : CReal) < CReal.ofRat (twoPowInv k) :=
    (CReal.ofRat_lt_iff 0 _).mpr (rt_twoPowInv_pos k)
  obtain ⟨N, hN⟩ := hx (CReal.ofRat (twoPowInv k)) hpos
  have ha := cAbs_le_iff.mp (hN N (Nat.le_refl N))
  have hc := hle N
  rw [Rat.one_mul]
  have h1 := CReal.add_le_add_right L ha.2
  rw [c_sub_add_cancel, CReal.add_comm _ L] at h1
  exact CReal.le_trans hc h1

private theorem tendsto_add_zero {u d : Nat → CReal} {L : CReal}
    (hu : CRealTendsto u L) (hd : CRealTendsto d 0) :
    CRealTendsto (fun n => u n + d n) L := by
  intro ε hε
  have h2 : (0 : CReal) < CReal.ofRat (1 / 2) * ε := by
    have h := CReal.mul_lt_mul_of_pos_left hε half_pos
    rwa [CReal.mul_zero] at h
  obtain ⟨N1, hN1⟩ := hu (CReal.ofRat (1 / 2) * ε) h2
  obtain ⟨N2, hN2⟩ := hd (CReal.ofRat (1 / 2) * ε) h2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  rw [CReal.sub_zero] at h2'
  have ht := local_cAbs_add_le (u n - L) (d n)
  have hrew : u n + d n - L = (u n - L) + d n := by
    simp only [CReal.sub_eq_add_neg]; ac_rfl
  rw [hrew]
  exact CReal.le_trans ht (c_half_add_half ε ▸ c_add_le h1 h2')

private noncomputable def ivtBis (g : CReal → CReal) (p q : CReal) : Nat → CReal × CReal
  | 0 => (p, q)
  | n + 1 =>
    let uv := ivtBis g p q n
    let m := CReal.ofRat (1 / 2) * (uv.1 + uv.2)
    open Classical in if g m ≤ 0 then (m, uv.2) else (uv.1, m)

private noncomputable def secBis (sec : CReal → CReal → CReal) (P : CReal → Prop)
    (a b : CReal) : Nat → CReal × CReal
  | 0 => (a, b)
  | n + 1 =>
    let uv := secBis sec P a b n
    let m := CReal.ofRat (1 / 2) * (uv.1 + uv.2)
    open Classical in if P (sec uv.1 m) then (uv.1, m) else (m, uv.2)

private theorem midpoint_diffs (u v : CReal) :
    CReal.ofRat (1 / 2) * (u + v) - u = CReal.ofRat (1 / 2) * (v - u) ∧
    v - CReal.ofRat (1 / 2) * (u + v) = CReal.ofRat (1 / 2) * (v - u) := by
  constructor
  · conv => lhs; arg 2; rw [← c_half_add_half u]
    rw [CReal.mul_add, CReal.mul_sub]
    simp only [CReal.sub_eq_add_neg, CReal.neg_add]
    rw [show CReal.ofRat (1 / 2) * u + CReal.ofRat (1 / 2) * v +
          (-(CReal.ofRat (1 / 2) * u) + -(CReal.ofRat (1 / 2) * u)) =
        CReal.ofRat (1 / 2) * v + -(CReal.ofRat (1 / 2) * u) +
          (CReal.ofRat (1 / 2) * u + -(CReal.ofRat (1 / 2) * u)) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero]
  · conv => lhs; arg 1; rw [← c_half_add_half v]
    rw [CReal.mul_add, CReal.mul_sub]
    simp only [CReal.sub_eq_add_neg, CReal.neg_add]
    rw [show CReal.ofRat (1 / 2) * v + CReal.ofRat (1 / 2) * v +
          (-(CReal.ofRat (1 / 2) * u) + -(CReal.ofRat (1 / 2) * v)) =
        CReal.ofRat (1 / 2) * v + -(CReal.ofRat (1 / 2) * u) +
          (CReal.ofRat (1 / 2) * v + -(CReal.ofRat (1 / 2) * v)) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero]

private theorem midpoint_le_bounds {u v : CReal} (huv : u ≤ v) :
    let m := CReal.ofRat (1 / 2) * (u + v)
    u ≤ m ∧ m ≤ v ∧
    m - u = CReal.ofRat (1 / 2) * (v - u) ∧
    v - m = CReal.ofRat (1 / 2) * (v - u) := by
  dsimp only
  obtain ⟨hdiff1, hdiff2⟩ := midpoint_diffs u v
  have hnn : (0 : CReal) ≤ CReal.ofRat (1 / 2) * (v - u) :=
    CReal.mul_nonneg half_pos.1 (CReal.sub_nonneg_iff.mpr huv)
  exact ⟨CReal.sub_nonneg_iff.mp (hdiff1.symm ▸ hnn),
    CReal.sub_nonneg_iff.mp (hdiff2.symm ▸ hnn), hdiff1, hdiff2⟩

private theorem midpoint_lt_bounds {u v : CReal} (huv : u < v) :
    let m := CReal.ofRat (1 / 2) * (u + v)
    u < m ∧ m < v ∧
    m - u = CReal.ofRat (1 / 2) * (v - u) ∧
    v - m = CReal.ofRat (1 / 2) * (v - u) := by
  dsimp only
  obtain ⟨hdiff1, hdiff2⟩ := midpoint_diffs u v
  have hpos : (0 : CReal) < CReal.ofRat (1 / 2) * (v - u) := by
    have h := CReal.mul_lt_mul_of_pos_left (c_sub_pos huv) half_pos
    rwa [CReal.mul_zero] at h
  exact ⟨c_lt_of_sub_pos (hdiff1.symm ▸ hpos), c_lt_of_sub_pos (hdiff2.symm ▸ hpos), hdiff1, hdiff2⟩

public section

/-- **1D Bisection IVT for Lipschitz Maps on `CReal`**:
if `g p ≤ 0 ≤ g q` with `p ≤ q`, then there exists `ξ ∈ [p, q]` with `g ξ = 0`. -/
theorem cReal_ivt_lip {g : CReal → CReal} {L : CReal}
    (hL : (0 : CReal) ≤ L) (hLip : ∀ x y : CReal, cAbs (g x - g y) ≤ L * cAbs (x - y))
    {p q : CReal} (hpq : p ≤ q) (hgp : g p ≤ 0) (hgq : 0 ≤ g q) :
    ∃ ξ : CReal, p ≤ ξ ∧ ξ ≤ q ∧ g ξ = 0 := by
  have hqp_nn : (0 : CReal) ≤ q - p := CReal.sub_nonneg_iff.mpr hpq
  have hInv : ∀ n : Nat,
      p ≤ (ivtBis g p q n).1 ∧ (ivtBis g p q n).1 ≤ (ivtBis g p q n).2 ∧
      (ivtBis g p q n).2 ≤ q ∧
      (ivtBis g p q n).2 - (ivtBis g p q n).1 = (q - p) * cPow (CReal.ofRat (1 / 2)) n ∧
      g (ivtBis g p q n).1 ≤ 0 ∧ 0 ≤ g (ivtBis g p q n).2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨CReal.le_refl p, hpq, CReal.le_refl q, ?_, hgp, hgq⟩
      change q - p = (q - p) * 1; rw [CReal.mul_one]
    | succ k ih =>
      obtain ⟨h1, h2, h3, hlen, hgu, hgv⟩ := ih
      obtain ⟨hmu, hmv, hdm1, hdm2⟩ := midpoint_le_bounds h2
      have hpow : cPow (CReal.ofRat (1 / 2)) (k + 1) =
          CReal.ofRat (1 / 2) * cPow (CReal.ofRat (1 / 2)) k := rfl
      simp only [ivtBis]
      by_cases hgm : g (CReal.ofRat (1 / 2) * ((ivtBis g p q k).1 + (ivtBis g p q k).2)) ≤ 0
      · rw [ite_eq_left hgm]
        refine ⟨CReal.le_trans h1 hmu, hmv, h3, ?_, hgm, hgv⟩
        rw [hdm2, hlen, hpow]; ac_rfl
      · rw [ite_eq_right hgm]
        have hgm_ge : 0 ≤ g (CReal.ofRat (1 / 2) * ((ivtBis g p q k).1 + (ivtBis g p q k).2)) :=
          (CReal.le_total 0 _).resolve_right hgm
        refine ⟨h1, hmu, CReal.le_trans hmv h3, ?_, hgu, hgm_ge⟩
        rw [hdm1, hlen, hpow]; ac_rfl
  have hStep : ∀ k : Nat,
      cAbs ((ivtBis g p q (k + 1)).1 - (ivtBis g p q k).1) ≤
        (q - p) * cPow (CReal.ofRat (1 / 2)) k := by
    intro k
    obtain ⟨_, h2, _, hlen, _, _⟩ := hInv k
    obtain ⟨_, _, hdm1, _⟩ := midpoint_le_bounds h2
    simp only [ivtBis]
    split
    · rw [hdm1, hlen]
      have hnn := CReal.mul_nonneg half_pos.1 (CReal.mul_nonneg hqp_nn (cPow_half_nonneg k))
      rw [local_cAbs_of_nonneg hnn]
      have hle := CReal.mul_le_mul_of_nonneg_right half_lt_one.1
        (CReal.mul_nonneg hqp_nn (cPow_half_nonneg k))
      rwa [CReal.one_mul] at hle
    · rw [CReal.sub_self, cAbs_zero]
      exact CReal.mul_nonneg hqp_nn (cPow_half_nonneg k)
  obtain ⟨ξ, hTendU, _⟩ := cReal_geom_cauchy_limit (x := fun n => (ivtBis g p q n).1)
    (C := q - p) (κ := CReal.ofRat (1 / 2)) hqp_nn half_pos.1 half_lt_one hStep
  have hIn : p ≤ ξ ∧ ξ ≤ q :=
    cRealTendsto_in_interval
      (fun n => ⟨(hInv n).1, CReal.le_trans (hInv n).2.1 (hInv n).2.2.1⟩) hTendU
  have hDiffZ : CRealTendsto (fun n => (ivtBis g p q n).2 - (ivtBis g p q n).1) 0 :=
    tendsto_of_cAbs_le_geom (C := q - p) hqp_nn fun n => by
      rw [CReal.sub_zero, (hInv n).2.2.2.1,
        local_cAbs_of_nonneg (CReal.mul_nonneg hqp_nn (cPow_half_nonneg n))]
      exact CReal.le_refl _
  have hTendV : CRealTendsto (fun n => (ivtBis g p q n).2) ξ := by
    have heq : (fun n => (ivtBis g p q n).2) =
        (fun n => (ivtBis g p q n).1 + ((ivtBis g p q n).2 - (ivtBis g p q n).1)) := by
      funext n; rw [CReal.add_comm, c_sub_add_cancel]
    rw [heq]; exact tendsto_add_zero hTendU hDiffZ
  have hgU := tendsto_of_lip hL hLip hTendU
  have hgV := tendsto_of_lip hL hLip hTendV
  have hle0 : g ξ ≤ 0 := tendsto_le_const (fun n => (hInv n).2.2.2.2.1) hgU
  have hge0 : 0 ≤ g ξ := const_le_tendsto (fun n => (hInv n).2.2.2.2.2) hgV
  exact ⟨ξ, hIn.1, hIn.2, CReal.le_antisymm hle0 hge0⟩

/-- **Mean Value Theorem on `CReal`** from a uniform quadratic derivative bound and globally
Lipschitz derivative (zero Mathlib, zero compactness/Rolle, pure secant bisection + IVT). -/
theorem cReal_mvt_of_quad_deriv {f f' : CReal → CReal} {C L : CReal}
    (hC : (0 : CReal) ≤ C) (hL : (0 : CReal) ≤ L)
    (hDeriv : ∀ t h : CReal, (0 : CReal) ≤ h →
      cAbs ((f (t + h) - f t) - f' t * h) ≤ C * (h * h))
    (hLip : ∀ x y : CReal, cAbs (f' x - f' y) ≤ L * cAbs (x - y))
    {a b : CReal} (hab : a ≤ b) :
    ∃ ξ : CReal, a ≤ ξ ∧ ξ ≤ b ∧ f b - f a = f' ξ * (b - a) := by
  by_cases heq : a = b
  · subst heq
    exact ⟨a, CReal.le_refl a, CReal.le_refl a,
      by rw [CReal.sub_self, CReal.sub_self, CReal.mul_zero]⟩
  have hlt : a < b := ⟨hab, heq⟩
  have hba_pos : (0 : CReal) < b - a := c_sub_pos hlt
  have hba_ne : b - a ≠ 0 := hba_pos.2.symm
  let s : CReal := (f b - f a) / (b - a)
  let sec : CReal → CReal → CReal := fun u v => (f v - f u) / (v - u)
  have hSecMid : ∀ u v : CReal, u < v →
      let m := CReal.ofRat (1 / 2) * (u + v)
      sec u v = CReal.ofRat (1 / 2) * sec u m + CReal.ofRat (1 / 2) * sec m v := by
    intro u v huv m
    have hvu : v - u ≠ 0 := (c_sub_pos huv).2.symm
    obtain ⟨_, _, hmu, hvm⟩ := midpoint_lt_bounds huv
    have hhalf_ne : CReal.ofRat (1 / 2) ≠ 0 := half_pos.2.symm
    have hmul_ne : CReal.ofRat (1 / 2) * (v - u) ≠ 0 :=
      fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hhalf_ne hvu
    have hHalfDiv : ∀ num : CReal,
        CReal.ofRat (1 / 2) * (num / (CReal.ofRat (1 / 2) * (v - u))) = num / (v - u) := by
      intro num
      rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
      have hmul : CReal.ofRat (1 / 2) * (num * (CReal.ofRat (1 / 2) * (v - u))⁻¹) *
          (CReal.ofRat (1 / 2) * (v - u)) =
          num * (v - u)⁻¹ * (CReal.ofRat (1 / 2) * (v - u)) := by
        have hcan1 := CReal.inv_mul_cancel hmul_ne
        have hcan2 := CReal.inv_mul_cancel hvu
        calc
          CReal.ofRat (1 / 2) * (num * (CReal.ofRat (1 / 2) * (v - u))⁻¹) *
              (CReal.ofRat (1 / 2) * (v - u))
            = CReal.ofRat (1 / 2) * num *
                ((CReal.ofRat (1 / 2) * (v - u))⁻¹ * (CReal.ofRat (1 / 2) * (v - u))) := by ac_rfl
          _ = CReal.ofRat (1 / 2) * num := by rw [hcan1, CReal.mul_one]
          _ = num * CReal.ofRat (1 / 2) * ((v - u)⁻¹ * (v - u)) := by
                rw [hcan2, CReal.mul_one]; ac_rfl
          _ = num * (v - u)⁻¹ * (CReal.ofRat (1 / 2) * (v - u)) := by ac_rfl
      have h2 := congrArg (· * (CReal.ofRat (1 / 2) * (v - u))⁻¹) hmul
      have hcan := CReal.mul_inv_cancel hmul_ne
      rw [CReal.mul_assoc, hcan, CReal.mul_one, CReal.mul_assoc, hcan, CReal.mul_one] at h2
      exact h2
    dsimp only [sec]
    rw [hmu, hvm, hHalfDiv (f m - f u), hHalfDiv (f v - f m),
      CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, ← CReal.add_mul]
    congr 1
    simp only [CReal.sub_eq_add_neg]
    rw [show f m + -f u + (f v + -f m) = f v + -f u + (f m + -f m) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero]
  have hSecErr : ∀ u v : CReal, u < v → cAbs (sec u v - f' u) ≤ C * (v - u) := by
    intro u v huv
    have hpos : (0 : CReal) < v - u := c_sub_pos huv
    have hinvPos : (0 : CReal) < (v - u)⁻¹ := c_inv_pos hpos
    have hd := hDeriv u (v - u) hpos.1
    rw [CReal.add_comm u (v - u), c_sub_add_cancel] at hd
    have hrew : sec u v - f' u = ((f v - f u) - f' u * (v - u)) * (v - u)⁻¹ := by
      dsimp only [sec]
      rw [CReal.div_eq_mul_inv]
      conv => rhs; rw [CReal.sub_mul, CReal.mul_assoc,
        CReal.mul_inv_cancel hpos.2.symm, CReal.mul_one]
    rw [hrew, cAbs_mul, local_cAbs_of_nonneg hinvPos.1]
    have hm := CReal.mul_le_mul_of_nonneg_right hd hinvPos.1
    have hcan : C * ((v - u) * (v - u)) * (v - u)⁻¹ = C * (v - u) := by
      calc
        C * ((v - u) * (v - u)) * (v - u)⁻¹ = C * (v - u) * ((v - u) * (v - u)⁻¹) := by ac_rfl
        _ = C * (v - u) := by rw [CReal.mul_inv_cancel hpos.2.symm, CReal.mul_one]
    rwa [hcan] at hm
  have hBisectSide : ∀ (P : CReal → Prop),
      P s →
      (∀ x y : CReal, P (CReal.ofRat (1 / 2) * x + CReal.ofRat (1 / 2) * y) → P x ∨ P y) →
      (∀ (seq : Nat → CReal) (L0 : CReal), (∀ n, P (seq n)) → CRealTendsto seq L0 → P L0) →
      ∃ z : CReal, a ≤ z ∧ z ≤ b ∧ P (f' z) := by
    intro P hPs hSplit hClosed
    have hInv : ∀ n : Nat,
        a ≤ (secBis sec P a b n).1 ∧ (secBis sec P a b n).1 < (secBis sec P a b n).2 ∧
        (secBis sec P a b n).2 ≤ b ∧
        (secBis sec P a b n).2 - (secBis sec P a b n).1 =
          (b - a) * cPow (CReal.ofRat (1 / 2)) n ∧
        P (sec (secBis sec P a b n).1 (secBis sec P a b n).2) := by
      intro n
      induction n with
      | zero =>
        refine ⟨CReal.le_refl a, hlt, CReal.le_refl b, ?_, hPs⟩
        change b - a = (b - a) * 1; rw [CReal.mul_one]
      | succ k ih =>
        obtain ⟨h1, h2, h3, hlen, hP⟩ := ih
        obtain ⟨hmu, hmv, hdm1, hdm2⟩ := midpoint_lt_bounds h2
        have hpow : cPow (CReal.ofRat (1 / 2)) (k + 1) =
            CReal.ofRat (1 / 2) * cPow (CReal.ofRat (1 / 2)) k := rfl
        have hor := hSplit (sec (secBis sec P a b k).1
            (CReal.ofRat (1 / 2) * ((secBis sec P a b k).1 + (secBis sec P a b k).2)))
          (sec (CReal.ofRat (1 / 2) * ((secBis sec P a b k).1 + (secBis sec P a b k).2))
            (secBis sec P a b k).2)
          (by rw [← hSecMid _ _ h2]; exact hP)
        simp only [secBis]
        by_cases hLhalf : P (sec (secBis sec P a b k).1
            (CReal.ofRat (1 / 2) * ((secBis sec P a b k).1 + (secBis sec P a b k).2)))
        · rw [ite_eq_left hLhalf]
          refine ⟨h1, hmu, CReal.le_trans hmv.1 h3, ?_, hLhalf⟩
          rw [hdm1, hlen, hpow]; ac_rfl
        · rw [ite_eq_right hLhalf]
          have hRhalf := hor.resolve_left hLhalf
          refine ⟨CReal.le_trans h1 hmu.1, hmv, h3, ?_, hRhalf⟩
          rw [hdm2, hlen, hpow]; ac_rfl
    have hStep : ∀ k : Nat,
        cAbs ((secBis sec P a b (k + 1)).1 - (secBis sec P a b k).1) ≤
          (b - a) * cPow (CReal.ofRat (1 / 2)) k := by
      intro k
      obtain ⟨_, h2, _, hlen, _⟩ := hInv k
      obtain ⟨_, _, hdm1, _⟩ := midpoint_lt_bounds h2
      simp only [secBis]
      split
      · rw [CReal.sub_self, cAbs_zero]
        exact CReal.mul_nonneg hba_pos.1 (cPow_half_nonneg k)
      · rw [hdm1, hlen]
        have hnn := CReal.mul_nonneg half_pos.1 (CReal.mul_nonneg hba_pos.1 (cPow_half_nonneg k))
        rw [local_cAbs_of_nonneg hnn]
        have hle := CReal.mul_le_mul_of_nonneg_right half_lt_one.1
          (CReal.mul_nonneg hba_pos.1 (cPow_half_nonneg k))
        rwa [CReal.one_mul] at hle
    obtain ⟨z, hTendZ, _⟩ := cReal_geom_cauchy_limit (x := fun n => (secBis sec P a b n).1)
      (C := b - a) (κ := CReal.ofRat (1 / 2)) hba_pos.1 half_pos.1 half_lt_one hStep
    have hzIn : a ≤ z ∧ z ≤ b :=
      cRealTendsto_in_interval
        (fun n => ⟨(hInv n).1, CReal.le_trans (hInv n).2.1.1 (hInv n).2.2.1⟩) hTendZ
    have hTendF' : CRealTendsto (fun n => f' (secBis sec P a b n).1) (f' z) :=
      tendsto_of_lip hL hLip hTendZ
    have hErrZ : CRealTendsto
        (fun n => sec (secBis sec P a b n).1 (secBis sec P a b n).2 -
          f' (secBis sec P a b n).1) 0 :=
      tendsto_of_cAbs_le_geom (C := C * (b - a)) (CReal.mul_nonneg hC hba_pos.1) fun n => by
        rw [CReal.sub_zero]
        have h1 := hSecErr _ _ (hInv n).2.1
        rw [(hInv n).2.2.2.1] at h1
        rwa [← CReal.mul_assoc] at h1
    have hTendSec : CRealTendsto
        (fun n => sec (secBis sec P a b n).1 (secBis sec P a b n).2) (f' z) := by
      have heq : (fun n => sec (secBis sec P a b n).1 (secBis sec P a b n).2) =
          (fun n => f' (secBis sec P a b n).1 +
            (sec (secBis sec P a b n).1 (secBis sec P a b n).2 -
              f' (secBis sec P a b n).1)) := by
        funext n; rw [CReal.add_comm, c_sub_add_cancel]
      rw [heq]; exact tendsto_add_zero hTendF' hErrZ
    exact ⟨z, hzIn.1, hzIn.2, hClosed _ _ (fun n => (hInv n).2.2.2.2) hTendSec⟩
  have hHalfSum : CReal.ofRat (1 / 2) * s + CReal.ofRat (1 / 2) * s = s := c_half_add_half s
  obtain ⟨p, hpa, hpb, hfp⟩ := hBisectSide (fun v => v ≤ s) (CReal.le_refl s)
    (fun x y hxy => by
      rcases CReal.le_total x s with hx | hx
      · exact Or.inl hx
      · right
        have hx' := CReal.mul_le_mul_of_nonneg_left hx half_pos.1
        have hy' : CReal.ofRat (1 / 2) * y ≤ CReal.ofRat (1 / 2) * s := by
          rw [← hHalfSum] at hxy
          exact c_le_of_add_le_l (CReal.le_trans (CReal.add_le_add_right _ hx') hxy)
        have h2 := CReal.mul_le_mul_of_nonneg_left hy' ((CReal.ofRat_le_iff 0 2).mpr (by decide))
        rwa [← CReal.mul_assoc, ← CReal.mul_assoc, c_two_mul_half,
          CReal.one_mul, CReal.one_mul] at h2)
    (fun seq L0 hle hT => tendsto_le_const hle hT)
  obtain ⟨q, hqa, hqb, hfq⟩ := hBisectSide (fun v => s ≤ v) (CReal.le_refl s)
    (fun x y hxy => by
      rcases CReal.le_total s x with hx | hx
      · exact Or.inl hx
      · right
        have hx' := CReal.mul_le_mul_of_nonneg_left hx half_pos.1
        have hy' : CReal.ofRat (1 / 2) * s ≤ CReal.ofRat (1 / 2) * y := by
          rw [← hHalfSum] at hxy
          exact c_le_of_add_le_l (CReal.le_trans hxy (CReal.add_le_add_right _ hx'))
        have h2 := CReal.mul_le_mul_of_nonneg_left hy' ((CReal.ofRat_le_iff 0 2).mpr (by decide))
        rwa [← CReal.mul_assoc, ← CReal.mul_assoc, c_two_mul_half,
          CReal.one_mul, CReal.one_mul] at h2)
    (fun seq L0 hle hT => const_le_tendsto hle hT)
  rcases CReal.le_total p q with hpq | hqp
  · obtain ⟨ξ, hξ1, hξ2, hξ0⟩ := cReal_ivt_lip (g := fun t => f' t - s) hL
      (fun x y => by
        have hrew : (f' x - s) - (f' y - s) = f' x - f' y := by
          simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
          rw [show f' x + -s + (-f' y + s) = f' x + -f' y + (-s + s) by ac_rfl,
            CReal.neg_add_cancel, CReal.add_zero]
        rw [hrew]; exact hLip x y)
      hpq (by have h := CReal.add_le_add_right (-s) hfp
              rwa [CReal.add_neg_cancel, ← CReal.sub_eq_add_neg] at h)
      (CReal.sub_nonneg_iff.mpr hfq)
    refine ⟨ξ, CReal.le_trans hpa hξ1, CReal.le_trans hξ2 hqb, ?_⟩
    have hfeq : f' ξ = s := CReal.sub_eq_zero_iff.mp hξ0
    rw [hfeq]; dsimp only [s]
    rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hba_ne, CReal.mul_one]
  · obtain ⟨ξ, hξ1, hξ2, hξ0⟩ := cReal_ivt_lip (g := fun t => s - f' t) hL
      (fun x y => by
        have hrew : (s - f' x) - (s - f' y) = -(f' x - f' y) := by
          simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
          rw [show s + -f' x + (-s + f' y) = -f' x + f' y + (s + -s) by ac_rfl,
            CReal.add_neg_cancel, CReal.add_zero]
        rw [hrew, local_cAbs_neg]; exact hLip x y)
      hqp (by have h := CReal.add_le_add_left s (CReal.neg_le_neg hfq)
              rwa [CReal.add_neg_cancel, ← CReal.sub_eq_add_neg] at h)
      (CReal.sub_nonneg_iff.mpr hfp)
    refine ⟨ξ, CReal.le_trans hqa hξ1, CReal.le_trans hξ2 hpb, ?_⟩
    have hfeq : f' ξ = s := (CReal.sub_eq_zero_iff.mp hξ0).symm
    rw [hfeq]; dsimp only [s]
    rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hba_ne, CReal.mul_one]

/-- **Mean Value Theorem for `cSin`**: `cSin b - cSin a = cCos ξ * (b - a)` for `ξ ∈ [a, b]`. -/
theorem cSin_mvt {a b : CReal} (hab : a ≤ b) :
    ∃ ξ : CReal, a ≤ ξ ∧ ξ ≤ b ∧ cSin b - cSin a = cCos ξ * (b - a) :=
  cReal_mvt_of_quad_deriv (f := cSin) (f' := cCos)
    (C := CReal.ofRat 3) (L := 1)
    ((CReal.ofRat_le_iff 0 3).mpr (by decide)) CReal.zero_lt_one.1
    (fun t h _ => cSin_quad_deriv t h)
    (fun x y => by rw [CReal.one_mul]; exact cCos_lip_one x y)
    hab

/-- **Mean Value Theorem for `cCos`**: `cCos b - cCos a = (-cSin ξ) * (b - a)` for `ξ ∈ [a, b]`. -/
theorem cCos_mvt {a b : CReal} (hab : a ≤ b) :
    ∃ ξ : CReal, a ≤ ξ ∧ ξ ≤ b ∧ cCos b - cCos a = (-cSin ξ) * (b - a) :=
  cReal_mvt_of_quad_deriv (f := cCos) (f' := fun t => -cSin t)
    (C := CReal.ofRat 3) (L := 1)
    ((CReal.ofRat_le_iff 0 3).mpr (by decide)) CReal.zero_lt_one.1
    (fun t h _ => cCos_quad_deriv t h)
    (fun x y => by
      have hrew : -cSin x - -cSin y = -(cSin x - cSin y) := by
        simp only [CReal.sub_eq_add_neg, CReal.neg_add]
      rw [CReal.one_mul, hrew, local_cAbs_neg]
      exact cSin_lip_one x y)
    hab

end

/-! ## 3. Principal Inverse Trig (`cAsin`, `cAcos`) Identities, Monotonicity, & MVT on `(-1, 1)` -/

private theorem one_sub_sq_pos {x : CReal} (hlo : -(1 : CReal) < x) (hhi : x < 1) :
    (0 : CReal) < 1 - x * x := by
  have h1 : (0 : CReal) < 1 - x := c_sub_pos hhi
  have h2 : (0 : CReal) < 1 + x := by
    have h := c_add_lt_l (1 : CReal) hlo; rwa [CReal.add_neg_cancel] at h
  have hmul := CReal.mul_lt_mul_of_pos_left h2 h1
  rw [CReal.mul_zero] at hmul
  have heq : (1 - x) * (1 + x) = 1 - x * x := by
    rw [CReal.sub_mul, CReal.one_mul, CReal.mul_add, CReal.mul_one, CReal.sub_eq_add_neg,
      CReal.neg_add, show 1 + x + (-x + -(x * x)) = 1 + -(x * x) + (x + -x) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg]
  rwa [heq] at hmul

public theorem cSqrt_pos_of_pos' {u : CReal} (hu : (0 : CReal) < u) : (0 : CReal) < cSqrt u := by
  refine ⟨cSqrt_nonneg u, fun h0 => ?_⟩
  have hsq := cSqrt_mul_self hu.1
  rw [← h0, CReal.zero_mul] at hsq
  exact hu.2 hsq

private theorem cSqrt_eq_of_sq_eq {u v : CReal} (hv : (0 : CReal) ≤ v) (hsq : v * v = u) :
    cSqrt u = v := by
  have hu : (0 : CReal) ≤ u := by rw [← hsq]; exact CReal.mul_nonneg hv hv
  have hs := cSqrt_mul_self hu
  have hnn := cSqrt_nonneg u
  have hfac : (cSqrt u - v) * (cSqrt u + v) = 0 := by
    have heq : (cSqrt u - v) * (cSqrt u + v) = cSqrt u * cSqrt u - v * v := by
      rw [CReal.sub_mul, CReal.mul_add, CReal.mul_add, CReal.mul_comm v (cSqrt u),
        CReal.sub_eq_add_neg, CReal.neg_add,
        show cSqrt u * cSqrt u + cSqrt u * v + (-(cSqrt u * v) + -(v * v)) =
          cSqrt u * cSqrt u + -(v * v) + (cSqrt u * v + -(cSqrt u * v)) by ac_rfl,
        CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg]
    rw [heq, hs, hsq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp hfac with h1 | h2
  · exact CReal.sub_eq_zero_iff.mp h1
  · have h1 : cSqrt u ≤ 0 := by
      have h := CReal.add_le_add_left (cSqrt u) hv; rwa [CReal.add_zero, h2] at h
    have h2' : v ≤ 0 := by
      have h := CReal.add_le_add_right v hnn; rwa [CReal.zero_add, h2] at h
    rw [CReal.le_antisymm h1 hnn, CReal.le_antisymm h2' hv]

private theorem cCos_pos_of_open_half_pi {θ : CReal}
    (hlo : -(CReal.ofRat (1 / 2) * cPi) < θ) (hhi : θ < CReal.ofRat (1 / 2) * cPi) :
    (0 : CReal) < cCos θ := by
  rcases CReal.le_total 0 θ with h0 | h0
  · by_cases heq : θ = 0
    · rw [heq, rt_cCos_zero realRefSpec]; exact CReal.zero_lt_one
    · exact (rt_cSin_cCos_pos_quad1 realRefSpec ⟨h0, Ne.symm heq⟩ hhi).2
  · by_cases heq : θ = 0
    · rw [heq, rt_cCos_zero realRefSpec]; exact CReal.zero_lt_one
    · rw [← rt_cCos_neg realRefSpec]
      have hneg_pos : (0 : CReal) < -θ := by
        refine ⟨c_neg_nn h0, fun h => heq ?_⟩
        have h1 := congrArg Neg.neg h.symm; rwa [CReal.neg_neg, CReal.neg_zero] at h1
      have hneg_lt : -θ < CReal.ofRat (1 / 2) * cPi := by
        have h := c_neg_lt_neg hlo; rwa [CReal.neg_neg] at h
      exact (rt_cSin_cCos_pos_quad1 realRefSpec hneg_pos hneg_lt).2

public section

/-- For `-1 < x < 1`, `0 < 1 - x^2` and `0 < sqrt(1 - x^2)`. -/
theorem cAsin_denom_pos {x : CReal} (hlo : -(1 : CReal) < x) (hhi : x < 1) :
    (0 : CReal) < 1 - x * x ∧ (0 : CReal) < cSqrt (1 - x * x) :=
  let h := one_sub_sq_pos hlo hhi
  ⟨h, cSqrt_pos_of_pos' h⟩

/-- Exact trigonometric inversion for `cAsin`: for `-1 < x < 1`,
`cSin (cAsin x) = x` and `cCos (cAsin x) = cSqrt (1 - x * x)`. -/
theorem cSin_cCos_cAsin {x : CReal} (hlo : -(1 : CReal) < x) (hhi : x < 1) :
    cSin (cAsin x) = x ∧ cCos (cAsin x) = cSqrt (1 - x * x) := by
  obtain ⟨h1mx2, hsPos⟩ := cAsin_denom_pos hlo hhi
  let s : CReal := cSqrt (1 - x * x)
  have hsNe : s ≠ 0 := hsPos.2.symm
  have hsSq : s * s = 1 - x * x := cSqrt_mul_self h1mx2.1
  have hinvPos : (0 : CReal) < 1 / s := by
    rw [CReal.div_eq_mul_inv, CReal.one_mul]; exact c_inv_pos hsPos
  have hradEq : 1 + (x / s) * (x / s) = (1 / s) * (1 / s) := by
    rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.one_mul]
    have hmul : (1 + (x * s⁻¹) * (x * s⁻¹)) * (s * s) = (s⁻¹ * s⁻¹) * (s * s) := by
      have hss : s⁻¹ * s = 1 := CReal.inv_mul_cancel hsNe
      have h1 : (x * s⁻¹) * (x * s⁻¹) * (s * s) = x * x := by
        calc
          (x * s⁻¹) * (x * s⁻¹) * (s * s) = x * x * ((s⁻¹ * s) * (s⁻¹ * s)) := by ac_rfl
          _ = x * x := by rw [hss, CReal.mul_one, CReal.mul_one]
      have h2 : s⁻¹ * s⁻¹ * (s * s) = 1 := by
        calc
          s⁻¹ * s⁻¹ * (s * s) = (s⁻¹ * s) * (s⁻¹ * s) := by ac_rfl
          _ = 1 := by rw [hss, CReal.mul_one]
      rw [CReal.add_mul, CReal.one_mul, h1, h2, hsSq, c_sub_add_cancel]
    have hssNe : s * s ≠ 0 := fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hsNe hsNe
    have h := congrArg (· * (s * s)⁻¹) hmul
    have hL : (1 + x * s⁻¹ * (x * s⁻¹)) * (s * s) * (s * s)⁻¹ = 1 + x * s⁻¹ * (x * s⁻¹) := by
      rw [CReal.mul_assoc, CReal.mul_inv_cancel hssNe, CReal.mul_one]
    have hR : s⁻¹ * s⁻¹ * (s * s) * (s * s)⁻¹ = s⁻¹ * s⁻¹ := by
      rw [CReal.mul_assoc, CReal.mul_inv_cancel hssNe, CReal.mul_one]
    rw [hL, hR] at h
    exact h
  have hsqrtEq : cSqrt (1 + (x / s) * (x / s)) = 1 / s :=
    cSqrt_eq_of_sq_eq hinvPos.1 hradEq.symm
  unfold cAsin
  change cSin (cAtan (x / s)) = x ∧ cCos (cAtan (x / s)) = s
  have hsc := rt_cSin_cCos_cAtan realRefSpec (x / s)
  rw [hsqrtEq] at hsc
  have hinvNe : 1 / s ≠ 0 := hinvPos.2.symm
  have hinvInv : (1 / s)⁻¹ = s := by
    have hm : (1 / s) * s = 1 := by
      rw [CReal.div_eq_mul_inv, CReal.one_mul, CReal.inv_mul_cancel hsNe]
    have h := congrArg (fun z => (1 / s)⁻¹ * z) hm
    rw [← CReal.mul_assoc, CReal.inv_mul_cancel hinvNe, CReal.one_mul, CReal.mul_one] at h
    exact h.symm
  refine ⟨?_, ?_⟩
  · rw [hsc.1, CReal.div_eq_mul_inv, hinvInv, CReal.div_eq_mul_inv, CReal.mul_assoc,
      CReal.inv_mul_cancel hsNe, CReal.mul_one]
  · rw [hsc.2, CReal.div_eq_mul_inv, CReal.one_mul, hinvInv]

/-- Principal range of `cAsin`: `-pi/2 < cAsin x < pi/2` for all `x`. -/
theorem cAsin_bounds (x : CReal) :
    -(CReal.ofRat (1 / 2) * cPi) < cAsin x ∧ cAsin x < CReal.ofRat (1 / 2) * cPi :=
  rt_cAtan_bounds realRefSpec _

/-- `cAsin` is strictly increasing on `(-1, 1)`. -/
theorem cAsin_strictMono {a b : CReal} (ha : -(1 : CReal) < a) (hab : a < b) (hb : b < 1) :
    cAsin a < cAsin b := by
  have ha1 : a < 1 := c_lt_tr hab hb
  have hb1 : -(1 : CReal) < b := c_lt_tr ha hab
  have hba := cAsin_bounds a
  have hbb := cAsin_bounds b
  have hsa := (cSin_cCos_cAsin ha ha1).1
  have hsb := (cSin_cCos_cAsin hb1 hb).1
  rcases CReal.le_total (cAsin b) (cAsin a) with hle | hge
  · exfalso
    by_cases heq : cAsin b = cAsin a
    · have := congrArg cSin heq; rw [hsa, hsb] at this; exact hab.2 this.symm
    · have hlt := rt_cSin_strictMono_half_pi realRefSpec hbb.1.1 ⟨hle, heq⟩ hba.2.1
      rw [hsa, hsb] at hlt; exact c_not_le_of_lt (c_lt_tr hab hlt) (CReal.le_refl a)
  · refine ⟨hge, fun heq => ?_⟩
    have := congrArg cSin heq; rw [hsa, hsb] at this; exact hab.2 this

/-- `cAsin` is monotone on `(-1, 1)`. -/
theorem cAsin_mono {a b : CReal} (ha : -(1 : CReal) < a) (hab : a ≤ b) (hb : b < 1) :
    cAsin a ≤ cAsin b := by
  by_cases heq : a = b
  · subst heq; exact CReal.le_refl _
  · exact (cAsin_strictMono ha ⟨hab, heq⟩ hb).1

/-- Exact trigonometric inversion for `cAcos`: for `-1 < x < 1`,
`cCos (cAcos x) = x` and `cSin (cAcos x) = cSqrt (1 - x * x)`. -/
theorem cCos_cSin_cAcos {x : CReal} (hlo : -(1 : CReal) < x) (hhi : x < 1) :
    cCos (cAcos x) = x ∧ cSin (cAcos x) = cSqrt (1 - x * x) := by
  unfold cAcos
  have hsh := rt_cSin_cCos_sub_from_half_pi realRefSpec (cAsin x)
  have hsc := cSin_cCos_cAsin hlo hhi
  exact ⟨hsh.2.trans hsc.1, hsh.1.trans hsc.2⟩

/-- Principal range of `cAcos`: `0 < cAcos x < pi` for all `x`. -/
theorem cAcos_bounds (x : CReal) : (0 : CReal) < cAcos x ∧ cAcos x < cPi := by
  have h := cAsin_bounds x
  unfold cAcos
  refine ⟨c_sub_pos h.2, ?_⟩
  have h1 := c_add_lt_l (CReal.ofRat (1 / 2) * cPi) (c_neg_lt_neg h.1)
  rwa [CReal.neg_neg, c_half_add_half, ← CReal.sub_eq_add_neg] at h1

/-- `cAcos` is strictly decreasing on `(-1, 1)`. -/
theorem cAcos_strictAnti {a b : CReal} (ha : -(1 : CReal) < a) (hab : a < b) (hb : b < 1) :
    cAcos b < cAcos a := by
  have h := cAsin_strictMono ha hab hb
  unfold cAcos; exact c_sub_lt_sub_l h

/-- `cAcos` is antitone on `(-1, 1)`. -/
theorem cAcos_anti {a b : CReal} (ha : -(1 : CReal) < a) (hab : a ≤ b) (hb : b < 1) :
    cAcos b ≤ cAcos a := by
  have h := cAsin_mono ha hab hb
  unfold cAcos; exact c_sub_le (CReal.le_refl _) h

/-- **Mean Value Theorem for `cAsin` on `(-1, 1)`**:
directly inverted from `cSin_mvt` via `rt_cSin_strictMono_half_pi` (zero extra bisection!). -/
theorem cAsin_mvt {a b : CReal} (ha : -(1 : CReal) < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ ξ : CReal, a ≤ ξ ∧ ξ ≤ b ∧
      cAsin b - cAsin a = (1 / cSqrt (1 - ξ * ξ)) * (b - a) := by
  have ha1 : a < 1 := c_le_lt hab hb
  have hb1 : -(1 : CReal) < b := c_lt_le ha hab
  have hmono : cAsin a ≤ cAsin b := cAsin_mono ha hab hb
  obtain ⟨θ, hθ1, hθ2, hsinEq⟩ := cSin_mvt hmono
  have hsa := (cSin_cCos_cAsin ha ha1).1
  have hsb := (cSin_cCos_cAsin hb1 hb).1
  rw [hsa, hsb] at hsinEq
  have hba := cAsin_bounds a
  have hbb := cAsin_bounds b
  have hθLo : -(CReal.ofRat (1 / 2) * cPi) < θ := c_lt_le hba.1 hθ1
  have hθHi : θ < CReal.ofRat (1 / 2) * cPi := c_le_lt hθ2 hbb.2
  have hcosPos : (0 : CReal) < cCos θ := cCos_pos_of_open_half_pi hθLo hθHi
  let ξ : CReal := cSin θ
  have haLeξ : a ≤ ξ := by
    rw [← hsa]
    by_cases heq : cAsin a = θ
    · rw [heq]; exact CReal.le_refl _
    · exact (rt_cSin_strictMono_half_pi realRefSpec hba.1.1 ⟨hθ1, heq⟩ hθHi.1).1
  have hξLeb : ξ ≤ b := by
    rw [← hsb]
    by_cases heq : θ = cAsin b
    · dsimp only [ξ]; rw [heq]; exact CReal.le_refl _
    · exact (rt_cSin_strictMono_half_pi realRefSpec hθLo.1 ⟨hθ2, heq⟩ hbb.2.1).1
  have hcosEq : cCos θ = cSqrt (1 - ξ * ξ) := by
    have hpyth := rt_cSin_sq_add_cCos_sq realRefSpec θ
    have hsq : cCos θ * cCos θ = 1 - ξ * ξ := by
      dsimp only [ξ]
      have h := congrArg (· + -(cSin θ * cSin θ)) hpyth
      rw [CReal.add_comm (cSin θ * cSin θ), CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
        ← CReal.sub_eq_add_neg] at h
      exact h
    exact (cSqrt_eq_of_sq_eq hcosPos.1 hsq).symm
  refine ⟨ξ, haLeξ, hξLeb, ?_⟩
  rw [← hcosEq, CReal.div_eq_mul_inv, CReal.one_mul]
  have hcosNe : cCos θ ≠ 0 := hcosPos.2.symm
  have hmul := congrArg (fun z => (cCos θ)⁻¹ * z) hsinEq
  rw [← CReal.mul_assoc, CReal.inv_mul_cancel hcosNe, CReal.one_mul] at hmul
  exact hmul.symm

/-- **Mean Value Theorem for `cAcos` on `(-1, 1)`**: immediate corollary of `cAsin_mvt`. -/
theorem cAcos_mvt {a b : CReal} (ha : -(1 : CReal) < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ ξ : CReal, a ≤ ξ ∧ ξ ≤ b ∧
      cAcos b - cAcos a = (-(1 / cSqrt (1 - ξ * ξ))) * (b - a) := by
  obtain ⟨ξ, h1, h2, heq⟩ := cAsin_mvt ha hab hb
  refine ⟨ξ, h1, h2, ?_⟩
  unfold cAcos
  have hsub : (CReal.ofRat (1 / 2) * cPi - cAsin b) - (CReal.ofRat (1 / 2) * cPi - cAsin a) =
      -(cAsin b - cAsin a) := by
    simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
    rw [show CReal.ofRat (1 / 2) * cPi + -cAsin b + (-(CReal.ofRat (1 / 2) * cPi) + cAsin a) =
      -cAsin b + cAsin a + (CReal.ofRat (1 / 2) * cPi + -(CReal.ofRat (1 / 2) * cPi)) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero]
  rw [hsub, heq, CReal.neg_mul]

end

/-! ## 4. Exact 2-Point Trig Slopes & `KrawIv` Chain-Rule Interval-Slope Enclosures -/

private theorem c_flip_mvt {y1 y2 d x1 x2 : CReal} (h : y1 - y2 = d * (x1 - x2)) :
    y2 - y1 = d * (x2 - x1) := by
  have h1 := congrArg Neg.neg h
  rwa [c_neg_sub, ← CReal.mul_neg, c_neg_sub] at h1

public section

theorem slopeSin_diag (a : CReal) : slopeSin a a = cCos a := by
  unfold slopeSin; simp

theorem slopeCos_diag (a : CReal) : slopeCos a a = -cSin a := by
  unfold slopeCos; simp

theorem slopeAsin_diag (a : CReal) : slopeAsin a a = 1 / cSqrt (1 - a * a) := by
  unfold slopeAsin; simp

theorem slopeAcos_diag (a : CReal) : slopeAcos a a = -(1 / cSqrt (1 - a * a)) := by
  unfold slopeAcos; simp

theorem slopeSin_identity (a b : CReal) : cSin b - cSin a = slopeSin a b * (b - a) := by
  unfold slopeSin
  by_cases h : a = b
  · subst h; simp [CReal.sub_self, CReal.mul_zero]
  · simp only [h, ↓reduceIte]
    have hne : b - a ≠ 0 := fun h0 => h (CReal.sub_eq_zero_iff.mp h0).symm
    rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hne, CReal.mul_one]

theorem slopeCos_identity (a b : CReal) : cCos b - cCos a = slopeCos a b * (b - a) := by
  unfold slopeCos
  by_cases h : a = b
  · subst h; simp [CReal.sub_self, CReal.mul_zero]
  · simp only [h, ↓reduceIte]
    have hne : b - a ≠ 0 := fun h0 => h (CReal.sub_eq_zero_iff.mp h0).symm
    rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hne, CReal.mul_one]

theorem slopeAsin_identity (a b : CReal) : cAsin b - cAsin a = slopeAsin a b * (b - a) := by
  unfold slopeAsin
  by_cases h : a = b
  · subst h; simp [CReal.sub_self, CReal.mul_zero]
  · simp only [h, ↓reduceIte]
    have hne : b - a ≠ 0 := fun h0 => h (CReal.sub_eq_zero_iff.mp h0).symm
    rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hne, CReal.mul_one]

theorem slopeAcos_identity (a b : CReal) : cAcos b - cAcos a = slopeAcos a b * (b - a) := by
  unfold slopeAcos
  by_cases h : a = b
  · subst h; simp [CReal.sub_self, CReal.mul_zero]
  · simp only [h, ↓reduceIte]
    have hne : b - a ≠ 0 := fun h0 => h (CReal.sub_eq_zero_iff.mp h0).symm
    rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hne, CReal.mul_one]

theorem cSin_mvt_inIv {a b : CReal} {uIv : KrawIv}
    (ha : CReal.inIv a uIv) (hb : CReal.inIv b uIv) :
    ∃ ξ : CReal, CReal.inIv ξ uIv ∧ cSin b - cSin a = cCos ξ * (b - a) := by
  rcases CReal.le_total a b with hab | hba
  · obtain ⟨ξ, h1, h2, heq⟩ := cSin_mvt hab
    exact ⟨ξ, ⟨CReal.le_trans ha.1 h1, CReal.le_trans h2 hb.2⟩, heq⟩
  · obtain ⟨ξ, h1, h2, heq⟩ := cSin_mvt hba
    exact ⟨ξ, ⟨CReal.le_trans hb.1 h1, CReal.le_trans h2 ha.2⟩, c_flip_mvt heq⟩

theorem cCos_mvt_inIv {a b : CReal} {uIv : KrawIv}
    (ha : CReal.inIv a uIv) (hb : CReal.inIv b uIv) :
    ∃ ξ : CReal, CReal.inIv ξ uIv ∧ cCos b - cCos a = (-cSin ξ) * (b - a) := by
  rcases CReal.le_total a b with hab | hba
  · obtain ⟨ξ, h1, h2, heq⟩ := cCos_mvt hab
    exact ⟨ξ, ⟨CReal.le_trans ha.1 h1, CReal.le_trans h2 hb.2⟩, heq⟩
  · obtain ⟨ξ, h1, h2, heq⟩ := cCos_mvt hba
    exact ⟨ξ, ⟨CReal.le_trans hb.1 h1, CReal.le_trans h2 ha.2⟩, c_flip_mvt heq⟩

theorem cAsin_mvt_inIv {a b : CReal} {uIv : KrawIv}
    (hLo : (-1 : Rat) < uIv.lo) (hHi : uIv.hi < 1)
    (ha : CReal.inIv a uIv) (hb : CReal.inIv b uIv) :
    ∃ ξ : CReal, CReal.inIv ξ uIv ∧
      cAsin b - cAsin a = (1 / cSqrt (1 - ξ * ξ)) * (b - a) := by
  have hm1 : -(1 : CReal) < CReal.ofRat uIv.lo := by
    have := (CReal.ofRat_lt_iff (-1) uIv.lo).mpr hLo
    rwa [CReal.ofRat_neg, CReal.ofRat_one] at this
  have hp1 : CReal.ofRat uIv.hi < 1 := by
    have := (CReal.ofRat_lt_iff uIv.hi 1).mpr hHi
    rwa [CReal.ofRat_one] at this
  rcases CReal.le_total a b with hab | hba
  · obtain ⟨ξ, h1, h2, heq⟩ := cAsin_mvt (c_lt_le hm1 ha.1) hab (c_le_lt hb.2 hp1)
    exact ⟨ξ, ⟨CReal.le_trans ha.1 h1, CReal.le_trans h2 hb.2⟩, heq⟩
  · obtain ⟨ξ, h1, h2, heq⟩ := cAsin_mvt (c_lt_le hm1 hb.1) hba (c_le_lt ha.2 hp1)
    exact ⟨ξ, ⟨CReal.le_trans hb.1 h1, CReal.le_trans h2 ha.2⟩, c_flip_mvt heq⟩

theorem cAcos_mvt_inIv {a b : CReal} {uIv : KrawIv}
    (hLo : (-1 : Rat) < uIv.lo) (hHi : uIv.hi < 1)
    (ha : CReal.inIv a uIv) (hb : CReal.inIv b uIv) :
    ∃ ξ : CReal, CReal.inIv ξ uIv ∧
      cAcos b - cAcos a = (-(1 / cSqrt (1 - ξ * ξ))) * (b - a) := by
  obtain ⟨ξ, hξ, heq⟩ := cAsin_mvt_inIv hLo hHi ha hb
  refine ⟨ξ, hξ, ?_⟩
  unfold cAcos
  have hsub : (CReal.ofRat (1 / 2) * cPi - cAsin b) - (CReal.ofRat (1 / 2) * cPi - cAsin a) =
      -(cAsin b - cAsin a) := by
    simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
    rw [show CReal.ofRat (1 / 2) * cPi + -cAsin b + (-(CReal.ofRat (1 / 2) * cPi) + cAsin a) =
      -cAsin b + cAsin a + (CReal.ofRat (1 / 2) * cPi + -(CReal.ofRat (1 / 2) * cPi)) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero]
  rw [hsub, heq, CReal.neg_mul]

/-- Interval-slope enclosure soundness for `SIN`. -/
theorem slopeSin_inIv {a b : CReal} {uIv cosIv : KrawIv}
    (ha : CReal.inIv a uIv) (hb : CReal.inIv b uIv)
    (hCos : ∀ t : CReal, CReal.inIv t uIv → CReal.inIv (cCos t) cosIv) :
    CReal.inIv (slopeSin a b) cosIv := by
  unfold slopeSin
  by_cases h : a = b
  · subst h; simp only [↓reduceIte]; exact hCos a ha
  · simp only [h, ↓reduceIte]
    obtain ⟨ξ, hξ, heq⟩ := cSin_mvt_inIv ha hb
    have hne : b - a ≠ 0 := fun h0 => h (CReal.sub_eq_zero_iff.mp h0).symm
    have hdiv : (cSin b - cSin a) / (b - a) = cCos ξ := by
      rw [heq, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one]
    rw [hdiv]; exact hCos ξ hξ

/-- Interval-slope enclosure soundness for `COS`. -/
theorem slopeCos_inIv {a b : CReal} {uIv sinIv : KrawIv}
    (ha : CReal.inIv a uIv) (hb : CReal.inIv b uIv)
    (hSin : ∀ t : CReal, CReal.inIv t uIv → CReal.inIv (cSin t) sinIv) :
    CReal.inIv (slopeCos a b) sinIv.neg := by
  unfold slopeCos
  by_cases h : a = b
  · subst h; simp only [↓reduceIte]; exact CReal.inIv_neg (hSin a ha)
  · simp only [h, ↓reduceIte]
    obtain ⟨ξ, hξ, heq⟩ := cCos_mvt_inIv ha hb
    have hne : b - a ≠ 0 := fun h0 => h (CReal.sub_eq_zero_iff.mp h0).symm
    have hdiv : (cCos b - cCos a) / (b - a) = -cSin ξ := by
      rw [heq, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one]
    rw [hdiv]; exact CReal.inIv_neg (hSin ξ hξ)

/-- Interval-slope enclosure soundness for `ASIN` on `uIv ⊂ (-1, 1)`. -/
theorem slopeAsin_inIv {a b : CReal} {uIv derivIv : KrawIv}
    (hLo : (-1 : Rat) < uIv.lo) (hHi : uIv.hi < 1)
    (ha : CReal.inIv a uIv) (hb : CReal.inIv b uIv)
    (hDer : ∀ t : CReal, CReal.inIv t uIv → CReal.inIv (1 / cSqrt (1 - t * t)) derivIv) :
    CReal.inIv (slopeAsin a b) derivIv := by
  unfold slopeAsin
  by_cases h : a = b
  · subst h; simp only [↓reduceIte]; exact hDer a ha
  · simp only [h, ↓reduceIte]
    obtain ⟨ξ, hξ, heq⟩ := cAsin_mvt_inIv hLo hHi ha hb
    have hne : b - a ≠ 0 := fun h0 => h (CReal.sub_eq_zero_iff.mp h0).symm
    have hdiv : (cAsin b - cAsin a) / (b - a) = 1 / cSqrt (1 - ξ * ξ) := by
      rw [heq, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one]
    rw [hdiv]; exact hDer ξ hξ

/-- Interval-slope enclosure soundness for `ACOS` on `uIv ⊂ (-1, 1)`. -/
theorem slopeAcos_inIv {a b : CReal} {uIv derivIv : KrawIv}
    (hLo : (-1 : Rat) < uIv.lo) (hHi : uIv.hi < 1)
    (ha : CReal.inIv a uIv) (hb : CReal.inIv b uIv)
    (hDer : ∀ t : CReal, CReal.inIv t uIv → CReal.inIv (1 / cSqrt (1 - t * t)) derivIv) :
    CReal.inIv (slopeAcos a b) derivIv.neg := by
  unfold slopeAcos
  by_cases h : a = b
  · subst h; simp only [↓reduceIte]; exact CReal.inIv_neg (hDer a ha)
  · simp only [h, ↓reduceIte]
    obtain ⟨ξ, hξ, heq⟩ := cAcos_mvt_inIv hLo hHi ha hb
    have hne : b - a ≠ 0 := fun h0 => h (CReal.sub_eq_zero_iff.mp h0).symm
    have hdiv : (cAcos b - cAcos a) / (b - a) = -(1 / cSqrt (1 - ξ * ξ)) := by
      rw [heq, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one]
    rw [hdiv]; exact CReal.inIv_neg (hDer ξ hξ)

theorem slopeSin_chain_inIv {u u' su : CReal} {uIv cosIv suIv outIv : KrawIv}
    (hu : CReal.inIv u uIv) (hu' : CReal.inIv u' uIv) (hsu : CReal.inIv su suIv)
    (hCos : ∀ t : CReal, CReal.inIv t uIv → CReal.inIv (cCos t) cosIv)
    (hSub : KrawIv.subIv (cosIv.mul suIv) outIv) :
    CReal.inIv (slopeSin u u' * su) outIv :=
  CReal.inIv_widen (CReal.inIv_mul (slopeSin_inIv hu hu' hCos) hsu) hSub

theorem slopeCos_chain_inIv {u u' su : CReal} {uIv sinIv suIv outIv : KrawIv}
    (hu : CReal.inIv u uIv) (hu' : CReal.inIv u' uIv) (hsu : CReal.inIv su suIv)
    (hSin : ∀ t : CReal, CReal.inIv t uIv → CReal.inIv (cSin t) sinIv)
    (hSub : KrawIv.subIv (sinIv.neg.mul suIv) outIv) :
    CReal.inIv (slopeCos u u' * su) outIv :=
  CReal.inIv_widen (CReal.inIv_mul (slopeCos_inIv hu hu' hSin) hsu) hSub

theorem slopeAsin_chain_inIv {u u' su : CReal} {uIv derivIv suIv outIv : KrawIv}
    (hLo : (-1 : Rat) < uIv.lo) (hHi : uIv.hi < 1)
    (hu : CReal.inIv u uIv) (hu' : CReal.inIv u' uIv) (hsu : CReal.inIv su suIv)
    (hDer : ∀ t : CReal, CReal.inIv t uIv → CReal.inIv (1 / cSqrt (1 - t * t)) derivIv)
    (hSub : KrawIv.subIv (derivIv.mul suIv) outIv) :
    CReal.inIv (slopeAsin u u' * su) outIv :=
  CReal.inIv_widen (CReal.inIv_mul (slopeAsin_inIv hLo hHi hu hu' hDer) hsu) hSub

theorem slopeAcos_chain_inIv {u u' su : CReal} {uIv derivIv suIv outIv : KrawIv}
    (hLo : (-1 : Rat) < uIv.lo) (hHi : uIv.hi < 1)
    (hu : CReal.inIv u uIv) (hu' : CReal.inIv u' uIv) (hsu : CReal.inIv su suIv)
    (hDer : ∀ t : CReal, CReal.inIv t uIv → CReal.inIv (1 / cSqrt (1 - t * t)) derivIv)
    (hSub : KrawIv.subIv (derivIv.neg.mul suIv) outIv) :
    CReal.inIv (slopeAcos u u' * su) outIv :=
  CReal.inIv_widen (CReal.inIv_mul (slopeAcos_inIv hLo hHi hu hu' hDer) hsu) hSub

end

/-! ## 5. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 cSin_lip_one
#assert_std3 cCos_lip_one
#assert_std3 cSin_quad_deriv
#assert_std3 cCos_quad_deriv
#assert_std3 cReal_ivt_lip
#assert_std3 cReal_mvt_of_quad_deriv
#assert_std3 cSin_mvt
#assert_std3 cCos_mvt
#assert_std3 cAsin_denom_pos
#assert_std3 cSin_cCos_cAsin
#assert_std3 cAsin_bounds
#assert_std3 cAsin_strictMono
#assert_std3 cAsin_mono
#assert_std3 cCos_cSin_cAcos
#assert_std3 cAcos_bounds
#assert_std3 cAcos_strictAnti
#assert_std3 cAcos_anti
#assert_std3 cAsin_mvt
#assert_std3 cAcos_mvt
#assert_std3 slopeSin_diag
#assert_std3 slopeCos_diag
#assert_std3 slopeAsin_diag
#assert_std3 slopeAcos_diag
#assert_std3 slopeSin_identity
#assert_std3 slopeCos_identity
#assert_std3 slopeAsin_identity
#assert_std3 slopeAcos_identity
#assert_std3 cSin_mvt_inIv
#assert_std3 cCos_mvt_inIv
#assert_std3 cAsin_mvt_inIv
#assert_std3 cAcos_mvt_inIv
#assert_std3 slopeSin_inIv
#assert_std3 slopeCos_inIv
#assert_std3 slopeAsin_inIv
#assert_std3 slopeAcos_inIv
#assert_std3 slopeSin_chain_inIv
#assert_std3 slopeCos_chain_inIv
#assert_std3 slopeAsin_chain_inIv
#assert_std3 slopeAcos_chain_inIv

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs
