/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.NurbsSsi
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiMath
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiPatchMath
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiKrawczykIvMath
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Constructive Krawczyk Uniqueness & Transversality (`NurbsSsiKrawczykMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` `maxHeartbeats`) constructive Banach fixed-point
proof for Export 7 (`brep_nurbs_ray_patch_krawczyk_cert`):
* `nurbs_ray_krawczyk_unique_root` — when `nurbsSsiRayKrawczyk` returns `UNIQUE_HIT`, there
  exists a **unique** transverse ray–patch intersection `(u*, v*, t*) ∈ box` in `CReal³` with
  `t* > 0`, `S(u*, v*) = R(t*)`, and `det(J(u*, v*, t*)) ≠ 0`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Ordered-Field & `Rat` / `RegSeq` Helpers -/

private noncomputable def nskPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * nskPowNC x n

private noncomputable def nskZPowNC (x : CReal) : Int → CReal
  | .ofNat n => nskPowNC x n
  | .negSucc n => (nskPowNC x (n + 1))⁻¹

private theorem nsk_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem nsk_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h1 : a⁻¹ * (a⁻¹)⁻¹ = 1 := CReal.mul_inv_cancel hne
    have h2 : a * (a⁻¹ * (a⁻¹)⁻¹) = a * 1 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem nsk_zpow_neg (a : CReal) (n : Int) :
    nskZPowNC a (-n) = (nskZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact nsk_inv_one.symm | succ _ => rfl
  | negSucc j => exact (nsk_inv_inv (nskPowNC a (j + 1))).symm

private noncomputable local instance : Pow CReal Nat := ⟨nskPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨nskZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (nskPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  ofNat_eq_natCast _ := rfl
  zsmul_natCast_eq_nsmul n a := by
    change CReal.ofRat ((n : Int) : Rat) * a = CReal.ofRat (n : Rat) * a; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  intCast_ofNat _ := rfl
  zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero; mul_inv_cancel := CReal.mul_inv_cancel
  div_eq_mul_inv := CReal.div_eq_mul_inv; zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (nskPowNC a n)
  zpow_neg := nsk_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private theorem nsk_ofI_add (a b : Int) :
    nurbsSsiCRealOfInt (a + b) = nurbsSsiCRealOfInt a + nurbsSsiCRealOfInt b := by
  unfold nurbsSsiCRealOfInt; rw [← CReal.ofRat_add, Rat.intCast_add]
private theorem nsk_ofI_sub (a b : Int) :
    nurbsSsiCRealOfInt (a - b) = nurbsSsiCRealOfInt a - nurbsSsiCRealOfInt b := by
  unfold nurbsSsiCRealOfInt; rw [← CReal.ofRat_sub, Rat.intCast_sub]
private theorem nsk_ofI_mul (a b : Int) :
    nurbsSsiCRealOfInt (a * b) = nurbsSsiCRealOfInt a * nurbsSsiCRealOfInt b := by
  unfold nurbsSsiCRealOfInt; rw [← CReal.ofRat_mul, Rat.intCast_mul]
private theorem nsk_ofI_neg (a : Int) :
    nurbsSsiCRealOfInt (-a) = -nurbsSsiCRealOfInt a := by
  unfold nurbsSsiCRealOfInt; rw [← CReal.ofRat_neg, Rat.intCast_neg]
private theorem nsk_ofI_le {a b : Int} (h : a ≤ b) :
    nurbsSsiCRealOfInt a ≤ nurbsSsiCRealOfInt b :=
  (CReal.ofRat_le_iff _ _).mpr (Rat.intCast_le_intCast.mpr h)
private theorem nsk_ofI_lt {a b : Int} (h : a < b) :
    nurbsSsiCRealOfInt a < nurbsSsiCRealOfInt b :=
  ⟨nsk_ofI_le (Int.le_of_lt h), fun heq => by
    have hq := CReal.ofRat_inj.mp heq
    have hi : a = b := by have := congrArg Rat.num hq; simpa using this
    omega⟩
private theorem nsk_ofI_pos {a : Int} (h : 0 < a) : (0 : CReal) < nurbsSsiCRealOfInt a :=
  nsk_ofI_lt h
private theorem nsk_ofI_ne_zero {a : Int} (h : a ≠ 0) : nurbsSsiCRealOfInt a ≠ 0 := fun hz => by
  have hq := CReal.ofRat_inj.mp hz
  have hi : a = 0 := by have := congrArg Rat.num hq; simpa using this
  exact h hi
private theorem nsk_ofRat_div (p q : Rat) :
    CReal.ofRat (p / q) = CReal.ofRat p / CReal.ofRat q := by
  by_cases hq : q = 0
  · subst hq
    have h0 : p / (0 : Rat) = 0 := by simp [Rat.div_def]
    rw [h0, CReal.div_eq_mul_inv, show CReal.ofRat 0 = (0 : CReal) from rfl,
      CReal.inv_zero, CReal.mul_zero]
  · have hqNe : CReal.ofRat q ≠ 0 := fun z => hq (CReal.ofRat_inj.mp z)
    have h1 : CReal.ofRat (p / q) * CReal.ofRat q = CReal.ofRat p := by
      rw [← CReal.ofRat_mul, Rat.div_mul_cancel hq]
    grind
private theorem nsk_inv_pos {b : CReal} (hb : (0 : CReal) < b) : (0 : CReal) < b⁻¹ := by
  have h1 : b * b⁻¹ = 1 := CReal.mul_inv_cancel hb.2.symm
  rcases CReal.le_total 0 b⁻¹ with hnn | hnp
  · exact ⟨hnn, fun h0 => by rw [← h0, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm⟩
  · have hle := CReal.mul_le_mul_of_nonneg_left hnp hb.1
    rw [h1, CReal.mul_zero] at hle
    have h01 : (0 : CReal) < 1 := nsk_ofI_pos (by decide)
    exact absurd (CReal.le_antisymm h01.1 hle) h01.2
private theorem nsk_mul_eq_zero_left {a b : CReal} (hm : a * b = 0) (hb : b ≠ 0) : a = 0 := by
  rcases CReal.mul_eq_zero_iff.mp hm with ha | hb0
  · exact ha
  · exact absurd hb0 hb
private theorem nsk_mul_lt_l {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by grind
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba).symm
private theorem nsk_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)
private theorem nsk_sub_le_sub {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; exact nsk_add_le h1 (CReal.neg_le_neg h2)
private theorem nsk_lt_of_lt_of_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun heq => h1.2 (CReal.le_antisymm h1.1 (heq ▸ h2))⟩
private theorem nsk_mul_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b) :
    (0 : CReal) ≤ a * b := by
  have := CReal.mul_le_mul_of_nonneg_left hb ha; rwa [CReal.mul_zero] at this
private theorem nsk_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b :=
  ⟨nsk_mul_nonneg ha.1 hb.1, fun hz => by
    rcases CReal.mul_eq_zero_iff.mp hz.symm with h0 | h0
    · exact ha.2 h0.symm
    · exact hb.2 h0.symm⟩
private theorem nsk_div_le_div {a b c : CReal} (hc : (0 : CReal) < c) (h : a ≤ b) :
    a / c ≤ b / c := by
  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
  exact CReal.mul_le_mul_of_nonneg_right h (nsk_inv_pos hc).1
private theorem nsk_mul_le_mul {a b c d : CReal} (ha : (0 : CReal) ≤ a) (hc : (0 : CReal) ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hcd ha)
    (CReal.mul_le_mul_of_nonneg_right hab (CReal.le_trans hc hcd))
private theorem nsk_div_lt_of_lt_mul {a b c : CReal} (hb : (0 : CReal) < b) (h : a < c * b) :
    a / b < c := by
  have hle := (cReal_div_le_iff hb).mpr h.1
  refine ⟨hle, fun heq => h.2 ?_⟩; have hbn : b ≠ 0 := hb.2.symm; grind
private theorem nsk_lt_div_of_mul_lt {a b c : CReal} (hb : (0 : CReal) < b) (h : c * b < a) :
    c < a / b := by
  have hle := (cReal_le_div_iff hb).mpr h.1
  refine ⟨hle, fun heq => h.2 ?_⟩; have hbn : b ≠ 0 := hb.2.symm; grind

private theorem nsk_nonneg_of_neg_le {A : CReal} (h : -A ≤ A) : (0 : CReal) ≤ A := by
  have h2p : (0 : CReal) < 2 := nsk_ofI_pos (by decide)
  have hsub := CReal.sub_nonneg_iff.mpr h
  have hEq : A - -A = 2 * A := by grind
  rw [hEq] at hsub
  have hdiv := (cReal_le_div_iff h2p).mpr (by rw [CReal.zero_mul]; exact hsub)
  have h2ne : (2 : CReal) ≠ 0 := h2p.2.symm
  have hEq2 : 2 * A / 2 = A := by grind
  rwa [hEq2] at hdiv

private theorem nsk_abs_mul_le {a x A X : CReal}
    (ha1 : -A ≤ a) (ha2 : a ≤ A) (hx1 : -X ≤ x) (hx2 : x ≤ X) :
    -(A * X) ≤ a * x ∧ a * x ≤ A * X := by
  have hAnn := nsk_nonneg_of_neg_le (CReal.le_trans ha1 ha2)
  have hXnn := nsk_nonneg_of_neg_le (CReal.le_trans hx1 hx2)
  have hAXnn := nsk_mul_nonneg hAnn hXnn
  have hnegAX : -(A * X) ≤ 0 := by have := CReal.neg_le_neg hAXnn; rwa [CReal.neg_zero] at this
  rcases CReal.le_total 0 a with ha0 | ha0 <;> rcases CReal.le_total 0 x with hx0 | hx0
  · exact ⟨CReal.le_trans hnegAX (nsk_mul_nonneg ha0 hx0), nsk_mul_le_mul ha0 hx0 ha2 hx2⟩
  · have hnx0 : (0 : CReal) ≤ -x := by have := CReal.neg_le_neg hx0; rwa [CReal.neg_zero] at this
    have hnxX : -x ≤ X := by have := CReal.neg_le_neg hx1; rwa [CReal.neg_neg] at this
    have hm := nsk_mul_le_mul ha0 hnx0 ha2 hnxX
    have hnn := nsk_mul_nonneg ha0 hnx0
    have hEq : -(a * -x) = a * x := by grind
    exact ⟨hEq ▸ CReal.neg_le_neg hm,
      CReal.le_trans (hEq ▸ by have := CReal.neg_le_neg hnn; rwa [CReal.neg_zero] at this) hAXnn⟩
  · have hna0 : (0 : CReal) ≤ -a := by have := CReal.neg_le_neg ha0; rwa [CReal.neg_zero] at this
    have hnaA : -a ≤ A := by have := CReal.neg_le_neg ha1; rwa [CReal.neg_neg] at this
    have hm := nsk_mul_le_mul hna0 hx0 hnaA hx2
    have hnn := nsk_mul_nonneg hna0 hx0
    have hEq : -(-a * x) = a * x := by grind
    exact ⟨hEq ▸ CReal.neg_le_neg hm,
      CReal.le_trans (hEq ▸ by have := CReal.neg_le_neg hnn; rwa [CReal.neg_zero] at this) hAXnn⟩
  · have hna0 : (0 : CReal) ≤ -a := by have := CReal.neg_le_neg ha0; rwa [CReal.neg_zero] at this
    have hnaA : -a ≤ A := by have := CReal.neg_le_neg ha1; rwa [CReal.neg_neg] at this
    have hnx0 : (0 : CReal) ≤ -x := by have := CReal.neg_le_neg hx0; rwa [CReal.neg_zero] at this
    have hnxX : -x ≤ X := by have := CReal.neg_le_neg hx1; rwa [CReal.neg_neg] at this
    have hm := nsk_mul_le_mul hna0 hnx0 hnaA hnxX
    have hnn := nsk_mul_nonneg hna0 hnx0
    have hEq : (-a) * (-x) = a * x := by grind
    exact ⟨CReal.le_trans hnegAX (hEq ▸ hnn), hEq ▸ hm⟩

private theorem nsk_rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

private theorem nsk_rat_pow_nonneg {q : Rat} (hq : 0 ≤ q) (k : Nat) : 0 ≤ q ^ k := by
  induction k with
  | zero => simp only [Rat.pow_zero]; decide
  | succ k ih =>
    have h1 : q ^ (k + 1) = q ^ k * q := Rat.pow_succ q k
    rw [h1]; exact Rat.mul_nonneg ih hq

private theorem nsk_rat_abs_le_iff (a b : Rat) : a.abs ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  have hdef : a.abs = if 0 ≤ a then a else -a := rfl
  rw [hdef]
  by_cases ha : 0 ≤ a
  · simp only [ha, ↓reduceIte]
    constructor
    · intro h
      have hb0 : 0 ≤ b := Rat.le_trans ha h
      exact ⟨Rat.le_trans (by have := Rat.neg_le_neg hb0; rwa [Rat.neg_zero] at this) ha, h⟩
    · intro ⟨_, h2⟩; exact h2
  · simp only [ha, ↓reduceIte]
    have haLt : a < 0 := Rat.not_le.mp ha
    constructor
    · intro h
      have h1 : -b ≤ a := by have := Rat.neg_le_neg h; rwa [Rat.neg_neg] at this
      have hb0 : 0 ≤ b := Rat.le_trans (Rat.le_of_lt (by
        have := Rat.neg_lt_neg haLt; rwa [Rat.neg_zero] at this)) h
      exact ⟨h1, Rat.le_trans (Rat.le_of_lt haLt) hb0⟩
    · intro ⟨h1, _⟩; have := Rat.neg_le_neg h1; rwa [Rat.neg_neg] at this

private theorem nsk_rat_pow_add (q : Rat) (m n : Nat) : q ^ (m + n) = q ^ m * q ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ k ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

private theorem nsk_rat_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem nsk_rat_abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  have ha := (nsk_rat_abs_le_iff a a.abs).mp Rat.le_refl
  have hb := (nsk_rat_abs_le_iff b b.abs).mp Rat.le_refl
  rw [nsk_rat_abs_le_iff]
  exact ⟨by rw [Rat.neg_add]; exact nsk_rat_add_le ha.1 hb.1, nsk_rat_add_le ha.2 hb.2⟩

private theorem nsk_rat_pow_decay {sm : Nat} (hsm : 1 ≤ sm) {q : Rat}
    (hq0 : 0 ≤ q) (hq1 : q ≤ ((sm - 1 : Nat) : Rat) / (sm : Rat)) (k : Nat) :
    (((sm + k : Nat) : Rat) / (sm : Rat)) * q ^ k ≤ 1 := by
  have hsmPos : (0 : Rat) < (sm : Rat) := by
    have : ((0 : Nat) : Rat) < (sm : Rat) := Rat.natCast_lt_natCast.mpr (by omega)
    simpa using this
  have hsmNe : (sm : Rat) ≠ 0 := Rat.ne_of_gt hsmPos
  induction k with
  | zero =>
    simp only [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
    rw [Rat.div_def, Rat.mul_inv_cancel _ hsmNe]; exact Rat.le_refl
  | succ k ih =>
    have hpowNn := nsk_rat_pow_nonneg hq0 k
    have hstep : (((sm + (k + 1) : Nat) : Rat) / (sm : Rat)) * q ≤
        (((sm + k : Nat) : Rat) / (sm : Rat)) := by
      have h1 : (((sm + (k + 1) : Nat) : Rat) / (sm : Rat)) * q ≤
          (((sm + (k + 1) : Nat) : Rat) / (sm : Rat)) * (((sm - 1 : Nat) : Rat) / (sm : Rat)) := by
        rw [← CReal.ofRat_le_iff, CReal.ofRat_mul, CReal.ofRat_mul]
        exact CReal.mul_le_mul_of_nonneg_left ((CReal.ofRat_le_iff _ _).mpr hq1)
          ((CReal.ofRat_le_iff 0 _).mpr (nsk_rat_div_nonneg Rat.natCast_nonneg hsmPos))
      refine Rat.le_trans h1 ?_
      rw [← CReal.ofRat_le_iff]
      simp only [CReal.ofRat_mul, nsk_ofRat_div]
      have hsmC : (0 : CReal) < CReal.ofRat (sm : Rat) := cReal_ofRat_lt_iff.mpr hsmPos
      have hsmCNe : CReal.ofRat (sm : Rat) ≠ 0 := hsmC.2.symm
      have hnat : (sm + (k + 1)) * (sm - 1) ≤ (sm + k) * sm := by
        have hsm1 : sm - 1 + 1 = sm := by omega
        have h1' : (sm + (k + 1)) * (sm - 1) = (sm + k) * (sm - 1) + (sm - 1) := by
          rw [show sm + (k + 1) = (sm + k) + 1 by omega, Nat.add_mul, Nat.one_mul]
        have h2' : (sm + k) * sm = (sm + k) * (sm - 1) + (sm + k) := by
          calc (sm + k) * sm = (sm + k) * (sm - 1 + 1) := by rw [hsm1]
            _ = (sm + k) * (sm - 1) + (sm + k) := by rw [Nat.mul_add, Nat.mul_one]
        omega
      have hC : CReal.ofRat ((sm + (k + 1) : Nat) : Rat) * CReal.ofRat ((sm - 1 : Nat) : Rat) ≤
          CReal.ofRat ((sm + k : Nat) : Rat) * CReal.ofRat (sm : Rat) := by
        rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, CReal.ofRat_le_iff,
          ← Rat.natCast_mul, ← Rat.natCast_mul]
        exact Rat.natCast_le_natCast.mpr hnat
      have hdiv := nsk_div_le_div (nsk_mul_pos hsmC hsmC) hC
      have hL : CReal.ofRat ((sm + (k + 1) : Nat) : Rat) * CReal.ofRat ((sm - 1 : Nat) : Rat) /
          (CReal.ofRat (sm : Rat) * CReal.ofRat (sm : Rat)) =
          CReal.ofRat ((sm + (k + 1) : Nat) : Rat) / CReal.ofRat (sm : Rat) *
          (CReal.ofRat ((sm - 1 : Nat) : Rat) / CReal.ofRat (sm : Rat)) := by grind
      have hR : CReal.ofRat ((sm + k : Nat) : Rat) * CReal.ofRat (sm : Rat) /
          (CReal.ofRat (sm : Rat) * CReal.ofRat (sm : Rat)) =
          CReal.ofRat ((sm + k : Nat) : Rat) / CReal.ofRat (sm : Rat) := by grind
      rwa [hL, hR] at hdiv
    have hpowSucc : q ^ (k + 1) = q ^ k * q := Rat.pow_succ q k
    have hAssoc : (((sm + (k + 1) : Nat) : Rat) / (sm : Rat)) * q ^ (k + 1) =
        ((((sm + (k + 1) : Nat) : Rat) / (sm : Rat)) * q) * q ^ k := by
      rw [hpowSucc]; apply CReal.ofRat_inj.mp; simp only [CReal.ofRat_mul]; grind
    rw [hAssoc]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hstep hpowNn) ih

private theorem nsk_creal_abs_max3 (a b c : CReal) :
    ∃ δ : CReal, (0 : CReal) ≤ δ ∧
      (-δ ≤ a ∧ a ≤ δ) ∧ (-δ ≤ b ∧ b ≤ δ) ∧ (-δ ≤ c ∧ c ≤ δ) ∧
      (δ = a ∨ δ = -a ∨ δ = b ∨ δ = -b ∨ δ = c ∨ δ = -c) := by
  have h1 (x : CReal) : ∃ ax : CReal, (0 : CReal) ≤ ax ∧ -ax ≤ x ∧ x ≤ ax ∧ (ax = x ∨ ax = -x) := by
    rcases CReal.le_total 0 x with h | h
    · exact ⟨x, h, CReal.le_trans (by have := CReal.neg_le_neg h; rwa [CReal.neg_zero] at this) h,
        CReal.le_refl x, Or.inl rfl⟩
    · have hn : (0 : CReal) ≤ -x := by have := CReal.neg_le_neg h; rwa [CReal.neg_zero] at this
      exact ⟨-x, hn, by rw [CReal.neg_neg]; exact CReal.le_refl x, CReal.le_trans h hn, Or.inr rfl⟩
  have ⟨aa, ha0, ha1, ha2, hae⟩ := h1 a
  have ⟨ab, hb0, hb1, hb2, hbe⟩ := h1 b
  have ⟨ac, hc0, hc1, hc2, hce⟩ := h1 c
  rcases CReal.le_total aa ab with hab | hba
  · rcases CReal.le_total ab ac with hbc | hcb
    · refine ⟨ac, hc0, ⟨CReal.le_trans (CReal.neg_le_neg (CReal.le_trans hab hbc)) ha1,
        CReal.le_trans ha2 (CReal.le_trans hab hbc)⟩,
        ⟨CReal.le_trans (CReal.neg_le_neg hbc) hb1, CReal.le_trans hb2 hbc⟩, ⟨hc1, hc2⟩, ?_⟩
      rcases hce with rfl | rfl <;> simp
    · refine ⟨ab, hb0, ⟨CReal.le_trans (CReal.neg_le_neg hab) ha1, CReal.le_trans ha2 hab⟩,
        ⟨hb1, hb2⟩, ⟨CReal.le_trans (CReal.neg_le_neg hcb) hc1, CReal.le_trans hc2 hcb⟩, ?_⟩
      rcases hbe with rfl | rfl <;> simp
  · rcases CReal.le_total aa ac with hac | hca
    · refine ⟨ac, hc0, ⟨CReal.le_trans (CReal.neg_le_neg hac) ha1, CReal.le_trans ha2 hac⟩,
        ⟨CReal.le_trans (CReal.neg_le_neg (CReal.le_trans hba hac)) hb1,
          CReal.le_trans hb2 (CReal.le_trans hba hac)⟩, ⟨hc1, hc2⟩, ?_⟩
      rcases hce with rfl | rfl <;> simp
    · refine ⟨aa, ha0, ⟨ha1, ha2⟩,
        ⟨CReal.le_trans (CReal.neg_le_neg hba) hb1, CReal.le_trans hb2 hba⟩,
        ⟨CReal.le_trans (CReal.neg_le_neg hca) hc1, CReal.le_trans hc2 hca⟩, ?_⟩
      rcases hae with rfl | rfl <;> simp

private theorem nsk_twoPowInv_nonneg (n : Nat) : (0 : Rat) ≤ twoPowInv n := by
  unfold twoPowInv; exact nsk_rat_div_nonneg (by decide) (Rat.pow_pos (by decide))

private theorem nsk_regSeq_close (r : RegSeq) (j : Nat) :
    -CReal.ofRat (twoPowInv j) ≤ Quotient.mk RegSeq.setoid r - CReal.ofRat (r.approx j) ∧
    Quotient.mk RegSeq.setoid r - CReal.ofRat (r.approx j) ≤ CReal.ofRat (twoPowInv j) := by
  have hB :
      CReal.inBall (Quotient.mk RegSeq.setoid r)
        ⟨r.approx j, twoPowInv j, nsk_twoPowInv_nonneg j⟩ :=
    CReal.inBall_of_approx r ⟨r.approx j, twoPowInv j, nsk_twoPowInv_nonneg j⟩ fun n => by
      dsimp only; rw [Rat.add_comm]; exact r.regular n j
  unfold CReal.inBall at hB; dsimp only at hB
  rw [CReal.ofRat_sub, CReal.ofRat_add] at hB
  have h1 := CReal.add_le_add_right (-CReal.ofRat (r.approx j)) hB.1
  have h2 := CReal.add_le_add_right (-CReal.ofRat (r.approx j)) hB.2
  have hL1 : CReal.ofRat (r.approx j) - CReal.ofRat (twoPowInv j) + -CReal.ofRat (r.approx j) =
      -CReal.ofRat (twoPowInv j) := by grind
  have hR1 : Quotient.mk RegSeq.setoid r + -CReal.ofRat (r.approx j) =
      Quotient.mk RegSeq.setoid r - CReal.ofRat (r.approx j) := by grind
  have hR2 : CReal.ofRat (r.approx j) + CReal.ofRat (twoPowInv j) + -CReal.ofRat (r.approx j) =
      CReal.ofRat (twoPowInv j) := by grind
  exact ⟨by rwa [hL1, hR1] at h1, by rwa [hR1, hR2] at h2⟩

private theorem nsk_regSeq_in_bounds (r : RegSeq) {lo hi : Rat} (hlo : lo ≤ hi)
    (h : ∀ j, lo ≤ r.approx j ∧ r.approx j ≤ hi) :
    CReal.ofRat lo ≤ Quotient.mk RegSeq.setoid r ∧
    Quotient.mk RegSeq.setoid r ≤ CReal.ofRat hi := by
  have hradNn : (0 : Rat) ≤ (hi - lo) / 2 := by
    have hsub : 0 ≤ hi - lo := by
      have := Rat.add_le_add_right (c := -lo).mpr hlo
      rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
    exact nsk_rat_div_nonneg hsub (by decide)
  let b : RatBall := ⟨(lo + hi) / 2, (hi - lo) / 2, hradNn⟩
  have hmidLo : b.mid - b.rad = lo := by
    apply CReal.ofRat_inj.mp; dsimp only [b]
    rw [CReal.ofRat_sub, nsk_ofRat_div, nsk_ofRat_div, CReal.ofRat_add, CReal.ofRat_sub]
    change (CReal.ofRat lo + CReal.ofRat hi) / 2 - (CReal.ofRat hi - CReal.ofRat lo) / 2 =
      CReal.ofRat lo
    grind
  have hmidHi : b.mid + b.rad = hi := by
    apply CReal.ofRat_inj.mp; dsimp only [b]
    rw [CReal.ofRat_add, nsk_ofRat_div, nsk_ofRat_div, CReal.ofRat_add, CReal.ofRat_sub]
    change (CReal.ofRat lo + CReal.ofRat hi) / 2 + (CReal.ofRat hi - CReal.ofRat lo) / 2 =
      CReal.ofRat hi
    grind
  have hB : CReal.inBall (Quotient.mk RegSeq.setoid r) b :=
    CReal.inBall_of_forall_inBall fun n => by
      unfold Flint.Ref.inBall; rw [hmidLo, hmidHi]; exact h n
  unfold CReal.inBall at hB; rwa [hmidLo, hmidHi] at hB

private theorem nsk_creal_zero_of_le_four_twoPowInv {x : CReal}
    (h : ∀ j : Nat, -CReal.ofRat (4 * twoPowInv j) ≤ x ∧ x ≤ CReal.ofRat (4 * twoPowInv j)) :
    x = 0 := by
  have hArch {y : CReal} (hy : (0 : CReal) < y) : ∃ k : Nat, CReal.ofRat (4 * twoPowInv k) < y := by
    have ⟨k, hk⟩ := cReal_archimedean (4 / y)
    refine ⟨k, ?_⟩
    have h2pow : k < 2 ^ k := by
      clear hk
      induction k with
      | zero => decide
      | succ m ih =>
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
        exact h2 ▸ Nat.add_lt_add_of_lt_of_le ih hpos
    have h2C : CReal.ofRat (k : Rat) < CReal.ofRat ((2 : Rat) ^ k) :=
      cReal_ofRat_lt_iff.mpr (by
        have hpowEq : ((2 ^ k : Nat) : Rat) = (2 : Rat) ^ k := Rat.natCast_pow 2 k
        rw [← hpowEq]; exact Rat.natCast_lt_natCast.mpr h2pow)
    have h4y : 4 / y < CReal.ofRat ((2 : Rat) ^ k) :=
      ⟨CReal.le_trans hk.1 h2C.1, fun z => h2C.2 (CReal.le_antisymm h2C.1 (z ▸ hk.1))⟩
    have h2pPos : (0 : CReal) < CReal.ofRat ((2 : Rat) ^ k) :=
      cReal_ofRat_lt_iff.mpr (Rat.pow_pos (by decide))
    have h4lt : (4 : CReal) < CReal.ofRat ((2 : Rat) ^ k) * y := by
      have h1 := nsk_mul_lt_l h4y hy
      have hyNe : y ≠ 0 := hy.2.symm
      have hEq1 : y * (4 / y) = 4 := by grind
      have hEq2 : y * CReal.ofRat ((2 : Rat) ^ k) = CReal.ofRat ((2 : Rat) ^ k) * y :=
        CReal.mul_comm _ _
      rwa [hEq1, hEq2] at h1
    have hdiv := nsk_div_lt_of_lt_mul h2pPos (by rwa [CReal.mul_comm] at h4lt)
    have hEq : CReal.ofRat (4 * twoPowInv k) = (4 : CReal) / CReal.ofRat ((2 : Rat) ^ k) := by
      unfold twoPowInv; rw [CReal.ofRat_mul, nsk_ofRat_div]
      change (4 : CReal) * (1 / CReal.ofRat ((2 : Rat) ^ k)) = _; grind
    rwa [hEq]
  rcases CReal.le_total 0 x with hnn | hnp
  · exact Classical.byContradiction fun hne => by
      have ⟨k, hk⟩ := hArch ⟨hnn, fun z => hne z.symm⟩
      exact hk.2 (CReal.le_antisymm hk.1 (h k).2)
  · exact Classical.byContradiction fun hne => by
      have hpos : (0 : CReal) < -x :=
        ⟨by have := CReal.neg_le_neg hnp; rwa [CReal.neg_zero] at this,
         fun z => hne (by
           have := congrArg Neg.neg z; rw [CReal.neg_zero, CReal.neg_neg] at this; exact this.symm)⟩
      have ⟨k, hk⟩ := hArch hpos
      have hle : -x ≤ CReal.ofRat (4 * twoPowInv k) := by
        have := CReal.neg_le_neg (h k).1; rwa [CReal.neg_neg] at this
      exact hk.2 (CReal.le_antisymm hk.1 hle)

/-! ## 1. Rational Krawczyk Map & Interval Cert Extraction -/

private noncomputable def nskKrawczykMap (ray : NurbsSsiRayModel) (p : NurbsSsiPatchModel)
    (hint : NurbsSsiHintModel) (u v t : CReal) : Pt3 :=
  let r := nurbsSsiRayResCReal ray p u v t
  let yd := nurbsSsiCRealOfInt hint.yDen
  let y (idx : Nat) : CReal := nurbsSsiCRealOfInt (nurbsSsiHintAt hint idx)
  ( u - (y 0 * r.1 + y 1 * r.2.1 + y 2 * r.2.2) / yd
  , v - (y 3 * r.1 + y 4 * r.2.1 + y 5 * r.2.2) / yd
  , t - (y 6 * r.1 + y 7 * r.2.1 + y 8 * r.2.2) / yd )

private def nskBernRat (d i : Nat) (u : Rat) : Rat :=
  ((binomNat d i : Nat) : Rat) * u ^ i * (1 - u) ^ (d - i)

private theorem nsk_ofRat_bernRat (d i : Nat) (u : Rat) :
    CReal.ofRat (nskBernRat d i u) = nurbsSsiBernstein d i (CReal.ofRat u) := by
  have hpow (x : Rat) (n : Nat) : CReal.ofRat (x ^ n) = nurbsSsiCPow (CReal.ofRat x) n := by
    induction n with
    | zero => rw [Rat.pow_zero]; rfl
    | succ k ih =>
      rw [Rat.pow_succ, CReal.ofRat_mul, ih, nurbsSsiCPow, CReal.mul_comm]
  unfold nskBernRat nurbsSsiBernstein
  rw [CReal.ofRat_mul, CReal.ofRat_mul, hpow, hpow, CReal.ofRat_sub]
  rfl

private def nskSumRat (f : Nat → Rat) : Nat → Rat
  | 0 => f 0
  | n + 1 => nskSumRat f n + f (n + 1)

private theorem nsk_ofRat_sumRat (f : Nat → Rat) (n : Nat) :
    CReal.ofRat (nskSumRat f n) = sumUpTo (fun k => CReal.ofRat (f k)) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [nskSumRat, sumUpTo, CReal.ofRat_add, ih]

private def nskKrawczykMapRat (ray : NurbsSsiRayModel) (p : NurbsSsiPatchModel)
    (hint : NurbsSsiHintModel) (pt : Rat × Rat × Rat) : Rat × Rat × Rat :=
  let (u, v, t) := pt
  let homog (comp : Nat) : Rat :=
    nskSumRat (fun i => nskSumRat (fun j =>
      nskBernRat p.degU i u * nskBernRat p.degV j v *
        ((nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp : Int) : Rat)) p.degV) p.degU
  let sr : Rat := (ray.scaleDen : Rat)
  let w := homog 3
  let r0 := sr * homog 0 - w * ((ray.ox : Rat) + t * (ray.dx : Rat))
  let r1 := sr * homog 1 - w * ((ray.oy : Rat) + t * (ray.dy : Rat))
  let r2 := sr * homog 2 - w * ((ray.oz : Rat) + t * (ray.dz : Rat))
  let yd : Rat := (hint.yDen : Rat)
  let y (idx : Nat) : Rat := (nurbsSsiHintAt hint idx : Rat)
  ( u - (y 0 * r0 + y 1 * r1 + y 2 * r2) / yd
  , v - (y 3 * r0 + y 4 * r1 + y 5 * r2) / yd
  , t - (y 6 * r0 + y 7 * r1 + y 8 * r2) / yd )

private theorem nsk_sumUpTo_congr (n : Nat) {f g : Nat → CReal}
    (h : ∀ k, k ≤ n → f k = g k) : sumUpTo f n = sumUpTo g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumUpTo]
    rw [ih fun j hj => h j (Nat.le_succ_of_le hj), h (k + 1) (Nat.le_refl _)]

private theorem nsk_ofRat_krawczykMapRat (ray : NurbsSsiRayModel) (p : NurbsSsiPatchModel)
    (hint : NurbsSsiHintModel) (pt : Rat × Rat × Rat) :
    let q := nskKrawczykMapRat ray p hint pt
    let g := nskKrawczykMap ray p hint (CReal.ofRat pt.1) (CReal.ofRat pt.2.1) (CReal.ofRat pt.2.2)
    CReal.ofRat q.1 = g.1 ∧ CReal.ofRat q.2.1 = g.2.1 ∧ CReal.ofRat q.2.2 = g.2.2 := by
  rcases pt with ⟨u, v, t⟩
  have hH (comp : Nat) :
      CReal.ofRat (nskSumRat (fun i => nskSumRat (fun j =>
        nskBernRat p.degU i u * nskBernRat p.degV j v *
          ((nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp : Int) : Rat))
        p.degV) p.degU) =
      nurbsSsiPatchHomog p comp (CReal.ofRat u) (CReal.ofRat v) := by
    unfold nurbsSsiPatchHomog; rw [nsk_ofRat_sumRat]
    refine nsk_sumUpTo_congr p.degU fun i _ => ?_
    rw [nsk_ofRat_sumRat]
    refine nsk_sumUpTo_congr p.degV fun j _ => ?_
    rw [CReal.ofRat_mul, CReal.ofRat_mul, nsk_ofRat_bernRat, nsk_ofRat_bernRat]; rfl
  unfold nskKrawczykMapRat nskKrawczykMap nurbsSsiRayResCReal
  simp only [CReal.ofRat_sub, nsk_ofRat_div, CReal.ofRat_add, CReal.ofRat_mul, hH]
  exact ⟨rfl, rfl, rfl⟩

private noncomputable def nskMa (ray : NurbsSsiRayModel) (p : NurbsSsiPatchModel)
    (box : NurbsSsiRayBoxModel) (hint : NurbsSsiHintModel) (r c : Nat) : Int :=
  let lo := nurbsSsiKrawczykMEntry ray p box hint r c false
  let hi := nurbsSsiKrawczykMEntry ray p box hint r c true
  let a0 := if lo < 0 then -lo else lo
  let a1 := if hi < 0 then -hi else hi
  if a1 ≤ a0 then a0 else a1

private theorem nsk_ma_bnd (ray : NurbsSsiRayModel) (p : NurbsSsiPatchModel)
    (box : NurbsSsiRayBoxModel) (hint : NurbsSsiHintModel) (r c : Nat) :
    -(nskMa ray p box hint r c) ≤ nurbsSsiKrawczykMEntry ray p box hint r c false ∧
    nurbsSsiKrawczykMEntry ray p box hint r c true ≤ nskMa ray p box hint r c ∧
    0 ≤ nskMa ray p box hint r c := by
  unfold nskMa; dsimp only; split <;> split <;> split <;> omega

private theorem nsk_krawczyk_cert_extract {ray : NurbsSsiRayModel} {p : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel}
    (hcert : (nurbsSsiRayKrawczyk ray p box hint).status = nurbsSsiRayUniqueHit) :
    let sm := nurbsSsiBernScale * hint.yDen
    let um := nurbsSsiFloorDiv (box.uLo + box.uHi) 2
    let vm := nurbsSsiFloorDiv (box.vLo + box.vHi) 2
    let tm := nurbsSsiFloorDiv (box.tLo + box.tHi) 2
    let ru := box.uHi - um; let rv := box.vHi - vm; let rt := box.tHi - tm
    nurbsSsiHintDet hint ≠ 0 ∧
    ∃ normInf : Int, 0 ≤ normInf ∧ normInf < sm ∧
      ∀ r, r < 3 →
        nskMa ray p box hint r 0 + nskMa ray p box hint r 1 + nskMa ray p box hint r 2 ≤ normInf ∧
        let yfLo := nurbsSsiKrawczykYfEntry ray p box hint r false
        let yfHi := nurbsSsiKrawczykYfEntry ray p box hint r true
        let mRad := nskMa ray p box hint r 0 * ru + nskMa ray p box hint r 1 * rv +
          nskMa ray p box hint r 2 * rt
        let loI := if r = 0 then box.uLo else if r = 1 then box.vLo else box.tLo
        let hiI := if r = 0 then box.uHi else if r = 1 then box.vHi else box.tHi
        let mI := if r = 0 then um else if r = 1 then vm else tm
        yfHi * box.boxDen + mRad < (mI - loI) * sm ∧
        (-yfLo) * box.boxDen + mRad < (hiI - mI) * sm := by
  unfold nurbsSsiRayKrawczyk at hcert; dsimp only at hcert
  by_cases hmiss : nurbsSsiRayMissesAabb ray p = true
  · simp [hmiss, nurbsSsiRayNoHit, nurbsSsiRayUniqueHit] at hcert
  · simp only [Bool.eq_false_iff.mpr hmiss, Bool.false_eq_true, ↓reduceIte] at hcert
    by_cases hdet : nurbsSsiHintDet hint = 0
    · simp [hdet, nurbsSsiRayIndet, nurbsSsiRayUniqueHit] at hcert
    · simp only [hdet, ↓reduceIte] at hcert
      let sm := nurbsSsiBernScale * hint.yDen
      let um := nurbsSsiFloorDiv (box.uLo + box.uHi) 2
      let vm := nurbsSsiFloorDiv (box.vLo + box.vHi) 2
      let tm := nurbsSsiFloorDiv (box.tLo + box.tHi) 2
      let ru := box.uHi - um; let rv := box.vHi - vm; let rt := box.tHi - tm
      let rowStep (r : Nat) (acc : Int × Bool) : Int × Bool :=
        let (normInf, allIn) := acc
        let ma0 := nskMa ray p box hint r 0
        let ma1 := nskMa ray p box hint r 1
        let ma2 := nskMa ray p box hint r 2
        let rowSum := ma0 + ma1 + ma2
        let normInf' := if normInf < rowSum then rowSum else normInf
        let ok0 := allIn ∧ ma0 < sm ∧ ma1 < sm ∧ ma2 < sm ∧ rowSum < sm
        let mRad := (if ma0 < sm then ma0 * ru else 0) +
                    (if ma1 < sm then ma1 * rv else 0) +
                    (if ma2 < sm then ma2 * rt else 0)
        let ok1 :=
          if !ok0 then false
          else
            let yfLo := nurbsSsiKrawczykYfEntry ray p box hint r false
            let yfHi := nurbsSsiKrawczykYfEntry ray p box hint r true
            let lim := 16 * sm
            let loI := if r = 0 then box.uLo else if r = 1 then box.vLo else box.tLo
            let hiI := if r = 0 then box.uHi else if r = 1 then box.vHi else box.tHi
            let mI  := if r = 0 then um else if r = 1 then vm else tm
            if yfLo < -lim ∨ lim < yfLo ∨ yfHi < -lim ∨ lim < yfHi then false
            else
              let lhsLo := (mI - loI) * sm
              let rhsLo := yfHi * box.boxDen + mRad
              let lhsHi := (hiI - mI) * sm
              let rhsHi := (-yfLo) * box.boxDen + mRad
              rhsLo < lhsLo ∧ rhsHi < lhsHi
        (normInf', ok1)
      have hStepInfo (r : Nat) (acc : Int × Bool) (hTrue : (rowStep r acc).2 = true) :
          acc.2 = true ∧ acc.1 ≤ (rowStep r acc).1 ∧
          nskMa ray p box hint r 0 + nskMa ray p box hint r 1 +
            nskMa ray p box hint r 2 ≤ (rowStep r acc).1 ∧
          let yfLo := nurbsSsiKrawczykYfEntry ray p box hint r false
          let yfHi := nurbsSsiKrawczykYfEntry ray p box hint r true
          let mRad := nskMa ray p box hint r 0 * ru + nskMa ray p box hint r 1 * rv +
            nskMa ray p box hint r 2 * rt
          let loI := if r = 0 then box.uLo else if r = 1 then box.vLo else box.tLo
          let hiI := if r = 0 then box.uHi else if r = 1 then box.vHi else box.tHi
          let mI := if r = 0 then um else if r = 1 then vm else tm
          yfHi * box.boxDen + mRad < (mI - loI) * sm ∧
          (-yfLo) * box.boxDen + mRad < (hiI - mI) * sm := by
        dsimp only [rowStep] at hTrue ⊢
        have hok0 : acc.2 = true ∧ nskMa ray p box hint r 0 < sm ∧
            nskMa ray p box hint r 1 < sm ∧ nskMa ray p box hint r 2 < sm ∧
            nskMa ray p box hint r 0 + nskMa ray p box hint r 1 +
              nskMa ray p box hint r 2 < sm := by
          by_cases h : (acc.2 = true ∧ nskMa ray p box hint r 0 < sm ∧
              nskMa ray p box hint r 1 < sm ∧ nskMa ray p box hint r 2 < sm ∧
              nskMa ray p box hint r 0 + nskMa ray p box hint r 1 +
                nskMa ray p box hint r 2 < sm)
          · exact h
          · rw [decide_eq_false h] at hTrue; simp at hTrue
        have hok0T : decide (acc.2 = true ∧ nskMa ray p box hint r 0 < sm ∧
            nskMa ray p box hint r 1 < sm ∧ nskMa ray p box hint r 2 < sm ∧
            nskMa ray p box hint r 0 + nskMa ray p box hint r 1 +
              nskMa ray p box hint r 2 < sm) = true :=
          decide_eq_true hok0
        rw [hok0T] at hTrue
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hok0.2.1, hok0.2.2.1, hok0.2.2.2.1] at hTrue
        by_cases hlim : nurbsSsiKrawczykYfEntry ray p box hint r false < -(16 * sm) ∨
            16 * sm < nurbsSsiKrawczykYfEntry ray p box hint r false ∨
            nurbsSsiKrawczykYfEntry ray p box hint r true < -(16 * sm) ∨
            16 * sm < nurbsSsiKrawczykYfEntry ray p box hint r true
        · rw [ite_eq_left hlim] at hTrue; exact Bool.noConfusion hTrue
        · rw [ite_eq_right hlim, decide_eq_true_eq] at hTrue
          refine ⟨hok0.1, ?_, ?_, hTrue.1, hTrue.2⟩
          · by_cases hlt :
                acc.1 < nskMa ray p box hint r 0 + nskMa ray p box hint r 1 +
                  nskMa ray p box hint r 2
            · rw [ite_eq_left hlt]; omega
            · rw [ite_eq_right hlt]; omega
          · by_cases hlt :
                acc.1 < nskMa ray p box hint r 0 + nskMa ray p box hint r 1 +
                  nskMa ray p box hint r 2
            · rw [ite_eq_left hlt]; omega
            · rw [ite_eq_right hlt]; omega
      let s0 := rowStep 0 (0, true)
      let s1 := rowStep 1 s0
      let s2 := rowStep 2 s1
      have hFinal : s2.2 = true ∧ s2.1 < sm :=
        Classical.byContradiction fun h => by
          have hc : (if s2.2 = true ∧ s2.1 < sm then
            ({ status := nurbsSsiRayUniqueHit, normNum := s2.1, normDen := sm,
               detY := nurbsSsiHintDet hint } : NurbsSsiRayOutModel)
            else { status := nurbsSsiRayIndet, normNum := s2.1, normDen := sm,
                   detY := nurbsSsiHintDet hint }).status =
            nurbsSsiRayUniqueHit := hcert
          rw [ite_eq_right h] at hc; simp [nurbsSsiRayIndet, nurbsSsiRayUniqueHit] at hc
      have hs2 := hStepInfo 2 s1 hFinal.1
      have hs1 := hStepInfo 1 s0 hs2.1
      have hs0 := hStepInfo 0 (0, true) hs1.1
      have h0le : (0 : Int) ≤ s0.1 := hs0.2.1
      have h1le : s0.1 ≤ s1.1 := hs1.2.1
      have h2le : s1.1 ≤ s2.1 := hs2.2.1
      refine ⟨hdet, s2.1, by omega, hFinal.2, fun r hr => ?_⟩
      have hrC : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hrC with rfl | rfl | rfl
      · have h0m :
            nskMa ray p box hint 0 0 + nskMa ray p box hint 0 1 +
              nskMa ray p box hint 0 2 ≤ s0.1 := hs0.2.2.1
        exact ⟨by omega, hs0.2.2.2⟩
      · have h1m :
            nskMa ray p box hint 1 0 + nskMa ray p box hint 1 1 +
              nskMa ray p box hint 1 2 ≤ s1.1 := hs1.2.2.1
        exact ⟨by omega, hs1.2.2.2⟩
      · exact ⟨hs2.2.2.1, hs2.2.2.2⟩

private theorem nsk_krawczykMEntry_sound {ray : NurbsSsiRayModel} {p : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel}
    (hyd : 0 < hint.yDen) (r c : Nat)
    {M : Nat → Nat → CReal}
    (hM : ∀ k, k < 3 →
      nurbsSsiCRealOfInt (nurbsSsiRayFIv ray p box (c + 1) k false) /
        nurbsSsiCRealOfInt 16384 ≤ M k c ∧
      M k c ≤ nurbsSsiCRealOfInt (nurbsSsiRayFIv ray p box (c + 1) k true) /
        nurbsSsiCRealOfInt 16384) :
    let sm := nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen)
    let yd := nurbsSsiCRealOfInt hint.yDen
    let y (idx : Nat) : CReal := nurbsSsiCRealOfInt (nurbsSsiHintAt hint idx)
    let entry := (if r = c then (1 : CReal) else 0) -
      (y (r * 3) * M 0 c + y (r * 3 + 1) * M 1 c + y (r * 3 + 2) * M 2 c) / yd
    nurbsSsiCRealOfInt (nurbsSsiKrawczykMEntry ray p box hint r c false) / sm ≤ entry ∧
    entry ≤ nurbsSsiCRealOfInt (nurbsSsiKrawczykMEntry ray p box hint r c true) / sm := by
  have hS : (0 : CReal) < nurbsSsiCRealOfInt 16384 := nsk_ofI_pos (by decide)
  have hydC : (0 : CReal) < nurbsSsiCRealOfInt hint.yDen := nsk_ofI_pos hyd
  have hsmPos : (0 : CReal) < nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) := by
    unfold nurbsSsiBernScale; exact nsk_ofI_pos (by omega)
  have hSNe : nurbsSsiCRealOfInt 16384 ≠ 0 := hS.2.symm
  have hydNe : nurbsSsiCRealOfInt hint.yDen ≠ 0 := hydC.2.symm
  have hterm (k : Nat) (hk : k < 3) :
      nurbsSsiCRealOfInt (nurbsSsiIvMul
        (nurbsSsiHintAt hint (r * 3 + k)) (nurbsSsiHintAt hint (r * 3 + k))
        (nurbsSsiRayFIv ray p box (c + 1) k false)
        (nurbsSsiRayFIv ray p box (c + 1) k true) false) ≤
      nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + k)) * (M k c * nurbsSsiCRealOfInt 16384) ∧
      nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + k)) * (M k c * nurbsSsiCRealOfInt 16384) ≤
      nurbsSsiCRealOfInt (nurbsSsiIvMul
        (nurbsSsiHintAt hint (r * 3 + k)) (nurbsSsiHintAt hint (r * 3 + k))
        (nurbsSsiRayFIv ray p box (c + 1) k false)
        (nurbsSsiRayFIv ray p box (c + 1) k true) true) :=
    nurbsSsi_ivMul_sound (CReal.le_refl _) (CReal.le_refl _)
      ((cReal_div_le_iff hS).mp (hM k hk).1)
      ((cReal_le_div_iff hS).mp (hM k hk).2)
  have ht0 := hterm 0 (by decide); have ht1 := hterm 1 (by decide); have ht2 := hterm 2 (by decide)
  have hSumLo := nsk_add_le (nsk_add_le ht0.1 ht1.1) ht2.1
  have hSumHi := nsk_add_le (nsk_add_le ht0.2 ht1.2) ht2.2
  unfold nurbsSsiKrawczykMEntry
  simp only [Bool.not_false, Bool.not_true, nsk_ofI_sub, nsk_ofI_add]
  have hsmEq : nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) =
      nurbsSsiCRealOfInt 16384 * nurbsSsiCRealOfInt hint.yDen := by
    unfold nurbsSsiBernScale; exact nsk_ofI_mul _ _
  have hDiag : nurbsSsiCRealOfInt (if r = c then nurbsSsiBernScale * hint.yDen else 0) /
      nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) = if r = c then (1 : CReal) else 0 := by
    by_cases hrc : r = c
    · simp only [hrc, ↓reduceIte]
      have hne : nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) ≠ 0 := hsmPos.2.symm
      grind
    · simp only [hrc, ↓reduceIte]; change (0 : CReal) / _ = 0; grind
  have hSumDiv :
      (nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3)) * (M 0 c * nurbsSsiCRealOfInt 16384) +
       nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 1)) * (M 1 c * nurbsSsiCRealOfInt 16384) +
       nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 2)) * (M 2 c * nurbsSsiCRealOfInt 16384)) /
      nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) =
      (nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3)) * M 0 c +
       nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 1)) * M 1 c +
       nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 2)) * M 2 c) /
      nurbsSsiCRealOfInt hint.yDen := by rw [hsmEq]; grind
  have hDivSub (a b : CReal) : (a - b) / nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) =
      a / nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) -
      b / nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) := by grind
  rw [hDivSub, hDivSub, hDiag]
  exact ⟨nsk_sub_le_sub (CReal.le_refl _) (hSumDiv ▸ nsk_div_le_div hsmPos hSumHi),
    nsk_sub_le_sub (CReal.le_refl _) (hSumDiv ▸ nsk_div_le_div hsmPos hSumLo)⟩

private theorem nsk_krawczykYfEntry_sound {ray : NurbsSsiRayModel} {p : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {cb wb : Int}
    (hp : NurbsSsiPatchValid p cb wb) (hin : NurbsSsiRayInputsValid ray box hint) (r : Nat) :
    let sm := nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen)
    let yd := nurbsSsiCRealOfInt hint.yDen
    let bd := nurbsSsiCRealOfInt box.boxDen
    let um := nurbsSsiCRealOfInt (nurbsSsiFloorDiv (box.uLo + box.uHi) 2) / bd
    let vm := nurbsSsiCRealOfInt (nurbsSsiFloorDiv (box.vLo + box.vHi) 2) / bd
    let tm := nurbsSsiCRealOfInt (nurbsSsiFloorDiv (box.tLo + box.tHi) 2) / bd
    let res := nurbsSsiRayResCReal ray p um vm tm
    let y (idx : Nat) : CReal := nurbsSsiCRealOfInt (nurbsSsiHintAt hint idx)
    let val := (y (r * 3) * res.1 + y (r * 3 + 1) * res.2.1 + y (r * 3 + 2) * res.2.2) / yd
    nurbsSsiCRealOfInt (nurbsSsiKrawczykYfEntry ray p box hint r false) / sm ≤ val ∧
    val ≤ nurbsSsiCRealOfInt (nurbsSsiKrawczykYfEntry ray p box hint r true) / sm := by
  have hS : (0 : CReal) < nurbsSsiCRealOfInt 16384 := nsk_ofI_pos (by decide)
  have hyd : 0 < hint.yDen := by
    rcases hin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hyd1, _, _⟩
    omega
  have hydC : (0 : CReal) < nurbsSsiCRealOfInt hint.yDen := nsk_ofI_pos hyd
  have hsmPos : (0 : CReal) < nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) := by
    unfold nurbsSsiBernScale; exact nsk_ofI_pos (by omega)
  have hSNe : nurbsSsiCRealOfInt 16384 ≠ 0 := hS.2.symm
  have hydNe : nurbsSsiCRealOfInt hint.yDen ≠ 0 := hydC.2.symm
  have hf (k : Nat) (hk : k < 3) := nurbsSsi_rayFIv_sound hp hin 0 k (by decide) hk rfl rfl rfl
  simp only [↓reduceIte] at hf
  have hterm (k : Nat) (hk : k < 3) :=
    nurbsSsi_ivMul_sound (CReal.le_refl (nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + k))))
      (CReal.le_refl _)
      ((cReal_div_le_iff hS).mp (hf k hk).1)
      ((cReal_le_div_iff hS).mp (hf k hk).2)
  have ht0 := hterm 0 (by decide); have ht1 := hterm 1 (by decide); have ht2 := hterm 2 (by decide)
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
    show (2 : Nat) ≠ 1 by decide] at ht0 ht1 ht2
  have hSumLo := nsk_add_le (nsk_add_le ht0.1 ht1.1) ht2.1
  have hSumHi := nsk_add_le (nsk_add_le ht0.2 ht1.2) ht2.2
  unfold nurbsSsiKrawczykYfEntry; simp only [nsk_ofI_add]
  have hsmEq : nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) =
      nurbsSsiCRealOfInt 16384 * nurbsSsiCRealOfInt hint.yDen := by
    unfold nurbsSsiBernScale; exact nsk_ofI_mul _ _
  let um :=
    nurbsSsiCRealOfInt (nurbsSsiFloorDiv (box.uLo + box.uHi) 2) / nurbsSsiCRealOfInt box.boxDen
  let vm :=
    nurbsSsiCRealOfInt (nurbsSsiFloorDiv (box.vLo + box.vHi) 2) / nurbsSsiCRealOfInt box.boxDen
  let tm :=
    nurbsSsiCRealOfInt (nurbsSsiFloorDiv (box.tLo + box.tHi) 2) / nurbsSsiCRealOfInt box.boxDen
  have hEq :
      (nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3)) *
          ((nurbsSsiRayResCReal ray p um vm tm).1 * nurbsSsiCRealOfInt 16384) +
       nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 1)) *
          ((nurbsSsiRayResCReal ray p um vm tm).2.1 * nurbsSsiCRealOfInt 16384) +
       nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 2)) *
          ((nurbsSsiRayResCReal ray p um vm tm).2.2 * nurbsSsiCRealOfInt 16384)) /
      nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) =
      (nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3)) * (nurbsSsiRayResCReal ray p um vm tm).1 +
       nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 1)) *
          (nurbsSsiRayResCReal ray p um vm tm).2.1 +
       nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 2)) *
          (nurbsSsiRayResCReal ray p um vm tm).2.2) /
      nurbsSsiCRealOfInt hint.yDen := by rw [hsmEq]; grind
  exact ⟨hEq ▸ nsk_div_le_div hsmPos hSumLo, hEq ▸ nsk_div_le_div hsmPos hSumHi⟩

/-! ## 2. Modular Krawczyk Building Blocks (Incidence, Contraction, Self-Map, Transversality) -/

private theorem nsk_box_in_01 {ray : NurbsSsiRayModel} {box : NurbsSsiRayBoxModel}
    {hint : NurbsSsiHintModel} (hin : NurbsSsiRayInputsValid ray box hint)
    {u v t : CReal} (hb : NurbsSsiInRayBoxCReal box u v t) :
    (0 : CReal) ≤ u ∧ u ≤ 1 ∧ (0 : CReal) ≤ v ∧ v ≤ 1 ∧ (0 : CReal) < t := by
  rcases hin with ⟨_, _, _, _, _, _, _, _, _, hbd1, _, hu0B, _, huhB, hv0B, _, hvhB, ht0B, _⟩
  have hbdPos : 0 < box.boxDen := by omega
  have hbdC : (0 : CReal) < nurbsSsiCRealOfInt box.boxDen := nsk_ofI_pos hbdPos
  refine
    ⟨CReal.le_trans ((cReal_le_div_iff hbdC).mpr
        (by rw [CReal.zero_mul]; exact nsk_ofI_le hu0B)) hb.1,
     CReal.le_trans hb.2.1 ((cReal_div_le_iff hbdC).mpr
        (by rw [CReal.one_mul]; exact nsk_ofI_le huhB)),
     CReal.le_trans ((cReal_le_div_iff hbdC).mpr
        (by rw [CReal.zero_mul]; exact nsk_ofI_le hv0B)) hb.2.2.1,
     CReal.le_trans hb.2.2.2.1 ((cReal_div_le_iff hbdC).mpr
        (by rw [CReal.one_mul]; exact nsk_ofI_le hvhB)),
     nsk_lt_of_lt_of_le (nsk_lt_div_of_mul_lt hbdC
        (by rw [CReal.zero_mul]; exact nsk_ofI_pos ht0B)) hb.2.2.2.2.1⟩

private theorem nsk_krawczyk_hit_iff_fix {ray : NurbsSsiRayModel} {p : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {cb wb : Int}
    (hp : NurbsSsiPatchValid p cb wb) (hin : NurbsSsiRayInputsValid ray box hint)
    (hdetNe : nurbsSsiHintDet hint ≠ 0)
    {u v t : CReal} (hb : NurbsSsiInRayBoxCReal box u v t) :
    nurbsSsiPatchEvalCReal p u v = nurbsSsiRayEvalCReal ray t ↔
    nskKrawczykMap ray p hint u v t = (u, v, t) := by
  have h01 := nsk_box_in_01 hin hb
  have hWPos := nurbsSsi_patch_den_pos hp h01.1 h01.2.1 h01.2.2.1 h01.2.2.2.1
  have hWNe : nurbsSsiPatchHomog p 3 u v ≠ 0 := hWPos.2.symm
  have hsrNe : nurbsSsiCRealOfInt ray.scaleDen ≠ 0 :=
    (nsk_ofI_pos (by have := hin.1; omega)).2.symm
  have hyd : 0 < hint.yDen := by
    rcases hin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hyd1, _, _⟩
    omega
  have hydNe : nurbsSsiCRealOfInt hint.yDen ≠ 0 := (nsk_ofI_pos hyd).2.symm
  have hResZeroIff : nurbsSsiPatchEvalCReal p u v = nurbsSsiRayEvalCReal ray t ↔
      nurbsSsiRayResCReal ray p u v t = (0, 0, 0) := by
    unfold nurbsSsiPatchEvalCReal nurbsSsiRayEvalCReal nurbsSsiRayResCReal
    constructor
    · intro h
      have h0 := congrArg Prod.fst h; have h1 := congrArg (fun x => x.2.1) h
      have h2 := congrArg (fun x => x.2.2) h
      exact Prod.ext (by grind) (Prod.ext (by grind) (by grind))
    · intro h
      have h0 := congrArg Prod.fst h; have h1 := congrArg (fun x => x.2.1) h
      have h2 := congrArg (fun x => x.2.2) h
      exact Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  rw [hResZeroIff]; unfold nskKrawczykMap
  constructor
  · intro hr; rw [hr]; exact Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  · intro hg
    have h0 :
        nurbsSsiCRealOfInt (nurbsSsiHintAt hint 0) * (nurbsSsiRayResCReal ray p u v t).1 +
        nurbsSsiCRealOfInt (nurbsSsiHintAt hint 1) * (nurbsSsiRayResCReal ray p u v t).2.1 +
        nurbsSsiCRealOfInt (nurbsSsiHintAt hint 2) * (nurbsSsiRayResCReal ray p u v t).2.2 = 0 := by
      have := congrArg Prod.fst hg; grind
    have h1 :
        nurbsSsiCRealOfInt (nurbsSsiHintAt hint 3) * (nurbsSsiRayResCReal ray p u v t).1 +
        nurbsSsiCRealOfInt (nurbsSsiHintAt hint 4) * (nurbsSsiRayResCReal ray p u v t).2.1 +
        nurbsSsiCRealOfInt (nurbsSsiHintAt hint 5) * (nurbsSsiRayResCReal ray p u v t).2.2 = 0 := by
      have := congrArg (fun x => x.2.1) hg; grind
    have h2 :
        nurbsSsiCRealOfInt (nurbsSsiHintAt hint 6) * (nurbsSsiRayResCReal ray p u v t).1 +
        nurbsSsiCRealOfInt (nurbsSsiHintAt hint 7) * (nurbsSsiRayResCReal ray p u v t).2.1 +
        nurbsSsiCRealOfInt (nurbsSsiHintAt hint 8) * (nurbsSsiRayResCReal ray p u v t).2.2 = 0 := by
      have := congrArg (fun x => x.2.2) hg; grind
    have hAdj (y00 y01 y02 y10 y11 y12 y20 y21 y22 f0 f1 f2 : CReal)
        (hd : y00 * (y11 * y22 - y12 * y21) - y01 * (y10 * y22 - y12 * y20) +
              y02 * (y10 * y21 - y11 * y20) ≠ 0)
        (e0 : y00 * f0 + y01 * f1 + y02 * f2 = 0)
        (e1 : y10 * f0 + y11 * f1 + y12 * f2 = 0)
        (e2 : y20 * f0 + y21 * f1 + y22 * f2 = 0) : f0 = 0 ∧ f1 = 0 ∧ f2 = 0 := by
      have hm0 : (y00 * (y11 * y22 - y12 * y21) - y01 * (y10 * y22 - y12 * y20) +
          y02 * (y10 * y21 - y11 * y20)) * f0 = 0 := by grind
      have hm1 : (y00 * (y11 * y22 - y12 * y21) - y01 * (y10 * y22 - y12 * y20) +
          y02 * (y10 * y21 - y11 * y20)) * f1 = 0 := by grind
      have hm2 : (y00 * (y11 * y22 - y12 * y21) - y01 * (y10 * y22 - y12 * y20) +
          y02 * (y10 * y21 - y11 * y20)) * f2 = 0 := by grind
      exact ⟨nsk_mul_eq_zero_left (CReal.mul_comm _ _ ▸ hm0) hd,
        nsk_mul_eq_zero_left (CReal.mul_comm _ _ ▸ hm1) hd,
        nsk_mul_eq_zero_left (CReal.mul_comm _ _ ▸ hm2) hd⟩
    have hdetC : nurbsSsiCRealOfInt (nurbsSsiHintDet hint) ≠ 0 := nsk_ofI_ne_zero hdetNe
    unfold nurbsSsiHintDet at hdetC
    simp only [nsk_ofI_add, nsk_ofI_sub, nsk_ofI_mul] at hdetC
    have ⟨hf0, hf1, hf2⟩ := hAdj _ _ _ _ _ _ _ _ _ _ _ _ hdetC h0 h1 h2
    exact Prod.ext hf0 (Prod.ext hf1 hf2)

private theorem nsk_krawczyk_diff_bound {ray : NurbsSsiRayModel} {p : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {cb wb : Int}
    (hp : NurbsSsiPatchValid p cb wb) (hin : NurbsSsiRayInputsValid ray box hint)
    {u1 v1 t1 u2 v2 t2 du dv dt : CReal}
    (hb1 : NurbsSsiInRayBoxCReal box u1 v1 t1) (hb2 : NurbsSsiInRayBoxCReal box u2 v2 t2)
    (hdu : -du ≤ u2 - u1 ∧ u2 - u1 ≤ du)
    (hdv : -dv ≤ v2 - v1 ∧ v2 - v1 ≤ dv)
    (hdt : -dt ≤ t2 - t1 ∧ t2 - t1 ≤ dt) :
    let g1 := nskKrawczykMap ray p hint u1 v1 t1
    let g2 := nskKrawczykMap ray p hint u2 v2 t2
    let sm := nurbsSsiBernScale * hint.yDen
    ∀ r, r < 3 →
      let dg := if r = 0 then g2.1 - g1.1 else if r = 1 then g2.2.1 - g1.2.1 else g2.2.2 - g1.2.2
      let bnd := (nurbsSsiCRealOfInt (nskMa ray p box hint r 0) * du +
        nurbsSsiCRealOfInt (nskMa ray p box hint r 1) * dv +
        nurbsSsiCRealOfInt (nskMa ray p box hint r 2) * dt) / nurbsSsiCRealOfInt sm;
      (-bnd) ≤ dg ∧ dg ≤ bnd := by
  have hyd : 0 < hint.yDen := by
    rcases hin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hyd1, _, _⟩
    omega
  have hsmPos : 0 < nurbsSsiBernScale * hint.yDen := by unfold nurbsSsiBernScale; omega
  have hsmC : (0 : CReal) < nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) :=
    nsk_ofI_pos hsmPos
  have hsmNe : nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) ≠ 0 := hsmC.2.symm
  have hydNe : nurbsSsiCRealOfInt hint.yDen ≠ 0 := (nsk_ofI_pos hyd).2.symm
  have ⟨M, hMBnd, hMEq⟩ := nurbsSsi_rayRes_mvt hp hin hb1 hb2
  dsimp only
  intro r hr
  have hE (c : Nat) (hc : c < 3) :
      -(nurbsSsiCRealOfInt (nskMa ray p box hint r c) /
          nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen)) ≤
        (if r = c then (1 : CReal) else 0) -
          (nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3)) * M 0 c +
           nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 1)) * M 1 c +
           nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 2)) * M 2 c) /
          nurbsSsiCRealOfInt hint.yDen ∧
      (if r = c then (1 : CReal) else 0) -
        (nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3)) * M 0 c +
         nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 1)) * M 1 c +
         nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 2)) * M 2 c) /
        nurbsSsiCRealOfInt hint.yDen ≤
      nurbsSsiCRealOfInt (nskMa ray p box hint r c) /
        nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) := by
    have hm := nsk_krawczykMEntry_sound hyd r c (fun k hk => hMBnd k c hk hc)
    have habs := nsk_ma_bnd ray p box hint r c
    have hlo := nsk_div_le_div hsmC (nsk_ofI_le habs.1)
    have hhi := nsk_div_le_div hsmC (nsk_ofI_le habs.2.1)
    rw [nsk_ofI_neg] at hlo
    have hnegDiv : -nurbsSsiCRealOfInt (nskMa ray p box hint r c) /
        nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) =
        -(nurbsSsiCRealOfInt (nskMa ray p box hint r c) /
          nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen)) := by grind
    rw [hnegDiv] at hlo
    exact ⟨CReal.le_trans hlo hm.1, CReal.le_trans hm.2 hhi⟩
  have h0 := nsk_abs_mul_le (hE 0 (by decide)).1 (hE 0 (by decide)).2 hdu.1 hdu.2
  have h1 := nsk_abs_mul_le (hE 1 (by decide)).1 (hE 1 (by decide)).2 hdv.1 hdv.2
  have h2 := nsk_abs_mul_le (hE 2 (by decide)).1 (hE 2 (by decide)).2 hdt.1 hdt.2
  have hdgEq :
      (if r = 0 then (nskKrawczykMap ray p hint u2 v2 t2).1 - (nskKrawczykMap ray p hint u1 v1 t1).1
       else if r = 1 then
         (nskKrawczykMap ray p hint u2 v2 t2).2.1 - (nskKrawczykMap ray p hint u1 v1 t1).2.1
       else
         (nskKrawczykMap ray p hint u2 v2 t2).2.2 - (nskKrawczykMap ray p hint u1 v1 t1).2.2) =
      ((if r = 0 then (1 : CReal) else 0) -
        (nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3)) * M 0 0 +
         nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 1)) * M 1 0 +
         nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 2)) * M 2 0) /
          nurbsSsiCRealOfInt hint.yDen) * (u2 - u1) +
      ((if r = 1 then (1 : CReal) else 0) -
        (nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3)) * M 0 1 +
         nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 1)) * M 1 1 +
         nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 2)) * M 2 1) /
          nurbsSsiCRealOfInt hint.yDen) * (v2 - v1) +
      ((if r = 2 then (1 : CReal) else 0) -
        (nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3)) * M 0 2 +
         nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 1)) * M 1 2 +
         nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 2)) * M 2 2) /
          nurbsSsiCRealOfInt hint.yDen) * (t2 - t1) := by
    have hf0 := hMEq 0 (by decide); have hf1 := hMEq 1 (by decide); have hf2 := hMEq 2 (by decide)
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide] at hf0 hf1 hf2
    unfold nskKrawczykMap
    have hrC : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hrC with rfl | rfl | rfl <;>
      (simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
        show (2 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide,
        show (1 : Nat) ≠ 2 by decide]; grind)
  rw [hdgEq]
  have hlo := nsk_add_le (nsk_add_le h0.1 h1.1) h2.1
  have hhi := nsk_add_le (nsk_add_le h0.2 h1.2) h2.2
  have hSumEq :
      nurbsSsiCRealOfInt (nskMa ray p box hint r 0) /
        nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) * du +
      nurbsSsiCRealOfInt (nskMa ray p box hint r 1) /
        nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) * dv +
      nurbsSsiCRealOfInt (nskMa ray p box hint r 2) /
        nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) * dt =
      (nurbsSsiCRealOfInt (nskMa ray p box hint r 0) * du +
       nurbsSsiCRealOfInt (nskMa ray p box hint r 1) * dv +
       nurbsSsiCRealOfInt (nskMa ray p box hint r 2) * dt) /
      nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) := by grind
  have hNegEq :
      -(nurbsSsiCRealOfInt (nskMa ray p box hint r 0) /
          nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) * du) +
      -(nurbsSsiCRealOfInt (nskMa ray p box hint r 1) /
          nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) * dv) +
      -(nurbsSsiCRealOfInt (nskMa ray p box hint r 2) /
          nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen) * dt) =
      -((nurbsSsiCRealOfInt (nskMa ray p box hint r 0) * du +
        nurbsSsiCRealOfInt (nskMa ray p box hint r 1) * dv +
        nurbsSsiCRealOfInt (nskMa ray p box hint r 2) * dt) /
        nurbsSsiCRealOfInt (nurbsSsiBernScale * hint.yDen)) := by grind
  exact ⟨hNegEq ▸ hlo, hSumEq ▸ hhi⟩

private theorem nsk_krawczyk_maps_in {ray : NurbsSsiRayModel} {p : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {cb wb : Int}
    (hp : NurbsSsiPatchValid p cb wb) (hin : NurbsSsiRayInputsValid ray box hint)
    (hcert : (nurbsSsiRayKrawczyk ray p box hint).status = nurbsSsiRayUniqueHit)
    {u v t : CReal} (hb : NurbsSsiInRayBoxCReal box u v t) :
    let g := nskKrawczykMap ray p hint u v t
    NurbsSsiInRayBoxCReal box g.1 g.2.1 g.2.2 := by
  have ⟨_, _, _, _, hRows⟩ := nsk_krawczyk_cert_extract hcert
  have ⟨hbdPos, hyd, hu0B, hulhB, huhB, hv0B, hvlhB, hvhB, ht0B, htlhB, hthB⟩ :
      0 < box.boxDen ∧ 0 < hint.yDen ∧ 0 ≤ box.uLo ∧ box.uLo < box.uHi ∧ box.uHi ≤ box.boxDen ∧
      0 ≤ box.vLo ∧ box.vLo < box.vHi ∧ box.vHi ≤ box.boxDen ∧
      0 < box.tLo ∧ box.tLo < box.tHi ∧ box.tHi ≤ 16 * box.boxDen := by
    rcases hin with ⟨_, _, _, _, _, _, _, _, _, hbd1, _, a, b, c, d, e, f, g, h, k, _, hyd1, _, _⟩
    exact ⟨by omega, by omega, a, b, c, d, e, f, g, h, k⟩
  let sm : Int := nurbsSsiBernScale * hint.yDen
  have hsmPos : 0 < sm := by dsimp [sm]; unfold nurbsSsiBernScale; omega
  have hsmC : (0 : CReal) < nurbsSsiCRealOfInt sm := nsk_ofI_pos hsmPos
  have hbdC : (0 : CReal) < nurbsSsiCRealOfInt box.boxDen := nsk_ofI_pos hbdPos
  have hsmNe : nurbsSsiCRealOfInt sm ≠ 0 := hsmC.2.symm
  have hbdNe : nurbsSsiCRealOfInt box.boxDen ≠ 0 := hbdC.2.symm
  let umI := nurbsSsiFloorDiv (box.uLo + box.uHi) 2
  let vmI := nurbsSsiFloorDiv (box.vLo + box.vHi) 2
  let tmI := nurbsSsiFloorDiv (box.tLo + box.tHi) 2
  let umC := nurbsSsiCRealOfInt umI / nurbsSsiCRealOfInt box.boxDen
  let vmC := nurbsSsiCRealOfInt vmI / nurbsSsiCRealOfInt box.boxDen
  let tmC := nurbsSsiCRealOfInt tmI / nurbsSsiCRealOfInt box.boxDen
  have hfu := nurbsSsi_floorDiv_spec (v := box.uLo + box.uHi) (d := 2) (by decide)
  have hfv := nurbsSsi_floorDiv_spec (v := box.vLo + box.vHi) (d := 2) (by decide)
  have hft := nurbsSsi_floorDiv_spec (v := box.tLo + box.tHi) (d := 2) (by decide)
  have hmidInBox : NurbsSsiInRayBoxCReal box umC vmC tmC :=
    ⟨nsk_div_le_div hbdC (nsk_ofI_le (by omega)), nsk_div_le_div hbdC (nsk_ofI_le (by omega)),
     nsk_div_le_div hbdC (nsk_ofI_le (by omega)), nsk_div_le_div hbdC (nsk_ofI_le (by omega)),
     nsk_div_le_div hbdC (nsk_ofI_le (by omega)), nsk_div_le_div hbdC (nsk_ofI_le (by omega))⟩
  have hrad (lo hi mI : Int) (x : CReal) (hm1 : mI - lo ≤ hi - mI)
      (hx1 : nurbsSsiCRealOfInt lo / nurbsSsiCRealOfInt box.boxDen ≤ x)
      (hx2 : x ≤ nurbsSsiCRealOfInt hi / nurbsSsiCRealOfInt box.boxDen) :
      -(nurbsSsiCRealOfInt (hi - mI) / nurbsSsiCRealOfInt box.boxDen) ≤
        x - nurbsSsiCRealOfInt mI / nurbsSsiCRealOfInt box.boxDen ∧
      x - nurbsSsiCRealOfInt mI / nurbsSsiCRealOfInt box.boxDen ≤
        nurbsSsiCRealOfInt (hi - mI) / nurbsSsiCRealOfInt box.boxDen := by
    have hI : -(hi - mI) ≤ lo - mI := by omega
    have h1 := nsk_div_le_div hbdC (nsk_ofI_le hI)
    rw [nsk_ofI_neg, nsk_ofI_sub, nsk_ofI_sub] at h1
    have hL : -(nurbsSsiCRealOfInt hi - nurbsSsiCRealOfInt mI) / nurbsSsiCRealOfInt box.boxDen =
        -(nurbsSsiCRealOfInt (hi - mI) / nurbsSsiCRealOfInt box.boxDen) := by
      rw [nsk_ofI_sub]; grind
    have hR : (nurbsSsiCRealOfInt lo - nurbsSsiCRealOfInt mI) / nurbsSsiCRealOfInt box.boxDen =
        nurbsSsiCRealOfInt lo / nurbsSsiCRealOfInt box.boxDen -
        nurbsSsiCRealOfInt mI / nurbsSsiCRealOfInt box.boxDen := by grind
    rw [hL, hR] at h1
    have h2 : nurbsSsiCRealOfInt hi / nurbsSsiCRealOfInt box.boxDen -
        nurbsSsiCRealOfInt mI / nurbsSsiCRealOfInt box.boxDen =
        nurbsSsiCRealOfInt (hi - mI) / nurbsSsiCRealOfInt box.boxDen := by rw [nsk_ofI_sub]; grind
    exact ⟨CReal.le_trans h1 (nsk_sub_le_sub hx1 (CReal.le_refl _)),
      h2 ▸ nsk_sub_le_sub hx2 (CReal.le_refl _)⟩
  have hdiff := nsk_krawczyk_diff_bound hp hin hmidInBox hb
    (hrad box.uLo box.uHi umI u (by omega) hb.1 hb.2.1)
    (hrad box.vLo box.vHi vmI v (by omega) hb.2.2.1 hb.2.2.2.1)
    (hrad box.tLo box.tHi tmI t (by omega) hb.2.2.2.2.1 hb.2.2.2.2.2)
  have hCoord (r : Nat) (hr : r < 3) :
      let g := nskKrawczykMap ray p hint u v t
      let gr := if r = 0 then g.1 else if r = 1 then g.2.1 else g.2.2
      let loI := if r = 0 then box.uLo else if r = 1 then box.vLo else box.tLo
      let hiI := if r = 0 then box.uHi else if r = 1 then box.vHi else box.tHi
      nurbsSsiCRealOfInt loI / nurbsSsiCRealOfInt box.boxDen ≤ gr ∧
      gr ≤ nurbsSsiCRealOfInt hiI / nurbsSsiCRealOfInt box.boxDen := by
    have hd := hdiff r hr; have hyf := nsk_krawczykYfEntry_sound hp hin r
    have hrI := (hRows r hr).2
    have hsmbd := nsk_mul_pos hsmC hbdC
    have hStep (loI hiI mI yfLo yfHi gVal gmVal yfVal : CReal)
        (hloI : yfHi * nurbsSsiCRealOfInt box.boxDen +
          (nurbsSsiCRealOfInt (nskMa ray p box hint r 0) * nurbsSsiCRealOfInt (box.uHi - umI) +
           nurbsSsiCRealOfInt (nskMa ray p box hint r 1) * nurbsSsiCRealOfInt (box.vHi - vmI) +
           nurbsSsiCRealOfInt (nskMa ray p box hint r 2) * nurbsSsiCRealOfInt (box.tHi - tmI)) ≤
          (mI - loI) * nurbsSsiCRealOfInt sm)
        (hhiI : (-yfLo) * nurbsSsiCRealOfInt box.boxDen +
          (nurbsSsiCRealOfInt (nskMa ray p box hint r 0) * nurbsSsiCRealOfInt (box.uHi - umI) +
           nurbsSsiCRealOfInt (nskMa ray p box hint r 1) * nurbsSsiCRealOfInt (box.vHi - vmI) +
           nurbsSsiCRealOfInt (nskMa ray p box hint r 2) * nurbsSsiCRealOfInt (box.tHi - tmI)) ≤
          (hiI - mI) * nurbsSsiCRealOfInt sm)
        (hgm : gmVal = mI / nurbsSsiCRealOfInt box.boxDen - yfVal)
        (hy1 : yfLo / nurbsSsiCRealOfInt sm ≤ yfVal) (hy2 : yfVal ≤ yfHi / nurbsSsiCRealOfInt sm)
        (hd1 : -((nurbsSsiCRealOfInt (nskMa ray p box hint r 0) *
                    (nurbsSsiCRealOfInt (box.uHi - umI) / nurbsSsiCRealOfInt box.boxDen) +
                  nurbsSsiCRealOfInt (nskMa ray p box hint r 1) *
                    (nurbsSsiCRealOfInt (box.vHi - vmI) / nurbsSsiCRealOfInt box.boxDen) +
                  nurbsSsiCRealOfInt (nskMa ray p box hint r 2) *
                    (nurbsSsiCRealOfInt (box.tHi - tmI) / nurbsSsiCRealOfInt box.boxDen)) /
                  nurbsSsiCRealOfInt sm) ≤ gVal - gmVal)
        (hd2 : gVal - gmVal ≤
                (nurbsSsiCRealOfInt (nskMa ray p box hint r 0) *
                   (nurbsSsiCRealOfInt (box.uHi - umI) / nurbsSsiCRealOfInt box.boxDen) +
                 nurbsSsiCRealOfInt (nskMa ray p box hint r 1) *
                   (nurbsSsiCRealOfInt (box.vHi - vmI) / nurbsSsiCRealOfInt box.boxDen) +
                 nurbsSsiCRealOfInt (nskMa ray p box hint r 2) *
                   (nurbsSsiCRealOfInt (box.tHi - tmI) / nurbsSsiCRealOfInt box.boxDen)) /
                 nurbsSsiCRealOfInt sm) :
        loI / nurbsSsiCRealOfInt box.boxDen ≤ gVal ∧
        gVal ≤ hiI / nurbsSsiCRealOfInt box.boxDen := by
      have hdivLo := nsk_div_le_div hsmbd hloI
      have hdivHi := nsk_div_le_div hsmbd hhiI
      constructor
      · have h1 := CReal.sub_nonneg_iff.mpr hdivLo
        have h2 := CReal.sub_nonneg_iff.mpr hy2
        have h3 := CReal.sub_nonneg_iff.mpr hd1
        have hsum := CReal.add_nonneg (CReal.add_nonneg h1 h2) h3
        have hEq :
            (mI - loI) * nurbsSsiCRealOfInt sm /
              (nurbsSsiCRealOfInt sm * nurbsSsiCRealOfInt box.boxDen) -
            (yfHi * nurbsSsiCRealOfInt box.boxDen +
             (nurbsSsiCRealOfInt (nskMa ray p box hint r 0) * nurbsSsiCRealOfInt (box.uHi - umI) +
              nurbsSsiCRealOfInt (nskMa ray p box hint r 1) * nurbsSsiCRealOfInt (box.vHi - vmI) +
              nurbsSsiCRealOfInt (nskMa ray p box hint r 2) * nurbsSsiCRealOfInt (box.tHi - tmI))) /
              (nurbsSsiCRealOfInt sm * nurbsSsiCRealOfInt box.boxDen) +
            (yfHi / nurbsSsiCRealOfInt sm - yfVal) +
            (gVal - gmVal -
              -((nurbsSsiCRealOfInt (nskMa ray p box hint r 0) *
                  (nurbsSsiCRealOfInt (box.uHi - umI) / nurbsSsiCRealOfInt box.boxDen) +
                nurbsSsiCRealOfInt (nskMa ray p box hint r 1) *
                  (nurbsSsiCRealOfInt (box.vHi - vmI) / nurbsSsiCRealOfInt box.boxDen) +
                nurbsSsiCRealOfInt (nskMa ray p box hint r 2) *
                  (nurbsSsiCRealOfInt (box.tHi - tmI) / nurbsSsiCRealOfInt box.boxDen)) /
                nurbsSsiCRealOfInt sm)) = gVal - loI / nurbsSsiCRealOfInt box.boxDen := by
          rw [hgm]; grind
        exact CReal.sub_nonneg_iff.mp (hEq ▸ hsum)
      · have h1 := CReal.sub_nonneg_iff.mpr hdivHi
        have h2 := CReal.sub_nonneg_iff.mpr hy1
        have h3 := CReal.sub_nonneg_iff.mpr hd2
        have hsum := CReal.add_nonneg (CReal.add_nonneg h1 h2) h3
        have hEq :
            (hiI - mI) * nurbsSsiCRealOfInt sm /
              (nurbsSsiCRealOfInt sm * nurbsSsiCRealOfInt box.boxDen) -
            (-yfLo * nurbsSsiCRealOfInt box.boxDen +
             (nurbsSsiCRealOfInt (nskMa ray p box hint r 0) * nurbsSsiCRealOfInt (box.uHi - umI) +
              nurbsSsiCRealOfInt (nskMa ray p box hint r 1) * nurbsSsiCRealOfInt (box.vHi - vmI) +
              nurbsSsiCRealOfInt (nskMa ray p box hint r 2) * nurbsSsiCRealOfInt (box.tHi - tmI))) /
              (nurbsSsiCRealOfInt sm * nurbsSsiCRealOfInt box.boxDen) +
            (yfVal - yfLo / nurbsSsiCRealOfInt sm) +
            ((nurbsSsiCRealOfInt (nskMa ray p box hint r 0) *
                (nurbsSsiCRealOfInt (box.uHi - umI) / nurbsSsiCRealOfInt box.boxDen) +
              nurbsSsiCRealOfInt (nskMa ray p box hint r 1) *
                (nurbsSsiCRealOfInt (box.vHi - vmI) / nurbsSsiCRealOfInt box.boxDen) +
              nurbsSsiCRealOfInt (nskMa ray p box hint r 2) *
                (nurbsSsiCRealOfInt (box.tHi - tmI) / nurbsSsiCRealOfInt box.boxDen)) /
              nurbsSsiCRealOfInt sm - (gVal - gmVal)) =
            hiI / nurbsSsiCRealOfInt box.boxDen - gVal := by
          rw [hgm]; grind
        exact CReal.sub_nonneg_iff.mp (hEq ▸ hsum)
    have hloC := nsk_ofI_le (Int.le_of_lt hrI.1); have hhiC := nsk_ofI_le (Int.le_of_lt hrI.2)
    have hrC : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hrC with rfl | rfl | rfl <;>
      (simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
        show (2 : Nat) ≠ 1 by decide] at hd hyf hloC hhiC ⊢
       rw [nsk_ofI_add, nsk_ofI_mul, nsk_ofI_add, nsk_ofI_add, nsk_ofI_mul, nsk_ofI_mul,
         nsk_ofI_mul, nsk_ofI_mul] at hloC
       conv at hloC => rhs; rw [nsk_ofI_sub]
       rw [nsk_ofI_add, nsk_ofI_mul, nsk_ofI_neg, nsk_ofI_add, nsk_ofI_add, nsk_ofI_mul,
         nsk_ofI_mul, nsk_ofI_mul, nsk_ofI_mul] at hhiC
       conv at hhiC => rhs; rw [nsk_ofI_sub]
       exact hStep _ _ _ _ _ _ _ _ hloC hhiC rfl hyf.1 hyf.2 hd.1 hd.2)
  have hc0 := hCoord 0 (by decide)
  have hc1 := hCoord 1 (by decide)
  have hc2 := hCoord 2 (by decide)
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
    show (2 : Nat) ≠ 1 by decide] at hc0 hc1 hc2
  exact ⟨hc0.1, hc0.2, hc1.1, hc1.2, hc2.1, hc2.2⟩

private theorem nsk_krawczyk_det_ne_zero {ray : NurbsSsiRayModel} {p : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {cb wb : Int}
    (hp : NurbsSsiPatchValid p cb wb) (hin : NurbsSsiRayInputsValid ray box hint)
    (hcert : (nurbsSsiRayKrawczyk ray p box hint).status = nurbsSsiRayUniqueHit)
    {u v t : CReal} (hb : NurbsSsiInRayBoxCReal box u v t) :
    nurbsSsiRayJacDetCReal ray p u v t ≠ 0 := by
  have ⟨_, normInf, hnormNn, hnormLt, hRows⟩ := nsk_krawczyk_cert_extract hcert
  have hyd : 0 < hint.yDen := by
    rcases hin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hyd1, _, _⟩
    omega
  let sm : Int := nurbsSsiBernScale * hint.yDen
  have hsmPos : 0 < sm := by dsimp [sm]; unfold nurbsSsiBernScale; omega
  have hsmC : (0 : CReal) < nurbsSsiCRealOfInt sm := nsk_ofI_pos hsmPos
  have hsmNe : nurbsSsiCRealOfInt sm ≠ 0 := hsmC.2.symm
  have hydNe : nurbsSsiCRealOfInt hint.yDen ≠ 0 := (nsk_ofI_pos hyd).2.symm
  let L : CReal := nurbsSsiCRealOfInt normInf / nurbsSsiCRealOfInt sm
  have hL1 : L < 1 := nsk_div_lt_of_lt_mul hsmC (by rw [CReal.one_mul]; exact nsk_ofI_lt hnormLt)
  let j := nurbsSsiRayJacCReal ray p u v t
  have hKerTriv (w0 w1 w2 : CReal)
      (h0 : j 0 0 * w0 + j 0 1 * w1 + j 0 2 * w2 = 0)
      (h1 : j 1 0 * w0 + j 1 1 * w1 + j 1 2 * w2 = 0)
      (h2 : j 2 0 * w0 + j 2 1 * w1 + j 2 2 * w2 = 0) : w0 = 0 ∧ w1 = 0 ∧ w2 = 0 := by
    have hMBnd (axis col : Nat) (hax : axis < 3) (hcol : col < 3) :
        nurbsSsiCRealOfInt (nurbsSsiRayFIv ray p box (col + 1) axis false) /
          nurbsSsiCRealOfInt 16384 ≤ j axis col ∧
        j axis col ≤ nurbsSsiCRealOfInt (nurbsSsiRayFIv ray p box (col + 1) axis true) /
          nurbsSsiCRealOfInt 16384 := by
      have hj := nurbsSsi_rayFIv_sound hp hin (col + 1) axis (by omega) hax
        ⟨hb.1, hb.2.1⟩ ⟨hb.2.2.1, hb.2.2.2.1⟩ ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hj; exact hj
    have ⟨δ, hδ0, hw0, hw1, hw2, hδEq⟩ := nsk_creal_abs_max3 w0 w1 w2
    have hRowW (r : Nat) (hr : r < 3) :
        let wr := if r = 0 then w0 else if r = 1 then w1 else w2;
        (-(L * δ)) ≤ wr ∧ wr ≤ L * δ := by
      have hE (c : Nat) (hc : c < 3) :
          -(nurbsSsiCRealOfInt (nskMa ray p box hint r c) / nurbsSsiCRealOfInt sm) ≤
            (if r = c then (1 : CReal) else 0) -
              (nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3)) * j 0 c +
               nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 1)) * j 1 c +
               nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 2)) * j 2 c) /
                nurbsSsiCRealOfInt hint.yDen ∧
          (if r = c then (1 : CReal) else 0) -
            (nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3)) * j 0 c +
             nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 1)) * j 1 c +
             nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 2)) * j 2 c) /
              nurbsSsiCRealOfInt hint.yDen ≤
            nurbsSsiCRealOfInt (nskMa ray p box hint r c) / nurbsSsiCRealOfInt sm := by
        have hm := nsk_krawczykMEntry_sound hyd r c (fun k hk => hMBnd k c hk hc)
        have habs := nsk_ma_bnd ray p box hint r c
        have hlo := nsk_div_le_div hsmC (nsk_ofI_le habs.1)
        have hhi := nsk_div_le_div hsmC (nsk_ofI_le habs.2.1)
        rw [nsk_ofI_neg] at hlo
        have hnegDiv : -nurbsSsiCRealOfInt (nskMa ray p box hint r c) / nurbsSsiCRealOfInt sm =
            -(nurbsSsiCRealOfInt (nskMa ray p box hint r c) / nurbsSsiCRealOfInt sm) := by grind
        exact ⟨CReal.le_trans (hnegDiv ▸ hlo) hm.1, CReal.le_trans hm.2 hhi⟩
      have hb0 := nsk_abs_mul_le (hE 0 (by decide)).1 (hE 0 (by decide)).2 hw0.1 hw0.2
      have hb1 := nsk_abs_mul_le (hE 1 (by decide)).1 (hE 1 (by decide)).2 hw1.1 hw1.2
      have hb2 := nsk_abs_mul_le (hE 2 (by decide)).1 (hE 2 (by decide)).2 hw2.1 hw2.2
      have hEqW : (if r = 0 then w0 else if r = 1 then w1 else w2) =
          ((if r = 0 then (1 : CReal) else 0) -
            (nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3)) * j 0 0 +
             nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 1)) * j 1 0 +
             nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 2)) * j 2 0) /
              nurbsSsiCRealOfInt hint.yDen) * w0 +
          ((if r = 1 then (1 : CReal) else 0) -
            (nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3)) * j 0 1 +
             nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 1)) * j 1 1 +
             nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 2)) * j 2 1) /
              nurbsSsiCRealOfInt hint.yDen) * w1 +
          ((if r = 2 then (1 : CReal) else 0) -
            (nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3)) * j 0 2 +
             nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 1)) * j 1 2 +
             nurbsSsiCRealOfInt (nurbsSsiHintAt hint (r * 3 + 2)) * j 2 2) /
              nurbsSsiCRealOfInt hint.yDen) * w2 := by
        have hrC : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hrC with rfl | rfl | rfl <;>
          (simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
            show (2 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 1 by decide,
            show (0 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 2 by decide]; grind)
      have hSumLe : nurbsSsiCRealOfInt (nskMa ray p box hint r 0) / nurbsSsiCRealOfInt sm * δ +
          nurbsSsiCRealOfInt (nskMa ray p box hint r 1) / nurbsSsiCRealOfInt sm * δ +
          nurbsSsiCRealOfInt (nskMa ray p box hint r 2) / nurbsSsiCRealOfInt sm * δ ≤ L * δ := by
        have hle := nsk_ofI_le (hRows r hr).1; simp only [nsk_ofI_add] at hle
        have hmul := CReal.mul_le_mul_of_nonneg_right (nsk_div_le_div hsmC hle) hδ0
        have hEq : (nurbsSsiCRealOfInt (nskMa ray p box hint r 0) +
            nurbsSsiCRealOfInt (nskMa ray p box hint r 1) +
            nurbsSsiCRealOfInt (nskMa ray p box hint r 2)) / nurbsSsiCRealOfInt sm * δ =
            nurbsSsiCRealOfInt (nskMa ray p box hint r 0) / nurbsSsiCRealOfInt sm * δ +
            nurbsSsiCRealOfInt (nskMa ray p box hint r 1) / nurbsSsiCRealOfInt sm * δ +
            nurbsSsiCRealOfInt (nskMa ray p box hint r 2) / nurbsSsiCRealOfInt sm * δ := by grind
        simpa [L, hEq] using hmul
      have hNegSum : -(L * δ) ≤
          -(nurbsSsiCRealOfInt (nskMa ray p box hint r 0) / nurbsSsiCRealOfInt sm * δ) +
          -(nurbsSsiCRealOfInt (nskMa ray p box hint r 1) / nurbsSsiCRealOfInt sm * δ) +
          -(nurbsSsiCRealOfInt (nskMa ray p box hint r 2) / nurbsSsiCRealOfInt sm * δ) := by
        have := CReal.neg_le_neg hSumLe; grind
      rw [hEqW]
      exact ⟨CReal.le_trans hNegSum (nsk_add_le (nsk_add_le hb0.1 hb1.1) hb2.1),
        CReal.le_trans (nsk_add_le (nsk_add_le hb0.2 hb1.2) hb2.2) hSumLe⟩
    have hr0 := hRowW 0 (by decide)
    have hr1 := hRowW 1 (by decide)
    have hr2 := hRowW 2 (by decide)
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide] at hr0 hr1 hr2
    have hδLe : δ ≤ L * δ := by
      rcases hδEq with h | h | h | h | h | h
      · have h1 := hr0.2; rwa [← h] at h1
      · have h1 := CReal.neg_le_neg hr0.1; rw [CReal.neg_neg] at h1; rwa [← h] at h1
      · have h1 := hr1.2; rwa [← h] at h1
      · have h1 := CReal.neg_le_neg hr1.1; rw [CReal.neg_neg] at h1; rwa [← h] at h1
      · have h1 := hr2.2; rwa [← h] at h1
      · have h1 := CReal.neg_le_neg hr2.1; rw [CReal.neg_neg] at h1; rwa [← h] at h1
    have hδZero : δ = 0 := Classical.byContradiction fun hne => by
      have hsub := nsk_mul_pos
        ⟨CReal.sub_nonneg_iff.mpr hL1.1, fun z => hL1.2 (CReal.sub_eq_zero_iff.mp z.symm).symm⟩
        ⟨hδ0, fun z => hne z.symm⟩
      have h0' : L * δ ≤ δ := CReal.sub_nonneg_iff.mp
        (by have hE : (1 - L) * δ = δ - L * δ := by grind
            rw [← hE]; exact hsub.1)
      have hEq : L * δ = δ := CReal.le_antisymm h0' hδLe
      exact hsub.2 (by grind)
    rw [hδZero, CReal.neg_zero] at hw0 hw1 hw2
    exact ⟨CReal.le_antisymm hw0.2 hw0.1, CReal.le_antisymm hw1.2 hw1.1,
      CReal.le_antisymm hw2.2 hw2.1⟩
  intro hdet0
  have hadj0 := hKerTriv (j 1 1 * j 2 2 - j 1 2 * j 2 1)
    (-(j 1 0 * j 2 2 - j 1 2 * j 2 0)) (j 1 0 * j 2 1 - j 1 1 * j 2 0)
    (by unfold nurbsSsiRayJacDetCReal at hdet0; grind) (by grind) (by grind)
  have hadj1 := hKerTriv (-(j 0 1 * j 2 2 - j 0 2 * j 2 1))
    (j 0 0 * j 2 2 - j 0 2 * j 2 0) (-(j 0 0 * j 2 1 - j 0 1 * j 2 0))
    (by grind) (by unfold nurbsSsiRayJacDetCReal at hdet0; grind) (by grind)
  have hadj2 := hKerTriv (j 0 1 * j 1 2 - j 0 2 * j 1 1)
    (-(j 0 0 * j 1 2 - j 0 2 * j 1 0)) (j 0 0 * j 1 1 - j 0 1 * j 1 0)
    (by grind) (by grind) (by unfold nurbsSsiRayJacDetCReal at hdet0; grind)
  by_cases h00 : j 0 0 = 0 ∧ j 0 1 = 0 ∧ j 0 2 = 0
  · by_cases h10 : j 1 0 = 0 ∧ j 1 1 = 0 ∧ j 1 2 = 0
    · by_cases h20 : j 2 0 = 0
      · exact CReal.one_ne_zero (hKerTriv 1 0 0 (by grind) (by grind) (by grind)).1
      · exact h20 (hKerTriv (-j 2 1) (j 2 0) 0 (by grind) (by grind) (by grind)).2.1
    · by_cases h1a : j 1 0 = 0
      · by_cases h1b : j 1 1 = 0
        · have h12 : j 1 2 ≠ 0 := fun z => h10 ⟨h1a, h1b, z⟩
          have h20 : j 2 0 = 0 := nsk_mul_eq_zero_left (by have := hadj0.2.1; grind) h12
          exact CReal.one_ne_zero (hKerTriv 1 0 0 (by grind) (by grind) (by grind)).1
        · have h20 : j 2 0 = 0 := nsk_mul_eq_zero_left (by have := hadj0.2.2; grind) h1b
          exact CReal.one_ne_zero (hKerTriv 1 0 0 (by grind) (by grind) (by grind)).1
      · exact h1a
          (hKerTriv (-j 1 1) (j 1 0) 0 (by grind) (by grind) (by have := hadj0.2.2; grind)).2.1
  · by_cases h0a : j 0 0 = 0
    · by_cases h0b : j 0 1 = 0
      · have h0c : j 0 2 ≠ 0 := fun z => h00 ⟨h0a, h0b, z⟩
        have h10 : j 1 0 = 0 := nsk_mul_eq_zero_left (by have := hadj2.2.1; grind) h0c
        have h20 : j 2 0 = 0 := nsk_mul_eq_zero_left (by have := hadj1.2.1; grind) h0c
        exact CReal.one_ne_zero (hKerTriv 1 0 0 (by grind) (by grind) (by grind)).1
      · have h10 : j 1 0 = 0 := nsk_mul_eq_zero_left (by have := hadj2.2.2; grind) h0b
        have h20 : j 2 0 = 0 := nsk_mul_eq_zero_left (by have := hadj1.2.2; grind) h0b
        exact CReal.one_ne_zero (hKerTriv 1 0 0 (by grind) (by grind) (by grind)).1
    · exact h0a
        (hKerTriv (-j 0 1) (j 0 0) 0
          (by grind) (by have := hadj2.2.2; grind) (by have := hadj1.2.2; grind)).2.1

/-! ## 3. Export 7 Flagship: Constructive Banach Fixed Point + Uniqueness + Transversality -/

/-- Pure-`Rat` Banach geometric tail bound for any sequence with
`|x_{k+1} - x_k| ≤ (normInf/sm)^k * 16`. -/
private theorem nsk_banach_tail_le {normInf sm : Int} (hnn : 0 ≤ normInf) (hlt : normInf < sm)
    (f : Nat → Rat)
    (hstep : ∀ k, (f (k + 1) - f k).abs ≤ ((normInf : Rat) / (sm : Rat)) ^ k * 16) :
    ∀ j n : Nat, 16 * sm.toNat * sm.toNat * 2 ^ j ≤ n →
      (f n - f (16 * sm.toNat * sm.toNat * 2 ^ j)).abs ≤ twoPowInv j := by
  have hsmPos : 0 < sm := by omega
  have hsmPosQ : (0 : Rat) < (sm : Rat) := Rat.intCast_lt_intCast.mpr hsmPos
  have hsmC : (0 : CReal) < CReal.ofRat (sm : Rat) := cReal_ofRat_lt_iff.mpr hsmPosQ
  have hsmNe : CReal.ofRat (sm : Rat) ≠ 0 := hsmC.2.symm
  let lQ : Rat := (normInf : Rat) / (sm : Rat)
  have hlQ0 : 0 ≤ lQ := nsk_rat_div_nonneg (Rat.intCast_nonneg.mpr hnn) hsmPosQ
  have hsmEqI : (sm.toNat : Int) = sm := Int.toNat_of_nonneg (Int.le_of_lt hsmPos)
  have hsmEqR : ((sm.toNat : Nat) : Rat) = (sm : Rat) := by
    have : ((sm.toNat : Nat) : Rat) = ((sm.toNat : Int) : Rat) := rfl
    rw [this, hsmEqI]
  have hlQ1 : lQ ≤ ((sm.toNat - 1 : Nat) : Rat) / (sm.toNat : Rat) := by
    dsimp only [lQ]; rw [hsmEqR, Rat.div_def, Rat.div_def]
    refine Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt (Rat.inv_pos.mpr hsmPosQ))
    have : ((sm.toNat - 1 : Nat) : Rat) = (((sm.toNat - 1 : Nat) : Int) : Rat) := rfl
    rw [this]; exact Rat.intCast_le_intCast.mpr (by omega)
  have h1mL : 1 / (sm : Rat) ≤ 1 - lQ := by
    rw [← CReal.ofRat_le_iff, nsk_ofRat_div, CReal.ofRat_sub]
    have h1 : CReal.ofRat (normInf : Rat) + 1 ≤ CReal.ofRat (sm : Rat) := by
      have := nsk_ofI_le (by omega : normInf + 1 ≤ sm); rw [nsk_ofI_add] at this; exact this
    have h2 := nsk_div_le_div hsmC h1
    have hL' : (CReal.ofRat (normInf : Rat) + 1) / CReal.ofRat (sm : Rat) =
        CReal.ofRat lQ + 1 / CReal.ofRat (sm : Rat) := by
      dsimp only [lQ]; rw [nsk_ofRat_div]; grind
    have hR' : CReal.ofRat (sm : Rat) / CReal.ofRat (sm : Rat) = 1 := by grind
    rw [hL', hR'] at h2
    have h3 := CReal.add_le_add_right (-CReal.ofRat lQ) h2
    have hE1 : CReal.ofRat lQ + 1 / CReal.ofRat (sm : Rat) + -CReal.ofRat lQ =
        1 / CReal.ofRat (sm : Rat) := by grind
    have hE2 : 1 + -CReal.ofRat lQ = 1 - CReal.ofRat lQ := by grind
    change (1 : CReal) / CReal.ofRat (sm : Rat) ≤ (1 : CReal) - CReal.ofRat lQ
    rwa [hE1, hE2] at h3
  have hMulSm {a : Rat} (ha : 0 ≤ a) : a ≤ a * (1 - lQ) * (sm : Rat) := by
    rw [← CReal.ofRat_le_iff, CReal.ofRat_mul, CReal.ofRat_mul]
    have h1 := CReal.mul_le_mul_of_nonneg_right
      (CReal.mul_le_mul_of_nonneg_left
        ((CReal.ofRat_le_iff _ _).mpr h1mL) ((CReal.ofRat_le_iff 0 _).mpr ha))
      hsmC.1
    rw [nsk_ofRat_div] at h1
    have hEq : CReal.ofRat a * (CReal.ofRat 1 / CReal.ofRat (sm : Rat)) * CReal.ofRat (sm : Rat) =
        CReal.ofRat a := by
      change CReal.ofRat a * (1 / CReal.ofRat (sm : Rat)) * CReal.ofRat (sm : Rat) = _
      grind
    rwa [hEq] at h1
  intro j n hjn
  let sj := 16 * sm.toNat * sm.toNat * 2 ^ j
  have hGeo (d : Nat) : (f (sj + d) - f sj).abs ≤ lQ ^ sj * 16 * (1 - lQ ^ d) * (sm : Rat) := by
    induction d with
    | zero =>
      simp only [Nat.add_zero, Rat.sub_self, Rat.abs_zero, Rat.pow_zero, Rat.mul_zero, Rat.zero_mul]
      exact Rat.le_refl
    | succ d ih =>
      have htri : (f (sj + (d + 1)) - f sj).abs ≤
          (f (sj + (d + 1)) - f (sj + d)).abs + (f (sj + d) - f sj).abs := by
        have heq :
            f (sj + (d + 1)) - f sj = (f (sj + (d + 1)) - f (sj + d)) + (f (sj + d) - f sj) := by
          apply CReal.ofRat_inj.mp; simp only [CReal.ofRat_sub, CReal.ofRat_add]; grind
        rw [heq]; exact nsk_rat_abs_add_le _ _
      have hs : (f (sj + (d + 1)) - f (sj + d)).abs ≤ lQ ^ (sj + d) * 16 := by
        rw [show sj + (d + 1) = (sj + d) + 1 by omega]; exact hstep (sj + d)
      have h2' := Rat.le_trans hs
        (hMulSm (Rat.mul_nonneg (nsk_rat_pow_nonneg hlQ0 _) (by decide)))
      have hEqR : lQ ^ (sj + d) * 16 * (1 - lQ) * (sm : Rat) +
          lQ ^ sj * 16 * (1 - lQ ^ d) * (sm : Rat) =
          lQ ^ sj * 16 * (1 - lQ ^ (d + 1)) * (sm : Rat) := by
        rw [nsk_rat_pow_add, Rat.pow_succ]
        apply CReal.ofRat_inj.mp; simp only [CReal.ofRat_add, CReal.ofRat_mul, CReal.ofRat_sub]
        have h1 : CReal.ofRat 1 = (1 : CReal) := rfl
        rw [h1]
        generalize CReal.ofRat (lQ ^ sj) = a; generalize CReal.ofRat (lQ ^ d) = b
        generalize CReal.ofRat lQ = c; generalize CReal.ofRat 16 = k
        generalize CReal.ofRat (sm : Rat) = s
        grind
      exact Rat.le_trans htri (hEqR ▸ nsk_rat_add_le h2' ih)
  have hd := hGeo (n - sj); rw [show sj + (n - sj) = n by omega] at hd
  have h1le : 1 - lQ ^ (n - sj) ≤ 1 := by
    have := Rat.add_le_add_left (c := (1 : Rat)).mpr
      (Rat.neg_le_neg (nsk_rat_pow_nonneg hlQ0 (n - sj)))
    rwa [Rat.neg_zero, Rat.add_zero, ← Rat.sub_eq_add_neg] at this
  have hpowNn := nsk_rat_pow_nonneg hlQ0 sj
  have hfac : lQ ^ sj * 16 * (1 - lQ ^ (n - sj)) * (sm : Rat) ≤ lQ ^ sj * 16 * (sm : Rat) := by
    rw [← CReal.ofRat_le_iff]; simp only [CReal.ofRat_mul]
    have hnnC : (0 : CReal) ≤ CReal.ofRat (lQ ^ sj * 16) :=
      (CReal.ofRat_le_iff 0 (lQ ^ sj * 16)).mpr (Rat.mul_nonneg hpowNn (by decide))
    have h1 := CReal.mul_le_mul_of_nonneg_left ((CReal.ofRat_le_iff _ _).mpr h1le) hnnC
    rw [CReal.ofRat_mul, show CReal.ofRat 1 = (1 : CReal) from rfl, CReal.mul_one] at h1
    exact CReal.mul_le_mul_of_nonneg_right h1 hsmC.1
  have hdec := nsk_rat_pow_decay (sm := sm.toNat) (by omega) hlQ0 hlQ1 sj
  have hleSched : (16 : Rat) * (sm : Rat) * (2 : Rat) ^ j ≤
      ((sm.toNat + sj : Nat) : Rat) / (sm.toNat : Rat) := by
    rw [← CReal.ofRat_le_iff, nsk_ofRat_div, CReal.ofRat_mul, CReal.ofRat_mul]
    have hsmNatC : (0 : CReal) < CReal.ofRat ((sm.toNat : Nat) : Rat) := hsmEqR ▸ hsmC
    apply (cReal_le_div_iff hsmNatC).mpr
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_mul, CReal.ofRat_le_iff]
    have hnat : 16 * sm.toNat * sm.toNat * 2 ^ j ≤ sm.toNat + sj := by dsimp [sj]; omega
    have hL : ((16 * sm.toNat * sm.toNat * 2 ^ j : Nat) : Rat) =
        (16 : Rat) * (sm : Rat) * (2 : Rat) ^ j * (sm.toNat : Rat) := by
      apply CReal.ofRat_inj.mp
      simp only [← hsmEqR, Rat.natCast_mul, Rat.natCast_pow, CReal.ofRat_mul]; grind
    exact hL ▸ Rat.natCast_le_natCast.mpr hnat
  have h2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hleSched hpowNn) hdec
  have hBnd : lQ ^ sj * 16 * (sm : Rat) ≤ twoPowInv j := by
    unfold twoPowInv
    rw [← CReal.ofRat_le_iff, nsk_ofRat_div, CReal.ofRat_mul, CReal.ofRat_mul]
    have h2pC : (0 : CReal) < CReal.ofRat ((2 : Rat) ^ j) :=
      cReal_ofRat_lt_iff.mpr (Rat.pow_pos (by decide))
    apply (cReal_le_div_iff h2pC).mpr
    have h2C := (CReal.ofRat_le_iff _ _).mpr h2; simp only [CReal.ofRat_mul] at h2C
    have hEq :
        CReal.ofRat (lQ ^ sj) * CReal.ofRat 16 * CReal.ofRat (sm : Rat) *
          CReal.ofRat ((2 : Rat) ^ j) =
        CReal.ofRat 16 * CReal.ofRat (sm : Rat) * CReal.ofRat ((2 : Rat) ^ j) *
          CReal.ofRat (lQ ^ sj) := by
      grind
    rwa [hEq]
  exact Rat.le_trans (Rat.le_trans hd hfac) hBnd

/-- **[EXPORT 7 FLAGSHIP — KRAWCZYK UNIQUE TRANSVERSE ROOT]** When
`brep_nurbs_ray_patch_krawczyk_cert` returns `UNIQUE_HIT`, there exists a **UNIQUE**
transverse ray–patch intersection `(u*, v*, t*) ∈ box` in `CReal³` with `t* > 0`,
`S(u*, v*) = R(t*)`, and `det(J(u*, v*, t*)) ≠ 0`! -/
public theorem nurbs_ray_krawczyk_unique_root {ray : NurbsSsiRayModel} {p : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {cb wb : Int}
    (hp : NurbsSsiPatchValid p cb wb) (hin : NurbsSsiRayInputsValid ray box hint)
    (hcert : (nurbsSsiRayKrawczyk ray p box hint).status = nurbsSsiRayUniqueHit) :
    ∃ u v t : CReal,
      NurbsSsiInRayBoxCReal box u v t ∧
      (0 : CReal) < t ∧
      nurbsSsiPatchEvalCReal p u v = nurbsSsiRayEvalCReal ray t ∧
      nurbsSsiRayJacDetCReal ray p u v t ≠ 0 ∧
      ∀ u' v' t' : CReal,
        NurbsSsiInRayBoxCReal box u' v' t' →
        nurbsSsiPatchEvalCReal p u' v' = nurbsSsiRayEvalCReal ray t' →
        u' = u ∧ v' = v ∧ t' = t := by
  have ⟨hdetNe, normInf, hnormNn, hnormLt, hRows⟩ := nsk_krawczyk_cert_extract hcert
  have ⟨hbdPos, hyd, hu0B, hulhB, huhB, hv0B, hvlhB, hvhB, ht0B, htlhB, hthB⟩ :
      0 < box.boxDen ∧ 0 < hint.yDen ∧ 0 ≤ box.uLo ∧ box.uLo < box.uHi ∧ box.uHi ≤ box.boxDen ∧
      0 ≤ box.vLo ∧ box.vLo < box.vHi ∧ box.vHi ≤ box.boxDen ∧
      0 < box.tLo ∧ box.tLo < box.tHi ∧ box.tHi ≤ 16 * box.boxDen := by
    rcases hin with ⟨_, _, _, _, _, _, _, _, _, hbd1, _, a, b, c, d, e, f, g, h, k, _, hyd1, _, _⟩
    exact ⟨by omega, by omega, a, b, c, d, e, f, g, h, k⟩
  let sm : Int := nurbsSsiBernScale * hint.yDen
  have hsmPos : 0 < sm := by dsimp [sm]; unfold nurbsSsiBernScale; omega
  have hsmC : (0 : CReal) < nurbsSsiCRealOfInt sm := nsk_ofI_pos hsmPos
  have hsmNe : nurbsSsiCRealOfInt sm ≠ 0 := hsmC.2.symm
  have hbdC : (0 : CReal) < nurbsSsiCRealOfInt box.boxDen := nsk_ofI_pos hbdPos
  let L : CReal := nurbsSsiCRealOfInt normInf / nurbsSsiCRealOfInt sm
  have hL1 : L < 1 := nsk_div_lt_of_lt_mul hsmC (by rw [CReal.one_mul]; exact nsk_ofI_lt hnormLt)
  have hgLip {u1 v1 t1 u2 v2 t2 δ : CReal}
      (hb1 : NurbsSsiInRayBoxCReal box u1 v1 t1) (hb2 : NurbsSsiInRayBoxCReal box u2 v2 t2)
      (hδ0 : (0 : CReal) ≤ δ)
      (hdu : -δ ≤ u2 - u1 ∧ u2 - u1 ≤ δ) (hdv : -δ ≤ v2 - v1 ∧ v2 - v1 ≤ δ)
      (hdt : -δ ≤ t2 - t1 ∧ t2 - t1 ≤ δ) :
      let g1 := nskKrawczykMap ray p hint u1 v1 t1;
      let g2 := nskKrawczykMap ray p hint u2 v2 t2;
      (-(L * δ)) ≤ g2.1 - g1.1 ∧ g2.1 - g1.1 ≤ L * δ ∧
      (-(L * δ)) ≤ g2.2.1 - g1.2.1 ∧ g2.2.1 - g1.2.1 ≤ L * δ ∧
      (-(L * δ)) ≤ g2.2.2 - g1.2.2 ∧ g2.2.2 - g1.2.2 ≤ L * δ := by
    have hR (r : Nat) (hr : r < 3) :
        (nurbsSsiCRealOfInt (nskMa ray p box hint r 0) * δ +
         nurbsSsiCRealOfInt (nskMa ray p box hint r 1) * δ +
         nurbsSsiCRealOfInt (nskMa ray p box hint r 2) * δ) / nurbsSsiCRealOfInt sm ≤ L * δ := by
      have hle := nsk_ofI_le (hRows r hr).1; simp only [nsk_ofI_add] at hle
      have h1 := CReal.mul_le_mul_of_nonneg_right (nsk_div_le_div hsmC hle) hδ0
      have hEq : (nurbsSsiCRealOfInt (nskMa ray p box hint r 0) +
          nurbsSsiCRealOfInt (nskMa ray p box hint r 1) +
          nurbsSsiCRealOfInt (nskMa ray p box hint r 2)) / nurbsSsiCRealOfInt sm * δ =
          (nurbsSsiCRealOfInt (nskMa ray p box hint r 0) * δ +
           nurbsSsiCRealOfInt (nskMa ray p box hint r 1) * δ +
           nurbsSsiCRealOfInt (nskMa ray p box hint r 2) * δ) /
            nurbsSsiCRealOfInt sm := by grind
      simpa [L, hEq] using h1
    have h0 := nsk_krawczyk_diff_bound hp hin hb1 hb2 hdu hdv hdt 0 (by decide)
    have h1 := nsk_krawczyk_diff_bound hp hin hb1 hb2 hdu hdv hdt 1 (by decide)
    have h2 := nsk_krawczyk_diff_bound hp hin hb1 hb2 hdu hdv hdt 2 (by decide)
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide] at h0 h1 h2
    exact ⟨CReal.le_trans (CReal.neg_le_neg (hR 0 (by decide))) h0.1,
      CReal.le_trans h0.2 (hR 0 (by decide)),
      CReal.le_trans (CReal.neg_le_neg (hR 1 (by decide))) h1.1,
      CReal.le_trans h1.2 (hR 1 (by decide)),
      CReal.le_trans (CReal.neg_le_neg (hR 2 (by decide))) h2.1,
      CReal.le_trans h2.2 (hR 2 (by decide))⟩
  -- Rational Banach iteration `x_{k+1} = g_Q(x_k)` starting at box midpoint `mQ`:
  let bdQ : Rat := (box.boxDen : Rat)
  let mQ : Rat × Rat × Rat :=
    ((nurbsSsiFloorDiv (box.uLo + box.uHi) 2 : Rat) / bdQ,
     (nurbsSsiFloorDiv (box.vLo + box.vHi) 2 : Rat) / bdQ,
     (nurbsSsiFloorDiv (box.tLo + box.tHi) 2 : Rat) / bdQ)
  let iter : Nat → Rat × Rat × Rat := Nat.rec mQ (fun _ pt => nskKrawczykMapRat ray p hint pt)
  let inBoxQ (pt : Rat × Rat × Rat) : Prop :=
    (box.uLo : Rat) / bdQ ≤ pt.1 ∧ pt.1 ≤ (box.uHi : Rat) / bdQ ∧
    (box.vLo : Rat) / bdQ ≤ pt.2.1 ∧ pt.2.1 ≤ (box.vHi : Rat) / bdQ ∧
    (box.tLo : Rat) / bdQ ≤ pt.2.2 ∧ pt.2.2 ≤ (box.tHi : Rat) / bdQ
  have hInBoxQ_iff (pt : Rat × Rat × Rat) :
      inBoxQ pt ↔
      NurbsSsiInRayBoxCReal box (CReal.ofRat pt.1) (CReal.ofRat pt.2.1) (CReal.ofRat pt.2.2) := by
    unfold inBoxQ NurbsSsiInRayBoxCReal nurbsSsiCRealOfInt
    simp only [← nsk_ofRat_div, CReal.ofRat_le_iff]
    exact Iff.rfl
  have hIterInBox (k : Nat) : inBoxQ (iter k) := by
    induction k with
    | zero =>
      rw [hInBoxQ_iff]
      have hfu := nurbsSsi_floorDiv_spec (v := box.uLo + box.uHi) (d := 2) (by decide)
      have hfv := nurbsSsi_floorDiv_spec (v := box.vLo + box.vHi) (d := 2) (by decide)
      have hft := nurbsSsi_floorDiv_spec (v := box.tLo + box.tHi) (d := 2) (by decide)
      unfold NurbsSsiInRayBoxCReal nurbsSsiCRealOfInt
      change _ ≤ CReal.ofRat ((nurbsSsiFloorDiv (box.uLo + box.uHi) 2 : Rat) / (box.boxDen : Rat)) ∧
        CReal.ofRat ((nurbsSsiFloorDiv (box.uLo + box.uHi) 2 : Rat) / (box.boxDen : Rat)) ≤ _ ∧
        _ ≤ CReal.ofRat ((nurbsSsiFloorDiv (box.vLo + box.vHi) 2 : Rat) / (box.boxDen : Rat)) ∧
        CReal.ofRat ((nurbsSsiFloorDiv (box.vLo + box.vHi) 2 : Rat) / (box.boxDen : Rat)) ≤ _ ∧
        _ ≤ CReal.ofRat ((nurbsSsiFloorDiv (box.tLo + box.tHi) 2 : Rat) / (box.boxDen : Rat)) ∧
        CReal.ofRat ((nurbsSsiFloorDiv (box.tLo + box.tHi) 2 : Rat) / (box.boxDen : Rat)) ≤ _
      simp only [nsk_ofRat_div]
      exact ⟨nsk_div_le_div hbdC (nsk_ofI_le (by omega)),
        nsk_div_le_div hbdC (nsk_ofI_le (by omega)),
        nsk_div_le_div hbdC (nsk_ofI_le (by omega)),
        nsk_div_le_div hbdC (nsk_ofI_le (by omega)),
        nsk_div_le_div hbdC (nsk_ofI_le (by omega)),
        nsk_div_le_div hbdC (nsk_ofI_le (by omega))⟩
    | succ k ih =>
      rw [hInBoxQ_iff] at ih ⊢
      have hg := nsk_krawczyk_maps_in hp hin hcert ih
      have hq := nsk_ofRat_krawczykMapRat ray p hint (iter k)
      change NurbsSsiInRayBoxCReal box (CReal.ofRat (nskKrawczykMapRat ray p hint (iter k)).1)
        (CReal.ofRat (nskKrawczykMapRat ray p hint (iter k)).2.1)
        (CReal.ofRat (nskKrawczykMapRat ray p hint (iter k)).2.2)
      rw [hq.1, hq.2.1, hq.2.2]; exact hg
  let lQ : Rat := (normInf : Rat) / (sm : Rat)
  let diamQ : Rat := 16
  have hsmPosQ : (0 : Rat) < (sm : Rat) := Rat.intCast_lt_intCast.mpr hsmPos
  have hlQ0 : 0 ≤ lQ := nsk_rat_div_nonneg (Rat.intCast_nonneg.mpr hnormNn) hsmPosQ
  have hStepBound (k : Nat) :
      ((iter (k + 1)).1 - (iter k).1).abs ≤ lQ ^ k * diamQ ∧
      ((iter (k + 1)).2.1 - (iter k).2.1).abs ≤ lQ ^ k * diamQ ∧
      ((iter (k + 1)).2.2 - (iter k).2.2).abs ≤ lQ ^ k * diamQ := by
    induction k with
    | zero =>
      have h0 := hIterInBox 0; have h1 := hIterInBox 1
      have hDiam {lo hi : Int} {a b : Rat} (hlo : 0 ≤ lo) (hhi : hi ≤ 16 * box.boxDen)
          (ha1 : (lo : Rat) / bdQ ≤ a) (ha2 : a ≤ (hi : Rat) / bdQ)
          (hb1 : (lo : Rat) / bdQ ≤ b) (hb2 : b ≤ (hi : Rat) / bdQ) : (b - a).abs ≤ diamQ := by
        have hbdQ : (0 : Rat) < bdQ := Rat.intCast_lt_intCast.mpr hbdPos
        have hhi16 : (hi : Rat) / bdQ ≤ 16 := by
          rw [Rat.div_def]
          have hle : (hi : Rat) ≤ 16 * bdQ := by
            have := Rat.intCast_le_intCast.mpr hhi; rwa [Rat.intCast_mul] at this
          have hm := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt (Rat.inv_pos.mpr hbdQ))
          rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hbdQ), Rat.mul_one] at hm
        have hlo0 : (0 : Rat) ≤ (lo : Rat) / bdQ :=
          nsk_rat_div_nonneg (Rat.intCast_nonneg.mpr hlo) hbdQ
        have ha0 := Rat.le_trans hlo0 ha1; have hb0 := Rat.le_trans hlo0 hb1
        have ha16 := Rat.le_trans ha2 hhi16; have hb16 := Rat.le_trans hb2 hhi16
        rw [nsk_rat_abs_le_iff]
        exact ⟨Rat.le_trans (Rat.neg_le_neg ha16) (by
            have := Rat.add_le_add_right (c := -a).mpr hb0
            rwa [Rat.zero_add, ← Rat.sub_eq_add_neg] at this),
          Rat.le_trans (by
            have := Rat.add_le_add_left (c := b).mpr (Rat.neg_le_neg ha0)
            rwa [Rat.neg_zero, Rat.add_zero, ← Rat.sub_eq_add_neg] at this) hb16⟩
      simp only [Rat.pow_zero, Rat.one_mul]
      exact ⟨hDiam hu0B (by omega) h0.1 h0.2.1 h1.1 h1.2.1,
        hDiam hv0B (by omega) h0.2.2.1 h0.2.2.2.1 h1.2.2.1 h1.2.2.2.1,
        hDiam (by omega) hthB h0.2.2.2.2.1 h0.2.2.2.2.2 h1.2.2.2.2.1 h1.2.2.2.2.2⟩
    | succ k ih =>
      have hk := (hInBoxQ_iff (iter k)).mp (hIterInBox k)
      have hk1 := (hInBoxQ_iff (iter (k + 1))).mp (hIterInBox (k + 1))
      have hδNn : (0 : CReal) ≤ CReal.ofRat (lQ ^ k * diamQ) :=
        (CReal.ofRat_le_iff 0 _).mpr (Rat.mul_nonneg (nsk_rat_pow_nonneg hlQ0 k) (by decide))
      have hlift {a b : Rat} (h : a.abs ≤ b) :
          -CReal.ofRat b ≤ CReal.ofRat a ∧ CReal.ofRat a ≤ CReal.ofRat b := by
        have ⟨h1, h2⟩ := (nsk_rat_abs_le_iff a b).mp h
        exact ⟨CReal.ofRat_neg b ▸ (CReal.ofRat_le_iff _ _).mpr h1, (CReal.ofRat_le_iff _ _).mpr h2⟩
      have hlip := hgLip hk hk1 hδNn
        (by simpa [CReal.ofRat_sub] using hlift ih.1)
        (by simpa [CReal.ofRat_sub] using hlift ih.2.1)
        (by simpa [CReal.ofRat_sub] using hlift ih.2.2)
      have hq1 := nsk_ofRat_krawczykMapRat ray p hint (iter k)
      have hq2 := nsk_ofRat_krawczykMapRat ray p hint (iter (k + 1))
      have hLpow : L * CReal.ofRat (lQ ^ k * diamQ) = CReal.ofRat (lQ ^ (k + 1) * diamQ) := by
        change CReal.ofRat (normInf : Rat) / CReal.ofRat (sm : Rat) *
          CReal.ofRat (lQ ^ k * diamQ) = _
        rw [← nsk_ofRat_div, ← CReal.ofRat_mul]; congr 1
        rw [Rat.pow_succ, ← Rat.mul_assoc, Rat.mul_comm lQ (lQ ^ k)]
      rw [hLpow] at hlip
      have hback {x y b : Rat}
          (h1 : -CReal.ofRat b ≤ CReal.ofRat y - CReal.ofRat x)
          (h2 : CReal.ofRat y - CReal.ofRat x ≤ CReal.ofRat b) : (y - x).abs ≤ b := by
        rw [nsk_rat_abs_le_iff, ← CReal.ofRat_le_iff, ← CReal.ofRat_le_iff,
          CReal.ofRat_neg, CReal.ofRat_sub]
        exact ⟨h1, h2⟩
      exact ⟨hback (hq1.1 ▸ hq2.1 ▸ hlip.1) (hq1.1 ▸ hq2.1 ▸ hlip.2.1),
        hback (hq1.2.1 ▸ hq2.2.1 ▸ hlip.2.2.1) (hq1.2.1 ▸ hq2.2.1 ▸ hlip.2.2.2.1),
        hback (hq1.2.2 ▸ hq2.2.2 ▸ hlip.2.2.2.2.1) (hq1.2.2 ▸ hq2.2.2 ▸ hlip.2.2.2.2.2)⟩
  -- Telescope & schedule `sched j = 16 * sm^2 * 2^j`:
  let sched (j : Nat) : Nat := 16 * sm.toNat * sm.toNat * 2 ^ j
  have hTailLe (j n : Nat) (hjn : sched j ≤ n) :
      ((iter n).1 - (iter (sched j)).1).abs ≤ twoPowInv j ∧
      ((iter n).2.1 - (iter (sched j)).2.1).abs ≤ twoPowInv j ∧
      ((iter n).2.2 - (iter (sched j)).2.2).abs ≤ twoPowInv j :=
    ⟨nsk_banach_tail_le hnormNn hnormLt (fun k => (iter k).1) (fun k => (hStepBound k).1) j n hjn,
     nsk_banach_tail_le hnormNn hnormLt
       (fun k => (iter k).2.1) (fun k => (hStepBound k).2.1) j n hjn,
     nsk_banach_tail_le hnormNn hnormLt
       (fun k => (iter k).2.2) (fun k => (hStepBound k).2.2) j n hjn⟩
  have hReg (coord : Rat × Rat × Rat → Rat)
      (hc : ∀ j n, sched j ≤ n → (coord (iter n) - coord (iter (sched j))).abs ≤ twoPowInv j) :
      ∀ j k : Nat,
        (coord (iter (sched j)) - coord (iter (sched k))).abs ≤ twoPowInv j + twoPowInv k := by
    intro j k
    by_cases hjk : j ≤ k
    · have h1 := hc j (sched k) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hjk))
      have hneg : (coord (iter (sched j)) - coord (iter (sched k))).abs =
          (coord (iter (sched k)) - coord (iter (sched j))).abs := by
        rw [show coord (iter (sched j)) - coord (iter (sched k)) =
          -(coord (iter (sched k)) - coord (iter (sched j))) by
          apply CReal.ofRat_inj.mp; simp only [CReal.ofRat_sub, CReal.ofRat_neg]; grind,
          Rat.abs_neg]
      rw [hneg]
      exact Rat.le_trans h1 (by
        have := Rat.add_le_add_left (c := twoPowInv j).mpr (nsk_twoPowInv_nonneg k)
        rwa [Rat.add_zero] at this)
    · have h1 := hc k (sched j)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      exact Rat.le_trans h1 (by
        have := Rat.add_le_add_right (c := twoPowInv k).mpr (nsk_twoPowInv_nonneg j)
        rwa [Rat.zero_add] at this)
  let rU : RegSeq :=
    ⟨fun j => (iter (sched j)).1, hReg (fun x => x.1) (fun j n h => (hTailLe j n h).1)⟩
  let rV : RegSeq :=
    ⟨fun j => (iter (sched j)).2.1, hReg (fun x => x.2.1) (fun j n h => (hTailLe j n h).2.1)⟩
  let rT : RegSeq :=
    ⟨fun j => (iter (sched j)).2.2, hReg (fun x => x.2.2) (fun j n h => (hTailLe j n h).2.2)⟩
  let uStar : CReal := Quotient.mk RegSeq.setoid rU
  let vStar : CReal := Quotient.mk RegSeq.setoid rV
  let tStar : CReal := Quotient.mk RegSeq.setoid rT
  have hbdQ : (0 : Rat) < bdQ := Rat.intCast_lt_intCast.mpr hbdPos
  have hStarInBox : NurbsSsiInRayBoxCReal box uStar vStar tStar := by
    have hu := nsk_regSeq_in_bounds rU
      (by
        rw [Rat.div_def, Rat.div_def]
        exact Rat.mul_le_mul_of_nonneg_right
          (Rat.intCast_le_intCast.mpr (Int.le_of_lt hulhB)) (Rat.le_of_lt (Rat.inv_pos.mpr hbdQ)))
      (fun j => ⟨(hIterInBox (sched j)).1, (hIterInBox (sched j)).2.1⟩)
    have hv := nsk_regSeq_in_bounds rV
      (by
        rw [Rat.div_def, Rat.div_def]
        exact Rat.mul_le_mul_of_nonneg_right
          (Rat.intCast_le_intCast.mpr (Int.le_of_lt hvlhB)) (Rat.le_of_lt (Rat.inv_pos.mpr hbdQ)))
      (fun j => ⟨(hIterInBox (sched j)).2.2.1, (hIterInBox (sched j)).2.2.2.1⟩)
    have ht := nsk_regSeq_in_bounds rT
      (by
        rw [Rat.div_def, Rat.div_def]
        exact Rat.mul_le_mul_of_nonneg_right
          (Rat.intCast_le_intCast.mpr (Int.le_of_lt htlhB)) (Rat.le_of_lt (Rat.inv_pos.mpr hbdQ)))
      (fun j => ⟨(hIterInBox (sched j)).2.2.2.2.1, (hIterInBox (sched j)).2.2.2.2.2⟩)
    unfold NurbsSsiInRayBoxCReal nurbsSsiCRealOfInt
    simp only [bdQ, nsk_ofRat_div] at hu hv ht
    exact ⟨hu.1, hu.2, hv.1, hv.2, ht.1, ht.2⟩
  have hStarFix : nskKrawczykMap ray p hint uStar vStar tStar = (uStar, vStar, tStar) := by
    have hClose4 (j : Nat) :
        let g := nskKrawczykMap ray p hint uStar vStar tStar;
        (-CReal.ofRat (4 * twoPowInv j)) ≤ g.1 - uStar ∧
        g.1 - uStar ≤ CReal.ofRat (4 * twoPowInv j) ∧
        (-CReal.ofRat (4 * twoPowInv j)) ≤ g.2.1 - vStar ∧
        g.2.1 - vStar ≤ CReal.ofRat (4 * twoPowInv j) ∧
        (-CReal.ofRat (4 * twoPowInv j)) ≤ g.2.2 - tStar ∧
        g.2.2 - tStar ≤ CReal.ofRat (4 * twoPowInv j) := by
      have hu := nsk_regSeq_close rU j
      have hv := nsk_regSeq_close rV j
      have ht := nsk_regSeq_close rT j
      have h2pNn : (0 : CReal) ≤ CReal.ofRat (twoPowInv j) :=
        (CReal.ofRat_le_iff 0 _).mpr (nsk_twoPowInv_nonneg j)
      have hlip := hgLip ((hInBoxQ_iff (iter (sched j))).mp (hIterInBox (sched j)))
        hStarInBox h2pNn hu hv ht
      have hstepJ := hTailLe j (sched j + 1) (Nat.le_succ _)
      have hqJ := nsk_ofRat_krawczykMapRat ray p hint (iter (sched j))
      have hLle : L * CReal.ofRat (twoPowInv j) ≤ CReal.ofRat (twoPowInv j) := by
        have := CReal.mul_le_mul_of_nonneg_right hL1.1 h2pNn; rwa [CReal.one_mul] at this
      have hLift {a : Rat} (h : a.abs ≤ twoPowInv j) :
          -CReal.ofRat (twoPowInv j) ≤ CReal.ofRat a ∧
          CReal.ofRat a ≤ CReal.ofRat (twoPowInv j) := by
        have ⟨h1, h2⟩ := (nsk_rat_abs_le_iff a (twoPowInv j)).mp h
        exact ⟨CReal.ofRat_neg _ ▸ (CReal.ofRat_le_iff _ _).mpr h1, (CReal.ofRat_le_iff _ _).mpr h2⟩
      have hs0 := hLift hstepJ.1; have hs1 := hLift hstepJ.2.1; have hs2 := hLift hstepJ.2.2
      simp only [CReal.ofRat_sub] at hs0 hs1 hs2
      have hcomb (gx gm xm xs : CReal)
          (h1 : -(L * CReal.ofRat (twoPowInv j)) ≤ gx - gm ∧
            gx - gm ≤ L * CReal.ofRat (twoPowInv j))
          (h2 : -CReal.ofRat (twoPowInv j) ≤ gm - xm ∧ gm - xm ≤ CReal.ofRat (twoPowInv j))
          (h3 : -CReal.ofRat (twoPowInv j) ≤ xs - xm ∧ xs - xm ≤ CReal.ofRat (twoPowInv j)) :
          -CReal.ofRat (4 * twoPowInv j) ≤ gx - xs ∧ gx - xs ≤ CReal.ofRat (4 * twoPowInv j) := by
        have h1' : -CReal.ofRat (twoPowInv j) ≤ gx - gm ∧ gx - gm ≤ CReal.ofRat (twoPowInv j) :=
          ⟨CReal.le_trans (CReal.neg_le_neg hLle) h1.1, CReal.le_trans h1.2 hLle⟩
        have h3' : -CReal.ofRat (twoPowInv j) ≤ xm - xs ∧ xm - xs ≤ CReal.ofRat (twoPowInv j) :=
          ⟨by have hneg := CReal.neg_le_neg h3.2
              have hE : -(xs - xm) = xm - xs := by grind
              rwa [hE] at hneg,
           by have hneg := CReal.neg_le_neg h3.1
              have hE1 : -(xs - xm) = xm - xs := by grind
              rw [CReal.neg_neg, hE1] at hneg; exact hneg⟩
        have hlo := nsk_add_le (nsk_add_le h1'.1 h2.1) h3'.1
        have hhi := nsk_add_le (nsk_add_le h1'.2 h2.2) h3'.2
        have hMid : gx - gm + (gm - xm) + (xm - xs) = gx - xs := by grind
        rw [hMid] at hlo hhi
        rw [CReal.ofRat_mul]
        change -(4 * CReal.ofRat (twoPowInv j)) ≤ _ ∧ _ ≤ 4 * CReal.ofRat (twoPowInv j)
        have h34 :
            CReal.ofRat (twoPowInv j) + CReal.ofRat (twoPowInv j) + CReal.ofRat (twoPowInv j) ≤
            4 * CReal.ofRat (twoPowInv j) := by
          have := CReal.add_le_add_left (3 * CReal.ofRat (twoPowInv j)) h2pNn
          have hL' : 3 * CReal.ofRat (twoPowInv j) + 0 =
              CReal.ofRat (twoPowInv j) + CReal.ofRat (twoPowInv j) +
                CReal.ofRat (twoPowInv j) := by grind
          have hR' : 3 * CReal.ofRat (twoPowInv j) + CReal.ofRat (twoPowInv j) =
              4 * CReal.ofRat (twoPowInv j) := by grind
          rwa [hL', hR'] at this
        have hNeg34 : -(4 * CReal.ofRat (twoPowInv j)) ≤
            -CReal.ofRat (twoPowInv j) + -CReal.ofRat (twoPowInv j) +
              -CReal.ofRat (twoPowInv j) := by
          have := CReal.neg_le_neg h34
          have hE :
              -(CReal.ofRat (twoPowInv j) + CReal.ofRat (twoPowInv j) +
                CReal.ofRat (twoPowInv j)) =
              -CReal.ofRat (twoPowInv j) + -CReal.ofRat (twoPowInv j) +
                -CReal.ofRat (twoPowInv j) := by grind
          rwa [hE] at this
        exact ⟨CReal.le_trans hNeg34 hlo, CReal.le_trans hhi h34⟩
      exact ⟨(hcomb _ _ _ _ ⟨hlip.1, hlip.2.1⟩ (hqJ.1 ▸ hs0) hu).1,
        (hcomb _ _ _ _ ⟨hlip.1, hlip.2.1⟩ (hqJ.1 ▸ hs0) hu).2,
        (hcomb _ _ _ _ ⟨hlip.2.2.1, hlip.2.2.2.1⟩ (hqJ.2.1 ▸ hs1) hv).1,
        (hcomb _ _ _ _ ⟨hlip.2.2.1, hlip.2.2.2.1⟩ (hqJ.2.1 ▸ hs1) hv).2,
        (hcomb _ _ _ _ ⟨hlip.2.2.2.2.1, hlip.2.2.2.2.2⟩ (hqJ.2.2 ▸ hs2) ht).1,
        (hcomb _ _ _ _ ⟨hlip.2.2.2.2.1, hlip.2.2.2.2.2⟩ (hqJ.2.2 ▸ hs2) ht).2⟩
    exact Prod.ext
      (CReal.sub_eq_zero_iff.mp
        (nsk_creal_zero_of_le_four_twoPowInv fun j => ⟨(hClose4 j).1, (hClose4 j).2.1⟩))
      (Prod.ext
        (CReal.sub_eq_zero_iff.mp
          (nsk_creal_zero_of_le_four_twoPowInv fun j => ⟨(hClose4 j).2.2.1, (hClose4 j).2.2.2.1⟩))
        (CReal.sub_eq_zero_iff.mp
          (nsk_creal_zero_of_le_four_twoPowInv fun j =>
            ⟨(hClose4 j).2.2.2.2.1, (hClose4 j).2.2.2.2.2⟩)))
  refine ⟨uStar, vStar, tStar, hStarInBox, (nsk_box_in_01 hin hStarInBox).2.2.2.2,
    (nsk_krawczyk_hit_iff_fix hp hin hdetNe hStarInBox).mpr hStarFix,
    nsk_krawczyk_det_ne_zero hp hin hcert hStarInBox, fun u' v' t' hb' hhit' => ?_⟩
  have hfix' := (nsk_krawczyk_hit_iff_fix hp hin hdetNe hb').mp hhit'
  have ⟨δ, hδ0, hdu, hdv, hdt, hδEq⟩ := nsk_creal_abs_max3 (u' - uStar) (v' - vStar) (t' - tStar)
  have hlip := hgLip hStarInBox hb' hδ0 hdu hdv hdt
  rw [hStarFix, hfix'] at hlip
  have hδLe : δ ≤ L * δ := by
    rcases hδEq with h | h | h | h | h | h
    · have h1 := hlip.2.1; rwa [← h] at h1
    · have h1 := CReal.neg_le_neg hlip.1; rw [CReal.neg_neg] at h1; rwa [← h] at h1
    · have h1 := hlip.2.2.2.1; rwa [← h] at h1
    · have h1 := CReal.neg_le_neg hlip.2.2.1; rw [CReal.neg_neg] at h1; rwa [← h] at h1
    · have h1 := hlip.2.2.2.2.2; rwa [← h] at h1
    · have h1 := CReal.neg_le_neg hlip.2.2.2.2.1; rw [CReal.neg_neg] at h1; rwa [← h] at h1
  have hδZero : δ = 0 := Classical.byContradiction fun hne => by
    have hsub := nsk_mul_pos
      ⟨CReal.sub_nonneg_iff.mpr hL1.1, fun z => hL1.2 (CReal.sub_eq_zero_iff.mp z.symm).symm⟩
      ⟨hδ0, fun z => hne z.symm⟩
    have h0' : L * δ ≤ δ := CReal.sub_nonneg_iff.mp
      (by have hE : (1 - L) * δ = δ - L * δ := by grind
          rw [← hE]; exact hsub.1)
    have hEq : L * δ = δ := CReal.le_antisymm h0' hδLe
    exact hsub.2 (by grind)
  rw [hδZero, CReal.neg_zero] at hdu hdv hdt
  exact ⟨CReal.sub_eq_zero_iff.mp (CReal.le_antisymm hdu.2 hdu.1),
    CReal.sub_eq_zero_iff.mp (CReal.le_antisymm hdv.2 hdv.1),
    CReal.sub_eq_zero_iff.mp (CReal.le_antisymm hdt.2 hdt.1)⟩

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbs_ray_krawczyk_unique_root

end LeanQbe.T.Examples.BRep.Proofs
