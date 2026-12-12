/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import Init.Grind.Ring.Field
public import Init.Grind.Ordered.Ring
public import Init.Grind.Ordered.Field
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mathlib `Lean.Grind` Field & LinearOrder Instances for `CReal` & `CComplex`

Registers `CReal` as a characteristic-0 ordered `Lean.Grind.Field` (`Std.IsLinearOrder`,
`Std.LawfulOrderLT`, `Lean.Grind.OrderedAdd`, `Lean.Grind.OrderedRing`, `Lean.Grind.IsCharP 0`,
`Lean.Grind.NoNatZeroDivisors`) and `CComplex` as a characteristic-0 `Lean.Grind.Field`
(`IsCharP 0`, `NoNatZeroDivisors`) purely over Lean 4 `Init` (`<= std3`, `0` `sorry`).

Also provides terminating downward `@[grind =]` bridges for `CReal.ofRat` and all named
`CComplex.{cAdd,cSub,cMul,cNeg,cInv,cDiv,cPow,zero,one}` operations so `grind` fires directly on
existing `Ref/Real`, `Ref/Ca`, `RealAlgebra`, `CaSoundness`, and `QqbarMath` goals.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

/-! ## 1. `CReal` Power, Inverse, Order, & `Lean.Grind.Field` / `OrderedRing` Instances -/

public instance : Pow CReal Nat := ⟨CReal.pow⟩

@[expose] public noncomputable def CReal.zpow (x : CReal) : Int → CReal
  | .ofNat n => x ^ n
  | .negSucc n => (x ^ (n + 1))⁻¹

public noncomputable instance : Pow CReal Int := ⟨CReal.zpow⟩

public theorem CReal.inv_one : (1 : CReal)⁻¹ = 1 := by
  have h := CReal.mul_inv_cancel CReal.one_ne_zero
  rwa [CReal.one_mul] at h

public theorem CReal.inv_inv (a : CReal) : a⁻¹⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h := CReal.mul_inv_cancel ha
      rw [h0, CReal.mul_zero] at h
      exact CReal.one_ne_zero h.symm
    have h1 := CReal.mul_inv_cancel hne
    have h2 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

public theorem CReal.zpow_neg (a : CReal) (n : Int) : a ^ (-n) = (a ^ n)⁻¹ := by
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      change CReal.pow a 0 = (CReal.pow a 0)⁻¹
      simp only [CReal.pow, CReal.inv_one]
    | succ j => rfl
  | negSucc j =>
    change CReal.zpow a (Int.ofNat (j + 1)) = (CReal.zpow a (Int.negSucc j))⁻¹
    dsimp only [CReal.zpow]
    exact (CReal.inv_inv (a ^ (j + 1))).symm

public noncomputable instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc
  add_comm := CReal.add_comm
  add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel
  sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc
  mul_comm := CReal.mul_comm
  mul_one := CReal.mul_one
  one_mul := CReal.one_mul
  left_distrib := CReal.mul_add
  right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul
  mul_zero := CReal.mul_zero
  pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (CReal.pow a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv
  zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero
  mul_inv_cancel := CReal.mul_inv_cancel
  zpow_zero _ := rfl
  zpow_succ a n := by
    rw [← Int.natCast_add_one]
    exact CReal.mul_comm a (CReal.pow a n)
  zpow_neg := CReal.zpow_neg

public instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    constructor
    · intro h
      apply Classical.byContradiction; intro hne
      have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
      rw [h] at hpos; exact absurd hpos (by decide)
    · intro h; subst h; rfl

public instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

public instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl
  le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm
  le_total := CReal.le_total

public theorem CReal.lt_iff (a b : CReal) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  change (a ≤ b ∧ a ≠ b) ↔ a ≤ b ∧ ¬ b ≤ a
  constructor
  · rintro ⟨hle, hne⟩; exact ⟨hle, fun hba => hne (CReal.le_antisymm hle hba)⟩
  · rintro ⟨hle, hnle⟩; exact ⟨hle, fun heq => hnle (heq ▸ CReal.le_refl a)⟩

public instance : Std.LawfulOrderLT CReal where
  lt_iff := CReal.lt_iff

public theorem CReal.add_le_left_iff {a b : CReal} (c : CReal) : a ≤ b ↔ a + c ≤ b + c := by
  constructor
  · exact CReal.add_le_add_right c
  · intro h
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'

public instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff := CReal.add_le_left_iff

public theorem CReal.zero_lt_one : (0 : CReal) < 1 :=
  ⟨(CReal.ofRat_le_iff 0 1).mpr (by decide), CReal.one_ne_zero.symm⟩

public theorem CReal.mul_lt_mul_of_pos_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have hprod : c * (b - a) = 0 := by
    rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp hprod with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

public theorem CReal.mul_lt_mul_of_pos_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]
  exact CReal.mul_lt_mul_of_pos_left h hc

public instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := CReal.zero_lt_one
  mul_lt_mul_of_pos_left := CReal.mul_lt_mul_of_pos_left
  mul_lt_mul_of_pos_right := CReal.mul_lt_mul_of_pos_right

/-! ## 2. Downward `@[grind =]` Homomorphism Bridge for `CReal.ofRat` -/

@[grind =] public theorem CReal.ofRat_ofNat (n : Nat) :
    CReal.ofRat (OfNat.ofNat n) = OfNat.ofNat n := rfl

@[grind =] public theorem CReal.ofRat_natCast (n : Nat) :
    CReal.ofRat (n : Rat) = (n : CReal) := rfl

@[grind =] public theorem CReal.ofRat_intCast (z : Int) :
    CReal.ofRat (z : Rat) = (z : CReal) := rfl

@[grind =] public theorem CReal.ofRat_add_grind (p q : Rat) :
    CReal.ofRat (p + q) = CReal.ofRat p + CReal.ofRat q := CReal.ofRat_add p q

@[grind =] public theorem CReal.ofRat_sub_grind (p q : Rat) :
    CReal.ofRat (p - q) = CReal.ofRat p - CReal.ofRat q := CReal.ofRat_sub p q

@[grind =] public theorem CReal.ofRat_neg_grind (p : Rat) :
    CReal.ofRat (-p) = -CReal.ofRat p := CReal.ofRat_neg p

@[grind =] public theorem CReal.ofRat_mul_grind (p q : Rat) :
    CReal.ofRat (p * q) = CReal.ofRat p * CReal.ofRat q := CReal.ofRat_mul p q

@[grind =] public theorem CReal.ofRat_inv (q : Rat) :
    CReal.ofRat q⁻¹ = (CReal.ofRat q)⁻¹ := by
  by_cases hq : q = 0
  · subst hq; rw [Rat.inv_zero, CReal.ofRat_zero, CReal.inv_zero]
  · have hne : CReal.ofRat q ≠ 0 := fun h => hq (CReal.ofRat_inj.mp h)
    have hmul : CReal.ofRat q * CReal.ofRat q⁻¹ = 1 := by
      rw [← CReal.ofRat_mul, Rat.mul_inv_cancel q hq]; rfl
    have h2 : CReal.ofRat q * (CReal.ofRat q⁻¹ - (CReal.ofRat q)⁻¹) = 0 := by
      rw [CReal.mul_sub, hmul, CReal.mul_inv_cancel hne, CReal.sub_self]
    rcases CReal.mul_eq_zero_iff.mp h2 with h0 | hsub
    · exact absurd h0 hne
    · exact CReal.sub_eq_zero_iff.mp hsub

@[grind =] public theorem CReal.ofRat_div (p q : Rat) :
    CReal.ofRat (p / q) = CReal.ofRat p / CReal.ofRat q := by
  rw [Rat.div_def, CReal.ofRat_mul, CReal.ofRat_inv, CReal.div_eq_mul_inv]

@[grind =] public theorem CReal.ofRat_pow_grind (q : Rat) (n : Nat) :
    CReal.ofRat (q ^ n) = (CReal.ofRat q) ^ n := CReal.ofRat_pow q n

@[grind =] public theorem CReal.ofRat_le_iff_grind (p q : Rat) :
    CReal.ofRat p ≤ CReal.ofRat q ↔ p ≤ q := CReal.ofRat_le_iff p q

@[grind =] public theorem CReal.ofRat_lt_iff (p q : Rat) :
    CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  rw [CReal.lt_iff, CReal.ofRat_le_iff, CReal.ofRat_le_iff]
  constructor
  · rintro ⟨hle, hnle⟩; exact Rat.not_le.mp hnle
  · intro hlt; exact ⟨Rat.le_of_lt hlt, Rat.not_le.mpr hlt⟩

/-! ## 3. `CComplex` Operators, `Lean.Grind.Field`, & `@[grind =]` Bridges -/

public instance (n : Nat) : OfNat CComplex n := ⟨CComplex.ofRat n⟩
public instance : NatCast CComplex := ⟨fun n => CComplex.ofRat n⟩
public instance : IntCast CComplex := ⟨fun z => CComplex.ofRat z⟩
public instance : Add CComplex := ⟨CComplex.cAdd⟩
public instance : Sub CComplex := ⟨CComplex.cSub⟩
public instance : Mul CComplex := ⟨CComplex.cMul⟩
public instance : Neg CComplex := ⟨CComplex.cNeg⟩
public noncomputable instance : Inv CComplex := ⟨CComplex.cInv⟩
public noncomputable instance : Div CComplex := ⟨CComplex.cDiv⟩
public instance : Pow CComplex Nat := ⟨CComplex.cPow⟩

@[expose] public noncomputable def CComplex.zpow (z : CComplex) : Int → CComplex
  | .ofNat n => z ^ n
  | .negSucc n => (z ^ (n + 1))⁻¹

public noncomputable instance : Pow CComplex Int := ⟨CComplex.zpow⟩

public theorem CComplex.zero_ne_one : (0 : CComplex) ≠ 1 := fun h =>
  CReal.one_ne_zero (congrArg Prod.fst h).symm

public theorem CComplex.cInv_zero : (0 : CComplex)⁻¹ = 0 := by
  apply Prod.ext <;> dsimp [Inv.inv, CComplex.cInv, CComplex.normSq, OfNat.ofNat, CComplex.ofRat]
  · grind
  · grind

public theorem CComplex.cInv_one : (1 : CComplex)⁻¹ = 1 := by
  have h : CComplex.cMul CComplex.one (CComplex.cInv CComplex.one) = CComplex.one :=
    CComplex.cMul_cInv_cancel CComplex.zero_ne_one.symm
  rw [CComplex.one_cMul] at h
  exact h

public theorem CComplex.cInv_inv (z : CComplex) : z⁻¹⁻¹ = z := by
  by_cases hz : z = 0
  · subst hz; rw [CComplex.cInv_zero, CComplex.cInv_zero]
  · have hne : CComplex.cInv z ≠ CComplex.zero := fun h0 => by
      have h := CComplex.cMul_cInv_cancel hz
      rw [h0, CComplex.cMul_zero] at h
      exact CComplex.zero_ne_one h
    have h1 := CComplex.cMul_cInv_cancel hne
    have h2 := congrArg (CComplex.cMul z) h1
    rw [← CComplex.cMul_assoc, CComplex.cMul_cInv_cancel hz, CComplex.one_cMul,
      CComplex.cMul_one] at h2
    exact h2

public theorem CComplex.zpow_neg (z : CComplex) (n : Int) : z ^ (-n) = (z ^ n)⁻¹ := by
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      change CComplex.cPow z 0 = (CComplex.cPow z 0)⁻¹
      change (1 : CComplex) = (1 : CComplex)⁻¹
      exact CComplex.cInv_one.symm
    | succ j => rfl
  | negSucc j =>
    change CComplex.zpow z (Int.ofNat (j + 1)) = (CComplex.zpow z (Int.negSucc j))⁻¹
    dsimp only [CComplex.zpow]
    exact (CComplex.cInv_inv (z ^ (j + 1))).symm

public noncomputable instance : Lean.Grind.Field CComplex where
  nsmul := ⟨fun (n : Nat) (z : CComplex) => (n : CComplex) * z⟩
  zsmul := ⟨fun (i : Int) (z : CComplex) => (i : CComplex) * z⟩
  add_assoc := CComplex.cAdd_assoc
  add_comm := CComplex.cAdd_comm
  add_zero := CComplex.cAdd_zero
  neg_add_cancel z := by
    change CComplex.cAdd (CComplex.cNeg z) z = CComplex.zero
    rw [CComplex.cAdd_comm]; exact CComplex.cAdd_cNeg z
  sub_eq_add_neg := CComplex.cSub_eq_cAdd_cNeg
  mul_assoc := CComplex.cMul_assoc
  mul_comm := CComplex.cMul_comm
  mul_one := CComplex.cMul_one
  one_mul := CComplex.one_cMul
  left_distrib := CComplex.cMul_cAdd
  right_distrib := CComplex.cAdd_cMul
  zero_mul := CComplex.zero_cMul
  mul_zero := CComplex.cMul_zero
  pow_zero _ := rfl
  pow_succ z n := CComplex.cMul_comm z (CComplex.cPow z n)
  ofNat_succ n := by
    apply Prod.ext
    · change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
      grind
    · change (0 : CReal) = 0 + 0; grind
  intCast_neg i := by
    apply Prod.ext
    · change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat); grind
    · change (0 : CReal) = -0; grind
  neg_zsmul i z := by
    change CComplex.cMul (CComplex.ofRat ((-i : Int) : Rat)) z =
      CComplex.cNeg (CComplex.cMul (CComplex.ofRat (i : Rat)) z)
    rw [Rat.intCast_neg, CComplex.ofRat_neg, CComplex.cNeg_cMul]
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := CComplex.zero_ne_one
  inv_zero := CComplex.cInv_zero
  mul_inv_cancel := CComplex.cMul_cInv_cancel
  zpow_zero _ := rfl
  zpow_succ z n := by
    rw [← Int.natCast_add_one]
    exact CComplex.cMul_comm z (CComplex.cPow z n)
  zpow_neg := CComplex.zpow_neg

public instance : Lean.Grind.IsCharP CComplex 0 :=
  Lean.Grind.IsCharP.mk' 0 CComplex fun x => by
    change (CReal.ofRat (x : Rat), (0 : CReal)) = (CReal.ofRat 0, (0 : CReal)) ↔ x % 0 = 0
    rw [Nat.mod_zero]
    constructor
    · intro h
      have h1 : CReal.ofRat (x : Rat) = CReal.ofRat 0 := congrArg Prod.fst h
      have h2 := CReal.ofRat_inj.mp h1
      apply Classical.byContradiction; intro hne
      have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
      rw [h2] at hpos; exact absurd hpos (by decide)
    · intro h; subst h; rfl

public instance : Lean.Grind.NoNatZeroDivisors CComplex :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

/-! ### `@[grind =]` Operator Bridges for Named `CComplex` Operations -/

@[grind =] public theorem CComplex.cAdd_eq_add (z w : CComplex) :
    CComplex.cAdd z w = z + w := rfl

@[grind =] public theorem CComplex.cSub_eq_sub (z w : CComplex) :
    CComplex.cSub z w = z - w := rfl

@[grind =] public theorem CComplex.cMul_eq_mul (z w : CComplex) :
    CComplex.cMul z w = z * w := rfl

@[grind =] public theorem CComplex.cNeg_eq_neg (z : CComplex) :
    CComplex.cNeg z = -z := rfl

@[grind =] public theorem CComplex.cInv_eq_inv (z : CComplex) :
    CComplex.cInv z = z⁻¹ := rfl

@[grind =] public theorem CComplex.cDiv_eq_div (z w : CComplex) :
    CComplex.cDiv z w = z / w := rfl

@[grind =] public theorem CComplex.cPow_eq_pow (z : CComplex) (n : Nat) :
    CComplex.cPow z n = z ^ n := rfl

@[grind =] public theorem CComplex.zero_eq_zero : CComplex.zero = (0 : CComplex) := rfl

@[grind =] public theorem CComplex.one_eq_one : CComplex.one = (1 : CComplex) := rfl

@[grind =] public theorem CComplex.ofReal_add_grind (x y : CReal) :
    CComplex.ofReal (x + y) = CComplex.ofReal x + CComplex.ofReal y := CComplex.ofReal_add x y

@[grind =] public theorem CComplex.ofReal_neg_grind (x : CReal) :
    CComplex.ofReal (-x) = -CComplex.ofReal x := CComplex.ofReal_neg x

@[grind =] public theorem CComplex.ofReal_mul_grind (x y : CReal) :
    CComplex.ofReal (x * y) = CComplex.ofReal x * CComplex.ofReal y := CComplex.ofReal_mul x y

@[grind =] public theorem CComplex.ofRat_ofNat (n : Nat) :
    CComplex.ofRat (OfNat.ofNat n) = OfNat.ofNat n := rfl

@[grind =] public theorem CComplex.ofRat_natCast (n : Nat) :
    CComplex.ofRat (n : Rat) = (n : CComplex) := rfl

@[grind =] public theorem CComplex.ofRat_intCast (z : Int) :
    CComplex.ofRat (z : Rat) = (z : CComplex) := rfl

@[grind =] public theorem CComplex.ofRat_add_grind (p q : Rat) :
    CComplex.ofRat (p + q) = CComplex.ofRat p + CComplex.ofRat q := CComplex.ofRat_add p q

@[grind =] public theorem CComplex.ofRat_neg_grind (p : Rat) :
    CComplex.ofRat (-p) = -CComplex.ofRat p := CComplex.ofRat_neg p

@[grind =] public theorem CComplex.ofRat_mul_grind (p q : Rat) :
    CComplex.ofRat (p * q) = CComplex.ofRat p * CComplex.ofRat q := CComplex.ofRat_mul p q

@[grind =] public theorem CComplex.ofRat_sub (p q : Rat) :
    CComplex.ofRat (p - q) = CComplex.ofRat p - CComplex.ofRat q := by
  rw [Rat.sub_eq_add_neg, CComplex.ofRat_add, CComplex.ofRat_neg]; grind

@[grind =] public theorem CComplex.ofRat_inv (q : Rat) :
    CComplex.ofRat q⁻¹ = (CComplex.ofRat q)⁻¹ := by
  by_cases hq : q = 0
  · subst hq; rw [Rat.inv_zero]; exact CComplex.cInv_zero.symm
  · have hne : CComplex.ofRat q ≠ 0 := fun h => hq (CReal.ofRat_inj.mp (congrArg Prod.fst h))
    have hmul : CComplex.ofRat q * CComplex.ofRat q⁻¹ = 1 := by
      change CComplex.cMul (CComplex.ofRat q) (CComplex.ofRat q⁻¹) = CComplex.one
      rw [← CComplex.ofRat_mul, Rat.mul_inv_cancel q hq]; rfl
    have hinv : CComplex.ofRat q * (CComplex.ofRat q)⁻¹ = 1 := CComplex.cMul_cInv_cancel hne
    have hsub : CComplex.ofRat q * (CComplex.ofRat q⁻¹ - (CComplex.ofRat q)⁻¹) = 0 := by grind
    rcases CComplex.cMul_eq_zero_iff.mp hsub with h0 | h0
    · exact absurd h0 hne
    · grind

@[grind =] public theorem CComplex.ofRat_div (p q : Rat) :
    CComplex.ofRat (p / q) = CComplex.ofRat p / CComplex.ofRat q := by
  rw [Rat.div_def, CComplex.ofRat_mul, CComplex.ofRat_inv]; rfl

/-! ## 4. One-Line `grind` Smoke Tests & `#assert_std3` Guards -/

private theorem smoke_binet_phi_psi (s5 : CReal) (hs5 : s5 * s5 = CReal.ofRat 5) :
    let phi := CReal.ofRat (1 / 2) * (1 + s5)
    let psi := CReal.ofRat (1 / 2) * (1 - s5)
    phi * phi = phi + 1 ∧ psi * psi = psi + 1 := by
  grind

private theorem smoke_complex_sqrt_alg (x y r u v : CReal)
    (hr : r * r = x * x + y * y)
    (hu : u * u = CReal.ofRat (1 / 2) * (r + x))
    (hv : v * v = CReal.ofRat (1 / 2) * (r - x)) :
    u * u - v * v = x ∧ (u * v + v * u) * (u * v + v * u) = y * y := by
  grind

private theorem smoke_brahmagupta (z w : CComplex) :
    CComplex.normSq (CComplex.cMul z w) = CComplex.normSq z * CComplex.normSq w := by
  dsimp [CComplex.normSq, CComplex.cMul]; grind

private theorem smoke_creal_linarith (a b c : CReal) (h1 : a ≤ b) (h2 : b < c) :
    a / 2 + b / 2 < c := by
  grind

private theorem smoke_ccomplex_field (z w : CComplex) (hw : w ≠ 0) :
    CComplex.cMul (CComplex.cDiv z w) w + CComplex.cSub w z = w := by
  grind

#assert_std3 CReal.inv_zero
#assert_std3 CReal.div_eq_mul_inv
#assert_std3 CReal.inv_inv
#assert_std3 CReal.lt_iff
#assert_std3 CReal.mul_lt_mul_of_pos_left
#assert_std3 CReal.ofRat_div
#assert_std3 CComplex.cInv_inv
#assert_std3 CComplex.ofRat_div
#assert_std3 smoke_binet_phi_psi
#assert_std3 smoke_complex_sqrt_alg
#assert_std3 smoke_brahmagupta
#assert_std3 smoke_creal_linarith
#assert_std3 smoke_ccomplex_field

end LeanQbe.T.Examples.Flint.Proofs
