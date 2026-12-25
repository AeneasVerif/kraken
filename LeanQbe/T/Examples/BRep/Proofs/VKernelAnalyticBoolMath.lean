/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Grind.Ring.Field
import Init.Grind.Ordered.Ring
import Init.Grind.Ordered.Field
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega

/-!
# Mathematical Soundness & Exact `i128` / `CReal³` Proofs for Stage V4a Analytic Boolean Engine
  (`BRep/Proofs/VKernelAnalyticBoolMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `0` ISA imports,
`0` `Flint.Proofs.RealGrind`, `0` `BRep.Proofs.CRealBridge`, `100%` `#assert_std3`,
all public decls prefixed `vkab*` / `Vkab*`) mathematical foundations for
`NativeBRepVKernelAnalyticBool`:
1. Exact 128-bit pure-GPR arithmetic (`vkab_umul64_hi_exact`, `vkab_mul128_hi_exact`,
   `vkab_mul_u64_i64_hi_exact`, `vkab_cmp_mul128_exact`, `vkab_i128_add_mul64_exact`).
2. Overflow-free `i64`/`i128` bounds across ALL 5 analytic surfaces (`Plane`, `Cylinder`,
   `Cone`, `Sphere`, `Torus`) in exact integer `SO(3)` frames, exact `CReal³` (`Set3`)
   polynomial sign equivalence, non-collinear `StepExportV3` `AXIS2_PLACEMENT_3D` guarantee,
   and exact bottom-up CSG DAG classification soundness.
3. Fast-Path coincident/internal wall cancellation, escalation detector soundness,
   persistent `TopoName` TNP uniqueness & `DIFF`/`WR5` flip parity, watertight twin
   involution & single-cycle loop bijection, and `StepExportV3` face-packing soundness.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` Setup (`0` `RealGrind`/`CRealBridge`) -/

private noncomputable def vkabPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkabPowNC x n

private noncomputable def vkabZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkabPowNC x n
  | .negSucc n => (vkabPowNC x (n + 1))⁻¹

private theorem vkab_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem vkab_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem vkab_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vkab_ofRat_lt_iff 0 1).mpr (by decide)

private theorem vkab_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vkab_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h1 : a⁻¹ * (a⁻¹)⁻¹ = 1 := CReal.mul_inv_cancel hne
    have h2 : a * (a⁻¹ * (a⁻¹)⁻¹) = a * 1 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vkab_zpow_neg (a : CReal) (n : Int) :
    vkabZPowNC a (-n) = (vkabZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkab_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkab_inv_inv (vkabPowNC a (j + 1))).symm

private theorem vkab_mul_lt_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem vkab_mul_lt_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vkab_mul_lt_left h hc

private noncomputable local instance : Pow CReal Nat := ⟨vkabPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkabZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkabPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv; zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero; mul_inv_cancel := CReal.mul_inv_cancel; zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkabPowNC a n)
  zpow_neg := vkab_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private local instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl; le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm; le_total := CReal.le_total

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vkab_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vkab_zero_lt_one
  mul_lt_mul_of_pos_left := vkab_mul_lt_left
  mul_lt_mul_of_pos_right := vkab_mul_lt_right

private noncomputable abbrev crI (z : Int) : CReal := CReal.ofRat (z : Rat)

private theorem crI_add (a b : Int) : crI (a + b) = crI a + crI b := by
  rw [crI, Rat.intCast_add, CReal.ofRat_add]

private theorem crI_sub (a b : Int) : crI (a - b) = crI a - crI b := by
  rw [crI, Rat.intCast_sub, CReal.ofRat_sub]

private theorem crI_mul (a b : Int) : crI (a * b) = crI a * crI b := by
  rw [crI, Rat.intCast_mul, CReal.ofRat_mul]

private theorem crI_le_iff (a b : Int) : crI a ≤ crI b ↔ a ≤ b := by
  rw [crI, CReal.ofRat_le_iff, Rat.intCast_le_intCast]

private theorem crI_lt_iff (a b : Int) : crI a < crI b ↔ a < b := by
  rw [vkab_lt_iff, crI_le_iff, crI_le_iff]; omega

private theorem crI_eq_iff (a b : Int) : crI a = crI b ↔ a = b :=
  ⟨fun h => by have := (crI_le_iff a b).mp (h ▸ CReal.le_refl _)
               have := (crI_le_iff b a).mp (h ▸ CReal.le_refl _); omega,
   fun h => h ▸ rfl⟩

/-! ## 1. Exact 128-Bit Pure-GPR Arithmetic Soundness -/

/-- Exact 4-way 32-bit partial-product proof for `brep_vkab_umul64_hi`. -/
public theorem vkab_umul64_hi_exact (ua ub : Nat) (hua : ua < 2 ^ 64) (hub : ub < 2 ^ 64) :
    let a0 := ua % 2 ^ 32
    let a1 := ua / 2 ^ 32
    let b0 := ub % 2 ^ 32
    let b1 := ub / 2 ^ 32
    let p00 := a0 * b0
    let p01 := a0 * b1
    let p10 := a1 * b0
    let p11 := a1 * b1
    let mid := p00 / 2 ^ 32 + p01 % 2 ^ 32 + p10 % 2 ^ 32
    (p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32) = vkabUmul64Hi ua ub ∧
    p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32 < 2 ^ 64 := by
  dsimp only [vkabUmul64Hi]
  have ha0 : ua % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb0 : ub % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha1 : ua / 2 ^ 32 < 2 ^ 32 := by omega
  have hb1 : ub / 2 ^ 32 < 2 ^ 32 := by omega
  have huaEq : ua = (ua / 2 ^ 32) * 2 ^ 32 + ua % 2 ^ 32 := by omega
  have hubEq : ub = (ub / 2 ^ 32) * 2 ^ 32 + ub % 2 ^ 32 := by omega
  have hprod : ua * ub =
      ((ua / 2 ^ 32) * (ub / 2 ^ 32) +
       ((ua % 2 ^ 32) * (ub / 2 ^ 32)) / 2 ^ 32 +
       ((ua / 2 ^ 32) * (ub % 2 ^ 32)) / 2 ^ 32 +
       (((ua % 2 ^ 32) * (ub % 2 ^ 32)) / 2 ^ 32 +
        ((ua % 2 ^ 32) * (ub / 2 ^ 32)) % 2 ^ 32 +
        ((ua / 2 ^ 32) * (ub % 2 ^ 32)) % 2 ^ 32) / 2 ^ 32) * 2 ^ 64 +
      (((((ua % 2 ^ 32) * (ub % 2 ^ 32)) / 2 ^ 32 +
         ((ua % 2 ^ 32) * (ub / 2 ^ 32)) % 2 ^ 32 +
         ((ua / 2 ^ 32) * (ub % 2 ^ 32)) % 2 ^ 32) % 2 ^ 32) * 2 ^ 32 +
       ((ua % 2 ^ 32) * (ub % 2 ^ 32)) % 2 ^ 32) := by
    have h1 := Nat.div_add_mod ((ua % 2 ^ 32) * (ub % 2 ^ 32)) (2 ^ 32)
    have h2 := Nat.div_add_mod ((ua % 2 ^ 32) * (ub / 2 ^ 32)) (2 ^ 32)
    have h3 := Nat.div_add_mod ((ua / 2 ^ 32) * (ub % 2 ^ 32)) (2 ^ 32)
    have h4 := Nat.div_add_mod
      (((ua % 2 ^ 32) * (ub % 2 ^ 32)) / 2 ^ 32 +
       ((ua % 2 ^ 32) * (ub / 2 ^ 32)) % 2 ^ 32 +
       ((ua / 2 ^ 32) * (ub % 2 ^ 32)) % 2 ^ 32) (2 ^ 32)
    conv => lhs; rw [huaEq, hubEq]
    grind
  have hremLt :
      (((((ua % 2 ^ 32) * (ub % 2 ^ 32)) / 2 ^ 32 +
         ((ua % 2 ^ 32) * (ub / 2 ^ 32)) % 2 ^ 32 +
         ((ua / 2 ^ 32) * (ub % 2 ^ 32)) % 2 ^ 32) % 2 ^ 32) * 2 ^ 32 +
       ((ua % 2 ^ 32) * (ub % 2 ^ 32)) % 2 ^ 32) < 2 ^ 64 := by
    have hr1 : (((ua % 2 ^ 32) * (ub % 2 ^ 32)) / 2 ^ 32 +
         ((ua % 2 ^ 32) * (ub / 2 ^ 32)) % 2 ^ 32 +
         ((ua / 2 ^ 32) * (ub % 2 ^ 32)) % 2 ^ 32) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hr2 : ((ua % 2 ^ 32) * (ub % 2 ^ 32)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hdiv : (ua * ub) / 2 ^ 64 =
      (ua / 2 ^ 32) * (ub / 2 ^ 32) +
      ((ua % 2 ^ 32) * (ub / 2 ^ 32)) / 2 ^ 32 +
      ((ua / 2 ^ 32) * (ub % 2 ^ 32)) / 2 ^ 32 +
      (((ua % 2 ^ 32) * (ub % 2 ^ 32)) / 2 ^ 32 +
       ((ua % 2 ^ 32) * (ub / 2 ^ 32)) % 2 ^ 32 +
       ((ua / 2 ^ 32) * (ub % 2 ^ 32)) % 2 ^ 32) / 2 ^ 32 := by
    rw [hprod, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 64),
      Nat.div_eq_of_lt hremLt, Nat.zero_add]
  have hlt : ua * ub < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hua hub
  exact ⟨hdiv.symm, by rw [hdiv.symm]; exact Nat.div_lt_of_lt_mul hlt⟩

/-- Hacker's Delight signed 64×64 high word theorem (`brep_vkab_mul128_hi`). -/
public theorem vkab_mul128_hi_exact (a b : BitVec 64) :
    let uhi := BitVec.ofNat 64 (vkabUmul64Hi a.toNat b.toNat)
    let h1 := if a.slt 0#64 then uhi - b else uhi
    let h2 := if b.slt 0#64 then h1 - a else h1
    h2 = BitVec.ofInt 64 (vkabMul128Hi a.toInt b.toInt) ∧
    vkabInI64 (vkabMul128Hi a.toInt b.toInt) := by
  dsimp only [vkabUmul64Hi, vkabMul128Hi, vkabInI64]
  change (let uhi := BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)
          let h1 := if a.slt 0#64 then uhi - b else uhi
          (if b.slt 0#64 then h1 - a else h1) = BitVec.ofInt 64 (a.toInt * b.toInt / 2 ^ 64)) ∧
         (-(2 ^ 63 : Int) ≤ a.toInt * b.toInt / 2 ^ 64 ∧ a.toInt * b.toInt / 2 ^ 64 < 2 ^ 63)
  have haLt : a.toNat < 2 ^ 64 := a.isLt
  have hbLt : b.toNat < 2 ^ 64 := b.isLt
  have haInt : a.toInt =
      if a.toNat < 2 ^ 63 then (a.toNat : Int) else (a.toNat : Int) - 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hbInt : b.toInt =
      if b.toNat < 2 ^ 63 then (b.toNat : Int) else (b.toNat : Int) - 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have haSlt : a.slt 0#64 = true ↔ 2 ^ 63 ≤ a.toNat := by
    rw [BitVec.slt_iff_toInt_lt, show (0#64 : BitVec 64).toInt = 0 from rfl, haInt]
    split <;> omega
  have hbSlt : b.slt 0#64 = true ↔ 2 ^ 63 ≤ b.toNat := by
    rw [BitVec.slt_iff_toInt_lt, show (0#64 : BitVec 64).toInt = 0 from rfl, hbInt]
    split <;> omega
  have hDivU : (((a.toNat * b.toNat) / 2 ^ 64 : Nat) : Int) =
      ((a.toNat : Int) * (b.toNat : Int)) / (2 ^ 64 : Int) := by
    have : ((a.toNat : Int) * (b.toNat : Int)) = ((a.toNat * b.toNat : Nat) : Int) :=
      (Int.natCast_mul _ _).symm
    rw [this]; omega
  have hRange : -(2 ^ 63 : Int) ≤ (a.toInt * b.toInt) / (2 ^ 64 : Int) ∧
      (a.toInt * b.toInt) / (2 ^ 64 : Int) < 2 ^ 63 := by
    have h1 := a.le_toInt; have h2 := a.toInt_lt
    have h3 := b.le_toInt; have h4 := b.toInt_lt
    have := Int.mul_nonneg (a := a.toInt + 2 ^ 63) (b := b.toInt + 2 ^ 63) (by omega) (by omega)
    have := Int.mul_nonneg (a := 2 ^ 63 - a.toInt) (b := b.toInt + 2 ^ 63) (by omega) (by omega)
    have := Int.mul_nonneg (a := a.toInt + 2 ^ 63) (b := 2 ^ 63 - b.toInt) (by omega) (by omega)
    have := Int.mul_nonneg (a := 2 ^ 63 - a.toInt) (b := 2 ^ 63 - b.toInt) (by omega) (by omega)
    have hLo : -(2 ^ 63 : Int) * 2 ^ 64 ≤ a.toInt * b.toInt := by grind
    have hHi : a.toInt * b.toInt < 2 ^ 63 * 2 ^ 64 := by grind
    omega
  refine ⟨?_, hRange⟩
  have hOfIntNat : ∀ (x : Int),
      (BitVec.ofInt 64 x).toNat = (x % (2 ^ 64 : Int)).toNat := fun x => by
    rw [BitVec.toNat_ofInt]; rfl
  have hUeq : BitVec.ofNat 64 ((a.toNat * b.toNat) / 2 ^ 64) =
      BitVec.ofInt 64 (((a.toNat : Int) * (b.toNat : Int)) / (2 ^ 64 : Int)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hOfIntNat, ← hDivU]
    have hlt : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 :=
      Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' haLt hbLt)
    omega
  have hSubBv : ∀ (x : Int) (y : BitVec 64),
      BitVec.ofInt 64 x - y = BitVec.ofInt 64 (x - (y.toNat : Int)) := fun x y => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hOfIntNat, hOfIntNat]
    have := y.isLt; omega
  rcases ha : a.slt 0#64 <;> rcases hb : b.slt 0#64
  · have haLt63 : a.toNat < 2 ^ 63 := by have := mt haSlt.mpr (by simp [ha]); omega
    have hbLt63 : b.toNat < 2 ^ 63 := by have := mt hbSlt.mpr (by simp [hb]); omega
    have hAi : a.toInt = (a.toNat : Int) := by rw [haInt]; split <;> omega
    have hBi : b.toInt = (b.toNat : Int) := by rw [hbInt]; split <;> omega
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [hUeq, hAi, hBi]
  · have haLt63 : a.toNat < 2 ^ 63 := by have := mt haSlt.mpr (by simp [ha]); omega
    have hbGe : 2 ^ 63 ≤ b.toNat := hbSlt.mp hb
    have hAi : a.toInt = (a.toNat : Int) := by rw [haInt]; split <;> omega
    have hBi : b.toInt = (b.toNat : Int) - 2 ^ 64 := by rw [hbInt]; split <;> omega
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [hUeq, hSubBv]
    have hIdent : a.toInt * b.toInt =
        (a.toNat : Int) * (b.toNat : Int) + (-(a.toNat : Int)) * 2 ^ 64 := by rw [hAi, hBi]; grind
    have hEd : (a.toInt * b.toInt) / (2 ^ 64 : Int) =
        ((a.toNat : Int) * (b.toNat : Int)) / (2 ^ 64 : Int) - (a.toNat : Int) := by
      rw [hIdent, Int.add_mul_ediv_right _ _ (by decide : (2 ^ 64 : Int) ≠ 0)]; omega
    rw [hEd]
  · have haGe : 2 ^ 63 ≤ a.toNat := haSlt.mp ha
    have hbLt63 : b.toNat < 2 ^ 63 := by have := mt hbSlt.mpr (by simp [hb]); omega
    have hAi : a.toInt = (a.toNat : Int) - 2 ^ 64 := by rw [haInt]; split <;> omega
    have hBi : b.toInt = (b.toNat : Int) := by rw [hbInt]; split <;> omega
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [hUeq, hSubBv]
    have hIdent : a.toInt * b.toInt =
        (a.toNat : Int) * (b.toNat : Int) + (-(b.toNat : Int)) * 2 ^ 64 := by rw [hAi, hBi]; grind
    have hEd : (a.toInt * b.toInt) / (2 ^ 64 : Int) =
        ((a.toNat : Int) * (b.toNat : Int)) / (2 ^ 64 : Int) - (b.toNat : Int) := by
      rw [hIdent, Int.add_mul_ediv_right _ _ (by decide : (2 ^ 64 : Int) ≠ 0)]; omega
    rw [hEd]
  · have haGe : 2 ^ 63 ≤ a.toNat := haSlt.mp ha
    have hbGe : 2 ^ 63 ≤ b.toNat := hbSlt.mp hb
    have hAi : a.toInt = (a.toNat : Int) - 2 ^ 64 := by rw [haInt]; split <;> omega
    have hBi : b.toInt = (b.toNat : Int) - 2 ^ 64 := by rw [hbInt]; split <;> omega
    simp only [↓reduceIte]; rw [hUeq, hSubBv, hSubBv]
    have hIdent : a.toInt * b.toInt =
        (a.toNat : Int) * (b.toNat : Int) +
        (2 ^ 64 - (a.toNat : Int) - (b.toNat : Int)) * 2 ^ 64 := by rw [hAi, hBi]; grind
    have hEd : (a.toInt * b.toInt) / (2 ^ 64 : Int) =
        ((a.toNat : Int) * (b.toNat : Int)) / (2 ^ 64 : Int) +
        (2 ^ 64 - (a.toNat : Int) - (b.toNat : Int)) := by
      rw [hIdent, Int.add_mul_ediv_right _ _ (by decide : (2 ^ 64 : Int) ≠ 0)]
    apply BitVec.eq_of_toNat_eq; rw [hOfIntNat, hOfIntNat, hEd]; omega

/-- Exact unsigned-64 × signed-64 high 64 bits (`brep_vkab_mul_u64_i64_hi`). -/
public theorem vkab_mul_u64_i64_hi_exact (ux c : BitVec 64) :
    let uhi := BitVec.ofNat 64 (vkabUmul64Hi ux.toNat c.toNat)
    let res := if c.slt 0#64 then uhi - ux else uhi
    res = BitVec.ofInt 64 (Int.ediv ((ux.toNat : Int) * c.toInt) (2 ^ 64 : Int)) ∧
    vkabInI64 (Int.ediv ((ux.toNat : Int) * c.toInt) (2 ^ 64 : Int)) := by
  dsimp only [vkabUmul64Hi, vkabInI64]
  change (let uhi := BitVec.ofNat 64 (ux.toNat * c.toNat / 2 ^ 64)
          (if c.slt 0#64 then uhi - ux else uhi) =
            BitVec.ofInt 64 (((ux.toNat : Int) * c.toInt) / (2 ^ 64 : Int))) ∧
         (-(2 ^ 63 : Int) ≤ ((ux.toNat : Int) * c.toInt) / (2 ^ 64 : Int) ∧
          ((ux.toNat : Int) * c.toInt) / (2 ^ 64 : Int) < 2 ^ 63)
  have huxLt : ux.toNat < 2 ^ 64 := ux.isLt
  have hcLt : c.toNat < 2 ^ 64 := c.isLt
  have hcInt : c.toInt =
      if c.toNat < 2 ^ 63 then (c.toNat : Int) else (c.toNat : Int) - 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hcSlt : c.slt 0#64 = true ↔ 2 ^ 63 ≤ c.toNat := by
    rw [BitVec.slt_iff_toInt_lt, show (0#64 : BitVec 64).toInt = 0 from rfl, hcInt]
    split <;> omega
  have hDivU : (((ux.toNat * c.toNat) / 2 ^ 64 : Nat) : Int) =
      ((ux.toNat : Int) * (c.toNat : Int)) / (2 ^ 64 : Int) := by
    have : ((ux.toNat : Int) * (c.toNat : Int)) = ((ux.toNat * c.toNat : Nat) : Int) :=
      (Int.natCast_mul _ _).symm
    rw [this]; omega
  have hRange : -(2 ^ 63 : Int) ≤ ((ux.toNat : Int) * c.toInt) / (2 ^ 64 : Int) ∧
      ((ux.toNat : Int) * c.toInt) / (2 ^ 64 : Int) < 2 ^ 63 := by
    have hc1 := c.le_toInt; have hc2 := c.toInt_lt
    have := Int.mul_nonneg (a := (ux.toNat : Int)) (b := c.toInt + 2 ^ 63) (by omega) (by omega)
    have := Int.mul_nonneg (a := (ux.toNat : Int)) (b := 2 ^ 63 - 1 - c.toInt)
      (by omega) (by omega)
    have hLo : -(2 ^ 63 : Int) * 2 ^ 64 ≤ (ux.toNat : Int) * c.toInt := by grind
    have hHi : (ux.toNat : Int) * c.toInt < 2 ^ 63 * 2 ^ 64 := by grind
    omega
  refine ⟨?_, hRange⟩
  have hOfIntNat : ∀ (x : Int),
      (BitVec.ofInt 64 x).toNat = (x % (2 ^ 64 : Int)).toNat := fun x => by
    rw [BitVec.toNat_ofInt]; rfl
  have hUeq : BitVec.ofNat 64 ((ux.toNat * c.toNat) / 2 ^ 64) =
      BitVec.ofInt 64 (((ux.toNat : Int) * (c.toNat : Int)) / (2 ^ 64 : Int)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hOfIntNat, ← hDivU]
    have hlt : ux.toNat * c.toNat / 2 ^ 64 < 2 ^ 64 :=
      Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' huxLt hcLt)
    omega
  have hSubBv : ∀ (x : Int) (y : BitVec 64),
      BitVec.ofInt 64 x - y = BitVec.ofInt 64 (x - (y.toNat : Int)) := fun x y => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hOfIntNat, hOfIntNat]
    have := y.isLt; omega
  rcases hc : c.slt 0#64
  · have hcLt63 : c.toNat < 2 ^ 63 := by have := mt hcSlt.mpr (by simp [hc]); omega
    have hCi : c.toInt = (c.toNat : Int) := by rw [hcInt]; split <;> omega
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [hUeq, hCi]
  · have hcGe : 2 ^ 63 ≤ c.toNat := hcSlt.mp hc
    have hCi : c.toInt = (c.toNat : Int) - 2 ^ 64 := by rw [hcInt]; split <;> omega
    simp only [↓reduceIte]; rw [hUeq, hSubBv]
    have hIdent : (ux.toNat : Int) * c.toInt =
        (ux.toNat : Int) * (c.toNat : Int) + (-(ux.toNat : Int)) * 2 ^ 64 := by rw [hCi]; grind
    have hEd : ((ux.toNat : Int) * c.toInt) / (2 ^ 64 : Int) =
        ((ux.toNat : Int) * (c.toNat : Int)) / (2 ^ 64 : Int) - (ux.toNat : Int) := by
      rw [hIdent, Int.add_mul_ediv_right _ _ (by decide : (2 ^ 64 : Int) ≠ 0)]; omega
    rw [hEd]

/-- Exact 128-bit product comparison `brep_vkab_cmp_mul128(a, b, c, d) = sign(a*b - c*d)`. -/
public theorem vkab_cmp_mul128_exact (a b c d : BitVec 64) :
    let h1 := BitVec.ofInt 64 (vkabMul128Hi a.toInt b.toInt)
    let h2 := BitVec.ofInt 64 (vkabMul128Hi c.toInt d.toInt)
    let l1 := a * b
    let l2 := c * d
    (if h1.slt h2 then (-1 : Int)
     else if h2.slt h1 then 1
     else if l1 < l2 then -1
     else if l2 < l1 then 1
     else 0) = vkabCmpMul128 a.toInt b.toInt c.toInt d.toInt := by
  have hr1 := (vkab_mul128_hi_exact a b).2
  have hr2 := (vkab_mul128_hi_exact c d).2
  have hh1 : (BitVec.ofInt 64 (vkabMul128Hi a.toInt b.toInt)).toInt =
      (a.toInt * b.toInt) / (2 ^ 64 : Int) :=
    BitVec.toInt_ofInt_eq_self (by decide) hr1.1 hr1.2
  have hh2 : (BitVec.ofInt 64 (vkabMul128Hi c.toInt d.toInt)).toInt =
      (c.toInt * d.toInt) / (2 ^ 64 : Int) :=
    BitVec.toInt_ofInt_eq_self (by decide) hr2.1 hr2.2
  have hl1 : ((a * b).toNat : Int) = (a.toInt * b.toInt) % (2 ^ 64 : Int) := by
    have hmul : a * b = BitVec.ofInt 64 (a.toInt * b.toInt) := by
      rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
    rw [hmul, BitVec.toNat_ofInt]; omega
  have hl2 : ((c * d).toNat : Int) = (c.toInt * d.toInt) % (2 ^ 64 : Int) := by
    have hmul : c * d = BitVec.ofInt 64 (c.toInt * d.toInt) := by
      rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
    rw [hmul, BitVec.toNat_ofInt]; omega
  have hlt1 : (a * b).toNat < 2 ^ 64 := (a * b).isLt
  have hlt2 : (c * d).toNat < 2 ^ 64 := (c * d).isLt
  have hdec1 : a.toInt * b.toInt =
      2 ^ 64 * ((a.toInt * b.toInt) / (2 ^ 64 : Int)) + ((a * b).toNat : Int) := by omega
  have hdec2 : c.toInt * d.toInt =
      2 ^ 64 * ((c.toInt * d.toInt) / (2 ^ 64 : Int)) + ((c * d).toNat : Int) := by omega
  dsimp only [vkabCmpMul128, vkabIntSign]
  rcases hs1 : (BitVec.ofInt 64 (vkabMul128Hi a.toInt b.toInt)).slt
      (BitVec.ofInt 64 (vkabMul128Hi c.toInt d.toInt))
  · rcases hs2 : (BitVec.ofInt 64 (vkabMul128Hi c.toInt d.toInt)).slt
        (BitVec.ofInt 64 (vkabMul128Hi a.toInt b.toInt))
    · have heq : (a.toInt * b.toInt) / (2 ^ 64 : Int) = (c.toInt * d.toInt) / (2 ^ 64 : Int) := by
        let x1 := BitVec.ofInt 64 (vkabMul128Hi a.toInt b.toInt)
        let x2 := BitVec.ofInt 64 (vkabMul128Hi c.toInt d.toInt)
        have h1 : ¬ ((a.toInt * b.toInt) / (2 ^ 64 : Int) < (c.toInt * d.toInt) / (2 ^ 64 : Int)) :=
          fun hlt => by
            have hslt : x1.slt x2 = true :=
              BitVec.slt_iff_toInt_lt.mpr (by rw [hh1, hh2]; exact hlt)
            rw [hs1] at hslt; cases hslt
        have h2 : ¬ ((c.toInt * d.toInt) / (2 ^ 64 : Int) < (a.toInt * b.toInt) / (2 ^ 64 : Int)) :=
          fun hlt => by
            have hslt : x2.slt x1 = true :=
              BitVec.slt_iff_toInt_lt.mpr (by rw [hh1, hh2]; exact hlt)
            rw [hs2] at hslt; cases hslt
        omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hl : a * b < c * d
      · have hlt : (a * b).toNat < (c * d).toNat := BitVec.lt_def.mp hl
        simp only [hl, ↓reduceIte]; split <;> omega
      · by_cases hg : c * d < a * b
        · have hgt : (c * d).toNat < (a * b).toNat := BitVec.lt_def.mp hg
          simp only [hl, hg, ↓reduceIte]; split <;> (try split) <;> omega
        · have hle : (a * b).toNat = (c * d).toNat := by
            rw [BitVec.lt_def] at hl hg; omega
          simp only [hl, hg, ↓reduceIte]; split <;> (try split) <;> omega
    · have hgt : (c.toInt * d.toInt) / (2 ^ 64 : Int) < (a.toInt * b.toInt) / (2 ^ 64 : Int) := by
        rwa [BitVec.slt_iff_toInt_lt, hh1, hh2] at hs2
      simp only [Bool.false_eq_true, ↓reduceIte]; split <;> (try split) <;> omega
  · have hlt : (a.toInt * b.toInt) / (2 ^ 64 : Int) < (c.toInt * d.toInt) / (2 ^ 64 : Int) := by
      rwa [BitVec.slt_iff_toInt_lt, hh1, hh2] at hs1
    simp only [↓reduceIte]; split <;> omega

/-- Exact `vkabI128Val (vkabI128OfInt v) = v` roundtrip for any `v ∈ [-2^127, 2^127 - 1]`. -/
public theorem vkab_i128OfInt_val {v : Int} (hlo : -(2 ^ 127 : Int) ≤ v) (hhi : v < 2 ^ 127) :
    vkabI128Val (vkabI128OfInt v) = v ∧
    (vkabI128OfInt v).lo < 2 ^ 64 ∧ vkabInI64 (vkabI128OfInt v).hi := by
  dsimp only [vkabI128Val, vkabI128OfInt, vkabInI64]
  have hloEq : ((v % (2 ^ 64 : Int)).toNat : Int) = v % (2 ^ 64 : Int) := by omega
  have hq : (v - ((v % (2 ^ 64 : Int)).toNat : Int)) / (2 ^ 64 : Int) = v / (2 ^ 64 : Int) := by
    omega
  rw [hq, hloEq]; omega

/-- Exact signed 128-bit FMA theorem (`brep_vkab_i128_add_mul64`). -/
public theorem vkab_i128_add_mul64_exact (acc : VkabI128Model) (alo ahi c : BitVec 64)
    (hlo : acc.lo < 2 ^ 64) (_hhi : vkabInI64 acc.hi)
    (htotLo : -(2 ^ 127 : Int) ≤
      vkabI128Val acc + (ahi.toInt * (2 ^ 64 : Int) + (alo.toNat : Int)) * c.toInt)
    (htotHi : vkabI128Val acc + (ahi.toInt * (2 ^ 64 : Int) + (alo.toNat : Int)) * c.toInt <
      2 ^ 127)
    (_hahic : -(2 ^ 63 : Int) ≤ ahi.toInt * c.toInt ∧ ahi.toInt * c.toInt < 2 ^ 63) :
    let plo := alo * c
    let phi := ahi * c + BitVec.ofInt 64 (Int.ediv ((alo.toNat : Int) * c.toInt) (2 ^ 64 : Int))
    let oldLo := BitVec.ofNat 64 acc.lo
    let nlo := oldLo + plo
    let carry : BitVec 64 := if nlo < oldLo then 1#64 else 0#64
    let nhi := BitVec.ofInt 64 acc.hi + phi + carry
    let tot := vkabI128Val acc + (ahi.toInt * (2 ^ 64 : Int) + (alo.toNat : Int)) * c.toInt
    nlo = BitVec.ofNat 64 (vkabI128OfInt tot).lo ∧
    nhi = BitVec.ofInt 64 (vkabI128OfInt tot).hi := by
  dsimp only
  let tot := vkabI128Val acc + (ahi.toInt * (2 ^ 64 : Int) + (alo.toNat : Int)) * c.toInt
  have hPlo : ((alo * c).toNat : Int) = ((alo.toNat : Int) * c.toInt) % (2 ^ 64 : Int) := by
    have hmul : alo * c = BitVec.ofInt 64 ((alo.toNat : Int) * c.toInt) := by
      rw [BitVec.ofInt_mul, BitVec.ofInt_toInt]
      have h1 : BitVec.ofInt 64 (alo.toNat : Int) = alo := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]; have := alo.isLt; omega
      rw [h1]
    rw [hmul, BitVec.toNat_ofInt]; omega
  have hloP : (alo * c).toNat < 2 ^ 64 := (alo * c).isLt
  have hOldLo : (BitVec.ofNat 64 acc.lo).toNat = acc.lo := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo]
  have hNloNat :
      (BitVec.ofNat 64 acc.lo + alo * c).toNat = (acc.lo + (alo * c).toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add, hOldLo]
  have hCarryCond : (BitVec.ofNat 64 acc.lo + alo * c < BitVec.ofNat 64 acc.lo) ↔
      2 ^ 64 ≤ acc.lo + (alo * c).toNat := by
    rw [BitVec.lt_def, hNloNat, hOldLo]; omega
  have hTotDecomp : tot =
      (acc.hi + ahi.toInt * c.toInt + ((alo.toNat : Int) * c.toInt) / (2 ^ 64 : Int) +
       (if 2 ^ 64 ≤ acc.lo + (alo * c).toNat then 1 else 0)) * (2 ^ 64 : Int) +
      (((acc.lo + (alo * c).toNat) % 2 ^ 64 : Nat) : Int) := by
    dsimp only [tot, vkabI128Val]
    have h1 : (alo.toNat : Int) * c.toInt =
        2 ^ 64 * (((alo.toNat : Int) * c.toInt) / (2 ^ 64 : Int)) + ((alo * c).toNat : Int) := by
      omega
    split <;> grind
  have hOf := vkab_i128OfInt_val htotLo htotHi
  have hval : (vkabI128OfInt tot).hi * (2 ^ 64 : Int) + ((vkabI128OfInt tot).lo : Int) = tot :=
    hOf.1
  have hlt1 : (vkabI128OfInt tot).lo < 2 ^ 64 := hOf.2.1
  have hlt2 : (acc.lo + (alo * c).toNat) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hLoRem : (vkabI128OfInt tot).lo = (acc.lo + (alo * c).toNat) % 2 ^ 64 := by
    have hEq := hval.trans hTotDecomp
    omega
  have hHiQuot : (vkabI128OfInt tot).hi =
      acc.hi + ahi.toInt * c.toInt + ((alo.toNat : Int) * c.toInt) / (2 ^ 64 : Int) +
      (if 2 ^ 64 ≤ acc.lo + (alo * c).toNat then 1 else 0) := by
    have hEq := hval.trans hTotDecomp
    rw [hLoRem] at hEq
    omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [hNloNat, hLoRem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  · have hAhiMul : ahi * c = BitVec.ofInt 64 (ahi.toInt * c.toInt) := by
      rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
    have hCarEq : (if BitVec.ofNat 64 acc.lo + alo * c < BitVec.ofNat 64 acc.lo
        then (1#64 : BitVec 64)
        else 0#64) =
        BitVec.ofInt 64 (if 2 ^ 64 ≤ acc.lo + (alo * c).toNat then 1 else 0) := by
      by_cases hc : 2 ^ 64 ≤ acc.lo + (alo * c).toNat
      · simp only [hCarryCond.mpr hc, hc, ↓reduceIte]; rfl
      · simp only [mt hCarryCond.mp hc, hc, ↓reduceIte]; rfl
    change BitVec.ofInt 64 acc.hi +
        (ahi * c + BitVec.ofInt 64 (((alo.toNat : Int) * c.toInt) / (2 ^ 64 : Int))) +
        (if BitVec.ofNat 64 acc.lo + alo * c < BitVec.ofNat 64 acc.lo then (1#64 : BitVec 64)
         else 0#64) = BitVec.ofInt 64 (vkabI128OfInt tot).hi
    rw [hAhiMul, hCarEq, hHiQuot]
    simp only [← BitVec.ofInt_add, Int.add_assoc]

/-! ## 2. Exact `i64`/`i128` Bounds & `CReal³` Soundness Across All 5 Analytic Surfaces -/

private theorem vkab_int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (a := -a) (b := -a) (by omega) (by omega); grind

private theorem vkab_int_mul_bound {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have := Int.mul_nonneg (a := A - a) (b := B - b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A - a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B - b) (by omega) (by omega)
  constructor <;> grind

/-- Exact overflow-free bounds on local coordinates, radii, and degree-4 torus intermediates. -/
public theorem vkab_surf_local_bounds {s : VkabSurfModel} {px py pz : Int}
    (hs : VkabSurfValid s) (hx : vkabInCoord px) (hy : vkabInCoord py) (hz : vkabInCoord pz) :
    let (lx, ly, lz) := vkabSurfLocalCoords s px py pz
    let sc : Int := (s.frameScale : Int)
    (-32768 ≤ px - s.cx ∧ px - s.cx ≤ 32768) ∧
    (-32768 ≤ py - s.cy ∧ py - s.cy ≤ 32768) ∧
    (-32768 ≤ pz - s.cz ∧ pz - s.cz ≤ 32768) ∧
    (-100663296 ≤ lx ∧ lx ≤ 100663296) ∧
    (-100663296 ≤ ly ∧ ly ≤ 100663296) ∧
    (-100663296 ≤ lz ∧ lz ≤ 100663296) ∧
    (0 ≤ lx * lx + ly * ly ∧ lx * lx + ly * ly ≤ 2 * (100663296 * 100663296)) ∧
    (0 ≤ lz * lz ∧ lz * lz ≤ 100663296 * 100663296) ∧
    (-(1024 * 16384) ≤ sc * s.r1 ∧ sc * s.r1 ≤ 1024 * 16384) ∧
    (-(1024 * 16384) ≤ sc * s.r2 ∧ sc * s.r2 ≤ 1024 * 16384) := by
  obtain ⟨_, _, hsc1, hsc2, hcx, hcy, hcz, hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz,
    hr1, hr2, _⟩ := hs
  unfold vkabInCoord vkabCoordBound vkabInFrame vkabFrameScaleMaxI vkabFrameScaleMax at *
  dsimp only [vkabSurfLocalCoords]
  have hdx : -32768 ≤ px - s.cx ∧ px - s.cx ≤ 32768 := by omega
  have hdy : -32768 ≤ py - s.cy ∧ py - s.cy ≤ 32768 := by omega
  have hdz : -32768 ≤ pz - s.cz ∧ pz - s.cz ≤ 32768 := by omega
  have h1 := vkab_int_mul_bound hdx hux; have h2 := vkab_int_mul_bound hdy huy
  have h3 := vkab_int_mul_bound hdz huz
  have h4 := vkab_int_mul_bound hdx hvx; have h5 := vkab_int_mul_bound hdy hvy
  have h6 := vkab_int_mul_bound hdz hvz
  have h7 := vkab_int_mul_bound hdx hwx; have h8 := vkab_int_mul_bound hdy hwy
  have h9 := vkab_int_mul_bound hdz hwz
  have hlx : -100663296 ≤ (px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz ∧
      (px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz ≤ 100663296 := by omega
  have hly : -100663296 ≤ (px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz ∧
      (px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz ≤ 100663296 := by omega
  have hlz : -100663296 ≤ (px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz ∧
      (px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz ≤ 100663296 := by omega
  have hlx2 := vkab_int_mul_bound hlx hlx; have hly2 := vkab_int_mul_bound hly hly
  have hlz2 := vkab_int_mul_bound hlz hlz
  have hnnX := vkab_int_sq_nonneg ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz)
  have hnnY := vkab_int_sq_nonneg ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz)
  have hnnZ := vkab_int_sq_nonneg ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz)
  have hsr1 := vkab_int_mul_bound (a := (s.frameScale : Int)) (A := 1024) (by omega) hr1
  have hsr2 := vkab_int_mul_bound (a := (s.frameScale : Int)) (A := 1024) (by omega) hr2
  refine ⟨hdx, hdy, hdz, hlx, hly, hlz, ⟨by omega, by omega⟩, ⟨hnnZ, hlz2.2⟩, hsr1, hsr2⟩

/-- Exact non-collinear `AXIS2_PLACEMENT_3D` guarantee: every validated `BrepVkabSurf` packs into a
valid Stage V4b `BrepStepV3Frame` (`W × U ≠ 0`, `|ax, ref_dir| ≤ 1024 << 2^30`). -/
public theorem vkab_surf_valid_implies_step_ax2 {s : VkabSurfModel} {cs : Int}
    (hs : VkabSurfValid s) :
    VkabStepAx2Valid
      { orig := { xS := s.cx * cs, yS := s.cy * cs, zS := s.cz * cs }
        ax := { xS := s.wx, yS := s.wy, zS := s.wz }
        refDir := { xS := s.ux, yS := s.uy, zS := s.uz } } := by
  obtain ⟨_, _, hsc1, hsc2, _, _, _, hux, huy, huz, _, _, _, hwx, hwy, hwz, _, _,
    huu, _, hww, _, _, hwu, _⟩ := hs
  unfold VkabStepAx2Valid vkabStepDirMax vkabInFrame vkabFrameScaleMaxI at *
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  -- Lagrange identity: ‖W × U‖² = ‖W‖²‖U‖² - (W·U)² = s⁴ > 0!
  let cx := s.wy * s.uz - s.wz * s.uy
  let cy := s.wz * s.ux - s.wx * s.uz
  let cz := s.wx * s.uy - s.wy * s.ux
  have hLag : cx * cx + cy * cy + cz * cz =
      (s.wx * s.wx + s.wy * s.wy + s.wz * s.wz) * (s.ux * s.ux + s.uy * s.uy + s.uz * s.uz) -
      (s.wx * s.ux + s.wy * s.uy + s.wz * s.uz) * (s.wx * s.ux + s.wy * s.uy + s.wz * s.uz) := by
    dsimp only [cx, cy, cz]; grind
  rw [hww, huu, hwu] at hLag
  have hscPos : (0 : Int) < (s.frameScale : Int) := by omega
  have hs2Pos : (0 : Int) < (s.frameScale : Int) * (s.frameScale : Int) :=
    Int.mul_pos hscPos hscPos
  have hs4Pos : (0 : Int) <
      ((s.frameScale : Int) * (s.frameScale : Int)) *
      ((s.frameScale : Int) * (s.frameScale : Int)) := Int.mul_pos hs2Pos hs2Pos
  apply Classical.byContradiction
  intro hNot
  have h1 : cx = 0 := Classical.byContradiction (fun h => hNot (Or.inl h))
  have h2 : cy = 0 := Classical.byContradiction (fun h => hNot (Or.inr (Or.inl h)))
  have h3 : cz = 0 := Classical.byContradiction (fun h => hNot (Or.inr (Or.inr h)))
  rw [h1, h2, h3] at hLag
  omega

/-- Exact `CReal³` evaluation bridge: at any integer point `(px, py, pz)`, `vkabSurfEvalReal` equals
`CReal.ofRat (vkabSurfEvalRaw s px py pz : Rat)` across all 5 analytic surfaces! -/
public theorem vkab_surf_eval_raw_real_eq (s : VkabSurfModel) (px py pz : Int) :
    vkabSurfEvalReal s (CReal.ofRat (px : Rat), CReal.ofRat (py : Rat), CReal.ofRat (pz : Rat)) =
      CReal.ofRat (vkabSurfEvalRaw s px py pz : Rat) := by
  unfold vkabSurfEvalReal vkabSurfEvalRaw vkabSurfLocalCoords
  dsimp only
  change _ = crI _
  simp only [← crI_sub, ← crI_mul, ← crI_add]
  repeat (first | split | rfl)

/-- Exact `Set3` sign soundness: `vkabSurfEvalSign s px py pz inw` characterizes strict interior,
boundary zero-locus, and strict exterior of `vkabSurfHalfSet3 s inw` over `CReal³`. -/
public theorem vkab_surf_eval_sign_exact_set3 (s : VkabSurfModel) (px py pz : Int)
    (inw : Nat) (hinw : inw ≤ 1) :
    let p : Pt3 := (CReal.ofRat (px : Rat), CReal.ofRat (py : Rat), CReal.ofRat (pz : Rat))
    let sg := vkabSurfEvalSign s px py pz inw
    (sg = -1 → vkabSurfHalfSet3 s inw p ∧ vkabSurfEvalReal s p ≠ 0) ∧
    (sg = 0 → vkabSurfEvalReal s p = 0) ∧
    (sg = 1 → ¬ vkabSurfHalfSet3 s inw p) := by
  dsimp only [vkabSurfEvalSign, vkabIntSign, vkabSurfHalfSet3]
  rw [vkab_surf_eval_raw_real_eq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hinw with rfl | rfl
  · simp only [↓reduceIte]
    have hlt := crI_lt_iff (vkabSurfEvalRaw s px py pz) 0
    have hle := crI_le_iff (vkabSurfEvalRaw s px py pz) 0
    have heq := crI_eq_iff (vkabSurfEvalRaw s px py pz) 0
    split <;> (try split) <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      first | omega | (exact ⟨hle.mpr (by omega), fun h0 => by have := heq.mp h0; omega⟩)
            | exact heq.mpr (by omega)
            | exact fun h0 => by have := hle.mp h0; omega
  · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    have hle := crI_le_iff 0 (vkabSurfEvalRaw s px py pz)
    have heq := crI_eq_iff (vkabSurfEvalRaw s px py pz) 0
    split <;> (try split) <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      first | omega | (exact ⟨hle.mpr (by omega), fun h0 => by have := heq.mp h0; omega⟩)
            | exact heq.mpr (by omega)
            | exact fun h0 => by have := hle.mp h0; omega

/-- Exact gradient 128-bit range theorem: for ALL 5 analytic surfaces (including deg-4 torus),
`vkabSurfGradVec` and every intermediate FMA product stay strictly inside `[-2^120, 2^120]`. -/
public theorem vkab_surf_grad_in_i128 {s : VkabSurfModel} {px py pz : Int}
    (hs : VkabSurfValid s) (hx : vkabInCoord px) (hy : vkabInCoord py) (hz : vkabInCoord pz) :
    let (gx, gy, gz) := vkabSurfGradVec s px py pz
    (-(2 ^ 120 : Int) ≤ gx ∧ gx < 2 ^ 120) ∧
    (-(2 ^ 120 : Int) ≤ gy ∧ gy < 2 ^ 120) ∧
    (-(2 ^ 120 : Int) ≤ gz ∧ gz < 2 ^ 120) := by
  have hb := vkab_surf_local_bounds hs hx hy hz
  obtain ⟨_, _, _, _, _, _, _, hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz, hr1, hr2, _⟩ := hs
  unfold vkabInCoord vkabCoordBound vkabInFrame vkabFrameScaleMaxI at *
  dsimp only [vkabSurfGradVec, vkabSurfLocalCoords] at hb ⊢
  obtain ⟨_, _, _, hlx, hly, hlz, hrho2, hlz2, hsr1, hsr2⟩ := hb
  have hglBound : ∀ glx gly glz : Int,
      (-2 ^ 90 ≤ glx ∧ glx ≤ 2 ^ 90) →
      (-2 ^ 90 ≤ gly ∧ gly ≤ 2 ^ 90) →
      (-2 ^ 90 ≤ glz ∧ glz ≤ 2 ^ 90) →
      (-(2 ^ 120 : Int) ≤ glx * s.ux + gly * s.vx + glz * s.wx ∧
        glx * s.ux + gly * s.vx + glz * s.wx < 2 ^ 120) ∧
      (-(2 ^ 120 : Int) ≤ glx * s.uy + gly * s.vy + glz * s.wy ∧
        glx * s.uy + gly * s.vy + glz * s.wy < 2 ^ 120) ∧
      (-(2 ^ 120 : Int) ≤ glx * s.uz + gly * s.vz + glz * s.wz ∧
        glx * s.uz + gly * s.vz + glz * s.wz < 2 ^ 120) := fun glx gly glz hx0 hy0 hz0 => by
    have := vkab_int_mul_bound hx0 hux; have := vkab_int_mul_bound hy0 hvx
    have := vkab_int_mul_bound hz0 hwx; have := vkab_int_mul_bound hx0 huy
    have := vkab_int_mul_bound hy0 hvy; have := vkab_int_mul_bound hz0 hwy
    have := vkab_int_mul_bound hx0 huz; have := vkab_int_mul_bound hy0 hvz
    have := vkab_int_mul_bound hz0 hwz
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  split
  · exact hglBound 0 0 1 (by omega) (by omega) (by omega)
  · split
    · exact hglBound _ _ 0 (by omega) (by omega) (by omega)
    · split
      · have hr1_2 := vkab_int_mul_bound hr1 hr1
        have hr2_2 := vkab_int_mul_bound hr2 hr2
        have h1 := vkab_int_mul_bound hr2_2 hlx
        have h2 := vkab_int_mul_bound hr2_2 hly
        have h3 := vkab_int_mul_bound hr1_2 hlz
        exact hglBound _ _ _ (by omega) (by omega) (by omega)
      · split
        · exact hglBound _ _ _ (by omega) (by omega) (by omega)
        · have hsr1_2 := vkab_int_mul_bound hsr1 hsr1
          have hsr2_2 := vkab_int_mul_bound hsr2 hsr2
          have hqxy : -(2 ^ 58 : Int) ≤
              (((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) *
               ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) +
               ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) *
               ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) +
               ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) *
               ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz)) -
              (s.frameScale : Int) * s.r1 * ((s.frameScale : Int) * s.r1) -
              (s.frameScale : Int) * s.r2 * ((s.frameScale : Int) * s.r2) ∧
              (((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) *
               ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) +
               ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) *
               ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) +
               ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) *
               ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz)) -
              (s.frameScale : Int) * s.r1 * ((s.frameScale : Int) * s.r1) -
              (s.frameScale : Int) * s.r2 * ((s.frameScale : Int) * s.r2) ≤ 2 ^ 58 := by omega
          have hqz : -(2 ^ 58 : Int) ≤
              (((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) *
               ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) +
               ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) *
               ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) +
               ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) *
               ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz)) +
              (s.frameScale : Int) * s.r1 * ((s.frameScale : Int) * s.r1) -
              (s.frameScale : Int) * s.r2 * ((s.frameScale : Int) * s.r2) ∧
              (((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) *
               ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) +
               ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) *
               ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) +
               ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) *
               ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz)) +
              (s.frameScale : Int) * s.r1 * ((s.frameScale : Int) * s.r1) -
              (s.frameScale : Int) * s.r2 * ((s.frameScale : Int) * s.r2) ≤ 2 ^ 58 := by omega
          have hgx := vkab_int_mul_bound hlx hqxy
          have hgy := vkab_int_mul_bound hly hqxy
          have hgz := vkab_int_mul_bound hlz hqz
          exact hglBound _ _ _ (by omega) (by omega) (by omega)

/-- Exact `CReal³` (`Set3`) continuity and CSG DAG classification soundness (`vkabClassifyPointCsg`
directly to Requicha's regularized `vkabSolidSet3`). -/
private def vkabContAt (f : Pt3 → CReal) (p : Pt3) : Prop :=
  ∀ ε : CReal, (0 : CReal) < ε →
    ∃ δ : CReal, (0 : CReal) < δ ∧ ∀ q : Pt3, Ball p δ q →
      -ε < f q - f p ∧ f q - f p < ε

private theorem vkab_creal_sq_nonneg (x : CReal) : (0 : CReal) ≤ x * x := by
  rcases CReal.le_total (0 : CReal) x with hx | hx
  · exact CReal.mul_le_mul_of_nonneg_left hx hx |> fun h => by
      simpa [CReal.mul_zero] using h
  · have hnx : (0 : CReal) ≤ -x := by grind
    have h := CReal.mul_le_mul_of_nonneg_left hnx hnx
    have hEq : (-x) * (-x) = x * x := by grind
    simpa [CReal.mul_zero, hEq] using h

private theorem vkab_creal_abs_lt_of_sq_lt {a r : CReal} (hr : (0 : CReal) < r)
    (hsq : a * a < r * r) : -r < a ∧ a < r := by
  refine ⟨?_, ?_⟩
  · apply Classical.byContradiction; intro hnot
    have hle : a ≤ -r := by grind
    have hna : r ≤ -a := by grind
    have h1 := CReal.mul_le_mul_of_nonneg_left hna hr.1
    have h2 := CReal.mul_le_mul_of_nonneg_right hna (CReal.le_trans hr.1 hna)
    have h3 : r * r ≤ a * a := by
      have hEq : (-a) * (-a) = a * a := by grind
      exact hEq ▸ CReal.le_trans h1 h2
    grind
  · apply Classical.byContradiction; intro hnot
    have hle : r ≤ a := by grind
    have h1 := CReal.mul_le_mul_of_nonneg_left hle hr.1
    have h2 := CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hr.1 hle)
    have h3 : r * r ≤ a * a := CReal.le_trans h1 h2
    grind

private theorem vkab_ball_coords_lt {p q : Pt3} {r : CReal} (hr : (0 : CReal) < r)
    (hb : Ball p r q) :
    (-r < q.1 - p.1 ∧ q.1 - p.1 < r) ∧
    (-r < q.2.1 - p.2.1 ∧ q.2.1 - p.2.1 < r) ∧
    (-r < q.2.2 - p.2.2 ∧ q.2.2 - p.2.2 < r) := by
  unfold Ball distSq at hb
  have hx := vkab_creal_sq_nonneg (p.1 - q.1)
  have hy := vkab_creal_sq_nonneg (p.2.1 - q.2.1)
  have hz := vkab_creal_sq_nonneg (p.2.2 - q.2.2)
  have h1 := vkab_creal_abs_lt_of_sq_lt hr (show (p.1 - q.1) * (p.1 - q.1) < r * r by grind)
  have h2 := vkab_creal_abs_lt_of_sq_lt hr (show (p.2.1 - q.2.1) * (p.2.1 - q.2.1) < r * r by grind)
  have h3 := vkab_creal_abs_lt_of_sq_lt hr (show (p.2.2 - q.2.2) * (p.2.2 - q.2.2) < r * r by grind)
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem vkab_ball_mono {p q : Pt3} {r1 r2 : CReal} (hr1 : (0 : CReal) < r1)
    (hle : r1 ≤ r2) (hb : Ball p r1 q) : Ball p r2 q := by
  unfold Ball at hb ⊢
  have h1 := CReal.mul_le_mul_of_nonneg_left hle hr1.1
  have h2 := CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hr1.1 hle)
  have h3 : r1 * r1 ≤ r2 * r2 := CReal.le_trans h1 h2
  grind

private theorem vkab_min_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ c : CReal, (0 : CReal) < c ∧ c ≤ a ∧ c ≤ b := by
  rcases CReal.le_total a b with h | h
  · exact ⟨a, ha, CReal.le_refl _, h⟩
  · exact ⟨b, hb, h, CReal.le_refl _⟩

private theorem vkab_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  apply Classical.byContradiction; intro hnot
  have hle : a⁻¹ ≤ (0 : CReal) := by grind
  have h1 := CReal.mul_le_mul_of_nonneg_left hle ha.1
  rw [CReal.mul_inv_cancel ha.2.symm, CReal.mul_zero] at h1
  have h01 := vkab_zero_lt_one
  grind

private theorem vkab_mul_abs_lt {u v A B : CReal} (_hA : (0 : CReal) < A) (hB : (0 : CReal) < B)
    (hu : -A < u ∧ u < A) (hv : -B ≤ v ∧ v ≤ B) :
    -(A * B) < u * v ∧ u * v < A * B := by
  have hAu : (0 : CReal) < A - u := by grind
  have hAp : (0 : CReal) < A + u := by grind
  have hBv : (0 : CReal) ≤ B - v := by grind
  have hBp : (0 : CReal) ≤ B + v := by grind
  have h1 : (0 : CReal) ≤ (A - u) * (B + v) := by
    simpa [CReal.mul_zero] using CReal.mul_le_mul_of_nonneg_left hBp hAu.1
  have h2 : (0 : CReal) ≤ (A + u) * (B - v) := by
    simpa [CReal.mul_zero] using CReal.mul_le_mul_of_nonneg_left hBv hAp.1
  have h3 : (0 : CReal) ≤ (A + u) * (B + v) := by
    simpa [CReal.mul_zero] using CReal.mul_le_mul_of_nonneg_left hBp hAp.1
  have h4 : (0 : CReal) ≤ (A - u) * (B - v) := by
    simpa [CReal.mul_zero] using CReal.mul_le_mul_of_nonneg_left hBv hAu.1
  have hId1 : (A - u) * (B + v) + (A + u) * (B - v) = (2 : CReal) * (A * B - u * v) := by grind
  have hId2 : (A + u) * (B + v) + (A - u) * (B - v) = (2 : CReal) * (A * B + u * v) := by grind
  have hPosSum1 : (0 : CReal) < (A - u) * (B + v) + (A + u) * (B - v) := by
    rcases CReal.le_total (0 : CReal) v with hv0 | hv0
    · have hBpPos : (0 : CReal) < B + v := by grind
      have ht : (0 : CReal) < (A - u) * (B + v) := by
        simpa [CReal.mul_zero] using vkab_mul_lt_left hBpPos hAu
      grind
    · have hBvPos : (0 : CReal) < B - v := by grind
      have ht : (0 : CReal) < (A + u) * (B - v) := by
        simpa [CReal.mul_zero] using vkab_mul_lt_left hBvPos hAp
      grind
  have hPosSum2 : (0 : CReal) < (A + u) * (B + v) + (A - u) * (B - v) := by
    rcases CReal.le_total (0 : CReal) v with hv0 | hv0
    · have hBpPos : (0 : CReal) < B + v := by grind
      have ht : (0 : CReal) < (A + u) * (B + v) := by
        simpa [CReal.mul_zero] using vkab_mul_lt_left hBpPos hAp
      grind
    · have hBvPos : (0 : CReal) < B - v := by grind
      have ht : (0 : CReal) < (A - u) * (B - v) := by
        simpa [CReal.mul_zero] using vkab_mul_lt_left hBvPos hAu
      grind
  have h2Pos : (0 : CReal) < (2 : CReal) := by have := vkab_zero_lt_one; grind
  constructor
  · rw [hId2] at hPosSum2; grind
  · rw [hId1] at hPosSum1; grind

private theorem vkab_contAt_const (c : CReal) (p : Pt3) : vkabContAt (fun _ => c) p := by
  intro ε hε; refine ⟨(1 : CReal), vkab_zero_lt_one, fun _ _ => ?_⟩; grind

private theorem vkab_contAt_x (p : Pt3) : vkabContAt (fun q => q.1) p := by
  intro ε hε; exact ⟨ε, hε, fun q hq => (vkab_ball_coords_lt hε hq).1⟩

private theorem vkab_contAt_y (p : Pt3) : vkabContAt (fun q => q.2.1) p := by
  intro ε hε; exact ⟨ε, hε, fun q hq => (vkab_ball_coords_lt hε hq).2.1⟩

private theorem vkab_contAt_z (p : Pt3) : vkabContAt (fun q => q.2.2) p := by
  intro ε hε; exact ⟨ε, hε, fun q hq => (vkab_ball_coords_lt hε hq).2.2⟩

private theorem vkab_contAt_add {f g : Pt3 → CReal} {p : Pt3}
    (hf : vkabContAt f p) (hg : vkabContAt g p) : vkabContAt (fun q => f q + g q) p := by
  intro ε hε
  have h2 : (0 : CReal) < (2 : CReal) := by
    have := vkab_zero_lt_one; grind
  have hhalf : (0 : CReal) < ε * (2 : CReal)⁻¹ := by
    simpa [CReal.mul_zero] using vkab_mul_lt_left (vkab_inv_pos h2) hε
  obtain ⟨d1, hd1, h1⟩ := hf _ hhalf
  obtain ⟨d2, hd2, h2'⟩ := hg _ hhalf
  obtain ⟨d, hd, hle1, hle2⟩ := vkab_min_pos hd1 hd2
  refine ⟨d, hd, fun q hq => ?_⟩
  have ha := h1 q (vkab_ball_mono hd hle1 hq)
  have hb := h2' q (vkab_ball_mono hd hle2 hq)
  have hsum : ε * (2 : CReal)⁻¹ + ε * (2 : CReal)⁻¹ = ε := by
    have hinv : (2 : CReal) * (2 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel h2.2.symm
    grind
  grind

private theorem vkab_contAt_sub {f g : Pt3 → CReal} {p : Pt3}
    (hf : vkabContAt f p) (hg : vkabContAt g p) : vkabContAt (fun q => f q - g q) p := by
  intro ε hε
  have h2 : (0 : CReal) < (2 : CReal) := by have := vkab_zero_lt_one; grind
  have hhalf : (0 : CReal) < ε * (2 : CReal)⁻¹ := by
    simpa [CReal.mul_zero] using vkab_mul_lt_left (vkab_inv_pos h2) hε
  obtain ⟨d1, hd1, h1⟩ := hf _ hhalf
  obtain ⟨d2, hd2, h2'⟩ := hg _ hhalf
  obtain ⟨d, hd, hle1, hle2⟩ := vkab_min_pos hd1 hd2
  refine ⟨d, hd, fun q hq => ?_⟩
  have ha := h1 q (vkab_ball_mono hd hle1 hq)
  have hb := h2' q (vkab_ball_mono hd hle2 hq)
  have hsum : ε * (2 : CReal)⁻¹ + ε * (2 : CReal)⁻¹ = ε := by
    have hinv : (2 : CReal) * (2 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel h2.2.symm
    grind
  grind

private theorem vkab_contAt_mul {f g : Pt3 → CReal} {p : Pt3}
    (hf : vkabContAt f p) (hg : vkabContAt g p) : vkabContAt (fun q => f q * g q) p := by
  intro ε hε
  let B : CReal := f p * f p + g p * g p + (1 : CReal)
  have hfp2 := vkab_creal_sq_nonneg (f p)
  have hgp2 := vkab_creal_sq_nonneg (g p)
  have h01 := vkab_zero_lt_one
  have hB1 : (1 : CReal) ≤ B := by dsimp only [B]; grind
  have hBpos : (0 : CReal) < B := by grind
  have h3Bpos : (0 : CReal) < (3 : CReal) * B := by grind
  have hfpB : -B ≤ f p ∧ f p ≤ B := by
    have h1 := vkab_creal_sq_nonneg (f p - 1)
    have h2 := vkab_creal_sq_nonneg (f p + 1)
    dsimp only [B]; constructor <;> grind
  have hgpB : -B ≤ g p ∧ g p ≤ B := by
    have h1 := vkab_creal_sq_nonneg (g p - 1)
    have h2 := vkab_creal_sq_nonneg (g p + 1)
    dsimp only [B]; constructor <;> grind
  have heps1 : (0 : CReal) < ε * ((3 : CReal) * B)⁻¹ := by
    simpa [CReal.mul_zero] using vkab_mul_lt_left (vkab_inv_pos h3Bpos) hε
  obtain ⟨η, hηPos, hη1, hηE⟩ := vkab_min_pos h01 heps1
  obtain ⟨d1, hd1, h1⟩ := hf η hηPos
  obtain ⟨d2, hd2, h2⟩ := hg η hηPos
  obtain ⟨d, hd, hle1, hle2⟩ := vkab_min_pos hd1 hd2
  refine ⟨d, hd, fun q hq => ?_⟩
  have ha := h1 q (vkab_ball_mono hd hle1 hq)
  have hb := h2 q (vkab_ball_mono hd hle2 hq)
  have hηB : η ≤ B := CReal.le_trans hη1 hB1
  have hbB : -B ≤ g q - g p ∧ g q - g p ≤ B := ⟨by grind, by grind⟩
  have hterm1 := vkab_mul_abs_lt hηPos hBpos ha hbB
  have hterm2 := vkab_mul_abs_lt hηPos hBpos ha hgpB
  have hterm3 := vkab_mul_abs_lt hηPos hBpos hb hfpB
  have h3Bη : (3 : CReal) * (η * B) ≤ ε := by
    have hinv : ((3 : CReal) * B) * ((3 : CReal) * B)⁻¹ = 1 :=
      CReal.mul_inv_cancel h3Bpos.2.symm
    have hmul := CReal.mul_le_mul_of_nonneg_left hηE h3Bpos.1
    have hEq1 : (3 : CReal) * B * η = (3 : CReal) * (η * B) := by grind
    have hEq2 : (3 : CReal) * B * (ε * ((3 : CReal) * B)⁻¹) = ε := by grind
    rw [hEq1, hEq2] at hmul
    exact hmul
  have hDecomp : f q * g q - f p * g p =
      (f q - f p) * (g q - g p) + (f q - f p) * g p + (g q - g p) * f p := by grind
  rw [hDecomp]
  have hLo : -((3 : CReal) * (η * B)) <
      (f q - f p) * (g q - g p) + (f q - f p) * g p + (g q - g p) * f p := by grind
  have hHi : (f q - f p) * (g q - g p) + (f q - f p) * g p + (g q - g p) * f p <
      (3 : CReal) * (η * B) := by grind
  exact ⟨by grind, by grind⟩

private theorem vkab_surf_eval_real_cont (s : VkabSurfModel) (p : Pt3) :
    vkabContAt (vkabSurfEvalReal s) p := by
  have hdx : vkabContAt (fun q : Pt3 => q.1 - CReal.ofRat (s.cx : Rat)) p :=
    vkab_contAt_sub (vkab_contAt_x p) (vkab_contAt_const _ p)
  have hdy : vkabContAt (fun q : Pt3 => q.2.1 - CReal.ofRat (s.cy : Rat)) p :=
    vkab_contAt_sub (vkab_contAt_y p) (vkab_contAt_const _ p)
  have hdz : vkabContAt (fun q : Pt3 => q.2.2 - CReal.ofRat (s.cz : Rat)) p :=
    vkab_contAt_sub (vkab_contAt_z p) (vkab_contAt_const _ p)
  have hlx : vkabContAt (fun q : Pt3 =>
      (q.1 - CReal.ofRat (s.cx : Rat)) * CReal.ofRat (s.ux : Rat) +
      (q.2.1 - CReal.ofRat (s.cy : Rat)) * CReal.ofRat (s.uy : Rat) +
      (q.2.2 - CReal.ofRat (s.cz : Rat)) * CReal.ofRat (s.uz : Rat)) p :=
    vkab_contAt_add (vkab_contAt_add (vkab_contAt_mul hdx (vkab_contAt_const _ p))
      (vkab_contAt_mul hdy (vkab_contAt_const _ p)))
      (vkab_contAt_mul hdz (vkab_contAt_const _ p))
  have hly : vkabContAt (fun q : Pt3 =>
      (q.1 - CReal.ofRat (s.cx : Rat)) * CReal.ofRat (s.vx : Rat) +
      (q.2.1 - CReal.ofRat (s.cy : Rat)) * CReal.ofRat (s.vy : Rat) +
      (q.2.2 - CReal.ofRat (s.cz : Rat)) * CReal.ofRat (s.vz : Rat)) p :=
    vkab_contAt_add (vkab_contAt_add (vkab_contAt_mul hdx (vkab_contAt_const _ p))
      (vkab_contAt_mul hdy (vkab_contAt_const _ p)))
      (vkab_contAt_mul hdz (vkab_contAt_const _ p))
  have hlz : vkabContAt (fun q : Pt3 =>
      (q.1 - CReal.ofRat (s.cx : Rat)) * CReal.ofRat (s.wx : Rat) +
      (q.2.1 - CReal.ofRat (s.cy : Rat)) * CReal.ofRat (s.wy : Rat) +
      (q.2.2 - CReal.ofRat (s.cz : Rat)) * CReal.ofRat (s.wz : Rat)) p :=
    vkab_contAt_add (vkab_contAt_add (vkab_contAt_mul hdx (vkab_contAt_const _ p))
      (vkab_contAt_mul hdy (vkab_contAt_const _ p)))
      (vkab_contAt_mul hdz (vkab_contAt_const _ p))
  have hrho2 := vkab_contAt_add (vkab_contAt_mul hlx hlx) (vkab_contAt_mul hly hly)
  have hlz2 := vkab_contAt_mul hlz hlz
  unfold vkabSurfEvalReal
  by_cases h0 : s.kind = vkabSurfPlane
  · simp only [h0, ↓reduceIte]; exact hlz
  · simp only [h0, ↓reduceIte]
    by_cases h1 : s.kind = vkabSurfCylinder
    · simp only [h1, ↓reduceIte]; exact vkab_contAt_sub hrho2 (vkab_contAt_const _ p)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : s.kind = vkabSurfCone
      · simp only [h2, ↓reduceIte]
        exact vkab_contAt_sub (vkab_contAt_mul (vkab_contAt_const _ p) hrho2)
          (vkab_contAt_mul (vkab_contAt_const _ p) hlz2)
      · simp only [h2, ↓reduceIte]
        by_cases h3 : s.kind = vkabSurfSphere
        · simp only [h3, ↓reduceIte]
          exact vkab_contAt_sub (vkab_contAt_add hrho2 hlz2) (vkab_contAt_const _ p)
        · simp only [h3, ↓reduceIte]
          let sc := CReal.ofRat ((s.frameScale : Int) : Rat)
          let sr1 := sc * CReal.ofRat (s.r1 : Rat)
          let sr2 := sc * CReal.ofRat (s.r2 : Rat)
          let sr1_2 := sr1 * sr1
          let sr2_2 := sr2 * sr2
          have hq := vkab_contAt_sub
            (vkab_contAt_add (vkab_contAt_add hrho2 hlz2) (vkab_contAt_const sr1_2 p))
            (vkab_contAt_const sr2_2 p)
          exact vkab_contAt_sub (vkab_contAt_mul hq hq)
            (vkab_contAt_mul (vkab_contAt_const (CReal.ofRat (4 : Int) * sr1_2) p) hrho2)

private theorem vkab_contAt_neg_ball {f : Pt3 → CReal} {p : Pt3}
    (hc : vkabContAt f p) (hlt : f p < (0 : CReal)) :
    ∃ r : CReal, (0 : CReal) < r ∧ ∀ q : Pt3, Ball p r q → f q < (0 : CReal) := by
  obtain ⟨r, hr, hq⟩ := hc (-f p) (by grind)
  exact ⟨r, hr, fun q hb => by have := (hq q hb).2; grind⟩

private theorem vkab_contAt_pos_ball {f : Pt3 → CReal} {p : Pt3}
    (hc : vkabContAt f p) (hgt : (0 : CReal) < f p) :
    ∃ r : CReal, (0 : CReal) < r ∧ ∀ q : Pt3, Ball p r q → (0 : CReal) < f q := by
  obtain ⟨r, hr, hq⟩ := hc (f p) hgt
  exact ⟨r, hr, fun q hb => by have := (hq q hb).1; grind⟩

private theorem vkab_interior_inter {S T : Set3} {p : Pt3}
    (hS : Interior S p) (hT : Interior T p) : Interior (fun q => S q ∧ T q) p := by
  obtain ⟨r1, hr1, h1⟩ := hS
  obtain ⟨r2, hr2, h2⟩ := hT
  obtain ⟨r, hr, hle1, hle2⟩ := vkab_min_pos hr1 hr2
  exact ⟨r, hr, fun q hq => ⟨h1 q (vkab_ball_mono hr hle1 hq), h2 q (vkab_ball_mono hr hle2 hq)⟩⟩

private theorem vkab_interior_mono {S T : Set3} {p : Pt3}
    (hS : Interior S p) (hSub : ∀ q, S q → T q) : Interior T p := by
  obtain ⟨r, hr, h1⟩ := hS
  exact ⟨r, hr, fun q hq => hSub q (h1 q hq)⟩

private theorem vkab_ball_self {p : Pt3} {r : CReal} (hr : (0 : CReal) < r) : Ball p r p := by
  unfold Ball distSq
  have hpos : (0 : CReal) < r * r := by
    simpa [CReal.mul_zero] using vkab_mul_lt_left hr hr
  grind

private theorem vkab_interior_implies_regularize {S : Set3} {p : Pt3}
    (h : Interior S p) : Regularize S p := by
  intro r hr; exact ⟨p, vkab_ball_self hr, h⟩

private theorem vkab_interior_not_implies_not_regularize {S : Set3} {p : Pt3}
    (h : Interior (fun q => ¬ S q) p) : ¬ Regularize S p := by
  intro hReg
  obtain ⟨r, hr, hOut⟩ := h
  obtain ⟨q, hqBall, hqInt⟩ := hReg r hr
  obtain ⟨r', hr', hIn⟩ := hqInt
  exact hOut q hqBall (hIn q (vkab_ball_self hr'))

private theorem vkab_csg_step_sound {surfs : List VkabSurfModel} {pt : VkabPt3Model}
    {acc : List Int} {accSet : List Set3} {nd : VkabCsgNodeModel}
    (hLen : acc.length = accSet.length)
    (hNd : VkabCsgNodeValid surfs.length acc.length nd)
    (hInv : ∀ (k : Nat) (hk : k < acc.length),
      let v := acc[k]'hk
      let S := accSet[k]'(hLen ▸ hk)
      let p : Pt3 := (CReal.ofRat (pt.x : Rat), CReal.ofRat (pt.y : Rat), CReal.ofRat (pt.z : Rat))
      (v = -1 ∨ v = 0 ∨ v = 1) ∧
      (v = -1 → Interior S p) ∧
      (v = 1 → Interior (fun q => ¬ S q) p)) :
    let p : Pt3 := (CReal.ofRat (pt.x : Rat), CReal.ofRat (pt.y : Rat), CReal.ofRat (pt.z : Rat))
    let v := vkabEvalCsgNodeStep surfs pt acc nd
    let cur : Set3 :=
      if nd.op = vkabCsgLeaf then
        let s := surfs.getD nd.leftIdx default
        let base := vkabSurfHalfSet3 s nd.rightIdx
        if nd.hasSlab = 0 then base
        else fun q =>
          let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
          let lz := (q.1 - ofI s.cx) * ofI s.wx + (q.2.1 - ofI s.cy) * ofI s.wy +
            (q.2.2 - ofI s.cz) * ofI s.wz
          base q ∧ ofI nd.zLo ≤ lz ∧ lz ≤ ofI nd.zHi
      else if nd.op = vkabCsgUnion then
        let sa := accSet.getD nd.leftIdx (fun _ => False)
        let sb := accSet.getD nd.rightIdx (fun _ => False)
        fun q => sa q ∨ sb q
      else if nd.op = vkabCsgInter then
        let sa := accSet.getD nd.leftIdx (fun _ => False)
        let sb := accSet.getD nd.rightIdx (fun _ => False)
        fun q => sa q ∧ sb q
      else if nd.op = vkabCsgDiff then
        let sa := accSet.getD nd.leftIdx (fun _ => False)
        let sb := accSet.getD nd.rightIdx (fun _ => False)
        fun q => sa q ∧ ¬ sb q
      else
        let sa := accSet.getD nd.leftIdx (fun _ => False)
        fun q => ¬ sa q
    (v = -1 ∨ v = 0 ∨ v = 1) ∧
    (v = -1 → Interior cur p) ∧
    (v = 1 → Interior (fun q => ¬ cur q) p) := by
  dsimp only [vkabEvalCsgNodeStep, VkabCsgNodeValid] at hNd ⊢
  let p : Pt3 := (CReal.ofRat (pt.x : Rat), CReal.ofRat (pt.y : Rat), CReal.ofRat (pt.z : Rat))
  have hGet : ∀ (k : Nat) (hk : k < acc.length),
      (acc.getD k 1 = -1 ∨ acc.getD k 1 = 0 ∨ acc.getD k 1 = 1) ∧
      (acc.getD k 1 = -1 → Interior (accSet.getD k (fun _ => False)) p) ∧
      (acc.getD k 1 = 1 → Interior (fun q => ¬ accSet.getD k (fun _ => False) q) p) := by
    intro k hk
    have hk' : k < accSet.length := hLen ▸ hk
    have h1 : acc.getD k 1 = acc[k]'hk := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    have h2 : accSet.getD k (fun _ => False) = accSet[k]'hk' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; rfl
    rw [h1, h2]; exact hInv k hk
  by_cases hLeaf : nd.op = vkabCsgLeaf
  · simp only [hLeaf, ↓reduceIte] at hNd ⊢
    let s := surfs.getD nd.leftIdx default
    let base := vkabSurfEvalSign s pt.x pt.y pt.z nd.rightIdx
    have hBaseSign := vkab_surf_eval_sign_exact_set3 s pt.x pt.y pt.z nd.rightIdx hNd.2.1
    have hBaseRng : base = -1 ∨ base = 0 ∨ base = 1 := by
      dsimp only [base, vkabSurfEvalSign, vkabIntSign]; split <;> split <;> (try split) <;> omega
    have hBaseIn : base = -1 → Interior (vkabSurfHalfSet3 s nd.rightIdx) p := by
      intro hb
      have hHalf := hBaseSign.1 hb
      have hCont := vkab_surf_eval_real_cont s p
      dsimp only [vkabSurfHalfSet3] at hHalf ⊢
      by_cases hi : nd.rightIdx = 0
      · simp only [hi, ↓reduceIte] at hHalf ⊢
        obtain ⟨r, hr, hq⟩ := vkab_contAt_neg_ball hCont (by grind)
        exact ⟨r, hr, fun q hqb => (hq q hqb).1⟩
      · simp only [hi, ↓reduceIte] at hHalf ⊢
        obtain ⟨r, hr, hq⟩ := vkab_contAt_pos_ball hCont (by grind)
        exact ⟨r, hr, fun q hqb => by
          dsimp only [vkabSurfHalfSet3]; simp only [hi, ↓reduceIte]; exact (hq q hqb).1⟩
    have hBaseOut : base = 1 → Interior (fun q => ¬ vkabSurfHalfSet3 s nd.rightIdx q) p := by
      intro hb
      have hNot := hBaseSign.2.2 hb
      have hCont := vkab_surf_eval_real_cont s p
      dsimp only [vkabSurfHalfSet3] at hNot ⊢
      by_cases hi : nd.rightIdx = 0
      · simp only [hi, ↓reduceIte] at hNot ⊢
        obtain ⟨r, hr, hq⟩ := vkab_contAt_pos_ball hCont (by grind)
        exact ⟨r, hr, fun q hqb hle => by have := hq q hqb; grind⟩
      · simp only [hi, ↓reduceIte] at hNot ⊢
        obtain ⟨r, hr, hq⟩ := vkab_contAt_neg_ball hCont (by grind)
        exact ⟨r, hr, fun q hqb hle => by have := hq q hqb; grind⟩
    by_cases hSl : nd.hasSlab = 0
    · simp only [hSl, ↓reduceIte]
      exact ⟨hBaseRng, hBaseIn, hBaseOut⟩
    · simp only [hSl, ↓reduceIte]
      let lzFn : Pt3 → CReal := fun q =>
        (q.1 - CReal.ofRat (s.cx : Rat)) * CReal.ofRat (s.wx : Rat) +
        (q.2.1 - CReal.ofRat (s.cy : Rat)) * CReal.ofRat (s.wy : Rat) +
        (q.2.2 - CReal.ofRat (s.cz : Rat)) * CReal.ofRat (s.wz : Rat)
      have hLzCont : vkabContAt lzFn p :=
        vkab_contAt_add
          (vkab_contAt_add
            (vkab_contAt_mul (vkab_contAt_sub (vkab_contAt_x p) (vkab_contAt_const _ p))
              (vkab_contAt_const _ p))
            (vkab_contAt_mul (vkab_contAt_sub (vkab_contAt_y p) (vkab_contAt_const _ p))
              (vkab_contAt_const _ p)))
          (vkab_contAt_mul (vkab_contAt_sub (vkab_contAt_z p) (vkab_contAt_const _ p))
            (vkab_contAt_const _ p))
      let lzI := (vkabSurfLocalCoords s pt.x pt.y pt.z).2.2
      have hLzEq : lzFn p = crI lzI := by
        dsimp only [lzFn, lzI, vkabSurfLocalCoords, p]
        change _ = crI _
        simp only [← crI_sub, ← crI_mul, ← crI_add]
      let slabS : Int :=
        if lzI < nd.zLo ∨ nd.zHi < lzI then 1
        else if lzI = nd.zLo ∨ lzI = nd.zHi then 0
        else -1
      have hSlRng : slabS = -1 ∨ slabS = 0 ∨ slabS = 1 := by
        dsimp only [slabS]; split <;> (try split) <;> omega
      have hSlIn : slabS = -1 →
          Interior (fun q => CReal.ofRat (nd.zLo : Rat) ≤ lzFn q ∧
            lzFn q ≤ CReal.ofRat (nd.zHi : Rat)) p := by
        intro hs1
        have hBet : nd.zLo < lzI ∧ lzI < nd.zHi := by
          dsimp only [slabS] at hs1; split at hs1 <;> (try split at hs1) <;> omega
        have hLoC := vkab_contAt_sub hLzCont (vkab_contAt_const (crI nd.zLo) p)
        have hHiC := vkab_contAt_sub hLzCont (vkab_contAt_const (crI nd.zHi) p)
        have hLoPos : (0 : CReal) < lzFn p - crI nd.zLo := by
          rw [hLzEq, ← crI_sub]; exact (crI_lt_iff 0 _).mpr (by omega)
        have hHiNeg : lzFn p - crI nd.zHi < (0 : CReal) := by
          rw [hLzEq, ← crI_sub]; exact (crI_lt_iff _ 0).mpr (by omega)
        obtain ⟨r1, hr1, hq1⟩ := vkab_contAt_pos_ball hLoC hLoPos
        obtain ⟨r2, hr2, hq2⟩ := vkab_contAt_neg_ball hHiC hHiNeg
        exact vkab_interior_inter ⟨r1, hr1, fun q hq => by have := hq1 q hq; grind⟩
          ⟨r2, hr2, fun q hq => by have := hq2 q hq; grind⟩
      have hSlOut : slabS = 1 →
          Interior (fun q => ¬ (CReal.ofRat (nd.zLo : Rat) ≤ lzFn q ∧
            lzFn q ≤ CReal.ofRat (nd.zHi : Rat))) p := by
        intro hs1
        have hOut : lzI < nd.zLo ∨ nd.zHi < lzI := by
          dsimp only [slabS] at hs1; split at hs1 <;> (try split at hs1) <;> omega
        rcases hOut with hLo | hHi
        · have hLoC := vkab_contAt_sub hLzCont (vkab_contAt_const (crI nd.zLo) p)
          have hNeg : lzFn p - crI nd.zLo < (0 : CReal) := by
            rw [hLzEq, ← crI_sub]; exact (crI_lt_iff _ 0).mpr (by omega)
          obtain ⟨r, hr, hq⟩ := vkab_contAt_neg_ball hLoC hNeg
          exact ⟨r, hr, fun q hqb hIn => by have := hq q hqb; grind⟩
        · have hHiC := vkab_contAt_sub hLzCont (vkab_contAt_const (crI nd.zHi) p)
          have hPos : (0 : CReal) < lzFn p - crI nd.zHi := by
            rw [hLzEq, ← crI_sub]; exact (crI_lt_iff 0 _).mpr (by omega)
          obtain ⟨r, hr, hq⟩ := vkab_contAt_pos_ball hHiC hPos
          exact ⟨r, hr, fun q hqb hIn => by have := hq q hqb; grind⟩
      change ((if base < slabS then slabS else base) = -1 ∨
              (if base < slabS then slabS else base) = 0 ∨
              (if base < slabS then slabS else base) = 1) ∧
        ((if base < slabS then slabS else base) = -1 →
          Interior (fun q => vkabSurfHalfSet3 s nd.rightIdx q ∧
            CReal.ofRat (nd.zLo : Rat) ≤ lzFn q ∧ lzFn q ≤ CReal.ofRat (nd.zHi : Rat)) p) ∧
        ((if base < slabS then slabS else base) = 1 →
          Interior (fun q => ¬ (vkabSurfHalfSet3 s nd.rightIdx q ∧
            CReal.ofRat (nd.zLo : Rat) ≤ lzFn q ∧ lzFn q ≤ CReal.ofRat (nd.zHi : Rat))) p)
      refine ⟨by split <;> omega, fun hIn => ?_, fun hOut => ?_⟩
      · have hB1 : base = -1 := by split at hIn <;> omega
        have hS1 : slabS = -1 := by split at hIn <;> omega
        exact vkab_interior_inter (hBaseIn hB1) (hSlIn hS1)
      · have hOr : base = 1 ∨ slabS = 1 := by split at hOut <;> omega
        rcases hOr with hB1 | hS1
        · exact vkab_interior_mono (hBaseOut hB1) (fun q hq h => hq h.1)
        · exact vkab_interior_mono (hSlOut hS1) (fun q hq h => hq h.2)
  · simp only [hLeaf, ↓reduceIte] at hNd ⊢
    by_cases hU : nd.op = vkabCsgUnion
    · simp only [hU, true_or, ↓reduceIte] at hNd ⊢
      obtain ⟨hRa, hIa, hOa⟩ := hGet nd.leftIdx hNd.1
      obtain ⟨hRb, hIb, hOb⟩ := hGet nd.rightIdx hNd.2
      refine ⟨by split <;> omega, fun hIn => ?_, fun hOut => ?_⟩
      · have hOr : acc.getD nd.leftIdx 1 = -1 ∨ acc.getD nd.rightIdx 1 = -1 := by
          split at hIn <;> omega
        rcases hOr with h1 | h2
        · exact vkab_interior_mono (hIa h1) (fun _ h => Or.inl h)
        · exact vkab_interior_mono (hIb h2) (fun _ h => Or.inr h)
      · have hAnd : acc.getD nd.leftIdx 1 = 1 ∧ acc.getD nd.rightIdx 1 = 1 := by
          split at hOut <;> omega
        exact vkab_interior_mono (vkab_interior_inter (hOa hAnd.1) (hOb hAnd.2))
          (fun _ ⟨ha, hb⟩ hor => hor.elim ha hb)
    · simp only [hU, false_or, ↓reduceIte] at hNd ⊢
      by_cases hI : nd.op = vkabCsgInter
      · simp only [hI, true_or, ↓reduceIte] at hNd ⊢
        obtain ⟨hRa, hIa, hOa⟩ := hGet nd.leftIdx hNd.1
        obtain ⟨hRb, hIb, hOb⟩ := hGet nd.rightIdx hNd.2
        refine ⟨by split <;> omega, fun hIn => ?_, fun hOut => ?_⟩
        · have hAnd : acc.getD nd.leftIdx 1 = -1 ∧ acc.getD nd.rightIdx 1 = -1 := by
            split at hIn <;> omega
          exact vkab_interior_inter (hIa hAnd.1) (hIb hAnd.2)
        · have hOr : acc.getD nd.leftIdx 1 = 1 ∨ acc.getD nd.rightIdx 1 = 1 := by
            split at hOut <;> omega
          rcases hOr with h1 | h2
          · exact vkab_interior_mono (hOa h1) (fun _ h ha => h ha.1)
          · exact vkab_interior_mono (hOb h2) (fun _ h ha => h ha.2)
      · simp only [hI, false_or, ↓reduceIte] at hNd ⊢
        by_cases hD : nd.op = vkabCsgDiff
        · simp only [hD, ↓reduceIte] at hNd ⊢
          obtain ⟨hRa, hIa, hOa⟩ := hGet nd.leftIdx hNd.1
          obtain ⟨hRb, hIb, hOb⟩ := hGet nd.rightIdx hNd.2
          refine ⟨by split <;> omega, fun hIn => ?_, fun hOut => ?_⟩
          · have hAnd : acc.getD nd.leftIdx 1 = -1 ∧ acc.getD nd.rightIdx 1 = 1 := by
              split at hIn <;> omega
            exact vkab_interior_inter (hIa hAnd.1) (hOb hAnd.2)
          · have hOr : acc.getD nd.leftIdx 1 = 1 ∨ acc.getD nd.rightIdx 1 = -1 := by
              split at hOut <;> omega
            rcases hOr with h1 | h2
            · exact vkab_interior_mono (hOa h1) (fun _ h ha => h ha.1)
            · exact vkab_interior_mono (hIb h2) (fun _ h ha => ha.2 h)
        · simp only [hD, ↓reduceIte] at hNd ⊢
          by_cases hC : nd.op = vkabCsgComp
          · simp only [hC, ↓reduceIte] at hNd
            obtain ⟨hRa, hIa, hOa⟩ := hGet nd.leftIdx hNd
            refine ⟨by omega, fun hIn => hOa (by omega), fun hOut => ?_⟩
            exact vkab_interior_mono (hIa (by omega)) (fun _ h hnot => hnot h)
          · simp only [hC, ↓reduceIte] at hNd

/-- Exact `CReal³` (`Set3`) soundness of `vkabClassifyPointCsg` directly against Requicha's
regularized `vkabSolidSet3`: for any valid analytic CSG solid descriptor `sol` and integer point
`pt`, `INSIDE (1)` implies `p ∈ vkabSolidSet3 sol` and `OUTSIDE (0)` implies `p ∉ vkabSolidSet3 sol`
(proved via `vkab_surf_eval_sign_exact_set3` and polynomial continuity on `CReal³`). -/
public theorem vkab_classify_point_csg_sound {sol : VkabSolidDescModel}
    (hSol : VkabSolidDescValid sol) (pt : VkabPt3Model) :
    let p : Pt3 := (CReal.ofRat (pt.x : Rat), CReal.ofRat (pt.y : Rat), CReal.ofRat (pt.z : Rat))
    let cls := vkabClassifyPointCsg sol pt
    (cls = vkabClassInside → vkabSolidSet3 sol p) ∧
    (cls = vkabClassOutside → ¬ vkabSolidSet3 sol p) ∧
    (cls = vkabClassInside ∨ cls = vkabClassOutside ∨ cls = vkabClassOnBoundary) := by
  have hAux : ∀ (nodes : List VkabCsgNodeModel) (acc : List Int) (accSet : List Set3)
      (hLen : acc.length = accSet.length),
      (∀ (j : Nat) (hj : j < nodes.length),
        VkabCsgNodeValid sol.surfs.length (acc.length + j) (nodes[j]'hj)) →
      (∀ (k : Nat) (hk : k < acc.length),
        let v := acc[k]'hk
        let S := accSet[k]'(hLen ▸ hk)
        let p : Pt3 :=
          (CReal.ofRat (pt.x : Rat), CReal.ofRat (pt.y : Rat), CReal.ofRat (pt.z : Rat))
        (v = -1 ∨ v = 0 ∨ v = 1) ∧
        (v = -1 → Interior S p) ∧
        (v = 1 → Interior (fun q => ¬ S q) p)) →
      let outV := vkabEvalCsgAux sol.surfs pt nodes acc
      let outS := vkabSolidRawSet3Aux sol.surfs nodes accSet
      ∃ (hLV : outV.length = acc.length + nodes.length)
        (hLS : outS.length = accSet.length + nodes.length),
        ∀ (k : Nat) (hk : k < outV.length),
          let v := outV[k]'hk
          let S := outS[k]'(by omega)
          let p : Pt3 :=
            (CReal.ofRat (pt.x : Rat), CReal.ofRat (pt.y : Rat), CReal.ofRat (pt.z : Rat))
          (v = -1 ∨ v = 0 ∨ v = 1) ∧
          (v = -1 → Interior S p) ∧
          (v = 1 → Interior (fun q => ¬ S q) p) := by
    intro nodes; induction nodes with
    | nil =>
      intro acc accSet hLen _ hInv
      exact ⟨by simp [vkabEvalCsgAux], by simp [vkabSolidRawSet3Aux], hInv⟩
    | cons nd rest ih =>
      intro acc accSet hLen hValid hInv
      have hNd0 := hValid 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hNd0
      have hStep := vkab_csg_step_sound (surfs := sol.surfs) (pt := pt) hLen hNd0 hInv
      let curS : Set3 :=
        if nd.op = vkabCsgLeaf then
          let s := sol.surfs.getD nd.leftIdx default
          let base := vkabSurfHalfSet3 s nd.rightIdx
          if nd.hasSlab = 0 then base
          else fun q =>
            let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
            let lz := (q.1 - ofI s.cx) * ofI s.wx + (q.2.1 - ofI s.cy) * ofI s.wy +
              (q.2.2 - ofI s.cz) * ofI s.wz
            base q ∧ ofI nd.zLo ≤ lz ∧ lz ≤ ofI nd.zHi
        else if nd.op = vkabCsgUnion then
          let sa := accSet.getD nd.leftIdx (fun _ => False)
          let sb := accSet.getD nd.rightIdx (fun _ => False)
          fun q => sa q ∨ sb q
        else if nd.op = vkabCsgInter then
          let sa := accSet.getD nd.leftIdx (fun _ => False)
          let sb := accSet.getD nd.rightIdx (fun _ => False)
          fun q => sa q ∧ sb q
        else if nd.op = vkabCsgDiff then
          let sa := accSet.getD nd.leftIdx (fun _ => False)
          let sb := accSet.getD nd.rightIdx (fun _ => False)
          fun q => sa q ∧ ¬ sb q
        else
          let sa := accSet.getD nd.leftIdx (fun _ => False)
          fun q => ¬ sa q
      dsimp only [vkabEvalCsgAux, vkabSolidRawSet3Aux]
      have hLen' : (acc ++ [vkabEvalCsgNodeStep sol.surfs pt acc nd]).length =
          (accSet ++ [curS]).length := by simp [hLen]
      have hValid' : ∀ (j : Nat) (hj : j < rest.length),
          VkabCsgNodeValid sol.surfs.length
            ((acc ++ [vkabEvalCsgNodeStep sol.surfs pt acc nd]).length + j) (rest[j]'hj) := by
        intro j hj
        have hv := hValid (j + 1) (by simp; omega)
        simp only [List.length_append, List.length_singleton]
        have hEq : acc.length + 1 + j = acc.length + (j + 1) := by omega
        rw [hEq]; exact hv
      have hInv' : ∀ (k : Nat) (hk : k < (acc ++ [vkabEvalCsgNodeStep sol.surfs pt acc nd]).length),
          let v := (acc ++ [vkabEvalCsgNodeStep sol.surfs pt acc nd])[k]'hk
          let S := (accSet ++ [curS])[k]'(hLen' ▸ hk)
          let p : Pt3 :=
            (CReal.ofRat (pt.x : Rat), CReal.ofRat (pt.y : Rat), CReal.ofRat (pt.z : Rat))
          (v = -1 ∨ v = 0 ∨ v = 1) ∧
          (v = -1 → Interior S p) ∧
          (v = 1 → Interior (fun q => ¬ S q) p) := by
        intro k hk
        by_cases hlt : k < acc.length
        · have hlt' : k < accSet.length := hLen ▸ hlt
          simp only [List.getElem_append_left hlt, List.getElem_append_left hlt']
          exact hInv k hlt
        · have hEq : k = acc.length := by simp at hk; omega
          subst hEq
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_cons_zero]
          have hS : (accSet ++ [curS])[acc.length]'(by simp [hLen]) = curS := by
            rw [List.getElem_append_right (by omega)]
            simp [hLen]
          rw [hS]
          exact hStep
      obtain ⟨hL1, hL2, hAll⟩ := ih (acc ++ [vkabEvalCsgNodeStep sol.surfs pt acc nd])
        (accSet ++ [curS]) hLen' hValid' hInv'
      dsimp only [curS] at hL2 hAll
      refine ⟨by rw [hL1]; simp; omega, by rw [hL2]; simp; omega, hAll⟩
  obtain ⟨_, _, hPos, _, hNodes⟩ := hSol
  obtain ⟨hLV, hLS, hAll⟩ := hAux sol.nodes [] [] rfl
    (fun j hj => by simpa using (hNodes j hj).1)
    (fun k hk => by simp at hk)
  have hIdxV : sol.nodes.length - 1 < (vkabEvalCsgAux sol.surfs pt sol.nodes []).length := by
    simp [hLV]; omega
  have hIdxS : sol.nodes.length - 1 < (vkabSolidRawSet3Aux sol.surfs sol.nodes []).length := by
    simp [hLS]; omega
  have hTop := hAll (sol.nodes.length - 1) hIdxV
  have hGetV : (vkabEvalCsgAux sol.surfs pt sol.nodes []).getD (sol.nodes.length - 1) 1 =
      (vkabEvalCsgAux sol.surfs pt sol.nodes [])[sol.nodes.length - 1]'hIdxV := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdxV]; rfl
  have hGetS :
      (vkabSolidRawSet3Aux sol.surfs sol.nodes []).getD (sol.nodes.length - 1) (fun _ => False) =
      (vkabSolidRawSet3Aux sol.surfs sol.nodes [])[sol.nodes.length - 1]'hIdxS := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdxS]; rfl
  dsimp only [vkabClassifyPointCsg, vkabSolidSet3]
  rw [hGetV, hGetS]
  refine ⟨fun hIn => ?_, fun hOut => ?_, ?_⟩
  · have hNeg : (vkabEvalCsgAux sol.surfs pt sol.nodes [])[sol.nodes.length - 1]'hIdxV = -1 := by
      rcases hTop.1 with h | h | h <;>
        simp_all [vkabClassInside, vkabClassOutside, vkabClassOnBoundary]
    exact vkab_interior_implies_regularize (hTop.2.1 hNeg)
  · have hPosV : (vkabEvalCsgAux sol.surfs pt sol.nodes [])[sol.nodes.length - 1]'hIdxV = 1 := by
      rcases hTop.1 with h | h | h <;>
        simp_all [vkabClassInside, vkabClassOutside, vkabClassOnBoundary]
    exact vkab_interior_not_implies_not_regularize (hTop.2.2 hPosV)
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/-! ## 3. Fast-Path Wall Cancellation, Escalation, `TopoName`, Watertightness, & `StepExportV3` -/

/-- Exact Fast-Path coincident & internal wall cancellation theorem. -/
public theorem vkab_fast_wall_cancellation (cells : List QcsgCellModel) (p : VkabPatchInModel) :
    let q := vkabFastUpdatePatch cells p
    let kp := (cells.getD p.cellPos default).kept
    let kn := (cells.getD p.cellNeg default).kept
    (kp = kn → q.onBoundary = 0 ∧ q.outOrient = 0) ∧
    (p.coincSense ≠ 0 ∧ p.coincOwner = 1 → q.onBoundary = 0 ∧ q.outOrient = 0) ∧
    (kp ≠ kn ∧ ¬ (p.coincSense ≠ 0 ∧ p.coincOwner = 1) →
      q.onBoundary = 1 ∧ (q.outOrient = 1 ∨ q.outOrient = -1)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · dsimp only [vkabFastUpdatePatch]; simp only [Or.inl h, ↓reduceIte]; exact ⟨trivial, trivial⟩
  · dsimp only [vkabFastUpdatePatch]; simp only [Or.inr h, ↓reduceIte]; exact ⟨trivial, trivial⟩
  · dsimp only [vkabFastUpdatePatch]
    have hneg : ¬ ((cells.getD p.cellPos default).kept = (cells.getD p.cellNeg default).kept ∨
        p.coincSense ≠ 0 ∧ p.coincOwner = 1) := fun h => h.elim h1 h2
    simp only [hneg, ↓reduceIte]; split <;> simp

/-- Exact length bound `(vkabFastExtractBnd cells ps).length ≤ ps.length`. -/
public theorem vkab_fast_extract_bnd_len_le (cells : List QcsgCellModel)
    (ps : List VkabPatchInModel) :
    (vkabFastExtractBnd cells ps).length ≤ ps.length := by
  have aux : ∀ (ls : List VkabPatchInModel) (k : Nat),
      (vkabFastExtractBndAux cells ls k).length ≤ ls.length := by
    intro ls; induction ls with
    | nil => intro _; exact Nat.le_refl _
    | cons _ _ ih =>
      intro k; unfold vkabFastExtractBndAux; dsimp only; split
      · exact Nat.le_trans (ih k) (Nat.le_succ _)
      · exact Nat.succ_le_succ (ih (k + 1))
  exact aux ps 0

/-- Exact `vkabFastExtractBndAux` append decomposition (for loop-invariant WP proofs). -/
public theorem vkab_fast_extract_bnd_append (cells : List QcsgCellModel)
    (xs ys : List VkabPatchInModel) (k : Nat) :
    vkabFastExtractBndAux cells (xs ++ ys) k =
      vkabFastExtractBndAux cells xs k ++
      vkabFastExtractBndAux cells ys (k + (vkabFastExtractBndAux cells xs k).length) := by
  induction xs generalizing k with
  | nil => simp [vkabFastExtractBndAux]
  | cons p rest ih =>
    simp only [List.cons_append, vkabFastExtractBndAux]
    split
    · exact ih k
    · simp only [List.length_cons, List.cons_append]
      rw [ih (k + 1), Nat.add_assoc, Nat.add_comm 1]

/-- Exact Fast-Path vs Total CAD Escalation mask characterization. -/
public theorem vkab_escalation_mask_zero_iff (brs : List VkabSsiBranchInModel)
    (vts : List VkabVertInModel) :
    vkabEscalationMask brs vts = 0 ↔
      (∀ b ∈ brs, b.maxJetOrd < 2 ∧ (b.flags &&& vkabBrTangent) = 0 ∧
        (b.flags &&& vkabBrCusp) = 0 ∧ (b.flags &&& vkabBrCoincident) = 0) ∧
      (∀ v ∈ vts, v.surfValence < 3) := by
  have hOrZero : ∀ a b : Nat, (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := fun a b => by
    constructor
    · intro h
      have h1 : ∀ i, (a ||| b).testBit i = false := fun i => by rw [h, Nat.zero_testBit]
      have ha : a = 0 := Nat.eq_of_testBit_eq fun i => by
        have := h1 i; rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
        rw [this.1, Nat.zero_testBit]
      have hb : b = 0 := Nat.eq_of_testBit_eq fun i => by
        have := h1 i; rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
        rw [this.2, Nat.zero_testBit]
      exact ⟨ha, hb⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hFoldV : ∀ (vs : List VkabVertInModel) (init : Nat),
      vs.foldl (fun acc v =>
        if 3 ≤ v.surfValence then acc ||| vkabEscTripleVert else acc) init = 0 ↔
      init = 0 ∧ ∀ v ∈ vs, v.surfValence < 3 := by
    intro vs; induction vs with
    | nil => intro init; simp
    | cons v rest ih =>
      intro init; simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp]
      by_cases h3 : 3 ≤ v.surfValence
      · simp only [h3, ↓reduceIte, hOrZero]
        constructor
        · rintro ⟨⟨_, h8⟩, _⟩; exact absurd h8 (by decide)
        · rintro ⟨_, hlt, _⟩; omega
      · simp only [h3, ↓reduceIte]; constructor
        · rintro ⟨h0, hrest⟩; exact ⟨h0, by omega, hrest⟩
        · rintro ⟨h0, _, hrest⟩; exact ⟨h0, hrest⟩
  have hStepB : ∀ (init : Nat) (b : VkabSsiBranchInModel),
      (let a1 := if 2 ≤ b.maxJetOrd then init ||| vkabEscHigherJet else init
       let a1t := if (b.flags &&& vkabBrTangent) ≠ 0 then a1 ||| vkabEscHigherJet else a1
       let a2 := if (b.flags &&& vkabBrCusp) ≠ 0 then a1t ||| vkabEscCusp else a1t
       if (b.flags &&& vkabBrCoincident) ≠ 0 then a2 ||| vkabEscCoincident else a2) = 0 ↔
      init = 0 ∧ b.maxJetOrd < 2 ∧ (b.flags &&& vkabBrTangent) = 0 ∧
        (b.flags &&& vkabBrCusp) = 0 ∧ (b.flags &&& vkabBrCoincident) = 0 := by
    intro init b; dsimp only
    constructor
    · intro h
      split at h
      · exact absurd ((hOrZero _ _).mp h).2 (by decide)
      · rename_i h3n
        have h3 : (b.flags &&& vkabBrCoincident) = 0 := Classical.byContradiction h3n
        split at h
        · exact absurd ((hOrZero _ _).mp h).2 (by decide)
        · rename_i h2n
          have h2 : (b.flags &&& vkabBrCusp) = 0 := Classical.byContradiction h2n
          split at h
          · exact absurd ((hOrZero _ _).mp h).2 (by decide)
          · rename_i htn
            have ht : (b.flags &&& vkabBrTangent) = 0 := Classical.byContradiction htn
            split at h
            · exact absurd ((hOrZero _ _).mp h).2 (by decide)
            · rename_i h1n
              exact ⟨h, by omega, ht, h2, h3⟩
    · rintro ⟨h0, h1, ht, h2, h3⟩
      have h1n : ¬ 2 ≤ b.maxJetOrd := by omega
      simp only [h3, h2, ht, h1n, ne_eq, not_true_eq_false, ↓reduceIte]
      exact h0
  have hFoldB : ∀ (bs : List VkabSsiBranchInModel) (init : Nat),
      bs.foldl (fun acc b =>
        let a1 := if 2 ≤ b.maxJetOrd then acc ||| vkabEscHigherJet else acc
        let a1t := if (b.flags &&& vkabBrTangent) ≠ 0 then a1 ||| vkabEscHigherJet else a1
        let a2 := if (b.flags &&& vkabBrCusp) ≠ 0 then a1t ||| vkabEscCusp else a1t
        if (b.flags &&& vkabBrCoincident) ≠ 0 then a2 ||| vkabEscCoincident else a2) init = 0 ↔
      init = 0 ∧ ∀ b ∈ bs, b.maxJetOrd < 2 ∧ (b.flags &&& vkabBrTangent) = 0 ∧
        (b.flags &&& vkabBrCusp) = 0 ∧ (b.flags &&& vkabBrCoincident) = 0 := by
    intro bs; induction bs with
    | nil => intro init; simp
    | cons b rest ih =>
      intro init; simp only [List.foldl_cons, ih, hStepB, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ => ⟨h0, h1, h2⟩, fun ⟨h0, h1, h2⟩ => ⟨⟨h0, h1⟩, h2⟩⟩
  unfold vkabEscalationMask
  rw [hFoldV, hFoldB]
  simp

/-- Persistent `TopoName` TNP uniqueness & `DIFF`/`WR5` orientation flip parity theorem. -/
public theorem vkab_toponame_emit_parity_and_unique {op : Nat}
    {srcs : List VkabTopoNameModel} {isVoids : List Nat}
    (hLin : VkabLineageValid srcs isVoids) :
    let out := vkabEmitTopoNames op srcs isVoids
    out.length = srcs.length ∧
    (∀ (i : Nat) (hi : i < out.length),
      let s := srcs[i]'(by simpa [out, vkabEmitTopoNames] using hi)
      let o := out[i]'hi
      o.srcSolid = s.srcSolid ∧ o.srcFace = s.srcFace ∧ o.patchId = s.patchId ∧
      o.orientBit ≤ 1 ∧
      o.orientBit = ((s.orientBit ^^^ (if op = 2 ∧ s.srcSolid = 1 then 1 else 0)) ^^^
        isVoids.getD i 0)) ∧
    (∀ (i j : Nat) (hi : i < out.length) (hj : j < out.length),
      i ≠ j →
      ¬ ((out[i]'hi).srcSolid = (out[j]'hj).srcSolid ∧
         (out[i]'hi).srcFace = (out[j]'hj).srcFace ∧
         (out[i]'hi).patchId = (out[j]'hj).patchId)) := by
  obtain ⟨_, _, hAll⟩ := hLin
  dsimp only [vkabEmitTopoNames]
  refine ⟨by simp, fun i hi => ?_, fun i j hi hj hne heq => ?_⟩
  · have hi' : i < srcs.length := by simpa using hi
    have hgi : srcs.getD i default = srcs[i]'hi' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
    have hsi := hAll i hi'
    simp only [List.getElem_map, List.getElem_range, hgi]
    have hx : ∀ a b : Nat, a ≤ 1 → b ≤ 1 → (a ^^^ b) ≤ 1 := fun a b ha hb => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> decide
    have hdf : (if op = 2 ∧ (srcs[i]'hi').srcSolid = 1 then 1 else 0) ≤ 1 := by split <;> omega
    exact ⟨trivial, trivial, trivial, hx _ _ (hx _ _ hsi.2.1 hdf) hsi.2.2.1, trivial⟩
  · have hi' : i < srcs.length := by simpa using hi
    have hj' : j < srcs.length := by simpa using hj
    have hgi : srcs.getD i default = srcs[i]'hi' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
    have hgj : srcs.getD j default = srcs[j]'hj' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; rfl
    simp only [List.getElem_map, List.getElem_range, hgi, hgj] at heq
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact (hAll j hj').2.2.2 i hlt heq
    · exact (hAll i hi').2.2.2 j hgt ⟨heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩

/-- Watertightness twin involution & no-slit & `WR5` cavity orientation theorem. -/
public theorem vkab_shell_watertight_twin_involution {sh : VkabShellModel}
    (hWt : VkabShellWatertight sh) :
    sh.hes.length = sh.edges.length * 2 ∧
    (∀ (h : Nat) (hh : h < sh.hes.length),
      let he := sh.hes[h]'hh
      let tw := sh.hes.getD he.twin default
      he.twin < sh.hes.length ∧ he.twin ≠ h ∧
      tw.twin = h ∧ tw.sense = 1 - he.sense ∧ tw.shellId = he.shellId) ∧
    (∀ (e : Nat) (he : e < sh.edges.length),
      (sh.edges[e]'he).curveKind = vkabCurveLine →
      (sh.edges[e]'he).vStart ≠ (sh.edges[e]'he).vEnd) ∧
    (∀ (sol : Nat) (hsol : sol < sh.solids.length),
      let s := sh.solids[sol]'hsol
      (sh.shells.getD s.shellStart default).isVoid = 0 ∧
      ∀ k, 1 ≤ k → k < s.shellCnt → (sh.shells.getD (s.shellStart + k) default).isVoid = 1) := by
  obtain ⟨hLoops, _, hEds, hHes⟩ := hWt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hElen, _, _, hH2E, hHlen,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSols, _⟩ := hLoops
  refine ⟨by omega, fun h hh => ?_,
    fun e he hL => (hEds e he).2.2.2.2.2.2.2.2.1 hL, fun sol hsol => ?_⟩
  · have h1 := hHes h hh
    exact ⟨by omega, h1.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1⟩
  · have hs := hSols sol hsol
    exact ⟨hs.2.2.2.2.2.1, fun k hk1 hk2 => (hs.2.2.2.2.2.2 k hk1 hk2).2⟩

/-- Exact `StepExportV3` face packing soundness across ALL 5 analytic surfaces (`Plane`, `Cylinder`,
`Cone`, `Sphere`, `Torus`): non-collinear `AXIS2_PLACEMENT_3D`, positive radii, non-spindle torus,
and valid cone semi-angle! -/
public theorem vkab_pack_step_v3_face_valid {fi cs coneMax : Nat}
    {sf : VkabFaceModel} {su : VkabSurfModel}
    (hSu : VkabSurfValid su) (hCs : 1 ≤ cs ∧ cs ≤ vkabMaxScaleMul)
    (hCone : su.kind = vkabSurfCone → 0 < sf.coneSemiS ∧ sf.coneSemiS ≤ coneMax) :
    let df := vkabPackStepV3Face fi sf su (cs : Int)
    VkabStepAx2Valid df.frame ∧
    (su.kind = vkabSurfPlane → df.surfKind = vkabStepSurfPlane) ∧
    (su.kind = vkabSurfCylinder → df.surfKind = vkabStepSurfCylinder ∧ 0 < df.rMajorS) ∧
    (su.kind = vkabSurfSphere → df.surfKind = vkabStepSurfSphere ∧ 0 < df.rMajorS) ∧
    (su.kind = vkabSurfCone → df.surfKind = vkabStepSurfCone ∧
      0 < df.rMinorS ∧ df.rMinorS ≤ coneMax) ∧
    (su.kind = vkabSurfTorus → df.surfKind = vkabStepSurfTorus ∧
      0 < df.rMinorS ∧ df.rMinorS < df.rMajorS) := by
  have hAx := vkab_surf_valid_implies_step_ax2 (cs := (cs : Int)) hSu
  obtain ⟨_, hkLe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hCylSph, hConeOk, hTorOk⟩ := hSu
  dsimp only [vkabPackStepV3Face, vkabSurfKindToStepV3]
  refine ⟨hAx, fun h => by simp [h], fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hr1 := hCylSph (Or.inl h)
    have hmul : 0 < su.r1 * (cs : Int) := Int.mul_pos hr1 (by omega)
    simp only [h, show vkabSurfCylinder ≠ vkabSurfPlane by decide, ↓reduceIte, true_or]
    exact ⟨trivial, by omega⟩
  · have hr1 := hCylSph (Or.inr h)
    have hmul : 0 < su.r1 * (cs : Int) := Int.mul_pos hr1 (by omega)
    simp only [h, show vkabSurfSphere ≠ vkabSurfPlane by decide,
      show vkabSurfSphere ≠ vkabSurfCylinder by decide, ↓reduceIte, true_or, or_true]
    exact ⟨trivial, by omega⟩
  · have hc := hCone h
    simp only [h, show vkabSurfCone ≠ vkabSurfPlane by decide,
      show vkabSurfCone ≠ vkabSurfCylinder by decide,
      show vkabSurfCone ≠ vkabSurfSphere by decide, ↓reduceIte]
    exact ⟨trivial, hc.1, hc.2⟩
  · obtain ⟨hr2p, hr2lt⟩ := hTorOk h
    have hm1 : 0 < su.r2 * (cs : Int) := Int.mul_pos hr2p (by omega)
    have hm2 : su.r2 * (cs : Int) < su.r1 * (cs : Int) :=
      Int.mul_lt_mul_of_pos_right hr2lt (by omega)
    simp only [h, show vkabSurfTorus ≠ vkabSurfPlane by decide,
      show vkabSurfTorus ≠ vkabSurfCylinder by decide,
      show vkabSurfTorus ≠ vkabSurfSphere by decide,
      show vkabSurfTorus ≠ vkabSurfCone by decide, ↓reduceIte, or_true]
    exact ⟨trivial, by omega, by omega⟩

/-! ## 4. Tier-1 Bridge Theorems (Fast-Path, Pinch Twins, CAD, Vertex Stars, & Packing) -/

/-- Exact bridge: `vkabFastBuildCells` equals `qcsgProduceCells` on `vkabFastRawCells`. -/
public theorem vkab_fast_build_cells_eq_qcsgProduceCells
    (solA solB : VkabSolidDescModel) (op : Nat) (wits : List VkabCellWitnessModel) :
    vkabFastBuildCells solA solB op wits =
      qcsgProduceCells op (vkabFastRawCells solA solB wits) := by
  unfold vkabFastBuildCells qcsgProduceCells vkabFastRawCells qcsgProduceCell
  rw [List.map_map]; apply List.map_congr_left; intro w _
  dsimp only [Function.comp_def, vkabBoolOpBit, qssiBoolOpBit]
  split <;> simp

/-- Exact pinch-twin count per branch (`vkabDecomposeBranchPinch` = `atotalBranchSurviving`). -/
public theorem vkab_decompose_branch_pinch_len (cells : List AtotalCadCell3Model)
    (secs : List AtotalJetSectorModel) (b sf sd : Nat) :
    (vkabDecomposeBranchPinch cells secs b sf sd).length =
      (atotalBranchSurviving cells secs sf sd).length := by
  simp [vkabDecomposeBranchPinch, atotalDecomposeBranchPinch]

/-- `AtotalPinchTwinsValid` transfers verbatim from `atotalDecomposeBranchPinch` to
`vkabDecomposeBranchPinch` (all fields except `branchId` are identical). -/
public theorem vkab_decompose_branch_pinch_valid {cells : List AtotalCadCell3Model}
    {secs : List AtotalJetSectorModel} {b sf sd : Nat}
    (hV : AtotalPinchTwinsValid (atotalDecomposeBranchPinch cells secs sf sd)) :
    AtotalPinchTwinsValid (vkabDecomposeBranchPinch cells secs b sf sd) := by
  obtain ⟨hEven, hAll⟩ := hV
  refine ⟨by simpa [vkabDecomposeBranchPinch] using hEven, fun p hp => ?_⟩
  have hp' : p < (atotalDecomposeBranchPinch cells secs sf sd).length := by
    simpa [vkabDecomposeBranchPinch] using hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := hAll p hp'
  simp only [vkabDecomposeBranchPinch, List.getElem_map, List.length_map]
  refine ⟨h1, h2, h3, h4, fun htw => ?_⟩
  have htw' : (atotalDecomposeBranchPinch cells secs sf sd)[p].twinSlot <
      (atotalDecomposeBranchPinch cells secs sf sd).length := by
    simpa [vkabDecomposeBranchPinch] using htw
  simpa [vkabDecomposeBranchPinch, List.getElem_map] using h5 htw'

/-- Whenever every sector in branch `b` carries `branchId = b`, `vkabDecomposeBranchPinch` equals
`atotalDecomposeBranchPinch` literally (all 8 fields identical!). -/
public theorem vkab_decompose_branch_pinch_eq_atotal {cells : List AtotalCadCell3Model}
    {secs : List AtotalJetSectorModel} {b sf sd : Nat}
    (hBr : ∀ k, k < sd → (secs.getD (sf + k) default).branchId = b) :
    vkabDecomposeBranchPinch cells secs b sf sd =
      atotalDecomposeBranchPinch cells secs sf sd := by
  have hSurvBr : ∀ k, k ≤ sd →
      ∀ x ∈ atotalBranchSurviving cells secs sf k, x.2.1.branchId = b := by
    intro k; induction k with
    | zero => intro _ x hx; simp [atotalBranchSurviving] at hx
    | succ k ih =>
      intro hk x hx
      unfold atotalBranchSurviving at hx; dsimp only at hx
      split at hx
      · rcases List.mem_append.mp hx with h1 | h2
        · exact ih (by omega) x h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hBr k (by omega)
      · exact ih (by omega) x hx
  unfold vkabDecomposeBranchPinch atotalDecomposeBranchPinch
  rw [List.map_map]; apply List.map_congr_left; intro p hp
  have hpLt : p < (atotalBranchSurviving cells secs sf sd).length := List.mem_range.mp hp
  have hGet : (atotalBranchSurviving cells secs sf sd).getD p (0, default, 0, 0) =
      (atotalBranchSurviving cells secs sf sd)[p]'hpLt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpLt]; rfl
  have hMem : (atotalBranchSurviving cells secs sf sd)[p]'hpLt ∈
      atotalBranchSurviving cells secs sf sd := List.getElem_mem hpLt
  have hEqB := hSurvBr sd (Nat.le_refl _) _ hMem
  dsimp only [Function.comp_def]; rw [hGet]; simp [hEqB]

/-- Exact prefix step for `vkabDecomposeAllPinches` over `brs.take (b + 1)`. -/
public theorem vkab_decompose_all_pinches_take_step (cells : List AtotalCadCell3Model)
    (brs : List AtotalBranchModel) (secs : List AtotalJetSectorModel)
    {b : Nat} (hb : b < brs.length) :
    vkabDecomposeAllPinches cells (brs.take (b + 1)) secs =
      vkabDecomposeAllPinches cells (brs.take b) secs ++
      vkabDecomposeBranchPinch cells secs b (brs[b]'hb).sectorFirst (brs[b]'hb).sectorDeg := by
  unfold vkabDecomposeAllPinches
  rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega),
      List.range_succ, List.flatMap_append, List.flatMap_singleton]
  have hGetB : (brs.take (b + 1)).getD b default = brs[b]'hb := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_take]
  rw [hGetB]; congr 1; simp only [List.flatMap]; congr 1; apply List.map_congr_left; intro j hj
  have hjLt : j < b := List.mem_range.mp hj
  have h1 : (brs.take (b + 1)).getD j default = brs[j]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_take]
  have h2 : (brs.take b).getD j default = brs[j]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_take]
  rw [h1, h2]

private theorem vkab_list_nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.nodup_cons, List.map_cons, List.mem_map] at hnd ⊢
    refine ⟨fun ⟨b, hb, hfab⟩ => hnd.1 (hinj b (List.mem_cons_of_mem a hb) a (by simp) hfab ▸ hb),
      ih hnd.2 fun x hx y hy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩

/-- **Direct `∂(∂C) = 0` Vertex-Star Link-Sphere Balance from `VkabVertStarsOk`**:
Every vertex `v < verts.length` passing `brep_vkab_check_vertex_stars` (`rc = 1#64`) has:
1. Even total surviving boundary incidence degree at `v`;
2. Exact sheet-by-sheet `in_deg(v, sid) = out_deg(v, sid)` (`∂(∂C) = 0`)! -/
public theorem vkab_vert_stars_ok_implies_balanced
    {cells : List AtotalCadCell3Model} {sheets : List AtotalSheetModel}
    {nBr : Nat} {verts : List AtotalVertStarModel} {incids : List AtotalVertIncidModel}
    (hOk : VkabVertStarsOk cells sheets nBr verts incids)
    (v : Nat) (hv : v < verts.length) :
    let vt := verts[v]'hv
    let survFn (j : Nat) : Bool :=
      let inc := incids.getD (vt.incFirst + j) default
      let sh := sheets.getD inc.sheetId default
      (cells.getD sh.cellBelow default).keep3d != (cells.getD sh.cellAbove default).keep3d
    let dirFn (j : Nat) : Nat := (incids.getD (vt.incFirst + j) default).dirIn
    let shFn (j : Nat) : Nat := (incids.getD (vt.incFirst + j) default).sheetId
    ((List.range vt.incCount).filter survFn).length % 2 = 0 ∧
    ∀ sid : Nat,
      ((List.range vt.incCount).filter (fun j => survFn j && decide (shFn j = sid) &&
        decide (dirFn j = 1))).length =
      ((List.range vt.incCount).filter (fun j => survFn j && decide (shFn j = sid) &&
        decide (dirFn j = 0))).length := by
  dsimp only
  let vt := verts[v]'hv
  let survFn (j : Nat) : Bool :=
    let inc := incids.getD (vt.incFirst + j) default
    let sh := sheets.getD inc.sheetId default
    (cells.getD sh.cellBelow default).keep3d != (cells.getD sh.cellAbove default).keep3d
  let dirFn (j : Nat) : Nat := (incids.getD (vt.incFirst + j) default).dirIn
  let shFn (j : Nat) : Nat := (incids.getD (vt.incFirst + j) default).sheetId
  let pair (j : Nat) : Nat := (incids.getD (vt.incFirst + j) default).pairIdx
  have hVt := hOk.2.2.2.2.2.2.2 v hv
  have hInv : ∀ j, j < vt.incCount → survFn j = true →
      pair j < vt.incCount ∧ pair j ≠ j ∧ survFn (pair j) = true ∧
      pair (pair j) = j ∧ shFn (pair j) = shFn j ∧ dirFn (pair j) = 1 - dirFn j ∧
      dirFn j ≤ 1 := by
    intro j hj hsurv
    have hidx : vt.incFirst + j < incids.length := by have := hVt.2.2.2.1; dsimp [vt] at hj ⊢; omega
    have hincD : incids.getD (vt.incFirst + j) default = incids[vt.incFirst + j]'hidx := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
    have hJ := hVt.2.2.2.2 j hj hidx
    have hs : (incids[vt.incFirst + j]'hidx).sheetId < sheets.length := hJ.2.2.1
    have hshD : sheets.getD (incids[vt.incFirst + j]'hidx).sheetId default =
        sheets[(incids[vt.incFirst + j]'hidx).sheetId]'hs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]; rfl
    have hSh := hJ.2.2.2.2.2.2 hs
    dsimp only [survFn] at hsurv; rw [hincD, hshD] at hsurv
    have hne : (cells.getD (sheets[(incids[vt.incFirst + j]'hidx).sheetId]'hs).cellBelow
          default).keep3d ≠
        (cells.getD (sheets[(incids[vt.incFirst + j]'hidx).sheetId]'hs).cellAbove
          default).keep3d := bne_iff_ne.mp hsurv
    have hpidx : vt.incFirst + (incids[vt.incFirst + j]'hidx).pairIdx < incids.length := by
      have h1 := hVt.2.2.2.1; have h2 := hJ.2.2.2.2.1; dsimp [vt] at h1 h2 ⊢; omega
    have hprD : incids.getD (vt.incFirst + (incids[vt.incFirst + j]'hidx).pairIdx) default =
        incids[vt.incFirst + (incids[vt.incFirst + j]'hidx).pairIdx]'hpidx := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpidx]; rfl
    obtain ⟨hPrInv, hShEq, hDirEq⟩ := hSh.2.2 hne hpidx
    refine ⟨by dsimp [pair]; rw [hincD]; exact hJ.2.2.2.2.1,
      by dsimp [pair]; rw [hincD]; exact hJ.2.2.2.2.2.1,
      by dsimp [survFn, pair]; rw [hincD, hprD, hShEq, hshD]; exact hsurv,
      by dsimp [pair]; rw [hincD, hprD]; exact hPrInv,
      by dsimp [shFn, pair]; rw [hincD, hprD]; exact hShEq,
      by dsimp [dirFn, pair]; rw [hincD, hprD]; exact hDirEq,
      by dsimp [dirFn]; rw [hincD]; exact hJ.2.2.2.1⟩
  have hBij : ∀ (P Q : Nat → Bool),
      (∀ j, j < vt.incCount → P j = true →
        pair j < vt.incCount ∧ Q (pair j) = true ∧ pair (pair j) = j) →
      (∀ j, j < vt.incCount → Q j = true →
        pair j < vt.incCount ∧ P (pair j) = true ∧ pair (pair j) = j) →
      ((List.range vt.incCount).filter P).length = ((List.range vt.incCount).filter Q).length := by
    intro P Q hPQ hQP
    have hLe : ∀ (A B : Nat → Bool),
        (∀ j, j < vt.incCount → A j = true →
          pair j < vt.incCount ∧ B (pair j) = true ∧ pair (pair j) = j) →
        ((List.range vt.incCount).filter A).length ≤
          ((List.range vt.incCount).filter B).length := by
      intro A B hAB
      let lA := (List.range vt.incCount).filter A; let lB := (List.range vt.incCount).filter B
      have hSub : ∀ x, x ∈ lA.map pair → x ∈ lB := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have hy' := List.mem_filter.mp hy
        obtain ⟨hpn, hBp, _⟩ := hAB y (List.mem_range.mp hy'.1) hy'.2
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hpn, hBp⟩
      have hNd : (lA.map pair).Nodup :=
        vkab_list_nodup_map_on (List.nodup_range.filter _) fun x hx y hy hxy => by
          have hx' := List.mem_filter.mp hx; have hy' := List.mem_filter.mp hy
          have h1 := (hAB x (List.mem_range.mp hx'.1) hx'.2).2.2
          have h2 := (hAB y (List.mem_range.mp hy'.1) hy'.2).2.2
          rw [← h1, hxy, h2]
      have hL := List.Nodup.length_le_of_subset hNd hSub; rwa [List.length_map] at hL
    exact Nat.le_antisymm (hLe P Q hPQ) (hLe Q P hQP)
  have hDirEq :
      ((List.range vt.incCount).filter (fun j => survFn j && decide (dirFn j = 1))).length =
      ((List.range vt.incCount).filter (fun j => survFn j && decide (dirFn j = 0))).length := by
    apply hBij
    · intro j hj hP; simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
      obtain ⟨h1, _, h3, h4, _, h6, _⟩ := hInv j hj hP.1
      exact ⟨h1, by simp [h3, h6, hP.2], h4⟩
    · intro j hj hQ; simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
      obtain ⟨h1, _, h3, h4, _, h6, _⟩ := hInv j hj hQ.1
      exact ⟨h1, by simp [h3, h6, hQ.2], h4⟩
  have hPart : ∀ (l : List Nat), (∀ j ∈ l, survFn j = true → dirFn j ≤ 1) →
      (l.filter survFn).length =
        (l.filter (fun j => survFn j && decide (dirFn j = 1))).length +
        (l.filter (fun j => survFn j && decide (dirFn j = 0))).length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hd; have hxs := ih (fun j hj => hd j (List.mem_cons_of_mem _ hj))
      simp only [List.filter_cons]
      by_cases ha : survFn x = true
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd x (by simp) ha) with h0 | h1
        · simp [ha, h0]; omega
        · simp [ha, h1]; omega
      · have haf : survFn x = false := Bool.eq_false_iff.mpr ha; simp [haf]; exact hxs
  have hEven : ((List.range vt.incCount).filter survFn).length % 2 = 0 := by
    have hp := hPart (List.range vt.incCount)
      (fun j hj ha => (hInv j (List.mem_range.mp hj) ha).2.2.2.2.2.2)
    rw [hp, hDirEq]; omega
  refine ⟨hEven, fun sid => ?_⟩
  apply hBij
  · intro j hj hP; simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨h1, _, h3, h4, h5, h6, _⟩ := hInv j hj hP.1.1
    refine ⟨h1, ?_, h4⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h3, h5.trans hP.1.2⟩, by dsimp only [dirFn] at h6; rw [h6, hP.2]⟩
  · intro j hj hQ; simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
    obtain ⟨h1, _, h3, h4, h5, h6, _⟩ := hInv j hj hQ.1.1
    refine ⟨h1, ?_, h4⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h3, h5.trans hQ.1.2⟩, by dsimp only [dirFn] at h6; rw [h6, hQ.2]⟩

/-- Bridge from runtime `VkabVertStarsOk` to Track T2b `AtotalVertStarsOk`. -/
public theorem vkab_vert_stars_ok_implies_atotal
    {cells : List AtotalCadCell3Model} {sheets : List AtotalSheetModel}
    {nBr : Nat} {verts : List AtotalVertStarModel} {incids : List AtotalVertIncidModel}
    (hOk : VkabVertStarsOk cells sheets nBr verts incids)
    (hNb : nBr ≤ atotalMaxBranches)
    (hVtMeta : ∀ (v : Nat) (hv : v < verts.length),
      (verts[v]'hv).vertKind ≤ 3 ∧ (verts[v]'hv).flags = atotalFlagActive)
    (hIncMeta : ∀ (i : Nat) (hi : i < incids.length), (incids[i]'hi).flags = atotalFlagActive)
    (hShNe : ∀ (s : Nat) (hs : s < sheets.length),
      (sheets[s]'hs).cellBelow ≠ (sheets[s]'hs).cellAbove)
    (hKp1 : ∀ (c : Nat) (hc : c < cells.length), (cells[c]'hc).keep3d ≤ 1) :
    AtotalVertStarsOk cells sheets nBr verts incids := by
  obtain ⟨hC1, hCm, _, hSm, hVm, hIm, hPref, hAll⟩ := hOk
  refine ⟨hC1, hCm, hSm, hNb, hVm, hIm, fun v hv => ?_, hPref⟩
  have hV := hAll v hv; obtain ⟨hVk, hVfl⟩ := hVtMeta v hv
  refine ⟨hV.2.2.1, hV.1, hV.2.1, hVk, hVfl, hV.2.2.2.1, hIm, fun j hj hidx => ?_⟩
  have hJ := hV.2.2.2.2 j hj hidx
  refine ⟨hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2.1, hIncMeta _ hidx, fun hs => ?_⟩
  have hSh := hJ.2.2.2.2.2.2 hs
  have hKb1 : (cells.getD (sheets[(incids[(verts[v]'hv).incFirst + j]'hidx).sheetId]'hs).cellBelow
      default).keep3d ≤ 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSh.1]; exact hKp1 _ hSh.1
  have hKa1 : (cells.getD (sheets[(incids[(verts[v]'hv).incFirst + j]'hidx).sheetId]'hs).cellAbove
      default).keep3d ≤ 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSh.2.1]; exact hKp1 _ hSh.2.1
  refine ⟨hSh.1, hSh.2.1, hShNe _ hs, hKb1, hKa1, fun hNe => ?_⟩
  refine ⟨hJ.2.2.2.2.1, hJ.2.2.2.2.2.1, fun hp => ?_⟩
  have hP := hSh.2.2 hNe hp
  have hPrV := (hV.2.2.2.2 (incids[(verts[v]'hv).incFirst + j]'hidx).pairIdx hJ.2.2.2.2.1 hp).1
  exact ⟨hPrV, hP.2.1, hP.2.2, hP.1⟩

/-- Exact length of `vkabCadInitCells` equals `atotalStackPrefixSum base base.length`. -/
public theorem vkab_cad_init_cells_len (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (wits : List VkabCellWitnessModel) :
    (vkabCadInitCells solA solB base wits).length = atotalStackPrefixSum base base.length := by
  have aux : ∀ k, k ≤ base.length →
      ((List.range k).flatMap fun b =>
        let bc := base.getD b default
        vkabCadInitStack solA solB wits b bc.dim2 bc.stackFirst bc.stackLen).length =
      atotalStackPrefixSum base k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
          ih (by omega), atotalStackPrefixSum, List.getElem?_eq_getElem (by omega)]
      simp only [vkabCadInitStack, List.length_map, List.length_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  exact aux base.length (Nat.le_refl _)

/-- Exact `BitVec` / range preservation for `vkabPackStepV3Face` under `VkabSurfValid`. -/
public theorem vkab_pack_step_v3_face_in_range {fi cs : Nat}
    {sf : VkabFaceModel} {su : VkabSurfModel}
    (hSu : VkabSurfValid su) (hCs : 1 ≤ cs ∧ cs ≤ vkabMaxScaleMul)
    (hFi : fi < 2 ^ 32) (hSh : sf.shellId < 2 ^ 32) (hOr : sf.orient < 2 ^ 32)
    (hLs : sf.loopStart < 2 ^ 32) (hLc : sf.loopCnt < 2 ^ 32)
    (hCr : sf.coneROrigS < 2 ^ 64) (hCs64 : sf.coneSemiS < 2 ^ 64) :
    let df := vkabPackStepV3Face fi sf su (cs : Int)
    df.faceId < 2 ^ 32 ∧ df.shellId < 2 ^ 32 ∧ df.surfKind < 2 ^ 32 ∧ df.orient < 2 ^ 32 ∧
    df.loopStart < 2 ^ 32 ∧ df.loopCnt < 2 ^ 32 ∧ df.rMajorS < 2 ^ 64 ∧ df.rMinorS < 2 ^ 64 ∧
    vkabInI64 df.frame.orig.xS ∧ vkabInI64 df.frame.orig.yS ∧ vkabInI64 df.frame.orig.zS ∧
    vkabInI64 df.frame.ax.xS ∧ vkabInI64 df.frame.ax.yS ∧ vkabInI64 df.frame.ax.zS ∧
    vkabInI64 df.frame.refDir.xS ∧ vkabInI64 df.frame.refDir.yS ∧ vkabInI64 df.frame.refDir.zS ∧
    BitVec.ofInt 64 (su.cx * (cs : Int)) = BitVec.ofInt 64 su.cx * BitVec.ofNat 64 cs ∧
    BitVec.ofInt 64 (su.cy * (cs : Int)) = BitVec.ofInt 64 su.cy * BitVec.ofNat 64 cs ∧
    BitVec.ofInt 64 (su.cz * (cs : Int)) = BitVec.ofInt 64 su.cz * BitVec.ofNat 64 cs ∧
    ((su.kind = vkabSurfCylinder ∨ su.kind = vkabSurfSphere ∨ su.kind = vkabSurfTorus) →
      BitVec.ofNat 64 (su.r1 * (cs : Int)).toNat = BitVec.ofInt 64 su.r1 * BitVec.ofNat 64 cs) ∧
    (su.kind = vkabSurfTorus →
      BitVec.ofNat 64 (su.r2 * (cs : Int)).toNat = BitVec.ofInt 64 su.r2 * BitVec.ofNat 64 cs) := by
  obtain ⟨_, hkLe, _, _, hcx, hcy, hcz, hux, huy, huz, _, _, _, hwx, hwy, hwz, hr1, hr2,
    _, _, _, _, _, _, _, hCylSph, _, hTor⟩ := hSu
  unfold vkabInCoord vkabCoordBound vkabInFrame vkabFrameScaleMaxI vkabMaxScaleMul at *
  have hMulBv : ∀ z : Int, BitVec.ofInt 64 (z * (cs : Int)) =
      BitVec.ofInt 64 z * BitVec.ofNat 64 cs := fun z => by
    rw [BitVec.ofInt_mul, BitVec.ofInt_natCast]
  have hPosBv : ∀ z : Int, 0 ≤ z → z ≤ 16384 →
      BitVec.ofNat 64 (z * (cs : Int)).toNat = BitVec.ofInt 64 z * BitVec.ofNat 64 cs :=
    fun z hz0 hzM => by
      rw [← hMulBv z]
      have hnn : 0 ≤ z * (cs : Int) := Int.mul_nonneg hz0 (by omega)
      have hEq : ((z * (cs : Int)).toNat : Int) = z * (cs : Int) := Int.toNat_of_nonneg hnn
      rw [← BitVec.ofInt_natCast, hEq]
  have hBnd : ∀ z : Int, -16384 ≤ z ∧ z ≤ 16384 → vkabInI64 (z * (cs : Int)) := fun z hz => by
    have h1 := vkab_int_mul_bound hz (b := (cs : Int)) (B := 1000000) (by omega)
    unfold vkabInI64; omega
  have hPosLt : ∀ z : Int, -16384 ≤ z ∧ z ≤ 16384 → (z * (cs : Int)).toNat < 2 ^ 64 :=
    fun z hz => by
    have h1 := vkab_int_mul_bound hz (b := (cs : Int)) (B := 1000000) (by omega); omega
  dsimp only [vkabPackStepV3Face, vkabSurfKindToStepV3]
  refine ⟨hFi, hSh, ?_, hOr, hLs, hLc, ?_, ?_, hBnd _ hcx, hBnd _ hcy, hBnd _ hcz,
    by unfold vkabInI64; omega, by unfold vkabInI64; omega, by unfold vkabInI64; omega,
    by unfold vkabInI64; omega, by unfold vkabInI64; omega, by unfold vkabInI64; omega,
    hMulBv su.cx, hMulBv su.cy, hMulBv su.cz, fun hK => ?_, fun hT => ?_⟩
  · repeat (first | split | decide)
  · split
    · decide
    · split; exact hPosLt _ hr1; exact hCr
  · split
    · exact hCs64
    · split; exact hPosLt _ hr2; decide
  · rcases hK with h1 | h2 | h3
    · have := hCylSph (Or.inl h1); exact hPosBv _ (by omega) hr1.2
    · have := hCylSph (Or.inr h2); exact hPosBv _ (by omega) hr1.2
    · have := hTor h3; exact hPosBv _ (by omega) hr1.2
  · have := hTor hT; exact hPosBv _ (by omega) hr2.2

/-- Monotonicity of `atotalBranchSecPrefix`. -/
public theorem vkab_branch_sec_prefix_mono (brs : List AtotalBranchModel) {a c : Nat} (h : a ≤ c) :
    atotalBranchSecPrefix brs a ≤ atotalBranchSecPrefix brs c := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [atotalBranchSecPrefix]; split <;> omega

/-- One-step length recursion for `atotalBranchSurviving`. -/
public theorem vkab_surv_step (cells : List AtotalCadCell3Model)
    (secs : List AtotalJetSectorModel) (sf k : Nat) :
    let s := secs.getD (sf + k) default
    let kb := (cells.getD s.cellBelow default).keep3d
    let ka := (cells.getD s.cellAbove default).keep3d
    (atotalBranchSurviving cells secs sf (k + 1)).length =
      (atotalBranchSurviving cells secs sf k).length + (if kb ≠ ka then 1 else 0) := by
  rw [atotalBranchSurviving]; dsimp only
  split
  · rename_i h; rw [List.length_append, List.length_singleton]
    have hne : (cells.getD (secs.getD (sf + k) default).cellBelow default).keep3d ≠
        (cells.getD (secs.getD (sf + k) default).cellAbove default).keep3d := bne_iff_ne.mp h
    split; · rfl
    · rename_i hc; exact absurd hne hc
  · rename_i h
    have heq : (cells.getD (secs.getD (sf + k) default).cellBelow default).keep3d =
        (cells.getD (secs.getD (sf + k) default).cellAbove default).keep3d :=
      Classical.byContradiction fun hne => h (bne_iff_ne.mpr hne)
    split; · rename_i hc; exact absurd heq hc
    · exact (Nat.add_zero _).symm

public theorem vkab_surv_le_k (cells : List AtotalCadCell3Model)
    (secs : List AtotalJetSectorModel) (sf : Nat) :
    ∀ k : Nat, (atotalBranchSurviving cells secs sf k).length ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by have ih := vkab_surv_le_k cells secs sf k; rw [vkab_surv_step]; split <;> omega

public theorem vkab_surv_mono (cells : List AtotalCadCell3Model)
    (secs : List AtotalJetSectorModel) (sf : Nat) :
    ∀ {k1 k2 : Nat}, k1 ≤ k2 →
      (atotalBranchSurviving cells secs sf k1).length ≤
        (atotalBranchSurviving cells secs sf k2).length := by
  intro k1 k2 hle
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [vkab_surv_step]; split <;> omega

public theorem vkab_surv_take_eq (cells : List AtotalCadCell3Model)
    {s1 s2 : List AtotalJetSectorModel} {sf lim : Nat} (hTake : s1.take lim = s2.take lim) :
    ∀ k : Nat, sf + k ≤ lim →
      atotalBranchSurviving cells s1 sf k = atotalBranchSurviving cells s2 sf k
  | 0, _ => rfl
  | k + 1, hle => by
      have ih := vkab_surv_take_eq cells (sf := sf) (lim := lim) hTake k (by omega)
      unfold atotalBranchSurviving; rw [ih]
      have hGet : s1.getD (sf + k) default = s2.getD (sf + k) default := by
        have h1 : (s1.take lim)[sf + k]? = s1[sf + k]? := by simp [show sf + k < lim by omega]
        have h2 : (s2.take lim)[sf + k]? = s2[sf + k]? := by simp [show sf + k < lim by omega]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← h1, ← h2, hTake]
      dsimp only; rw [hGet]

public theorem vkab_pinch_all_take_eq (cells : List AtotalCadCell3Model)
    {s1 s2 : List AtotalJetSectorModel} {lim : Nat} (hTake : s1.take lim = s2.take lim)
    (bs : List AtotalBranchModel)
    (hAll : ∀ (j : Nat) (hj : j < bs.length),
      (bs[j]'hj).sectorFirst + (bs[j]'hj).sectorDeg ≤ lim) :
    vkabDecomposeAllPinches cells bs s1 = vkabDecomposeAllPinches cells bs s2 := by
  unfold vkabDecomposeAllPinches; simp only [List.flatMap]; congr 1
  apply List.map_congr_left; intro j hj
  have hjL : j < bs.length := List.mem_range.mp hj
  have hG : bs.getD j default = bs[j]'hjL := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL]; rfl
  rw [hG]; unfold vkabDecomposeBranchPinch atotalDecomposeBranchPinch
  rw [vkab_surv_take_eq cells hTake _ (hAll j hjL)]

public theorem vkab_pinch_all_take_len_le (cells : List AtotalCadCell3Model)
    (brs : List AtotalBranchModel) (secs : List AtotalJetSectorModel) {k : Nat}
    (hk : k ≤ brs.length) :
    (vkabDecomposeAllPinches cells (brs.take k) secs).length ≤
      (vkabDecomposeAllPinches cells brs secs).length := by
  have hRng : List.range brs.length =
      List.range k ++ (List.range (brs.length - k)).map (· + k) := by
    have hAux : ∀ a c, List.range (a + c) = List.range a ++ (List.range c).map (· + a) := by
      intro a c; induction c with
      | zero => simp
      | succ c ih =>
        rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
            List.map_singleton, List.append_assoc, Nat.add_comm c a]
    simpa [Nat.add_sub_of_le hk] using hAux k (brs.length - k)
  unfold vkabDecomposeAllPinches
  rw [List.length_take_of_le hk, hRng, List.flatMap_append, List.length_append]
  have hCon : ((List.range k).flatMap fun j =>
      vkabDecomposeBranchPinch cells secs j ((brs.take k).getD j default).sectorFirst
        ((brs.take k).getD j default).sectorDeg) =
      ((List.range k).flatMap fun j =>
      vkabDecomposeBranchPinch cells secs j (brs.getD j default).sectorFirst
        (brs.getD j default).sectorDeg) := by
    simp only [List.flatMap]; congr 1; apply List.map_congr_left; intro j hj
    have hjL : j < k := List.mem_range.mp hj
    have h1 : (brs.take k).getD j default = brs[j]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
          Option.getD_some, List.getElem_take]
    have h2 : brs.getD j default = brs[j]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [h1, h2]
  rw [hCon]; exact Nat.le_add_right _ _

public theorem vkab_pinch_ring_wf_transfer {cells : List AtotalCadCell3Model}
    {s1 s2 : List AtotalJetSectorModel} {sf sd lim : Nat}
    (hLen : s2.length = s1.length) (hTake : s2.take lim = s1.take lim) (hBd : sf + sd ≤ lim)
    (hR : AtotalBranchRingWf cells s1 sf sd) :
    AtotalBranchRingWf cells s2 sf sd := by
  have hS1L : sf + sd ≤ s1.length := hR.2.2.2.1
  have hSecM : s1.length ≤ atotalMaxSectors := hR.2.2.2.2.1
  have hEq : ∀ (k : Nat) (_ : k < sd), s2[sf + k]'(by omega) = s1[sf + k]'(by omega) :=
    fun k hk => by
      have hT := congrArg (fun l => l[sf + k]?) hTake
      have hL1 : sf + k < (s1.take lim).length := by rw [List.length_take]; omega
      have hL2 : sf + k < (s2.take lim).length := by rw [List.length_take]; omega
      rw [List.getElem?_eq_getElem hL2, List.getElem_take,
          List.getElem?_eq_getElem hL1, List.getElem_take] at hT
      exact Option.some.inj hT
  refine ⟨hR.1, hR.2.1, hR.2.2.1, by omega, by omega, fun k hk hIdx => ?_, fun hL hF => ?_⟩
  · have h0 := hR.2.2.2.2.2.1 k hk (by omega)
    rw [hEq k hk]; refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1,
      fun hk1 hIdx2 => ?_⟩
    have hE2 := hEq (k + 1) hk1
    simp only [Nat.add_assoc] at hE2 ⊢; rw [hE2]; exact h0.2.2.2.2.2.2 hk1 (by omega)
  · have hSd2 := hR.2.2.1
    have hL0 := hR.2.2.2.2.2.2 (by omega) (by omega)
    have hE1 : sf + sd - 1 = sf + (sd - 1) := by omega
    have hEqL := hEq (sd - 1) (by omega); have hEqF := hEq 0 (by omega)
    simp only [Nat.add_zero] at hEqF
    have hL1 : (s1[sf + (sd - 1)]'(by omega)).cellAbove = (s1[sf]'(by omega)).cellBelow := by
      simpa [hE1] using hL0
    have hL2 : (s2[sf + (sd - 1)]'(by omega)).cellAbove = (s2[sf]'(by omega)).cellBelow := by
      rw [hEqL, hEqF]; exact hL1
    simpa [hE1] using hL2

public theorem vkab_pinch_ring_wf_of_pass0 {cells : List AtotalCadCell3Model}
    {secsNext sorted : List AtotalJetSectorModel} {sf sd : Nat}
    (hCL1 : 0 < cells.length) (hCLm : cells.length ≤ atotalMaxCells)
    (hSd2 : 2 ≤ sd) (hBd : sf + sd ≤ secsNext.length) (hSecM : secsNext.length ≤ atotalMaxSectors)
    (hSortLen : sorted.length = sd)
    (hSlice : ∀ j (hj : j < sd), secsNext[sf + j]'(by omega) = sorted[j]'(by omega))
    (hSorted : AtotalStrictlySorted sorted)
    (hAllVal : ∀ j (hj : j < sorted.length), atotalJetValid (sorted[j]'hj))
    (hPass0 : ∀ (j : Nat) (hj : j < sd) (hIdx : sf + j < secsNext.length),
      let s := secsNext[sf + j]'hIdx
      s.cellBelow < cells.length ∧ s.cellAbove < cells.length ∧ s.cellBelow ≠ s.cellAbove ∧
      (cells.getD s.cellBelow default).keep3d ≤ 1 ∧ (cells.getD s.cellAbove default).keep3d ≤ 1 ∧
      (secsNext[sf + (if j + 1 < sd then j + 1 else 0)]'(by split <;> omega)).cellBelow =
        s.cellAbove) :
    AtotalBranchRingWf cells secsNext sf sd := by
  refine ⟨hCL1, hCLm, hSd2, hBd, hSecM, fun k hk hIdx => ?_, fun hlast hfirst => ?_⟩
  · have hP := hPass0 k hk hIdx
    refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, ?_, fun hk1 hIdx2 => ?_⟩
    · rw [hSlice k hk]; exact hAllVal k (by omega)
    · refine ⟨?_, ?_⟩
      · have hE2 := hSlice (k + 1) hk1
        rw [hSlice k hk]; simp only [Nat.add_assoc] at hE2 ⊢; rw [hE2]
        exact hSorted k (k + 1) (by omega) (by omega) (by omega)
      · have := hP.2.2.2.2.2; simp only [hk1, ↓reduceIte, Nat.add_assoc] at this ⊢
        exact this.symm
  · have hP := hPass0 (sd - 1) (by omega) (by omega)
    have hL := hP.2.2.2.2.2; simp only [show ¬ (sd - 1 + 1 < sd) by omega, ↓reduceIte,
      Nat.add_zero] at hL
    have hEq : sf + (sd - 1) = sf + sd - 1 := by omega
    simpa [hEq] using hL.symm

/-! ## 5. 100% `#assert_std3` Compile-Time Axiom Guards -/

#assert_std3 vkab_umul64_hi_exact
#assert_std3 vkab_mul128_hi_exact
#assert_std3 vkab_mul_u64_i64_hi_exact
#assert_std3 vkab_cmp_mul128_exact
#assert_std3 vkab_i128OfInt_val
#assert_std3 vkab_i128_add_mul64_exact
#assert_std3 vkab_surf_local_bounds
#assert_std3 vkab_surf_valid_implies_step_ax2
#assert_std3 vkab_surf_eval_raw_real_eq
#assert_std3 vkab_surf_eval_sign_exact_set3
#assert_std3 vkab_surf_grad_in_i128
#assert_std3 vkab_classify_point_csg_sound
#assert_std3 vkab_fast_wall_cancellation
#assert_std3 vkab_fast_extract_bnd_len_le
#assert_std3 vkab_fast_extract_bnd_append
#assert_std3 vkab_escalation_mask_zero_iff
#assert_std3 vkab_toponame_emit_parity_and_unique
#assert_std3 vkab_shell_watertight_twin_involution
#assert_std3 vkab_pack_step_v3_face_valid
#assert_std3 vkab_fast_build_cells_eq_qcsgProduceCells
#assert_std3 vkab_decompose_branch_pinch_len
#assert_std3 vkab_decompose_branch_pinch_valid
#assert_std3 vkab_decompose_branch_pinch_eq_atotal
#assert_std3 vkab_decompose_all_pinches_take_step
#assert_std3 vkab_vert_stars_ok_implies_balanced
#assert_std3 vkab_vert_stars_ok_implies_atotal
#assert_std3 vkab_cad_init_cells_len
#assert_std3 vkab_pack_step_v3_face_in_range
#assert_std3 vkab_branch_sec_prefix_mono
#assert_std3 vkab_surv_step
#assert_std3 vkab_surv_le_k
#assert_std3 vkab_surv_mono
#assert_std3 vkab_surv_take_eq
#assert_std3 vkab_pinch_all_take_eq
#assert_std3 vkab_pinch_all_take_len_le
#assert_std3 vkab_pinch_ring_wf_transfer
#assert_std3 vkab_pinch_ring_wf_of_pass0

end LeanQbe.T.Examples.BRep.Proofs
