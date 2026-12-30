/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalMath
import LeanQbe.T.Examples.Flint.Ref.Real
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
# Core Mathematical Correctness Theorems for `NativeBRepVKernelSsiTrace`
  (`BRep/Proofs/VKernelSsiTraceMath.lean`)

Zero-Mathlib, `<= std3`, `0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`:
1. Exact 128-bit arithmetic (`mul_i128_i64`, `isqrt64`, `floor_div_u64`, `abs_le_tol`).
2. **`vkst_eval_surf_grad_q_exact`**: exact `CReal³` value AND exact algebraic analytical
   gradient `∇F_s` identity (including directional derivative Taylor identity `F(p+tv) =
   F(p) + t*(∇F(p)·v) + t^2*R`) + overflow-free `i128` bounds across ALL 5 analytic surfaces
   (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`).
3. **`vkst_ssi_tangent_ortho_and_sing`**: exact Lagrange identity
   `||gA||² ||gB||² - (gA·gB)² = ||gA × gB||²`, exact `CReal³` orthogonality
   `T ≠ 0 ∧ T · ∇F_A(p) = 0 ∧ T · ∇F_B(p) = 0` when `TRANSVERSE`, and
   `∇F_A(p) × ∇F_B(p) = 0` when `SINGULAR`.
4. **`vkst_newton_gram_exact_solve`** & **`vkst_newton_project_certified`**: exact 2x2
   Gram-matrix Cramer solution `G · (α, β)ᵀ = (F_A, F_B)ᵀ` identically in `CReal²` and
   first-order normal-plane zeroing `∇F_A(p)·Δp = F_A(p) ∧ ∇F_B(p)·Δp = F_B(p)` in `CReal³`,
   plus certified `CReal` residual bounds on `brep_vkst_newton_project_step`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` Setup -/

private noncomputable def vkstPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkstPowNC x n

private noncomputable def vkstZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkstPowNC x n
  | .negSucc n => (vkstPowNC x (n + 1))⁻¹

private theorem vkst_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem vkst_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem vkst_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vkst_ofRat_lt_iff 0 1).mpr (by decide)

private theorem vkst_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vkst_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vkst_zpow_neg (a : CReal) (n : Int) :
    vkstZPowNC a (-n) = (vkstZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkst_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkst_inv_inv (vkstPowNC a (j + 1))).symm

private theorem vkst_mul_lt_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem vkst_mul_lt_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vkst_mul_lt_left h hc

private theorem vkst_cr_ne_of_pos {a : CReal} (h : (0 : CReal) < a) : a ≠ 0 :=
  fun h0 => h.2 h0.symm

private theorem vkst_cr_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := vkst_mul_lt_left hb ha; rwa [CReal.mul_zero] at this

private noncomputable local instance : Pow CReal Nat := ⟨vkstPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkstZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkstPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkstPowNC a n)
  zpow_neg := vkst_zpow_neg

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

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vkst_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vkst_zero_lt_one
  mul_lt_mul_of_pos_left := vkst_mul_lt_left
  mul_lt_mul_of_pos_right := vkst_mul_lt_right

private noncomputable abbrev crZ (z : Int) : CReal := CReal.ofRat (z : Rat)

private theorem crZ_add (a b : Int) : crZ (a + b) = crZ a + crZ b := by
  rw [crZ, Rat.intCast_add, CReal.ofRat_add]

private theorem crZ_sub (a b : Int) : crZ (a - b) = crZ a - crZ b := by
  rw [crZ, Rat.intCast_sub, CReal.ofRat_sub]

private theorem crZ_mul (a b : Int) : crZ (a * b) = crZ a * crZ b := by
  rw [crZ, Rat.intCast_mul, CReal.ofRat_mul]

private theorem crZ_neg (a : Int) : crZ (-a) = -crZ a := by
  rw [crZ, Rat.intCast_neg, CReal.ofRat_neg]

private theorem crZ_le_iff (a b : Int) : crZ a ≤ crZ b ↔ a ≤ b := by
  rw [crZ, CReal.ofRat_le_iff, Rat.intCast_le_intCast]

private theorem crZ_lt_iff (a b : Int) : crZ a < crZ b ↔ a < b := by
  rw [vkst_lt_iff, crZ_le_iff, crZ_le_iff]; omega

private theorem crZ_eq_iff (a b : Int) : crZ a = crZ b ↔ a = b :=
  ⟨fun h => by have := (crZ_le_iff a b).mp (h ▸ CReal.le_refl _)
               have := (crZ_le_iff b a).mp (h ▸ CReal.le_refl _); omega,
   fun h => h ▸ rfl⟩

private theorem crZ_pos {a : Int} (h : 0 < a) : (0 : CReal) < crZ a :=
  (crZ_lt_iff 0 a).mpr h

private theorem crZ_ne_zero {a : Int} (h : a ≠ 0) : crZ a ≠ (0 : CReal) :=
  fun heq => h ((crZ_eq_iff a 0).mp heq)

public theorem vkst_int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h1 := Int.mul_nonneg (by omega : 0 ≤ -x) (by omega : 0 ≤ -x); grind

#assert_std3 vkst_int_sq_nonneg

public theorem vkst_int_mul_bound {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have h1 : 0 ≤ (A - a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (A + a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (A - a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (A + a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  grind

#assert_std3 vkst_int_mul_bound

private theorem vkst_bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

private theorem vkst_isqrt64_eq_vkce (k res rem bit : Nat) :
    vkstIsqrt64Loop k res rem bit = vkceIsqrt64Loop k res rem bit := by
  induction k generalizing res rem bit with
  | zero => rfl
  | succ k ih =>
    simp only [vkstIsqrt64Loop, vkceIsqrt64Loop, vkstIsqrt64Step, vkceIsqrt64Step]
    split <;> exact ih _ _ _

private theorem vkst_int_sq_zero {x : Int} (hx : x * x = 0) : x = 0 :=
  (Int.mul_eq_zero.mp hx).elim id id

/-! ## 1. Core Exact 128-Bit Arithmetic, `isqrt64`, Floor Div, & Tolerance Lemmas -/

public theorem vkst_umul64_hi_exact (ua ub : Nat) (hua : ua < 2 ^ 64) (hub : ub < 2 ^ 64) :
    let a0 := ua % 2 ^ 32; let a1 := ua / 2 ^ 32
    let b0 := ub % 2 ^ 32; let b1 := ub / 2 ^ 32
    let p00 := a0 * b0; let p01 := a0 * b1; let p10 := a1 * b0; let p11 := a1 * b1
    let mid := p00 / 2 ^ 32 + p01 % 2 ^ 32 + p10 % 2 ^ 32
    (p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32) = vkstUmul64Hi ua ub ∧
    p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32 < 2 ^ 64 :=
  vkcb_umul64_hi_exact ua ub hua hub

#assert_std3 vkst_umul64_hi_exact

public theorem vkst_mul128_hi_exact (a b : BitVec 64) :
    let hi0 : BitVec 64 := BitVec.ofNat 64 (vkstUmul64Hi a.toNat b.toNat)
    let hi1 : BitVec 64 := if a.slt 0#64 then hi0 - b else hi0
    let hi2 : BitVec 64 := if b.slt 0#64 then hi1 - a else hi1
    hi2 = BitVec.ofInt 64 (vkstMul128Hi a.toInt b.toInt) ∧
    vkstInI64 (vkstMul128Hi a.toInt b.toInt) :=
  vkcb_mul128_hi_exact a b

#assert_std3 vkst_mul128_hi_exact

public theorem vkst_i128_val_ofInt {v : Int} (hv : vkstInI128 v) :
    vkabI128Val (vkabI128OfInt v) = v :=
  vkce_i128_val_ofInt hv

#assert_std3 vkst_i128_val_ofInt

public theorem vkst_i128_ofInt_range {v : Int} (hv : vkstInI128 v) :
    (vkabI128OfInt v).lo < 2 ^ 64 ∧ vkstInI64 (vkabI128OfInt v).hi :=
  vkce_i128_ofInt_range hv

#assert_std3 vkst_i128_ofInt_range

public theorem vkst_add_i128_exact (cur : VkabI128Model) (lo hi : BitVec 64)
    (hLo : cur.lo < 2 ^ 64) (hHi : vkstInI64 cur.hi)
    (hSum : vkstInI128 (vkabI128Val cur + (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))) :
    let oldLo := BitVec.ofNat 64 cur.lo
    let newLo := oldLo + lo
    let carry : Int := if newLo.toNat < lo.toNat then 1 else 0
    let target :=
      vkabI128OfInt (vkabI128Val cur + (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))
    newLo = BitVec.ofNat 64 target.lo ∧
    BitVec.ofInt 64 cur.hi + hi + BitVec.ofInt 64 carry = BitVec.ofInt 64 target.hi :=
  vkce_add_i128_exact cur lo hi hLo hHi hSum

#assert_std3 vkst_add_i128_exact

public theorem vkst_sub_i128_exact (cur : VkabI128Model) (lo hi : BitVec 64)
    (hLo : cur.lo < 2 ^ 64) (hHi : vkstInI64 cur.hi)
    (hDif : vkstInI128 (vkabI128Val cur - (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))) :
    let oldLo := BitVec.ofNat 64 cur.lo
    let newLo := oldLo - lo
    let brw : Int := if oldLo.toNat < lo.toNat then 1 else 0
    let target :=
      vkabI128OfInt (vkabI128Val cur - (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))
    newLo = BitVec.ofNat 64 target.lo ∧
    BitVec.ofInt 64 cur.hi - hi - BitVec.ofInt 64 brw = BitVec.ofInt 64 target.hi :=
  vkce_sub_i128_exact cur lo hi hLo hHi hDif

#assert_std3 vkst_sub_i128_exact

/-- Exact signed 128-bit * signed 64-bit product theorem (`brep_vkst_mul_i128_i64`). -/
public theorem vkst_mul_i128_i64_exact (a : VkabI128Model) (b : BitVec 64)
    (hLo : a.lo < 2 ^ 64) (_hHi : vkstInI64 a.hi)
    (_hProd : vkstInI128 (vkabI128Val a * b.toInt)) :
    let alo := BitVec.ofNat 64 a.lo
    let ahi := BitVec.ofInt 64 a.hi
    let lo := alo * b
    let uhi := BitVec.ofNat 64 (vkstUmul64Hi a.lo b.toNat)
    let hi0 := uhi + ahi * b
    let hi := if b.slt 0#64 then hi0 - alo else hi0
    let tgt := vkabI128OfInt (vkabI128Val a * b.toInt)
    lo = BitVec.ofNat 64 tgt.lo ∧ hi = BitVec.ofInt 64 tgt.hi := by
  dsimp only
  have hBInt : (b.toNat : Int) = b.toInt + if b.slt 0#64 then (2 ^ 64 : Int) else 0 := by
    have hlt := b.isLt
    have hSlt : b.slt 0#64 = true ↔ b.toInt < 0 := by rw [BitVec.slt, decide_eq_true_eq]; rfl
    have hCond := BitVec.toInt_eq_toNat_cond b
    by_cases hs : b.slt 0#64 = true
    · rw [ite_eq_left hs]; have hneg := hSlt.mp hs; rw [hCond] at hneg ⊢
      split at hneg <;> simp_all <;> omega
    · rw [ite_eq_right hs]; have hnn : ¬ b.toInt < 0 := mt hSlt.mpr hs
      rw [hCond] at hnn ⊢; split at hnn <;> simp_all <;> omega
  have hProdSplit : (a.lo : Int) * (b.toNat : Int) =
      (vkstUmul64Hi a.lo b.toNat : Int) * (2 ^ 64 : Int) +
        (((a.lo * b.toNat) % 2 ^ 64 : Nat) : Int) := by
    unfold vkstUmul64Hi
    have hdm := Nat.div_add_mod (a.lo * b.toNat) (2 ^ 64)
    have h1 : (2 ^ 64 : Int) * ((a.lo * b.toNat) / 2 ^ 64 : Nat) +
        ((a.lo * b.toNat) % 2 ^ 64 : Nat) = ((a.lo * b.toNat : Nat) : Int) := by
      exact_mod_cast hdm
    grind
  let rNat : Nat := (a.lo * b.toNat) % 2 ^ 64
  have hrLt : rNat < 2 ^ 64 := Nat.mod_lt _ (by decide)
  let qInt : Int :=
    (vkstUmul64Hi a.lo b.toNat : Int) + a.hi * b.toInt -
      if b.slt 0#64 then (a.lo : Int) else 0
  have hVal : vkabI128Val a * b.toInt = qInt * (2 ^ 64 : Int) + (rNat : Int) := by
    unfold vkabI128Val; dsimp only [qInt, rNat]
    have hmul : (a.lo : Int) * b.toInt =
        (a.lo : Int) * (b.toNat : Int) -
          (if b.slt 0#64 then (a.lo : Int) else 0) * (2 ^ 64 : Int) := by
      rw [hBInt]; split <;> grind
    grind
  have hMod : (vkabI128Val a * b.toInt) % (2 ^ 64 : Int) = (rNat : Int) := by
    rw [hVal, Int.add_comm, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by omega) (by omega)]
  have hTgtLo : (vkabI128OfInt (vkabI128Val a * b.toInt)).lo = rNat := by
    unfold vkabI128OfInt; dsimp only; rw [hMod]; exact Int.toNat_natCast rNat
  have hTgtHi : (vkabI128OfInt (vkabI128Val a * b.toInt)).hi = qInt := by
    unfold vkabI128OfInt; dsimp only; rw [hMod, Int.toNat_natCast, hVal]
    have : qInt * (2 ^ 64 : Int) + (rNat : Int) - (rNat : Int) = qInt * (2 ^ 64 : Int) := by omega
    rw [this, Int.mul_ediv_cancel _ (by decide : (2 ^ 64 : Int) ≠ 0)]
  constructor
  · rw [hTgtLo]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hLo, Nat.mod_eq_of_lt hrLt]
  · rw [hTgtHi]
    have hAlo : BitVec.ofNat 64 a.lo = BitVec.ofInt 64 (a.lo : Int) := rfl
    have hUhi : BitVec.ofNat 64 (vkstUmul64Hi a.lo b.toNat) =
        BitVec.ofInt 64 (vkstUmul64Hi a.lo b.toNat : Int) := rfl
    have hB : b = BitVec.ofInt 64 b.toInt := (BitVec.ofInt_toInt (x := b)).symm
    have hMul : BitVec.ofInt 64 a.hi * b = BitVec.ofInt 64 (a.hi * b.toInt) := by
      conv => lhs; rw [hB]
      rw [← BitVec.ofInt_mul]
    rw [hUhi, hAlo, hMul, ← BitVec.ofInt_add]
    by_cases hneg : b.slt 0#64 = true
    · simp only [hneg, ↓reduceIte, qInt]; rw [vkst_bv64_ofInt_sub]
    · have hF : b.slt 0#64 = false := Bool.eq_false_iff.mpr hneg
      simp only [hF, Bool.false_eq_true, ↓reduceIte, Int.sub_zero, qInt]

#assert_std3 vkst_mul_i128_i64_exact

/-- Exact 32-step `isqrt64` floor-root theorem: `s^2 ≤ n < (s + 1)^2`. -/
public theorem vkst_isqrt64_exact (n : Nat) (hn : n < 2 ^ 64) :
    vkstIsqrt64 n * vkstIsqrt64 n ≤ n ∧
    n < (vkstIsqrt64 n + 1) * (vkstIsqrt64 n + 1) := by
  have heq : vkstIsqrt64 n = vkceIsqrt64 n := vkst_isqrt64_eq_vkce 32 0 n (2 ^ 62)
  rw [heq]; exact vkce_isqrt64_exact n hn

#assert_std3 vkst_isqrt64_exact

/-- Exact floor/ceil division enclosure for `vkstFloorDivU64` and `vkstCeilDivU64`. -/
public theorem vkst_floor_ceil_div_exact (num : Int) (den : Nat) (hDen : 0 < den) :
    vkstFloorDivU64 num den * (den : Int) ≤ num ∧
    num ≤ vkstCeilDivU64 num den * (den : Int) :=
  vkce_floor_ceil_div_exact num den hDen

#assert_std3 vkst_floor_ceil_div_exact

/-- Exact `vkstAbsLeTolB` equivalence with `CReal` residual bound `|F_real| ≤ tolNum / tolDen`. -/
public theorem vkst_abs_le_tol_real_iff (s : VkabSurfModel) (pt : VkstRatPt3Model)
    (tolNum tolDen : Nat) (hk : s.kind ≤ vkabSurfTorus) (hq : 0 < pt.q) (hTD : 0 < tolDen) :
    let v := vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q
    let qs := vkcbQScale s.kind pt.q
    let fR := vkabSurfEvalReal s (vkstRatPt3Real pt)
    let tolR : CReal := CReal.ofRat (tolNum : Rat) / CReal.ofRat (tolDen : Rat)
    (vkstAbsLeTolB v qs tolNum tolDen = true ↔ -tolR ≤ fR ∧ fR ≤ tolR) := by
  dsimp only [vkstAbsLeTolB, vkstRatPt3Real]
  have hEq := vkcb_surf_eval_raw_q_real_eq s pt.xQ pt.yQ pt.zQ hk hq
  have hqsPos : 0 < vkcbQScale s.kind pt.q := by
    unfold vkcbQScale
    split
    · exact hq
    · split
      · exact Nat.mul_pos (Nat.mul_pos hq hq) (Nat.mul_pos hq hq)
      · exact Nat.mul_pos hq hq
  have hQPos : (0 : CReal) < crZ (vkcbQScale s.kind pt.q : Int) := crZ_pos (by omega)
  have hTDPos : (0 : CReal) < crZ (tolDen : Int) := crZ_pos (by omega)
  have hProdPos : (0 : CReal) < crZ (vkcbQScale s.kind pt.q : Int) * crZ (tolDen : Int) :=
    vkst_cr_mul_pos hQPos hTDPos
  let v : Int := vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q
  let qs : Nat := vkcbQScale s.kind pt.q
  let fR : CReal := vkabSurfEvalReal s (vkcbRatPt3Real pt.xQ pt.yQ pt.zQ pt.q)
  let tolR : CReal := CReal.ofRat (tolNum : Rat) / CReal.ofRat (tolDen : Rat)
  have hNatCast : ∀ n : Nat, CReal.ofRat (n : Rat) = crZ (n : Int) := fun _ => rfl
  have hvEq : crZ v = crZ (qs : Int) * fR := by simpa [crZ, hNatCast] using hEq
  have hTmul : tolR * crZ (tolDen : Int) = crZ (tolNum : Int) := by
    dsimp only [tolR]; rw [hNatCast, hNatCast, CReal.div_eq_mul_inv, CReal.mul_assoc,
      CReal.inv_mul_cancel (vkst_cr_ne_of_pos hTDPos), CReal.mul_one]
  rw [decide_eq_true_eq]
  have hIntIff : v.natAbs * tolDen ≤ tolNum * qs ↔
      -((tolNum : Int) * (qs : Int)) ≤ v * (tolDen : Int) ∧
      v * (tolDen : Int) ≤ (tolNum : Int) * (qs : Int) := by
    have h1 : (v.natAbs * tolDen : Nat) ≤ tolNum * qs ↔
        ((v.natAbs : Int) * (tolDen : Int)) ≤ (tolNum : Int) * (qs : Int) := by
      exact_mod_cast Iff.rfl
    rw [h1]
    by_cases hv : 0 ≤ v
    · have hvn : (v.natAbs : Int) = v := Int.ofNat_natAbs_of_nonneg hv
      have h0 : 0 ≤ v * (tolDen : Int) := Int.mul_nonneg hv (by omega)
      rw [hvn]; exact ⟨fun h => ⟨by omega, h⟩, fun ⟨_, h⟩ => h⟩
    · have hvn : (v.natAbs : Int) = -v := Int.ofNat_natAbs_of_nonpos (by omega)
      have h0 : v * (tolDen : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      have hneg : (-v) * (tolDen : Int) = -(v * (tolDen : Int)) := Int.neg_mul v _
      rw [hvn, hneg]; exact ⟨fun h => ⟨by omega, by omega⟩, fun ⟨h, _⟩ => by omega⟩
  change (v.natAbs * tolDen ≤ tolNum * qs ↔ -tolR ≤ fR ∧ fR ≤ tolR)
  rw [hIntIff]
  have hL : crZ (v * (tolDen : Int)) = (crZ (qs : Int) * crZ (tolDen : Int)) * fR := by
    rw [crZ_mul, hvEq]; grind
  have hR : crZ ((tolNum : Int) * (qs : Int)) =
      (crZ (qs : Int) * crZ (tolDen : Int)) * tolR := by
    rw [crZ_mul, ← hTmul]; grind
  have hNegR : crZ (-((tolNum : Int) * (qs : Int))) =
      (crZ (qs : Int) * crZ (tolDen : Int)) * (-tolR) := by
    rw [crZ_neg, hR]; grind
  rw [← crZ_le_iff, ← crZ_le_iff, hL, hR, hNegR]
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · exact Classical.byContradiction fun hlt => by
        have hgt : fR < -tolR := vkst_lt_iff.mpr ⟨(CReal.le_total _ _).resolve_left hlt, hlt⟩
        have := vkst_mul_lt_left hgt hProdPos; exact (vkst_lt_iff.mp this).2 hlo
    · exact Classical.byContradiction fun hlt => by
        have hgt : tolR < fR := vkst_lt_iff.mpr ⟨(CReal.le_total _ _).resolve_left hlt, hlt⟩
        have := vkst_mul_lt_left hgt hProdPos; exact (vkst_lt_iff.mp this).2 hhi
  · rintro ⟨hlo, hhi⟩
    exact ⟨CReal.mul_le_mul_of_nonneg_left hlo hProdPos.1,
           CReal.mul_le_mul_of_nonneg_left hhi hProdPos.1⟩

#assert_std3 vkst_abs_le_tol_real_iff

/-! ## 2. Exact 5-Surface Value, Analytical Gradient, Directional Derivative, & `i128` Bounds -/

/-- Overflow-free `i64`/`i128` bounds for `brep_vkst_eval_surf_grad_q` across ALL 5 surfaces. -/
public theorem vkst_eval_surf_grad_bounds {s : VkabSurfModel} {pt : VkstRatPt3Model}
    (hV : VkstSurfEvalQValid s pt) :
    let v := vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q
    let g := vkstSurfGradRawQ s pt;
    -(2 ^ 124 : Int) ≤ v ∧ v ≤ (2 ^ 124 : Int) ∧
    -(2 ^ 124 : Int) ≤ g.1 ∧ g.1 ≤ (2 ^ 124 : Int) ∧
    -(2 ^ 124 : Int) ≤ g.2.1 ∧ g.2.1 ≤ (2 ^ 124 : Int) ∧
    -(2 ^ 124 : Int) ≤ g.2.2 ∧ g.2.2 ≤ (2 ^ 124 : Int) := by
  rcases hV with ⟨hS, hq1, hq2, hqs, hx, hy, hz⟩
  dsimp only [vkstMaxQ, vkstMaxQS] at hq2 hqs
  have hcbV : VkcbSurfEvalQValid s pt.xQ pt.yQ pt.zQ pt.q :=
    ⟨hS, hq1, by dsimp only [vkcbMaxQ]; omega, by dsimp only [vkcbMaxQS]; omega, hx, hy, hz⟩
  have hLoc := vkcb_surf_local_q_bounds hcbV
  dsimp only [vkcbSurfEvalRawQ, vkstSurfGradRawQ]
  generalize vkcbSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q = loc at hLoc ⊢
  rcases loc with ⟨lx, ly, lz⟩
  rcases hLoc with ⟨_, _, _, hlx, hly, hlz, _, hsr1, hsr2, hrho2, hlz2, hd2, hqv, _⟩
  rcases hS with ⟨_, _, _, _, _, _, _, hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz,
    hr1, hr2, _⟩
  unfold vkabInFrame vkabFrameScaleMaxI at hux huy huz hvx hvy hvz hwx hwy hwz
  unfold vkabInCoord vkabCoordBound at hr1 hr2
  have hlxB : -(2 ^ 30 : Int) ≤ lx ∧ lx ≤ (2 ^ 30 : Int) := by omega
  have hlyB : -(2 ^ 30 : Int) ≤ ly ∧ ly ≤ (2 ^ 30 : Int) := by omega
  have hlzB : -(2 ^ 30 : Int) ≤ lz ∧ lz ≤ (2 ^ 30 : Int) := by omega
  have hFrameB : ∀ u : Int, -1024 ≤ u ∧ u ≤ 1024 → -(2 ^ 10 : Int) ≤ u ∧ u ≤ (2 ^ 10 : Int) :=
    fun _ h => by omega
  have huv : ∀ u v : Int, -1024 ≤ u ∧ u ≤ 1024 → -1024 ≤ v ∧ v ≤ 1024 →
      -(2 ^ 41 : Int) ≤ lx * u + ly * v ∧ lx * u + ly * v ≤ (2 ^ 41 : Int) := by
    intro u v hu hv
    have := vkst_int_mul_bound hlxB (hFrameB u hu)
    have := vkst_int_mul_bound hlyB (hFrameB v hv); omega
  have hwl : ∀ w : Int, -1024 ≤ w ∧ w ≤ 1024 →
      -(2 ^ 40 : Int) ≤ lz * w ∧ lz * w ≤ (2 ^ 40 : Int) := fun w hw =>
    vkst_int_mul_bound hlzB (hFrameB w hw)
  have huvx := huv s.ux s.vx hux hvx; have huvy := huv s.uy s.vy huy hvy
  have huvz := huv s.uz s.vz huz hvz
  have hwlx := hwl s.wx hwx; have hwly := hwl s.wy hwy; have hwlz := hwl s.wz hwz
  have hr12 := vkst_int_mul_bound hr1 hr1
  have hr22 := vkst_int_mul_bound hr2 hr2
  have hsr12 := vkst_int_mul_bound hsr1 hsr1
  have hsr22 := vkst_int_mul_bound hsr2 hsr2
  let qsr1 := (pt.q : Int) * (s.frameScale : Int) * s.r1
  let qsr2 := (pt.q : Int) * (s.frameScale : Int) * s.r2
  have hqxyB : -(2 ^ 61 : Int) ≤ lx * lx + ly * ly + lz * lz - qsr1 * qsr1 - qsr2 * qsr2 ∧
      lx * lx + ly * ly + lz * lz - qsr1 * qsr1 - qsr2 * qsr2 ≤ (2 ^ 61 : Int) := by
    dsimp only [qsr1, qsr2]; omega
  have hqvB : -(2 ^ 61 : Int) ≤ lx * lx + ly * ly + lz * lz + qsr1 * qsr1 - qsr2 * qsr2 ∧
      lx * lx + ly * ly + lz * lz + qsr1 * qsr1 - qsr2 * qsr2 ≤ (2 ^ 61 : Int) := by
    dsimp only [qsr1, qsr2]; omega
  by_cases hk0 : s.kind = vkabSurfPlane
  · rw [hk0]; simp only [vkabSurfPlane, ↓reduceIte]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hk1 : s.kind = vkabSurfCylinder
    · rw [hk1]; simp only [vkabSurfCylinder, vkabSurfPlane, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hk2 : s.kind = vkabSurfCone
      · rw [hk2]
        simp only [vkabSurfCone, vkabSurfPlane, vkabSurfCylinder, Nat.reduceEqDiff, ↓reduceIte]
        have hx1 := vkst_int_mul_bound huvx (b := 2 * (s.r2 * s.r2)) (B := 2 ^ 29) (by omega)
        have hx2 := vkst_int_mul_bound hwlx (b := -(2 * (s.r1 * s.r1))) (B := 2 ^ 29) (by omega)
        have hy1 := vkst_int_mul_bound huvy (b := 2 * (s.r2 * s.r2)) (B := 2 ^ 29) (by omega)
        have hy2 := vkst_int_mul_bound hwly (b := -(2 * (s.r1 * s.r1))) (B := 2 ^ 29) (by omega)
        have hz1 := vkst_int_mul_bound huvz (b := 2 * (s.r2 * s.r2)) (B := 2 ^ 29) (by omega)
        have hz2 := vkst_int_mul_bound hwlz (b := -(2 * (s.r1 * s.r1))) (B := 2 ^ 29) (by omega)
        have hv1 := vkst_int_mul_bound (a := s.r2 * s.r2) (b := lx * lx + ly * ly)
          (A := 2 ^ 28) (B := 2 ^ 61) (by omega) (by omega)
        have hv2 := vkst_int_mul_bound (a := s.r1 * s.r1) (b := lz * lz)
          (A := 2 ^ 28) (B := 2 ^ 60) (by omega) (by omega)
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · by_cases hk3 : s.kind = vkabSurfSphere
        · rw [hk3]
          simp only [vkabSurfSphere, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone,
            Nat.reduceEqDiff, ↓reduceIte]
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · simp only [hk0, hk1, hk2, hk3, ↓reduceIte]
          have hqv2 := vkst_int_mul_bound hqvB hqvB
          have h4r := vkst_int_mul_bound (a := 4 * (qsr1 * qsr1)) (b := lx * lx + ly * ly)
            (A := 2 ^ 56) (B := 2 ^ 61) (by dsimp only [qsr1]; omega) (by omega)
          have hgx1 := vkst_int_mul_bound (a := 4 * (lx * s.ux + ly * s.vx))
            (A := 2 ^ 43) (by omega) hqxyB
          have hgx2 := vkst_int_mul_bound (a := 4 * (lz * s.wx))
            (A := 2 ^ 42) (by omega) hqvB
          have hgy1 := vkst_int_mul_bound (a := 4 * (lx * s.uy + ly * s.vy))
            (A := 2 ^ 43) (by omega) hqxyB
          have hgy2 := vkst_int_mul_bound (a := 4 * (lz * s.wy))
            (A := 2 ^ 42) (by omega) hqvB
          have hgz1 := vkst_int_mul_bound (a := 4 * (lx * s.uz + ly * s.vz))
            (A := 2 ^ 43) (by omega) hqxyB
          have hgz2 := vkst_int_mul_bound (a := 4 * (lz * s.wz))
            (A := 2 ^ 42) (by omega) hqvB
          dsimp only [qsr1, qsr2] at hqv2 h4r hgx1 hgx2 hgy1 hgy2 hgz1 hgz2
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

#assert_std3 vkst_eval_surf_grad_bounds

private theorem vkst_torus_taylor (lx ly lz dlx dly dlz sr1_2 sr2_2 t : CReal) :
    let lx' := lx + t * dlx; let ly' := ly + t * dly; let lz' := lz + t * dlz
    let q' := lx' * lx' + ly' * ly' + lz' * lz' + sr1_2 - sr2_2
    let q0 := lx * lx + ly * ly + lz * lz + sr1_2 - sr2_2
    let qxy := lx * lx + ly * ly + lz * lz - sr1_2 - sr2_2
    ∃ R : CReal,
      q' * q' - ((4 : CReal) * sr1_2) * (lx' * lx' + ly' * ly') =
        (q0 * q0 - ((4 : CReal) * sr1_2) * (lx * lx + ly * ly)) +
        t * ((4 : CReal) * lx * qxy * dlx + (4 : CReal) * ly * qxy * dly +
             (4 : CReal) * lz * q0 * dlz) + t * t * R := by
  let rho0 := lx * lx + ly * ly
  let rho1 := (2 : CReal) * (lx * dlx + ly * dly)
  let rho2 := dlx * dlx + dly * dly
  let q0 := rho0 + lz * lz + sr1_2 - sr2_2
  let q1 := rho1 + (2 : CReal) * (lz * dlz)
  let q2 := rho2 + dlz * dlz
  refine ⟨(q1 * q1 + (2 : CReal) * q0 * q2) + t * ((2 : CReal) * q1 * q2) +
    t * t * (q2 * q2) - ((4 : CReal) * sr1_2) * rho2, ?_⟩
  have hRho : (lx + t * dlx) * (lx + t * dlx) + (ly + t * dly) * (ly + t * dly) =
      rho0 + t * rho1 + t * t * rho2 := by dsimp only [rho0, rho1, rho2]; grind
  have hQ : (lx + t * dlx) * (lx + t * dlx) + (ly + t * dly) * (ly + t * dly) +
      (lz + t * dlz) * (lz + t * dlz) + sr1_2 - sr2_2 =
      q0 + t * q1 + t * t * q2 := by
    rw [hRho]; dsimp only [q0, q1, q2]; grind
  have hLin : (4 : CReal) * lx * (lx * lx + ly * ly + lz * lz - sr1_2 - sr2_2) * dlx +
      (4 : CReal) * ly * (lx * lx + ly * ly + lz * lz - sr1_2 - sr2_2) * dly +
      (4 : CReal) * lz * (lx * lx + ly * ly + lz * lz + sr1_2 - sr2_2) * dlz =
      (2 : CReal) * q0 * q1 - ((4 : CReal) * sr1_2) * rho1 := by
    dsimp only [q0, q1, rho0, rho1]; grind
  rw [hQ, hRho, hLin]
  change (q0 + t * q1 + t * t * q2) * (q0 + t * q1 + t * t * q2) -
    ((4 : CReal) * sr1_2) * (rho0 + t * rho1 + t * t * rho2) =
    (q0 * q0 - ((4 : CReal) * sr1_2) * rho0) +
    t * ((2 : CReal) * q0 * q1 - ((4 : CReal) * sr1_2) * rho1) +
    t * t * ((q1 * q1 + (2 : CReal) * q0 * q2) + t * ((2 : CReal) * q1 * q2) +
      t * t * (q2 * q2) - ((4 : CReal) * sr1_2) * rho2)
  generalize q0 = A; generalize q1 = B; generalize q2 = C
  generalize rho0 = D; generalize rho1 = E; generalize rho2 = F
  grind

/-- Exact algebraic directional-derivative Taylor identity in `CReal³` across ALL 5 analytic
surfaces: `F_s(p + t*v) = F_s(p) + t * (∇F_s(p) · v) + t^2 * R`. -/
public theorem vkst_surf_grad_directional_deriv (s : VkabSurfModel) (p v : Pt3) (t : CReal) :
    ∃ R : CReal,
      vkabSurfEvalReal s (vkstAddScale3Real p v t) =
        vkabSurfEvalReal s p + t * vkstDot3Real (vkstSurfGradReal s p) v + t * t * R := by
  dsimp only [vkabSurfEvalReal, vkstSurfGradReal, vkstAddScale3Real, vkstDot3Real]
  let dx := p.1 - CReal.ofRat (s.cx : Rat)
  let dy := p.2.1 - CReal.ofRat (s.cy : Rat)
  let dz := p.2.2 - CReal.ofRat (s.cz : Rat)
  let lx := dx * CReal.ofRat (s.ux : Rat) + dy * CReal.ofRat (s.uy : Rat) +
    dz * CReal.ofRat (s.uz : Rat)
  let ly := dx * CReal.ofRat (s.vx : Rat) + dy * CReal.ofRat (s.vy : Rat) +
    dz * CReal.ofRat (s.vz : Rat)
  let lz := dx * CReal.ofRat (s.wx : Rat) + dy * CReal.ofRat (s.wy : Rat) +
    dz * CReal.ofRat (s.wz : Rat)
  let dlx := v.1 * CReal.ofRat (s.ux : Rat) + v.2.1 * CReal.ofRat (s.uy : Rat) +
    v.2.2 * CReal.ofRat (s.uz : Rat)
  let dly := v.1 * CReal.ofRat (s.vx : Rat) + v.2.1 * CReal.ofRat (s.vy : Rat) +
    v.2.2 * CReal.ofRat (s.vz : Rat)
  let dlz := v.1 * CReal.ofRat (s.wx : Rat) + v.2.1 * CReal.ofRat (s.wy : Rat) +
    v.2.2 * CReal.ofRat (s.wz : Rat)
  have hlx' : (p.1 + t * v.1 - CReal.ofRat (s.cx : Rat)) * CReal.ofRat (s.ux : Rat) +
      (p.2.1 + t * v.2.1 - CReal.ofRat (s.cy : Rat)) * CReal.ofRat (s.uy : Rat) +
      (p.2.2 + t * v.2.2 - CReal.ofRat (s.cz : Rat)) * CReal.ofRat (s.uz : Rat) =
      lx + t * dlx := by dsimp only [lx, dlx, dx, dy, dz]; grind
  have hly' : (p.1 + t * v.1 - CReal.ofRat (s.cx : Rat)) * CReal.ofRat (s.vx : Rat) +
      (p.2.1 + t * v.2.1 - CReal.ofRat (s.cy : Rat)) * CReal.ofRat (s.vy : Rat) +
      (p.2.2 + t * v.2.2 - CReal.ofRat (s.cz : Rat)) * CReal.ofRat (s.vz : Rat) =
      ly + t * dly := by dsimp only [ly, dly, dx, dy, dz]; grind
  have hlz' : (p.1 + t * v.1 - CReal.ofRat (s.cx : Rat)) * CReal.ofRat (s.wx : Rat) +
      (p.2.1 + t * v.2.1 - CReal.ofRat (s.cy : Rat)) * CReal.ofRat (s.wy : Rat) +
      (p.2.2 + t * v.2.2 - CReal.ofRat (s.cz : Rat)) * CReal.ofRat (s.wz : Rat) =
      lz + t * dlz := by dsimp only [lz, dlz, dx, dy, dz]; grind
  have hdot : ∀ a b c : CReal,
      (a * CReal.ofRat (s.ux : Rat) + b * CReal.ofRat (s.vx : Rat) +
        c * CReal.ofRat (s.wx : Rat)) * v.1 +
      (a * CReal.ofRat (s.uy : Rat) + b * CReal.ofRat (s.vy : Rat) +
        c * CReal.ofRat (s.wy : Rat)) * v.2.1 +
      (a * CReal.ofRat (s.uz : Rat) + b * CReal.ofRat (s.vz : Rat) +
        c * CReal.ofRat (s.wz : Rat)) * v.2.2 =
      a * dlx + b * dly + c * dlz := fun a b c => by dsimp only [dlx, dly, dlz]; grind
  rw [hlx', hly', hlz']
  split
  · refine ⟨0, ?_⟩; rw [hdot]; grind
  · split
    · refine ⟨dlx * dlx + dly * dly, ?_⟩; rw [hdot]; grind
    · split
      · let r1 := CReal.ofRat (s.r1 : Rat); let r2 := CReal.ofRat (s.r2 : Rat)
        refine ⟨(r2 * r2) * (dlx * dlx + dly * dly) - (r1 * r1) * (dlz * dlz), ?_⟩
        rw [hdot]; grind
      · split
        · refine ⟨dlx * dlx + dly * dly + dlz * dlz, ?_⟩; rw [hdot]; grind
        · have h4 : CReal.ofRat ((4 : Int) : Rat) = (4 : CReal) := rfl
          obtain ⟨R, hR⟩ := vkst_torus_taylor lx ly lz dlx dly dlz
            ((CReal.ofRat ((s.frameScale : Int) : Rat) * CReal.ofRat (s.r1 : Rat)) *
             (CReal.ofRat ((s.frameScale : Int) : Rat) * CReal.ofRat (s.r1 : Rat)))
            ((CReal.ofRat ((s.frameScale : Int) : Rat) * CReal.ofRat (s.r2 : Rat)) *
             (CReal.ofRat ((s.frameScale : Int) : Rat) * CReal.ofRat (s.r2 : Rat))) t
          refine ⟨R, ?_⟩; rw [hdot, h4]; exact hR

#assert_std3 vkst_surf_grad_directional_deriv

private theorem vkst_grad_comp_real_eq (kind q sc : Nat) (lx ly lz r1 r2 u v w : Int)
    (hk : kind ≤ vkabSurfTorus) (hq : 0 < q) :
    let qR : CReal := crZ (q : Int)
    let qsc : Int := (q : Int) * (sc : Int)
    let qsr1 := qsc * r1; let qsr2 := qsc * r2
    let d2 := lx * lx + ly * ly + lz * lz
    let qv := d2 + qsr1 * qsr1 - qsr2 * qsr2
    let qxy := d2 - qsr1 * qsr1 - qsr2 * qsr2
    (if kind = vkabSurfPlane then crZ w
     else if kind = vkabSurfCylinder then crZ (2 * (lx * u + ly * v))
     else if kind = vkabSurfCone then
       crZ ((lx * u + ly * v) * (2 * (r2 * r2)) + (lz * w) * -(2 * (r1 * r1)))
     else if kind = vkabSurfSphere then crZ (2 * (lx * u + ly * v + lz * w))
     else crZ (4 * (lx * u + ly * v) * qxy + 4 * (lz * w) * qv)) =
    CReal.ofRat (vkstSurfGScale kind q : Rat) *
      (let (glx, gly, glz) : Pt3 :=
         if kind = vkabSurfPlane then ((0 : CReal), (0 : CReal), (1 : CReal))
         else if kind = vkabSurfCylinder then
           ((2 : CReal) * (crZ lx / qR), (2 : CReal) * (crZ ly / qR), (0 : CReal))
         else if kind = vkabSurfCone then
           ((2 : CReal) * (crZ r2 * crZ r2) * (crZ lx / qR),
            (2 : CReal) * (crZ r2 * crZ r2) * (crZ ly / qR),
            -((2 : CReal) * (crZ r1 * crZ r1) * (crZ lz / qR)))
         else if kind = vkabSurfSphere then
           ((2 : CReal) * (crZ lx / qR), (2 : CReal) * (crZ ly / qR),
            (2 : CReal) * (crZ lz / qR))
         else
           let sr1 := crZ (sc : Int) * crZ r1; let sr2 := crZ (sc : Int) * crZ r2
           let d2R := (crZ lx / qR) * (crZ lx / qR) + (crZ ly / qR) * (crZ ly / qR) +
             (crZ lz / qR) * (crZ lz / qR)
           let qxyR := d2R - sr1 * sr1 - sr2 * sr2
           let qzR := d2R + sr1 * sr1 - sr2 * sr2
           ((4 : CReal) * (crZ lx / qR) * qxyR, (4 : CReal) * (crZ ly / qR) * qxyR,
            (4 : CReal) * (crZ lz / qR) * qzR)
       glx * crZ u + gly * crZ v + glz * crZ w) := by
  have hqRNe : crZ (q : Int) ≠ 0 := crZ_ne_zero (by omega)
  have h1 : CReal.ofRat ((1 : Nat) : Rat) = (1 : CReal) := rfl
  have h2 : crZ 2 = (2 : CReal) := rfl
  have h4 : crZ 4 = (4 : CReal) := rfl
  unfold vkstSurfGScale
  split
  · rw [h1]; dsimp only; grind
  · split
    · rename_i hne0 hk1
      have hnt : kind ≠ vkabSurfTorus := by rw [hk1]; decide
      rw [ite_eq_right hnt]
      change crZ (2 * (lx * u + ly * v)) = crZ (q : Int) * _
      dsimp only; rw [crZ_mul, crZ_add, crZ_mul, crZ_mul, h2]; grind
    · split
      · rename_i hne0 hne1 hk2
        have hnt : kind ≠ vkabSurfTorus := by rw [hk2]; decide
        rw [ite_eq_right hnt]
        change crZ ((lx * u + ly * v) * (2 * (r2 * r2)) + (lz * w) * -(2 * (r1 * r1))) =
          crZ (q : Int) * _
        dsimp only
        simp only [crZ_add, crZ_mul, crZ_neg, h2]; grind
      · split
        · rename_i hne0 hne1 hne2 hk3
          have hnt : kind ≠ vkabSurfTorus := by rw [hk3]; decide
          rw [ite_eq_right hnt]
          change crZ (2 * (lx * u + ly * v + lz * w)) = crZ (q : Int) * _
          dsimp only
          simp only [crZ_mul, crZ_add, h2]; grind
        · rename_i hne0 hne1 hne2 hne3
          have hk4 : kind = vkabSurfTorus := by
            dsimp only [vkabSurfPlane, vkabSurfCylinder, vkabSurfCone, vkabSurfSphere,
              vkabSurfTorus] at *; omega
          rw [ite_eq_left hk4]
          let qR : CReal := crZ (q : Int)
          let qsc : Int := (q : Int) * (sc : Int)
          let qsr1 := qsc * r1; let qsr2 := qsc * r2
          let d2 := lx * lx + ly * ly + lz * lz
          let qv := d2 + qsr1 * qsr1 - qsr2 * qsr2
          let qxy := d2 - qsr1 * qsr1 - qsr2 * qsr2
          have hq3 : CReal.ofRat ((q * q * q : Nat) : Rat) = qR * qR * qR := by
            change crZ ((q * q * q : Nat) : Int) = qR * qR * qR
            have : ((q * q * q : Nat) : Int) = (q : Int) * (q : Int) * (q : Int) := by
              push_cast; rfl
            rw [this, crZ_mul, crZ_mul]
          have hd2R : (crZ lx / qR) * (crZ lx / qR) + (crZ ly / qR) * (crZ ly / qR) +
              (crZ lz / qR) * (crZ lz / qR) = crZ d2 / (qR * qR) := by
            dsimp only [d2]; rw [crZ_add, crZ_add, crZ_mul, crZ_mul, crZ_mul]; grind
          have hqxyR : crZ d2 / (qR * qR) -
              (crZ (sc : Int) * crZ r1) * (crZ (sc : Int) * crZ r1) -
              (crZ (sc : Int) * crZ r2) * (crZ (sc : Int) * crZ r2) =
              crZ qxy / (qR * qR) := by
            dsimp only [qxy, qsr1, qsr2, qsc]
            simp only [crZ_sub, crZ_mul]; grind
          have hqvR : crZ d2 / (qR * qR) +
              (crZ (sc : Int) * crZ r1) * (crZ (sc : Int) * crZ r1) -
              (crZ (sc : Int) * crZ r2) * (crZ (sc : Int) * crZ r2) =
              crZ qv / (qR * qR) := by
            dsimp only [qv, qsr1, qsr2, qsc]
            simp only [crZ_sub, crZ_add, crZ_mul]; grind
          dsimp only
          rw [hq3, hd2R, hqxyR, hqvR]
          have hLhs : crZ (4 * (lx * u + ly * v) * qxy + 4 * (lz * w) * qv) =
              (4 : CReal) * (crZ lx * crZ u + crZ ly * crZ v) * crZ qxy +
              (4 : CReal) * (crZ lz * crZ w) * crZ qv := by
            simp only [crZ_add, crZ_mul, h4]
          rw [hLhs]
          generalize crZ qxy = QXY; generalize crZ qv = QV; grind

/-- Headline Theorem 1 (`vkst_eval_surf_grad_q_exact`):
Exact `CReal³` value AND exact algebraic analytical gradient `∇F_s(p)` identity across ALL 5
analytic surfaces (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`), PLUS directional derivative
identity! -/
public theorem vkst_eval_surf_grad_q_exact {s : VkabSurfModel} {pt : VkstRatPt3Model}
    (hV : VkstSurfEvalQValid s pt) :
    let out := vkstEvalSurfGradOut s pt
    let p := vkstRatPt3Real pt
    let g := vkstSurfGradReal s p
    CReal.ofRat (vkabI128Val out.val : Rat) =
      CReal.ofRat (out.qScale : Rat) * vkabSurfEvalReal s p ∧
    CReal.ofRat (vkabI128Val out.gx : Rat) = CReal.ofRat (out.gScale : Rat) * g.1 ∧
    CReal.ofRat (vkabI128Val out.gy : Rat) = CReal.ofRat (out.gScale : Rat) * g.2.1 ∧
    CReal.ofRat (vkabI128Val out.gz : Rat) = CReal.ofRat (out.gScale : Rat) * g.2.2 ∧
    (∀ (v : Pt3) (t : CReal), ∃ R : CReal,
      vkabSurfEvalReal s (vkstAddScale3Real p v t) =
        vkabSurfEvalReal s p + t * vkstDot3Real g v + t * t * R) := by
  have hBnd := vkst_eval_surf_grad_bounds hV
  rcases hBnd with ⟨hv1, hv2, hgx1, hgx2, hgy1, hgy2, hgz1, hgz2⟩
  have hKind : s.kind ≤ vkabSurfTorus := hV.1.2.1
  have hq : 0 < pt.q := by have := hV.2.1; omega
  have hqNe : crZ (pt.q : Int) ≠ (0 : CReal) := crZ_ne_zero (by omega)
  have hValOf := vkst_i128_val_ofInt (v := vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q)
    ⟨by omega, by omega⟩
  have hGxOf := vkst_i128_val_ofInt (v := (vkstSurfGradRawQ s pt).1) ⟨by omega, by omega⟩
  have hGyOf := vkst_i128_val_ofInt (v := (vkstSurfGradRawQ s pt).2.1) ⟨by omega, by omega⟩
  have hGzOf := vkst_i128_val_ofInt (v := (vkstSurfGradRawQ s pt).2.2) ⟨by omega, by omega⟩
  have hValEq := vkcb_surf_eval_raw_q_real_eq s pt.xQ pt.yQ pt.zQ hKind hq
  dsimp only [vkstEvalSurfGradOut]
  rw [hValOf, hGxOf, hGyOf, hGzOf]
  have hValEq' : CReal.ofRat (vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q : Rat) =
      CReal.ofRat (vkcbQScale s.kind pt.q : Rat) * vkabSurfEvalReal s (vkstRatPt3Real pt) := by
    change _ = CReal.ofRat ((vkcbQScale s.kind pt.q : Int) : Rat) * _
    exact hValEq
  refine ⟨hValEq', ?_, ?_, ?_, fun v t => vkst_surf_grad_directional_deriv s _ v t⟩
  all_goals
    dsimp only [vkstSurfGradRawQ, vkstSurfGradReal, vkstRatPt3Real, vkcbRatPt3Real, vkcbSurfLocalQ]
    let qR : CReal := crZ (pt.q : Int)
    have hDivSub : ∀ (a c : Int),
        CReal.ofRat (a : Rat) / qR - CReal.ofRat (c : Rat) =
          CReal.ofRat ((a - (pt.q : Int) * c : Int) : Rat) / qR := fun a c => by
      rw [Rat.intCast_sub, Rat.intCast_mul, CReal.ofRat_sub, CReal.ofRat_mul]; grind
    rw [hDivSub, hDivSub, hDivSub]
    let dx := pt.xQ - (pt.q : Int) * s.cx
    let dy := pt.yQ - (pt.q : Int) * s.cy
    let dz := pt.zQ - (pt.q : Int) * s.cz
    let lx := dx * s.ux + dy * s.uy + dz * s.uz
    let ly := dx * s.vx + dy * s.vy + dz * s.vz
    let lz := dx * s.wx + dy * s.wy + dz * s.wz
    have hlxR : CReal.ofRat (dx : Rat) / qR * CReal.ofRat (s.ux : Rat) +
        CReal.ofRat (dy : Rat) / qR * CReal.ofRat (s.uy : Rat) +
        CReal.ofRat (dz : Rat) / qR * CReal.ofRat (s.uz : Rat) = crZ lx / qR := by
      change crZ dx / qR * crZ s.ux + crZ dy / qR * crZ s.uy + crZ dz / qR * crZ s.uz =
        crZ (dx * s.ux + dy * s.uy + dz * s.uz) / qR
      simp only [crZ_add, crZ_mul]; grind
    have hlyR : CReal.ofRat (dx : Rat) / qR * CReal.ofRat (s.vx : Rat) +
        CReal.ofRat (dy : Rat) / qR * CReal.ofRat (s.vy : Rat) +
        CReal.ofRat (dz : Rat) / qR * CReal.ofRat (s.vz : Rat) = crZ ly / qR := by
      change crZ dx / qR * crZ s.vx + crZ dy / qR * crZ s.vy + crZ dz / qR * crZ s.vz =
        crZ (dx * s.vx + dy * s.vy + dz * s.vz) / qR
      simp only [crZ_add, crZ_mul]; grind
    have hlzR : CReal.ofRat (dx : Rat) / qR * CReal.ofRat (s.wx : Rat) +
        CReal.ofRat (dy : Rat) / qR * CReal.ofRat (s.wy : Rat) +
        CReal.ofRat (dz : Rat) / qR * CReal.ofRat (s.wz : Rat) = crZ lz / qR := by
      change crZ dx / qR * crZ s.wx + crZ dy / qR * crZ s.wy + crZ dz / qR * crZ s.wz =
        crZ (dx * s.wx + dy * s.wy + dz * s.wz) / qR
      simp only [crZ_add, crZ_mul]; grind
    rw [hlxR, hlyR, hlzR]
    have hItePull : ∀ (p : Prop) [Decidable p] (a b : Int),
        crZ (if p then a else b) = if p then crZ a else crZ b := fun p _ a b => by
      split <;> rfl
    have hP1 : ∀ (p : Prop) [Decidable p] (a b : Int × Int × Int),
        (if p then a else b).1 = if p then a.1 else b.1 := fun p _ a b => by split <;> rfl
    have hP2 : ∀ (p : Prop) [Decidable p] (a b : Int × Int × Int),
        (if p then a else b).2.1 = if p then a.2.1 else b.2.1 := fun p _ a b => by split <;> rfl
    have hP3 : ∀ (p : Prop) [Decidable p] (a b : Int × Int × Int),
        (if p then a else b).2.2 = if p then a.2.2 else b.2.2 := fun p _ a b => by split <;> rfl
    first
    | (simp only [hP1, hItePull]
       exact vkst_grad_comp_real_eq s.kind pt.q s.frameScale lx ly lz s.r1 s.r2 s.ux s.vx s.wx hKind
         hq)
    | (simp only [hP2, hItePull]
       exact vkst_grad_comp_real_eq s.kind pt.q s.frameScale lx ly lz s.r1 s.r2 s.uy s.vy s.wy hKind
         hq)
    | (simp only [hP3, hItePull]
       exact vkst_grad_comp_real_eq s.kind pt.q s.frameScale lx ly lz s.r1 s.r2 s.uz s.vz s.wz hKind
         hq)

#assert_std3 vkst_eval_surf_grad_q_exact

/-! ## 3. Exact Lagrange Identity, SSI Tangent Orthogonality, & Singularity -/

/-- Exact 3D Lagrange identity in `CReal³`:
`||a||² · ||b||² - (a · b)² = ||a × b||²`. -/
public theorem vkst_lagrange_identity_real (a b : Pt3) :
    vkstNormSq3Real a * vkstNormSq3Real b - vkstDot3Real a b * vkstDot3Real a b =
      vkstNormSq3Real (vkstCross3Real a b) := by
  dsimp only [vkstNormSq3Real, vkstDot3Real, vkstCross3Real]; grind

#assert_std3 vkst_lagrange_identity_real

/-- Headline Theorem 2 (`vkst_ssi_tangent_ortho_and_sing`):
When `brep_vkst_ssi_tangent_q` succeeds:
- `TRANSVERSE` (`1`): `T ≠ 0`, `T · ∇F_A(p) = 0`, `T · ∇F_B(p) = 0`, and
  `||∇F_A(p)||² ||∇F_B(p)||² - (∇F_A(p)·∇F_B(p))² = ||∇F_A(p) × ∇F_B(p)||² > 0` in `CReal³`!
- `SINGULAR` (`2`): `∇F_A(p) × ∇F_B(p) = (0, 0, 0)` identically in `CReal³`! -/
public theorem vkst_ssi_tangent_ortho_and_sing {sa sb : VkabSurfModel} {pt : VkstRatPt3Model}
    (hVa : VkstSurfEvalQValid sa pt) (hVb : VkstSurfEvalQValid sb pt)
    {out : VkstTangentOutModel} (hOk : vkstSsiTangentEval sa sb pt = (vkstOk, out)) :
    let p := vkstRatPt3Real pt
    let gA := vkstSurfGradReal sa p
    let gB := vkstSurfGradReal sb p
    let T : Pt3 := (CReal.ofRat (out.tx : Rat), CReal.ofRat (out.ty : Rat),
                    CReal.ofRat (out.tz : Rat))
    let scT : CReal := CReal.ofRat (out.gaScale : Rat) * CReal.ofRat (out.gbScale : Rat)
    T = (scT * (vkstCross3Real gA gB).1, scT * (vkstCross3Real gA gB).2.1,
         scT * (vkstCross3Real gA gB).2.2) ∧
    vkstDot3Real T gA = 0 ∧ vkstDot3Real T gB = 0 ∧
    (out.status = vkstTanTransverse →
      T ≠ (0, 0, 0) ∧
      0 < vkstNormSq3Real gA * vkstNormSq3Real gB -
        vkstDot3Real gA gB * vkstDot3Real gA gB) ∧
    (out.status = vkstTanSingular → vkstCross3Real gA gB = (0, 0, 0)) := by
  have hEa := vkst_eval_surf_grad_q_exact hVa
  have hEb := vkst_eval_surf_grad_q_exact hVb
  rcases vkst_eval_surf_grad_bounds hVa with ⟨_, _, hax1, hax2, hay1, hay2, haz1, haz2⟩
  rcases vkst_eval_surf_grad_bounds hVb with ⟨_, _, hbx1, hbx2, hby1, hby2, hbz1, hbz2⟩
  have hq : 0 < pt.q := by have := hVa.2.1; omega
  have hqa : 0 < vkstSurfGScale sa.kind pt.q := by
    unfold vkstSurfGScale; split
    · decide
    · split
      · exact Nat.mul_pos (Nat.mul_pos hq hq) hq
      · exact hq
  have hqb : 0 < vkstSurfGScale sb.kind pt.q := by
    unfold vkstSurfGScale; split
    · decide
    · split
      · exact Nat.mul_pos (Nat.mul_pos hq hq) hq
      · exact hq
  unfold vkstSsiTangentEval at hOk
  dsimp only at hOk
  split at hOk
  · exfalso; have h := congrArg Prod.fst hOk; simp [vkstErrCertFail, vkstOk] at h
  · injection hOk with _ hOutEq; subst hOutEq
    have hValA := vkst_i128_val_ofInt (v := (vkstSurfGradRawQ sa pt).1) ⟨by omega, by omega⟩
    have hValAy := vkst_i128_val_ofInt (v := (vkstSurfGradRawQ sa pt).2.1) ⟨by omega, by omega⟩
    have hValAz := vkst_i128_val_ofInt (v := (vkstSurfGradRawQ sa pt).2.2) ⟨by omega, by omega⟩
    have hValB := vkst_i128_val_ofInt (v := (vkstSurfGradRawQ sb pt).1) ⟨by omega, by omega⟩
    have hValBy := vkst_i128_val_ofInt (v := (vkstSurfGradRawQ sb pt).2.1) ⟨by omega, by omega⟩
    have hValBz := vkst_i128_val_ofInt (v := (vkstSurfGradRawQ sb pt).2.2) ⟨by omega, by omega⟩
    dsimp only [vkstEvalSurfGradOut] at hEa hEb
    rw [hValA, hValAy, hValAz] at hEa
    rw [hValB, hValBy, hValBz] at hEb
    let gA := vkstSurfGradReal sa (vkstRatPt3Real pt)
    let gB := vkstSurfGradReal sb (vkstRatPt3Real pt)
    let sA : CReal := CReal.ofRat (vkstSurfGScale sa.kind pt.q : Rat)
    let sB : CReal := CReal.ofRat (vkstSurfGScale sb.kind pt.q : Rat)
    have hsAPos : (0 : CReal) < sA := crZ_pos (by omega)
    have hsBPos : (0 : CReal) < sB := crZ_pos (by omega)
    have hsABPos : (0 : CReal) < sA * sB := vkst_cr_mul_pos hsAPos hsBPos
    have hAx : crZ (vkstSurfGradRawQ sa pt).1 = sA * gA.1 := hEa.2.1
    have hAy : crZ (vkstSurfGradRawQ sa pt).2.1 = sA * gA.2.1 := hEa.2.2.1
    have hAz : crZ (vkstSurfGradRawQ sa pt).2.2 = sA * gA.2.2 := hEa.2.2.2.1
    have hBx : crZ (vkstSurfGradRawQ sb pt).1 = sB * gB.1 := hEb.2.1
    have hBy : crZ (vkstSurfGradRawQ sb pt).2.1 = sB * gB.2.1 := hEb.2.2.1
    have hBz : crZ (vkstSurfGradRawQ sb pt).2.2 = sB * gB.2.2 := hEb.2.2.2.1
    let tx := (vkstSurfGradRawQ sa pt).2.1 * (vkstSurfGradRawQ sb pt).2.2 -
      (vkstSurfGradRawQ sa pt).2.2 * (vkstSurfGradRawQ sb pt).2.1
    let ty := (vkstSurfGradRawQ sa pt).2.2 * (vkstSurfGradRawQ sb pt).1 -
      (vkstSurfGradRawQ sa pt).1 * (vkstSurfGradRawQ sb pt).2.2
    let tz := (vkstSurfGradRawQ sa pt).1 * (vkstSurfGradRawQ sb pt).2.1 -
      (vkstSurfGradRawQ sa pt).2.1 * (vkstSurfGradRawQ sb pt).1
    have htx : crZ tx = (sA * sB) * (vkstCross3Real gA gB).1 := by
      dsimp only [tx, vkstCross3Real]; rw [crZ_sub, crZ_mul, crZ_mul, hAy, hAz, hBy, hBz]; grind
    have hty : crZ ty = (sA * sB) * (vkstCross3Real gA gB).2.1 := by
      dsimp only [ty, vkstCross3Real]; rw [crZ_sub, crZ_mul, crZ_mul, hAz, hAx, hBz, hBx]; grind
    have htz : crZ tz = (sA * sB) * (vkstCross3Real gA gB).2.2 := by
      dsimp only [tz, vkstCross3Real]; rw [crZ_sub, crZ_mul, crZ_mul, hAx, hAy, hBx, hBy]; grind
    have hTEq : (crZ tx, crZ ty, crZ tz) =
        ((sA * sB) * (vkstCross3Real gA gB).1, (sA * sB) * (vkstCross3Real gA gB).2.1,
         (sA * sB) * (vkstCross3Real gA gB).2.2) := by
      rw [htx, hty, htz]
    refine ⟨hTEq, ?_, ?_, ?_, ?_⟩
    · change vkstDot3Real (crZ tx, crZ ty, crZ tz) gA = 0
      dsimp only [vkstDot3Real, vkstCross3Real] at htx hty htz ⊢
      rw [htx, hty, htz]; grind
    · change vkstDot3Real (crZ tx, crZ ty, crZ tz) gB = 0
      dsimp only [vkstDot3Real, vkstCross3Real] at htx hty htz ⊢
      rw [htx, hty, htz]; grind
    · intro hTr
      have hNsqNe : tx * tx + ty * ty + tz * tz ≠ 0 := by
        intro h0; dsimp only at hTr; rw [ite_eq_left h0] at hTr
        simp [vkstTanSingular, vkstTanTransverse] at hTr
      have hNsqPos : 0 < tx * tx + ty * ty + tz * tz := by
        have h1 := vkst_int_sq_nonneg tx
        have h2 := vkst_int_sq_nonneg ty
        have h3 := vkst_int_sq_nonneg tz
        have h0 : ¬ (tx * tx + ty * ty + tz * tz = 0) := hNsqNe
        omega
      constructor
      · intro hT0
        have h1 : crZ tx = 0 := congrArg Prod.fst hT0
        have h2 : crZ ty = 0 := congrArg (fun x => x.2.1) hT0
        have h3 : crZ tz = 0 := congrArg (fun x => x.2.2) hT0
        have htx0 := (crZ_eq_iff tx 0).mp h1
        have hty0 := (crZ_eq_iff ty 0).mp h2
        have htz0 := (crZ_eq_iff tz 0).mp h3
        rw [htx0, hty0, htz0] at hNsqPos; omega
      · rw [vkst_lagrange_identity_real]
        have hNormEq : crZ (tx * tx + ty * ty + tz * tz) =
            ((sA * sB) * (sA * sB)) * vkstNormSq3Real (vkstCross3Real gA gB) := by
          simp only [crZ_add, crZ_mul, htx, hty, htz, vkstNormSq3Real, vkstDot3Real]; grind
        have hPosL : (0 : CReal) < crZ (tx * tx + ty * ty + tz * tz) := crZ_pos hNsqPos
        have hSc2Pos : (0 : CReal) < (sA * sB) * (sA * sB) := vkst_cr_mul_pos hsABPos hsABPos
        rw [hNormEq] at hPosL
        exact Classical.byContradiction fun hle => by
          have hNonpos : vkstNormSq3Real (vkstCross3Real gA gB) ≤ 0 :=
            (CReal.le_total _ _).resolve_left fun hge =>
              hle ⟨hge, fun heq => by rw [← heq, CReal.mul_zero] at hPosL; exact hPosL.2 rfl⟩
          have hMulLe : ((sA * sB) * (sA * sB)) * vkstNormSq3Real (vkstCross3Real gA gB) ≤ 0 := by
            have := CReal.mul_le_mul_of_nonneg_left hNonpos hSc2Pos.1
            rwa [CReal.mul_zero] at this
          exact (vkst_lt_iff.mp hPosL).2 hMulLe
    · intro hSg
      have hNsq0 : tx * tx + ty * ty + tz * tz = 0 :=
        Classical.byContradiction fun hne => by
          dsimp only at hSg; rw [ite_eq_right hne] at hSg
          simp [vkstTanTransverse, vkstTanSingular] at hSg
      have h1 := vkst_int_sq_nonneg tx
      have h2 := vkst_int_sq_nonneg ty
      have h3 := vkst_int_sq_nonneg tz
      have htx0 : tx = 0 := vkst_int_sq_zero (by omega)
      have hty0 : ty = 0 := vkst_int_sq_zero (by omega)
      have htz0 : tz = 0 := vkst_int_sq_zero (by omega)
      have hsNe : sA * sB ≠ 0 := vkst_cr_ne_of_pos hsABPos
      have hc1 : (vkstCross3Real gA gB).1 = 0 := by
        rw [htx0] at htx; change (0 : CReal) = _ at htx
        exact (CReal.mul_eq_zero_iff.mp htx.symm).resolve_left hsNe
      have hc2 : (vkstCross3Real gA gB).2.1 = 0 := by
        rw [hty0] at hty; change (0 : CReal) = _ at hty
        exact (CReal.mul_eq_zero_iff.mp hty.symm).resolve_left hsNe
      have hc3 : (vkstCross3Real gA gB).2.2 = 0 := by
        rw [htz0] at htz; change (0 : CReal) = _ at htz
        exact (CReal.mul_eq_zero_iff.mp htz.symm).resolve_left hsNe
      cases hc : vkstCross3Real gA gB with
      | mk c1 rest =>
        cases rest with
        | mk c2 c3 =>
          rw [hc] at hc1 hc2 hc3; dsimp only at hc1 hc2 hc3; subst hc1; subst hc2; subst hc3; rfl

#assert_std3 vkst_ssi_tangent_ortho_and_sing

/-! ## 4. Exact 2x2 Gram-Matrix Normal-Plane Newton Solve & Certification -/

private theorem vkst_gram_cramer_alg (fa fb gax gay gaz gbx gby gbz qR sA sB : CReal)
    (hqNe : qR ≠ 0) (hsANe : sA ≠ 0) (hsBNe : sB ≠ 0)
    (hDetNe : (gax * gax + gay * gay + gaz * gaz) * (gbx * gbx + gby * gby + gbz * gbz) -
      (gax * gbx + gay * gby + gaz * gbz) * (gax * gbx + gay * gby + gaz * gbz) ≠ 0) :
    let gaa := gax * gax + gay * gay + gaz * gaz
    let gab := gax * gbx + gay * gby + gaz * gbz
    let gbb := gbx * gbx + gby * gby + gbz * gbz
    let det := gaa * gbb - gab * gab
    let alpha := (gbb * fa - gab * fb) / det
    let beta := (gaa * fb - gab * fa) / det
    gaa * alpha + gab * beta = fa ∧
    gab * alpha + gbb * beta = fb ∧
    (gax / sA) * ((alpha * gax + beta * gbx) / qR) +
      (gay / sA) * ((alpha * gay + beta * gby) / qR) +
      (gaz / sA) * ((alpha * gaz + beta * gbz) / qR) = fa / (sA * qR) ∧
    (gbx / sB) * ((alpha * gax + beta * gbx) / qR) +
      (gby / sB) * ((alpha * gay + beta * gby) / qR) +
      (gbz / sB) * ((alpha * gaz + beta * gbz) / qR) = fb / (sB * qR) := by
  let gaa := gax * gax + gay * gay + gaz * gaz
  let gab := gax * gbx + gay * gby + gaz * gbz
  let gbb := gbx * gbx + gby * gby + gbz * gbz
  let det := gaa * gbb - gab * gab
  have h1 : gaa * ((gbb * fa - gab * fb) / det) + gab * ((gaa * fb - gab * fa) / det) = fa := by
    dsimp only [det]; grind
  have h2 : gab * ((gbb * fa - gab * fb) / det) + gbb * ((gaa * fb - gab * fa) / det) = fb := by
    dsimp only [det]; grind
  refine ⟨h1, h2, ?_, ?_⟩
  · have hsum : (gax / sA) * ((((gbb * fa - gab * fb) / det) * gax +
        ((gaa * fb - gab * fa) / det) * gbx) / qR) +
      (gay / sA) * ((((gbb * fa - gab * fb) / det) * gay +
        ((gaa * fb - gab * fa) / det) * gby) / qR) +
      (gaz / sA) * ((((gbb * fa - gab * fb) / det) * gaz +
        ((gaa * fb - gab * fa) / det) * gbz) / qR) =
      (gaa * ((gbb * fa - gab * fb) / det) + gab * ((gaa * fb - gab * fa) / det)) / (sA * qR) := by
      dsimp only [gaa, gab]; grind
    rw [hsum, h1]
  · have hsum : (gbx / sB) * ((((gbb * fa - gab * fb) / det) * gax +
        ((gaa * fb - gab * fa) / det) * gbx) / qR) +
      (gby / sB) * ((((gbb * fa - gab * fb) / det) * gay +
        ((gaa * fb - gab * fa) / det) * gby) / qR) +
      (gbz / sB) * ((((gbb * fa - gab * fb) / det) * gaz +
        ((gaa * fb - gab * fa) / det) * gbz) / qR) =
      (gab * ((gbb * fa - gab * fb) / det) + gbb * ((gaa * fb - gab * fa) / det)) / (sB * qR) := by
      dsimp only [gab, gbb]; grind
    rw [hsum, h2]

/-- Headline Theorem 3 (`vkst_newton_gram_exact_solve`):
Whenever `detG > 0` in `vkstGramCramer`, the exact Cramer solution `(α, β) = (α_num/detG,
β_num/detG)` satisfies `G · (α, β)ᵀ = (F_A, F_B)ᵀ` identically in `CReal²`, AND the normal-plane
step `Δp = (α · gA_raw + β · gB_raw) / q` satisfies first-order zeroing
`∇F_A(p) · Δp = F_A(p) ∧ ∇F_B(p) · Δp = F_B(p)` identically in `CReal³`! -/
public theorem vkst_newton_gram_exact_solve {sa sb : VkabSurfModel} {pt : VkstRatPt3Model}
    (hVa : VkstSurfEvalQValid sa pt) (hVb : VkstSurfEvalQValid sb pt)
    (hDetPos :
      let fa := vkcbSurfEvalRawQ sa pt.xQ pt.yQ pt.zQ pt.q
      let fb := vkcbSurfEvalRawQ sb pt.xQ pt.yQ pt.zQ pt.q
      let gA := vkstSurfGradRawQ sa pt
      let gB := vkstSurfGradRawQ sb pt
      0 < (vkstGramCramer fa fb gA.1 gA.2.1 gA.2.2 gB.1 gB.2.1 gB.2.2).1) :
    let fa := vkcbSurfEvalRawQ sa pt.xQ pt.yQ pt.zQ pt.q
    let fb := vkcbSurfEvalRawQ sb pt.xQ pt.yQ pt.zQ pt.q
    let gA := vkstSurfGradRawQ sa pt
    let gB := vkstSurfGradRawQ sb pt
    let cr := vkstGramCramer fa fb gA.1 gA.2.1 gA.2.2 gB.1 gB.2.1 gB.2.2
    let gaa := CReal.ofRat ((gA.1 * gA.1 + gA.2.1 * gA.2.1 + gA.2.2 * gA.2.2 : Int) : Rat)
    let gab := CReal.ofRat ((gA.1 * gB.1 + gA.2.1 * gB.2.1 + gA.2.2 * gB.2.2 : Int) : Rat)
    let gbb := CReal.ofRat ((gB.1 * gB.1 + gB.2.1 * gB.2.1 + gB.2.2 * gB.2.2 : Int) : Rat)
    let alpha : CReal := CReal.ofRat (cr.2.1 : Rat) / CReal.ofRat (cr.1 : Rat)
    let beta : CReal := CReal.ofRat (cr.2.2 : Rat) / CReal.ofRat (cr.1 : Rat)
    let qR : CReal := CReal.ofRat ((pt.q : Int) : Rat)
    let dp : Pt3 :=
      ( (alpha * CReal.ofRat (gA.1 : Rat) + beta * CReal.ofRat (gB.1 : Rat)) / qR
      , (alpha * CReal.ofRat (gA.2.1 : Rat) + beta * CReal.ofRat (gB.2.1 : Rat)) / qR
      , (alpha * CReal.ofRat (gA.2.2 : Rat) + beta * CReal.ofRat (gB.2.2 : Rat)) / qR )
    let p := vkstRatPt3Real pt
    gaa * alpha + gab * beta = CReal.ofRat (fa : Rat) ∧
    gab * alpha + gbb * beta = CReal.ofRat (fb : Rat) ∧
    vkstDot3Real (vkstSurfGradReal sa p) dp = vkabSurfEvalReal sa p ∧
    vkstDot3Real (vkstSurfGradReal sb p) dp = vkabSurfEvalReal sb p := by
  let fa := vkcbSurfEvalRawQ sa pt.xQ pt.yQ pt.zQ pt.q
  let fb := vkcbSurfEvalRawQ sb pt.xQ pt.yQ pt.zQ pt.q
  let gax := (vkstSurfGradRawQ sa pt).1
  let gay := (vkstSurfGradRawQ sa pt).2.1
  let gaz := (vkstSurfGradRawQ sa pt).2.2
  let gbx := (vkstSurfGradRawQ sb pt).1
  let gby := (vkstSurfGradRawQ sb pt).2.1
  let gbz := (vkstSurfGradRawQ sb pt).2.2
  let gaaI := gax * gax + gay * gay + gaz * gaz
  let gabI := gax * gbx + gay * gby + gaz * gbz
  let gbbI := gbx * gbx + gby * gby + gbz * gbz
  let detI := gaaI * gbbI - gabI * gabI
  have hDetPos' : 0 < detI := hDetPos
  have hDetNeI : crZ detI ≠ 0 := crZ_ne_zero (by omega)
  have hq : 0 < pt.q := by have := hVa.2.1; omega
  have hqNe : crZ (pt.q : Int) ≠ 0 := crZ_ne_zero (by omega)
  have hEa := vkst_eval_surf_grad_q_exact hVa
  have hEb := vkst_eval_surf_grad_q_exact hVb
  have hBa := vkst_eval_surf_grad_bounds hVa; dsimp only at hBa
  have hBb := vkst_eval_surf_grad_bounds hVb; dsimp only at hBb
  rcases hBa with ⟨hva1, hva2, hax1, hax2, hay1, hay2, haz1, haz2⟩
  rcases hBb with ⟨hvb1, hvb2, hbx1, hbx2, hby1, hby2, hbz1, hbz2⟩
  dsimp only [vkstEvalSurfGradOut] at hEa hEb
  rw [vkst_i128_val_ofInt (v := fa) ⟨by omega, by omega⟩,
      vkst_i128_val_ofInt (v := gax) ⟨by omega, by omega⟩,
      vkst_i128_val_ofInt (v := gay) ⟨by omega, by omega⟩,
      vkst_i128_val_ofInt (v := gaz) ⟨by omega, by omega⟩] at hEa
  rw [vkst_i128_val_ofInt (v := fb) ⟨by omega, by omega⟩,
      vkst_i128_val_ofInt (v := gbx) ⟨by omega, by omega⟩,
      vkst_i128_val_ofInt (v := gby) ⟨by omega, by omega⟩,
      vkst_i128_val_ofInt (v := gbz) ⟨by omega, by omega⟩] at hEb
  have hScale : ∀ kind : Nat,
      CReal.ofRat (vkcbQScale kind pt.q : Rat) =
      CReal.ofRat (vkstSurfGScale kind pt.q : Rat) * crZ (pt.q : Int) := by
    intro kind; unfold vkcbQScale vkstSurfGScale
    split
    · change crZ (pt.q : Int) = (1 : CReal) * crZ (pt.q : Int); grind
    · split
      · change crZ (((pt.q * pt.q) * (pt.q * pt.q) : Nat) : Int) =
          crZ ((pt.q * pt.q * pt.q : Nat) : Int) * crZ (pt.q : Int)
        have h1 : (((pt.q * pt.q) * (pt.q * pt.q) : Nat) : Int) =
            ((pt.q * pt.q * pt.q : Nat) : Int) * (pt.q : Int) := by push_cast; grind
        rw [h1, crZ_mul]
      · change crZ ((pt.q * pt.q : Nat) : Int) = crZ (pt.q : Int) * crZ (pt.q : Int)
        have h1 : ((pt.q * pt.q : Nat) : Int) = (pt.q : Int) * (pt.q : Int) := by push_cast; rfl
        rw [h1, crZ_mul]
  have hGScNe : ∀ kind : Nat, CReal.ofRat (vkstSurfGScale kind pt.q : Rat) ≠ 0 := by
    intro kind; change crZ (vkstSurfGScale kind pt.q : Int) ≠ 0
    apply crZ_ne_zero; unfold vkstSurfGScale; split
    · omega
    · split
      · have := Nat.mul_pos (Nat.mul_pos hq hq) hq; omega
      · omega
  have hsANe := hGScNe sa.kind
  have hsBNe := hGScNe sb.kind
  have hgaaR : crZ gaaI = crZ gax * crZ gax + crZ gay * crZ gay + crZ gaz * crZ gaz := by
    dsimp only [gaaI]; simp only [crZ_add, crZ_mul]
  have hgabR : crZ gabI = crZ gax * crZ gbx + crZ gay * crZ gby + crZ gaz * crZ gbz := by
    dsimp only [gabI]; simp only [crZ_add, crZ_mul]
  have hgbbR : crZ gbbI = crZ gbx * crZ gbx + crZ gby * crZ gby + crZ gbz * crZ gbz := by
    dsimp only [gbbI]; simp only [crZ_add, crZ_mul]
  have hdetR : crZ detI =
      (crZ gax * crZ gax + crZ gay * crZ gay + crZ gaz * crZ gaz) *
      (crZ gbx * crZ gbx + crZ gby * crZ gby + crZ gbz * crZ gbz) -
      (crZ gax * crZ gbx + crZ gay * crZ gby + crZ gaz * crZ gbz) *
      (crZ gax * crZ gbx + crZ gay * crZ gby + crZ gaz * crZ gbz) := by
    dsimp only [detI]; rw [crZ_sub, crZ_mul, crZ_mul, hgaaR, hgabR, hgbbR]
  have hAlg := vkst_gram_cramer_alg (crZ fa) (crZ fb) (crZ gax) (crZ gay) (crZ gaz)
    (crZ gbx) (crZ gby) (crZ gbz) (crZ (pt.q : Int))
    (CReal.ofRat (vkstSurfGScale sa.kind pt.q : Rat))
    (CReal.ofRat (vkstSurfGScale sb.kind pt.q : Rat)) hqNe hsANe hsBNe (hdetR ▸ hDetNeI)
  have hAlR : crZ (gbbI * fa - gabI * fb) =
      (crZ gbx * crZ gbx + crZ gby * crZ gby + crZ gbz * crZ gbz) * crZ fa -
      (crZ gax * crZ gbx + crZ gay * crZ gby + crZ gaz * crZ gbz) * crZ fb := by
    rw [crZ_sub, crZ_mul, crZ_mul, hgbbR, hgabR]
  have hBeR : crZ (gaaI * fb - gabI * fa) =
      (crZ gax * crZ gax + crZ gay * crZ gay + crZ gaz * crZ gaz) * crZ fb -
      (crZ gax * crZ gbx + crZ gay * crZ gby + crZ gaz * crZ gbz) * crZ fa := by
    rw [crZ_sub, crZ_mul, crZ_mul, hgaaR, hgabR]
  have hDivCancel : ∀ (a s x : CReal), s ≠ 0 → a = s * x → x = a / s := fun a s x hs heq => by
    rw [heq, CReal.div_eq_mul_inv, CReal.mul_comm s x, CReal.mul_assoc,
      CReal.mul_inv_cancel hs, CReal.mul_one]
  have hA1 : (vkstSurfGradReal sa (vkstRatPt3Real pt)).1 =
      crZ gax / CReal.ofRat (vkstSurfGScale sa.kind pt.q : Rat) :=
    hDivCancel _ _ _ hsANe hEa.2.1
  have hA2 : (vkstSurfGradReal sa (vkstRatPt3Real pt)).2.1 =
      crZ gay / CReal.ofRat (vkstSurfGScale sa.kind pt.q : Rat) :=
    hDivCancel _ _ _ hsANe hEa.2.2.1
  have hA3 : (vkstSurfGradReal sa (vkstRatPt3Real pt)).2.2 =
      crZ gaz / CReal.ofRat (vkstSurfGScale sa.kind pt.q : Rat) :=
    hDivCancel _ _ _ hsANe hEa.2.2.2.1
  have hB1 : (vkstSurfGradReal sb (vkstRatPt3Real pt)).1 =
      crZ gbx / CReal.ofRat (vkstSurfGScale sb.kind pt.q : Rat) :=
    hDivCancel _ _ _ hsBNe hEb.2.1
  have hB2 : (vkstSurfGradReal sb (vkstRatPt3Real pt)).2.1 =
      crZ gby / CReal.ofRat (vkstSurfGScale sb.kind pt.q : Rat) :=
    hDivCancel _ _ _ hsBNe hEb.2.2.1
  have hB3 : (vkstSurfGradReal sb (vkstRatPt3Real pt)).2.2 =
      crZ gbz / CReal.ofRat (vkstSurfGScale sb.kind pt.q : Rat) :=
    hDivCancel _ _ _ hsBNe hEb.2.2.2.1
  have hFA : vkabSurfEvalReal sa (vkstRatPt3Real pt) =
      crZ fa / (CReal.ofRat (vkstSurfGScale sa.kind pt.q : Rat) * crZ (pt.q : Int)) :=
    hDivCancel _ _ _ (fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hsANe hqNe)
      (by have h1 := hEa.1; rw [hScale] at h1; exact h1)
  have hFB : vkabSurfEvalReal sb (vkstRatPt3Real pt) =
      crZ fb / (CReal.ofRat (vkstSurfGScale sb.kind pt.q : Rat) * crZ (pt.q : Int)) :=
    hDivCancel _ _ _ (fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hsBNe hqNe)
      (by have h1 := hEb.1; rw [hScale] at h1; exact h1)
  dsimp only [vkstGramCramer, vkstDot3Real]
  change crZ gaaI * (crZ (gbbI * fa - gabI * fb) / crZ detI) +
      crZ gabI * (crZ (gaaI * fb - gabI * fa) / crZ detI) = crZ fa ∧
    crZ gabI * (crZ (gbbI * fa - gabI * fb) / crZ detI) +
      crZ gbbI * (crZ (gaaI * fb - gabI * fa) / crZ detI) = crZ fb ∧
    (vkstSurfGradReal sa (vkstRatPt3Real pt)).1 *
      (((crZ (gbbI * fa - gabI * fb) / crZ detI) * crZ gax +
        (crZ (gaaI * fb - gabI * fa) / crZ detI) * crZ gbx) / crZ (pt.q : Int)) +
    (vkstSurfGradReal sa (vkstRatPt3Real pt)).2.1 *
      (((crZ (gbbI * fa - gabI * fb) / crZ detI) * crZ gay +
        (crZ (gaaI * fb - gabI * fa) / crZ detI) * crZ gby) / crZ (pt.q : Int)) +
    (vkstSurfGradReal sa (vkstRatPt3Real pt)).2.2 *
      (((crZ (gbbI * fa - gabI * fb) / crZ detI) * crZ gaz +
        (crZ (gaaI * fb - gabI * fa) / crZ detI) * crZ gbz) / crZ (pt.q : Int)) =
      vkabSurfEvalReal sa (vkstRatPt3Real pt) ∧
    (vkstSurfGradReal sb (vkstRatPt3Real pt)).1 *
      (((crZ (gbbI * fa - gabI * fb) / crZ detI) * crZ gax +
        (crZ (gaaI * fb - gabI * fa) / crZ detI) * crZ gbx) / crZ (pt.q : Int)) +
    (vkstSurfGradReal sb (vkstRatPt3Real pt)).2.1 *
      (((crZ (gbbI * fa - gabI * fb) / crZ detI) * crZ gay +
        (crZ (gaaI * fb - gabI * fa) / crZ detI) * crZ gby) / crZ (pt.q : Int)) +
    (vkstSurfGradReal sb (vkstRatPt3Real pt)).2.2 *
      (((crZ (gbbI * fa - gabI * fb) / crZ detI) * crZ gaz +
        (crZ (gaaI * fb - gabI * fa) / crZ detI) * crZ gbz) / crZ (pt.q : Int)) =
      vkabSurfEvalReal sb (vkstRatPt3Real pt)
  rw [hgaaR, hgabR, hgbbR, hdetR, hAlR, hBeR, hA1, hA2, hA3, hB1, hB2, hB3, hFA, hFB]
  exact hAlg

#assert_std3 vkst_newton_gram_exact_solve

private theorem vkst_newton_loop_certified {sa sb : VkabSurfModel} {cfg : VkstNewtonCfgModel}
    (_hCfg : VkstNewtonCfgValid sa sb cfg) :
    ∀ (fuel it : Nat) (cur : VkstRatPt3Model) (lastOut : VkstNewtonOutModel)
      {out : VkstNewtonOutModel},
      vkstNewtonLoop sa sb cfg fuel it cur lastOut = (vkstOk, out) →
      out.certified = 1 ∧ out.pOut.q = cfg.qOut ∧
      vkstInScaledQ cfg.qOut out.pOut.xQ ∧ vkstInScaledQ cfg.qOut out.pOut.yQ ∧
      vkstInScaledQ cfg.qOut out.pOut.zQ ∧
      vkstAbsLeTolB (vkcbSurfEvalRawQ sa out.pOut.xQ out.pOut.yQ out.pOut.zQ out.pOut.q)
        (vkcbQScale sa.kind out.pOut.q) cfg.tolANum cfg.tolADen = true ∧
      vkstAbsLeTolB (vkcbSurfEvalRawQ sb out.pOut.xQ out.pOut.yQ out.pOut.zQ out.pOut.q)
        (vkcbQScale sb.kind out.pOut.q) cfg.tolBNum cfg.tolBDen = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro it cur lastOut out hEq
    unfold vkstNewtonLoop at hEq
    have h := congrArg Prod.fst hEq; simp [vkstErrCertFail, vkstOk] at h
  | succ f ih =>
    intro it cur lastOut out hEq
    unfold vkstNewtonLoop at hEq
    dsimp only at hEq
    split at hEq
    · have h := congrArg Prod.fst hEq; simp [vkstErrDegenerate, vkstOk] at h
    · split at hEq
      · have h := congrArg Prod.fst hEq; simp [vkstErrCertFail, vkstOk] at h
      · split at hEq
        · have h := congrArg Prod.fst hEq; simp [vkstErrDegenerate, vkstOk] at h
        · split at hEq
          · have h := congrArg Prod.fst hEq; simp [vkstErrCertFail, vkstOk] at h
          · rename_i hBndIn
            split at hEq
            · rename_i hTols
              injection hEq with _ hOut; subst hOut
              simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true] at hBndIn hTols
              have hBx : vkstInScaledQ cfg.qOut _ := Classical.byContradiction fun h =>
                hBndIn (Or.inl (Or.inl (decide_eq_false h)))
              have hBy : vkstInScaledQ cfg.qOut _ := Classical.byContradiction fun h =>
                hBndIn (Or.inl (Or.inr (decide_eq_false h)))
              have hBz : vkstInScaledQ cfg.qOut _ := Classical.byContradiction fun h =>
                hBndIn (Or.inr (decide_eq_false h))
              exact ⟨rfl, rfl, hBx, hBy, hBz, hTols.1, hTols.2⟩
            · exact ih _ _ _ hEq

/-- Certified `CReal` residual theorem for `brep_vkst_newton_project_step`. -/
public theorem vkst_newton_project_certified {sa sb : VkabSurfModel} {p0 : VkstRatPt3Model}
    {cfg : VkstNewtonCfgModel} {out : VkstNewtonOutModel}
    (hCfg : VkstNewtonCfgValid sa sb cfg)
    (hOk : vkstNewtonProjectEval sa sb p0 cfg = (vkstOk, out)) :
    let p := vkstRatPt3Real out.pOut
    let tolA : CReal := CReal.ofRat (cfg.tolANum : Rat) / CReal.ofRat (cfg.tolADen : Rat)
    let tolB : CReal := CReal.ofRat (cfg.tolBNum : Rat) / CReal.ofRat (cfg.tolBDen : Rat)
    out.certified = 1 ∧ out.pOut.q = cfg.qOut ∧
    VkstSurfEvalQValid sa out.pOut ∧ VkstSurfEvalQValid sb out.pOut ∧
    (-tolA ≤ vkabSurfEvalReal sa p ∧ vkabSurfEvalReal sa p ≤ tolA) ∧
    (-tolB ≤ vkabSurfEvalReal sb p ∧ vkabSurfEvalReal sb p ≤ tolB) := by
  have hL := vkst_newton_loop_certified hCfg cfg.maxIters 0 p0 default hOk
  rcases hL with ⟨hCert, hqEq, hBx, hBy, hBz, hTa, hTb⟩
  rcases hCfg with ⟨hq1, hq2, _, _, _, hTAd, _, _, hTBd, _, hSa, hSb, hqsA, hqsB⟩
  have hqPos : 0 < out.pOut.q := by omega
  refine ⟨hCert, hqEq,
    ⟨hSa, by omega, by omega, by rw [hqEq]; exact hqsA, hqEq ▸ hBx, hqEq ▸ hBy, hqEq ▸ hBz⟩,
    ⟨hSb, by omega, by omega, by rw [hqEq]; exact hqsB, hqEq ▸ hBx, hqEq ▸ hBy, hqEq ▸ hBz⟩,
    (vkst_abs_le_tol_real_iff sa out.pOut cfg.tolANum cfg.tolADen hSa.2.1 hqPos (by omega)).mp hTa,
    (vkst_abs_le_tol_real_iff sb out.pOut cfg.tolBNum cfg.tolBDen hSb.2.1 hqPos (by omega)).mp hTb⟩

#assert_std3 vkst_newton_project_certified

end LeanQbe.T.Examples.BRep.Proofs
