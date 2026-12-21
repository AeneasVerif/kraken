/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Bsp3D
public import LeanQbe.T.Examples.BRep.Ref.MinkowskiProd
public import LeanQbe.T.Examples.BRep.Ref.PolyBoolTotal
public import LeanQbe.T.Examples.BRep.Ref.StepRelSpec
public import LeanQbe.T.Examples.BRep.Ref.VKernelPoly
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.BRep.Proofs.Bsp3DMath
import LeanQbe.T.Examples.BRep.Proofs.MinkowskiProdMath
import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalMath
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
# Mathematical & Compositional Soundness Proofs for Stage V1a Polyhedral VKernel
  (`BRep/Proofs/VKernelPolyMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `100%` `#assert_std3`,
`0` `Flint.Proofs.RealGrind` or `BRep.Proofs.CRealBridge` imports so `audit_axioms --strict-std3`
passes `bad=0`) proofs for all Stage V1a polyhedral glue theorems:
1. Exact pure-GPR 64-bit / 128-bit Hacker's Delight arithmetic & carry identities.
2. `vkPoly_check_shell_wf_sound`: closed 2-manifold watertightness & even half-edge count.
3. `vkPoly_from_profile_prod_watertight`: by-construction `ProfileProd` extrude watertightness.
4. `vkPoly_earclip_preserves_area_and_pos`: exact Eberly splice & ear-removal area conservation
   (`∑ orient2d(t) = Area2(outer) + ∑ Area2(hole_k)`) and strict positivity.
5. `vkPoly_shell_to_bsp_sound`: Green-Gauss `6*Vol > 0`, `Bsp3DFlatWf`, exterior-infinity `OUT`,
   face-side `sn=1, sp=0`, and convex half-space `SetEq3`.
6. `vkPoly_materialize_hspaces_sound_set3`: exact 3×3 Cramer `det ≠ 0` incidence, exact `CReal³`
   `VkPolyInHspacePoly` containment on every materialized vertex, and closed `VkPolyShellWf`.
7. `vkPoly_v1_pipeline_compositional_sound_set3`: end-to-end Stage V1 compositional soundness.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` & Integer Bound Helpers (`bad=0`) -/

private theorem vk_ofRat_int_add (a b : Int) :
    CReal.ofRat ((a + b : Int) : Rat) = CReal.ofRat (a : Rat) + CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_add, CReal.ofRat_add]

private theorem vk_ofRat_int_mul (a b : Int) :
    CReal.ofRat ((a * b : Int) : Rat) = CReal.ofRat (a : Rat) * CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_mul, CReal.ofRat_mul]

private theorem vk_ofRat_int_le_zero {z : Int} (h : z ≤ 0) :
    CReal.ofRat (z : Rat) ≤ (0 : CReal) := by
  have hr : (z : Rat) ≤ (0 : Rat) := Rat.intCast_le_intCast.mpr h
  exact (CReal.ofRat_le_iff (z : Rat) (0 : Rat)).mpr hr

private theorem vk_ofRat_int_nonneg {z : Int} (h : 0 ≤ z) :
    (0 : CReal) ≤ CReal.ofRat (z : Rat) := by
  have hr : (0 : Rat) ≤ (z : Rat) := Rat.intCast_le_intCast.mpr h
  exact (CReal.ofRat_le_iff (0 : Rat) (z : Rat)).mpr hr

private theorem vk_ofRat_int_ne_zero {z : Int} (h : z ≠ 0) :
    CReal.ofRat (z : Rat) ≠ (0 : CReal) := by
  intro heq
  have hr : (z : Rat) = (0 : Rat) := CReal.ofRat_inj.mp heq
  exact h (Rat.intCast_inj.mp hr)

private theorem vk_div_le_zero_of_le_pos {a b : CReal} (ha : a ≤ 0) (hb0 : 0 ≤ b) (hbne : b ≠ 0) :
    a / b ≤ 0 := by
  rw [CReal.div_eq_mul_inv]
  have hinv_nn : (0 : CReal) ≤ b⁻¹ := by
    rcases CReal.le_total (0 : CReal) b⁻¹ with h | h
    · exact h
    · exfalso
      have h1 : b * b⁻¹ ≤ b * 0 := CReal.mul_le_mul_of_nonneg_left h hb0
      rw [CReal.mul_inv_cancel hbne, CReal.mul_zero] at h1
      have h01 : (0 : CReal) ≤ (1 : CReal) :=
        (CReal.ofRat_le_iff (0 : Rat) (1 : Rat)).mpr (by decide)
      exact CReal.one_ne_zero (CReal.le_antisymm h1 h01)
  have hm := CReal.mul_le_mul_of_nonneg_right ha hinv_nn
  rwa [CReal.zero_mul] at hm

private theorem vk_div_zero {b : CReal} : (0 : CReal) / b = 0 := by
  rw [CReal.div_eq_mul_inv, CReal.zero_mul]

private theorem vk_int_mul_abs_bound {x y A B : Int}
    (hx0 : -A ≤ x) (hx1 : x ≤ A) (hy0 : -B ≤ y) (hy1 : y ≤ B) :
    -(A * B) ≤ x * y ∧ x * y ≤ A * B := by
  have hA : 0 ≤ A := by omega
  have hB : 0 ≤ B := by omega
  have hNat : x.natAbs ≤ A.natAbs ∧ y.natAbs ≤ B.natAbs := by omega
  have hMul : x.natAbs * y.natAbs ≤ A.natAbs * B.natAbs :=
    Nat.mul_le_mul hNat.1 hNat.2
  have hProd : (x * y).natAbs ≤ (A * B).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul]; exact hMul
  have hAB : 0 ≤ A * B := Int.mul_nonneg hA hB
  omega

/-! ## 1. Pure-GPR Exact 64-Bit / 128-Bit Hacker's Delight Arithmetic Lemmas -/

/-- Exact 4-limb 32×32 decomposition for `brep_vk_umul64_hi`: returns `(a * b) / 2^64`. -/
public theorem vkPoly_umul64_hi_exact (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    let a0 := a % 2 ^ 32
    let a1 := a / 2 ^ 32
    let b0 := b % 2 ^ 32
    let b1 := b / 2 ^ 32
    let p00 := a0 * b0
    let p01 := a0 * b1
    let p10 := a1 * b0
    let p11 := a1 * b1
    let mid := p00 / 2 ^ 32 + p01 % 2 ^ 32 + p10 % 2 ^ 32
    p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32 = vkPolyUmul64Hi a b ∧
    vkPolyUmul64Hi a b < 2 ^ 64 := by
  dsimp only [vkPolyUmul64Hi]
  have hlt : a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  have hqLt : a * b / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hlt
  refine ⟨?_, hqLt⟩
  let a0 := a % 2 ^ 32
  let a1 := a / 2 ^ 32
  let b0 := b % 2 ^ 32
  let b1 := b / 2 ^ 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := p00 / 2 ^ 32 + p01 % 2 ^ 32 + p10 % 2 ^ 32
  change p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32 = a * b / 2 ^ 64
  have haE : a = a0 + 2 ^ 32 * a1 := by omega
  have hbE : b = b0 + 2 ^ 32 * b1 := by omega
  have hp00 : p00 = p00 % 2 ^ 32 + 2 ^ 32 * (p00 / 2 ^ 32) := by omega
  have hp01 : p01 = p01 % 2 ^ 32 + 2 ^ 32 * (p01 / 2 ^ 32) := by omega
  have hp10 : p10 = p10 % 2 ^ 32 + 2 ^ 32 * (p10 / 2 ^ 32) := by omega
  have hmid : mid = mid % 2 ^ 32 + 2 ^ 32 * (mid / 2 ^ 32) := by omega
  have hmul : a * b =
      (p00 % 2 ^ 32 + 2 ^ 32 * (mid % 2 ^ 32)) +
      2 ^ 64 * (p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32) := by
    have hZ : ((a * b : Nat) : Int) =
        (((p00 % 2 ^ 32 + 2 ^ 32 * (mid % 2 ^ 32)) +
          2 ^ 64 * (p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32) : Nat) : Int) := by
      have haZ : (a : Int) = a0 + 2 ^ 32 * a1 := by omega
      have hbZ : (b : Int) = b0 + 2 ^ 32 * b1 := by omega
      have h00Z : (p00 : Int) = (p00 % 2 ^ 32 : Nat) + 2 ^ 32 * (p00 / 2 ^ 32 : Nat) := by omega
      have h01Z : (p01 : Int) = (p01 % 2 ^ 32 : Nat) + 2 ^ 32 * (p01 / 2 ^ 32 : Nat) := by omega
      have h10Z : (p10 : Int) = (p10 % 2 ^ 32 : Nat) + 2 ^ 32 * (p10 / 2 ^ 32 : Nat) := by omega
      have hmZ : (mid : Int) = (mid % 2 ^ 32 : Nat) + 2 ^ 32 * (mid / 2 ^ 32 : Nat) := by omega
      have hDef00 : (p00 : Int) = (a0 : Int) * (b0 : Int) := Int.natCast_mul _ _
      have hDef01 : (p01 : Int) = (a0 : Int) * (b1 : Int) := Int.natCast_mul _ _
      have hDef10 : (p10 : Int) = (a1 : Int) * (b0 : Int) := Int.natCast_mul _ _
      have hDef11 : (p11 : Int) = (a1 : Int) * (b1 : Int) := Int.natCast_mul _ _
      have hDefM : (mid : Int) = (p00 / 2 ^ 32 : Nat) + (p01 % 2 ^ 32 : Nat) +
          (p10 % 2 ^ 32 : Nat) := by omega
      simp only [Int.natCast_add, Int.natCast_mul]
      grind
    exact Int.ofNat.inj hZ
  have hrem : p00 % 2 ^ 32 + 2 ^ 32 * (mid % 2 ^ 32) < 2 ^ 64 := by
    have h1 : p00 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h2 : mid % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 64), Nat.div_eq_of_lt hrem, Nat.zero_add]

private theorem vk_bv64_toInt_slt (x : BitVec 64) :
    x.toInt = if x.slt 0#64 then (x.toNat : Int) - 2 ^ 64 else (x.toNat : Int) := by
  have hlt : x.toNat < 2 ^ 64 := x.isLt
  have hslt : (x.slt 0#64 = true) ↔ x.toInt < 0 := by
    simpa [show (0#64).toInt = 0 from rfl] using (BitVec.slt_iff_toInt_lt (x := x) (y := 0#64))
  have hti := BitVec.toInt_eq_toNat_cond x
  cases hs : x.slt 0#64
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hge : ¬ x.toInt < 0 := fun h => by rw [hslt.mpr h] at hs; exact Bool.noConfusion hs
    split at hti <;> omega
  · simp only [↓reduceIte]
    have hlt0 : x.toInt < 0 := hslt.mp hs
    split at hti <;> omega

private theorem vk_fdiv_mul_add (q r : Int) (hr0 : 0 ≤ r) (hr1 : r < 2 ^ 64) :
    (q * (2 ^ 64 : Int) + r).fdiv (2 ^ 64 : Int) = q := by
  have h2 : (q * (2 ^ 64 : Int) + r).fdiv (2 ^ 64 : Int) =
      (q * (2 ^ 64 : Int) + r) / (2 ^ 64 : Int) := by
    rw [Int.fdiv_eq_ediv]; simp
  rw [h2]; omega

/-- Exact signed 64×64 Hacker's Delight high-word identity for `brep_vk_mul128_hi`. -/
public theorem vkPoly_mul128_hi_hackers_delight (a b : BitVec 64) :
    let hi0 : BitVec 64 := BitVec.ofNat 64 (vkPolyUmul64Hi a.toNat b.toNat)
    let hi1 : BitVec 64 := if a.slt 0#64 then hi0 - b else hi0
    let hi2 : BitVec 64 := if b.slt 0#64 then hi1 - a else hi1
    hi2 = BitVec.ofInt 64 (vkPolyMul128Hi a.toInt b.toInt) := by
  dsimp only [vkPolyUmul64Hi, vkPolyMul128Hi]
  have hA := vk_bv64_toInt_slt a
  have hB := vk_bv64_toInt_slt b
  have hmul : ((a.toNat * b.toNat : Nat) : Int) =
      ((a.toNat * b.toNat / 2 ^ 64 : Nat) : Int) * (2 ^ 64 : Int) +
      ((a.toNat * b.toNat % 2 ^ 64 : Nat) : Int) := by
    have h := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64); omega
  have hmod : 0 ≤ ((a.toNat * b.toNat % 2 ^ 64 : Nat) : Int) ∧
      ((a.toNat * b.toNat % 2 ^ 64 : Nat) : Int) < 2 ^ 64 :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide))⟩
  have hOfNat : ∀ n : Nat, BitVec.ofNat 64 n = BitVec.ofInt 64 (n : Int) := fun _ => rfl
  cases hsa : a.slt 0#64 <;> cases hsb : b.slt 0#64 <;>
    simp only [hsa, hsb, Bool.false_eq_true, ↓reduceIte] at hA hB ⊢
  · rw [hA, hB, ← Int.natCast_mul, hmul, vk_fdiv_mul_add _ _ hmod.1 hmod.2, hOfNat]
  · have hprod : a.toInt * b.toInt =
        (((a.toNat * b.toNat / 2 ^ 64 : Nat) : Int) - (a.toNat : Int)) * (2 ^ 64 : Int) +
        ((a.toNat * b.toNat % 2 ^ 64 : Nat) : Int) := by
      have hnm : (a.toNat : Int) * (b.toNat : Int) = ((a.toNat * b.toNat : Nat) : Int) :=
        (Int.natCast_mul _ _).symm
      rw [hA, hB]; grind
    rw [hprod, vk_fdiv_mul_add _ _ hmod.1 hmod.2]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    have haLt := a.isLt; omega
  · have hprod : a.toInt * b.toInt =
        (((a.toNat * b.toNat / 2 ^ 64 : Nat) : Int) - (b.toNat : Int)) * (2 ^ 64 : Int) +
        ((a.toNat * b.toNat % 2 ^ 64 : Nat) : Int) := by
      have hnm : (a.toNat : Int) * (b.toNat : Int) = ((a.toNat * b.toNat : Nat) : Int) :=
        (Int.natCast_mul _ _).symm
      rw [hA, hB]; grind
    rw [hprod, vk_fdiv_mul_add _ _ hmod.1 hmod.2]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    have hbLt := b.isLt; omega
  · have hprod : a.toInt * b.toInt =
        (((a.toNat * b.toNat / 2 ^ 64 : Nat) : Int) - (b.toNat : Int) - (a.toNat : Int) +
          (2 ^ 64 : Int)) * (2 ^ 64 : Int) +
        ((a.toNat * b.toNat % 2 ^ 64 : Nat) : Int) := by
      have hnm : (a.toNat : Int) * (b.toNat : Int) = ((a.toNat * b.toNat : Nat) : Int) :=
        (Int.natCast_mul _ _).symm
      rw [hA, hB]; grind
    rw [hprod, vk_fdiv_mul_add _ _ hmod.1 hmod.2]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    have haLt := a.isLt; have hbLt := b.isLt; omega

/-- Exact unsigned-64 × signed-64 Hacker's Delight high-word identity (`mul_u64_i64_hi`). -/
public theorem vkPoly_mul_u64_i64_hi_hackers_delight (ux c : BitVec 64) :
    let hi0 : BitVec 64 := BitVec.ofNat 64 (vkPolyUmul64Hi ux.toNat c.toNat)
    let hi1 : BitVec 64 := if c.slt 0#64 then hi0 - ux else hi0
    hi1 = BitVec.ofInt 64 (vkPolyMulU64I64Hi ux.toNat c.toInt) := by
  dsimp only [vkPolyUmul64Hi, vkPolyMulU64I64Hi]
  have hC := vk_bv64_toInt_slt c
  have hmul : ((ux.toNat * c.toNat : Nat) : Int) =
      ((ux.toNat * c.toNat / 2 ^ 64 : Nat) : Int) * (2 ^ 64 : Int) +
      ((ux.toNat * c.toNat % 2 ^ 64 : Nat) : Int) := by
    have h := Nat.div_add_mod (ux.toNat * c.toNat) (2 ^ 64); omega
  have hmod : 0 ≤ ((ux.toNat * c.toNat % 2 ^ 64 : Nat) : Int) ∧
      ((ux.toNat * c.toNat % 2 ^ 64 : Nat) : Int) < 2 ^ 64 :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide))⟩
  have hOfNat : ∀ n : Nat, BitVec.ofNat 64 n = BitVec.ofInt 64 (n : Int) := fun _ => rfl
  cases hsc : c.slt 0#64 <;> simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hC ⊢
  · rw [hC, ← Int.natCast_mul, hmul, vk_fdiv_mul_add _ _ hmod.1 hmod.2, hOfNat]
  · have hprod : (ux.toNat : Int) * c.toInt =
        (((ux.toNat * c.toNat / 2 ^ 64 : Nat) : Int) - (ux.toNat : Int)) * (2 ^ 64 : Int) +
        ((ux.toNat * c.toNat % 2 ^ 64 : Nat) : Int) := by
      have hnm : (ux.toNat : Int) * (c.toNat : Int) = ((ux.toNat * c.toNat : Nat) : Int) :=
        (Int.natCast_mul _ _).symm
      rw [hC]; grind
    rw [hprod, vk_fdiv_mul_add _ _ hmod.1 hmod.2]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    have hxLt := ux.isLt; omega

/-- Exact 128-bit reconstruction of signed `a * b` from `(a * b).toNat` and `vkPolyMul128Hi`. -/
public theorem vkPoly_mul128_reconstruct (a b : BitVec 64) :
    vkPolyMul128Hi a.toInt b.toInt * (2 ^ 64 : Int) + ((a * b).toNat : Int) =
      a.toInt * b.toInt := by
  dsimp only [vkPolyMul128Hi]
  have hf : (a.toInt * b.toInt).fdiv (2 ^ 64 : Int) = (a.toInt * b.toInt) / (2 ^ 64 : Int) := by
    rw [Int.fdiv_eq_ediv]; simp
  rw [hf]
  have hMod : ((a * b).toNat : Int) = (a.toInt * b.toInt) % (2 ^ 64 : Int) := by
    have h1 : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 64 := BitVec.toNat_mul a b
    have hA : (a.toNat : Int) % (2 ^ 64 : Int) = a.toInt % (2 ^ 64 : Int) := by
      have := BitVec.toInt_eq_toNat_cond a; split at this <;> omega
    have hB : (b.toNat : Int) % (2 ^ 64 : Int) = b.toInt % (2 ^ 64 : Int) := by
      have := BitVec.toInt_eq_toNat_cond b; split at this <;> omega
    have hPow : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := rfl
    rw [h1, Int.natCast_emod, Int.natCast_mul, hPow, Int.mul_emod, hA, hB, ← Int.mul_emod]
  rw [hMod]
  omega

/-- Exact 128-bit two-word addition with unsigned carry bit. -/
public theorem vkPoly_i128_add_carry_exact (alo plo : BitVec 64) (ahi phi : Int) :
    let nlo := alo + plo
    let cy : Int := if nlo.ult alo then 1 else 0
    (ahi + phi + cy) * (2 ^ 64 : Int) + (nlo.toNat : Int) =
      (ahi * (2 ^ 64 : Int) + (alo.toNat : Int)) +
      (phi * (2 ^ 64 : Int) + (plo.toNat : Int)) := by
  dsimp only
  have hlt1 : alo.toNat < 2 ^ 64 := alo.isLt
  have hlt2 : plo.toNat < 2 ^ 64 := plo.isLt
  have hadd : (alo + plo).toNat = (alo.toNat + plo.toNat) % 2 ^ 64 := BitVec.toNat_add alo plo
  have hult : ((alo + plo).ult alo = true) ↔ (alo + plo).toNat < alo.toNat :=
    BitVec.ult_iff_toNat_lt
  by_cases hwrap : alo.toNat + plo.toNat < 2 ^ 64
  · have hEq : (alo + plo).toNat = alo.toNat + plo.toNat := by rw [hadd, Nat.mod_eq_of_lt hwrap]
    have hFalse : (alo + plo).ult alo = false := by
      cases hu : (alo + plo).ult alo
      · rfl
      · exfalso; have := hult.mp hu; omega
    simp only [hFalse, Bool.false_eq_true, ↓reduceIte, hEq]; omega
  · have hEq : (alo + plo).toNat = alo.toNat + plo.toNat - 2 ^ 64 := by rw [hadd]; omega
    have hTrue : (alo + plo).ult alo = true := hult.mpr (by omega)
    simp only [hTrue, ↓reduceIte, hEq]; omega

/-- Exact 128-bit two-word negation identity. -/
public theorem vkPoly_i128_neg_exact (lo : BitVec 64) (hi : Int) :
    (if lo = 0#64 then (-hi) * (2 ^ 64 : Int) + 0
     else (-hi - 1) * (2 ^ 64 : Int) + (((0#64 - lo).toNat : Int))) =
    -(hi * (2 ^ 64 : Int) + (lo.toNat : Int)) := by
  by_cases h0 : lo = 0#64
  · subst h0
    have hz : ((0#64).toNat : Int) = 0 := rfl
    simp only [↓reduceIte, hz, Int.add_zero]
    exact Int.neg_mul hi (2 ^ 64 : Int)
  · have hpos : 0 < lo.toNat := by
      cases Nat.eq_zero_or_pos lo.toNat with
      | inl hz => exfalso; apply h0; apply BitVec.eq_of_toNat_eq; exact hz
      | inr hp => exact hp
    have hlt : lo.toNat < 2 ^ 64 := lo.isLt
    have hsub : (0#64 - lo).toNat = 2 ^ 64 - lo.toNat := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    simp only [h0, ↓reduceIte, hsub]; omega

/-! ## 2. Closed 2-Manifold Watertightness (`vkPoly_check_shell_wf_sound`) -/

private theorem vkPoly_even_of_fpf_involution :
    ∀ (n : Nat) (f : Nat → Nat),
      (∀ i, i < n → f i < n ∧ f i ≠ i ∧ f (f i) = i) → 2 ∣ n := by
  intro n
  refine Nat.strongRecOn (motive := fun n =>
    ∀ (f : Nat → Nat), (∀ i, i < n → f i < n ∧ f i ≠ i ∧ f (f i) = i) → 2 ∣ n) n ?_
  intro n ih f hf
  cases n with
  | zero => exact ⟨0, rfl⟩
  | succ m =>
    cases m with
    | zero =>
      have ⟨h1, h2, _⟩ := hf 0 (by omega)
      omega
    | succ k =>
      let p := f (k + 1)
      have hp : p < k + 2 ∧ p ≠ k + 1 ∧ f p = k + 1 := hf (k + 1) (by omega)
      have hpLt : p ≤ k := by omega
      let swap : Nat → Nat := fun x => if x = p then k else if x = k then p else x
      have hswap_inv : ∀ x, swap (swap x) = x := by
        intro x; dsimp only [swap]; by_cases h1 : x = p <;> by_cases h2 : x = k <;> simp_all
      let g : Nat → Nat := fun x => swap (f (swap x))
      have hg : ∀ i, i < k → g i < k ∧ g i ≠ i ∧ g (g i) = i := by
        intro i hi
        have hsi : swap i < k + 2 := by
          dsimp only [swap]; by_cases h1 : i = p <;> by_cases h2 : i = k <;> simp [h1, h2] <;> omega
        have hsi_ne1 : swap i ≠ k + 1 := by
          dsimp only [swap]; by_cases h1 : i = p <;> by_cases h2 : i = k <;> simp [h1, h2] <;> omega
        have hsi_nep : swap i ≠ p := by
          dsimp only [swap]; by_cases h1 : i = p <;> by_cases h2 : i = k <;> simp_all <;> omega
        have hfs := hf (swap i) hsi
        have hfs_ne1 : f (swap i) ≠ k + 1 := by
          intro hEq
          have := congrArg f hEq
          rw [hfs.2.2] at this
          exact hsi_nep this
        have hfs_nep : f (swap i) ≠ p := by
          intro hEq
          have := congrArg f hEq
          rw [hfs.2.2, hp.2.2] at this
          exact hsi_ne1 this
        have hgLt : g i < k := by
          have hgEq : g i =
              if f (swap i) = p then k else if f (swap i) = k then p else f (swap i) := rfl
          rw [hgEq]
          by_cases h1 : f (swap i) = p
          · exact False.elim (hfs_nep h1)
          · rw [ite_eq_right h1]
            by_cases h2 : f (swap i) = k
            · rw [ite_eq_left h2]; omega
            · rw [ite_eq_right h2]; omega
        have hgNe : g i ≠ i := by
          intro hEq
          have := congrArg swap hEq
          dsimp only [g] at this
          rw [hswap_inv] at this
          exact hfs.2.1 this
        have hgInv : g (g i) = i := by
          dsimp only [g]
          rw [hswap_inv, hfs.2.2, hswap_inv]
        exact ⟨hgLt, hgNe, hgInv⟩
      obtain ⟨q, hq⟩ := ih k (by omega) g hg
      exact ⟨q + 1, by omega⟩

/-- **Theorem 1 (`vkPoly_check_shell_wf_sound`)**: passing `VkPolyShellWf` guarantees full
closed 2-manifold half-edge watertightness (`twin` fixed-point-free involution reversing endpoints,
`next`/`prev` mutual bijection, loop-vertex closure, positive `w > 0`, and even half-edge count). -/
public theorem vkPoly_check_shell_wf_sound {sh : VkPolyShellModel} (hwf : VkPolyShellWf sh) :
    (∀ (i : Nat) (hi : i < sh.verts.length), 0 < (sh.verts[i]'hi).w) ∧
    (2 ∣ sh.hes.length) ∧
    (∀ (h : Nat) (hh : h < sh.hes.length),
      let he := sh.hes[h]'hh
      let tw := sh.hes.getD he.twin default
      let nx := sh.hes.getD he.next default
      let pv := sh.hes.getD he.prev default
      he.twin < sh.hes.length ∧ he.twin ≠ h ∧ tw.twin = h ∧
      tw.v0 = he.v1 ∧ tw.v1 = he.v0 ∧
      he.next < sh.hes.length ∧ he.prev < sh.hes.length ∧
      nx.prev = h ∧ pv.next = h ∧ nx.v0 = he.v1 ∧ nx.loopId = he.loopId) := by
  unfold VkPolyShellWf at hwf
  obtain ⟨_, _, _, _, hHL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hVerts, _, _, _, hHes, _, _⟩ := hwf
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; exact (hVerts i hi).2.2.2.2.2.2.1
  · apply vkPoly_even_of_fpf_involution sh.hes.length (fun i => (sh.hes.getD i default).twin)
    intro i hi
    have hh := hHes i hi
    have hGet : sh.hes.getD i default = sh.hes[i]'hi := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hGet]
    exact ⟨hHL ▸ hh.2.2.2.2.1, hh.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro h hh
    have h1 := hHes h hh
    exact ⟨hHL ▸ h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hHL ▸ h1.2.2.2.2.2.2.1, hHL ▸ h1.2.2.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## 3. Direct `ProfileProd` Conversion Watertightness (`vkPoly_from_profile_prod_watertight`) -/

/-- Follow `he.next` `k` steps starting from half-edge `h` in a `ProfileProd` half-edge array. -/
public def vkPolyProfHeWalk (hes : List VkPolyProfHeModel) (h : Nat) : Nat → Nat
  | 0 => h
  | k + 1 => (hes.getD (vkPolyProfHeWalk hes h k) default).next

/-- Well-formed `ProfileProd` extrude output bundle predicate (certified by `ProfileProd`). -/
public def VkPolyProfExtrudeValid (loops : List VkPolyProfLoopModel) (m : Nat)
    (verts : List VkPolyVertModel) (surfs : List VkPolyProfSurfModel)
    (faces : List VkPolyProfFaceModel) (hes : List VkPolyProfHeModel) : Prop :=
  1 ≤ loops.length ∧ loops.length ≤ vkPolyMaxCount ∧
  2 ≤ m ∧ m ≤ 32760 ∧ 2 * loops.length + m ≤ vkPolyMaxCount ∧
  verts.length = 2 * m ∧ surfs.length = 2 + m ∧ faces.length = 2 + m ∧ hes.length = 6 * m ∧
  loops.foldl (fun acc lp => acc + lp.segCount) 0 = m ∧
  (loops.getD 0 default).isHole = 0 ∧
  (∀ l, l < loops.length →
    let lp := loops.getD l default
    2 ≤ lp.segCount ∧ lp.segStart + lp.segCount ≤ m ∧ lp.isHole ≤ 1 ∧
    (∀ k, k < lp.segCount →
      (hes.getD (lp.segStart + k) default).loop = l ∧
      (hes.getD (m + lp.segStart + k) default).loop = l ∧
      (0 < k → vkPolyProfHeWalk hes lp.segStart k ≠ lp.segStart) ∧
      (0 < k → vkPolyProfHeWalk hes (m + lp.segStart) k ≠ m + lp.segStart)) ∧
    vkPolyProfHeWalk hes lp.segStart lp.segCount = lp.segStart ∧
    vkPolyProfHeWalk hes (m + lp.segStart) lp.segCount = m + lp.segStart) ∧
  (∀ s, s < m →
    (∀ k, 0 < k → k < 4 → vkPolyProfHeWalk hes (2 * m + 4 * s) k ≠ 2 * m + 4 * s) ∧
    vkPolyProfHeWalk hes (2 * m + 4 * s) 4 = 2 * m + 4 * s) ∧
  (∀ (i : Nat) (hi : i < verts.length), (verts[i]'hi).Wf) ∧
  (∀ (i : Nat) (hi : i < surfs.length),
    let s := surfs[i]'hi
    1 ≤ s.kind ∧ s.kind ≤ 5 ∧ (s.orient = 1 ∨ s.orient = -1) ∧
    s.tag0 < 2 ^ 64 ∧ s.tag1 < 2 ^ 64 ∧
    (s.kind = 1 →
      -vkPolyCoordBound ≤ s.p0 ∧ s.p0 ≤ vkPolyCoordBound ∧
      -vkPolyCoordBound ≤ s.p1 ∧ s.p1 ≤ vkPolyCoordBound ∧
      -vkPolyCoordBound ≤ s.p2 ∧ s.p2 ≤ vkPolyCoordBound ∧
      (s.p0 ≠ 0 ∨ s.p1 ≠ 0 ∨ s.p2 ≠ 0) ∧
      -vkPolyPlaneDBound ≤ s.p3 ∧ s.p3 ≤ vkPolyPlaneDBound)) ∧
  (∀ (i : Nat) (hi : i < faces.length), (faces[i]'hi).originTag < 2 ^ 64) ∧
  (∀ (h : Nat) (hh : h < hes.length),
    let he := hes[h]'hh
    he.v0 < 2 * m ∧ he.v1 < 2 * m ∧ he.v0 ≠ he.v1 ∧
    he.twin < 6 * m ∧ he.twin ≠ h ∧
    he.next < 6 * m ∧ he.next ≠ h ∧
    he.prev < 6 * m ∧ he.prev ≠ h ∧
    (h < m → he.loop < loops.length ∧ he.next < m ∧ (hes.getD he.next default).loop = he.loop) ∧
    (m ≤ h ∧ h < 2 * m →
      he.loop < loops.length ∧ m ≤ he.next ∧ he.next < 2 * m ∧
      (hes.getD he.next default).loop = he.loop) ∧
    (2 * m ≤ h → 2 * m ≤ he.next ∧ (he.next - 2 * m) / 4 = (h - 2 * m) / 4) ∧
    let tw := hes.getD he.twin default
    let nx := hes.getD he.next default
    let pv := hes.getD he.prev default
    tw.twin = h ∧ tw.v0 = he.v1 ∧ tw.v1 = he.v0 ∧
    nx.prev = h ∧ pv.next = h ∧ nx.v0 = he.v1)

private theorem vk_foldl_add_shift {α : Type} (f : α → Nat) (xs : List α) (a : Nat) :
    xs.foldl (fun acc x => acc + f x) a = a + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x), Nat.add_assoc]

private theorem vk_foldl_add_const {α : Type} (c : Nat) (xs : List α) :
    xs.foldl (fun acc _ => acc + c) 0 = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
    rw [vk_foldl_add_shift (fun _ => c) xs c, ih, Nat.succ_mul]
    omega

private theorem vk_foldl_add_congr {α : Type} (f g : α → Nat) (xs : List α) (a : Nat)
    (h : ∀ x ∈ xs, f x = g x) :
    xs.foldl (fun acc x => acc + f x) a = xs.foldl (fun acc x => acc + g x) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp)]
    exact ih (a + g x) (fun y hy => h y (by simp [hy]))

/-- **Theorem 2 (`vkPoly_from_profile_prod_watertight`)**: BY CONSTRUCTION, converting a valid
`ProfileProd` extrude output via `vkPolyOfProfExtrude` produces a closed 2-manifold
`VkPolyShellWf` watertight shell! -/
public theorem vkPoly_from_profile_prod_watertight {loops : List VkPolyProfLoopModel} {m : Nat}
    {verts : List VkPolyVertModel} {surfs : List VkPolyProfSurfModel}
    {faces : List VkPolyProfFaceModel} {hes : List VkPolyProfHeModel}
    (hValid : VkPolyProfExtrudeValid loops m verts surfs faces hes) :
    VkPolyShellWf (vkPolyOfProfExtrude loops m verts surfs faces hes) := by
  rcases hValid with ⟨hLPos, hLMax, hM2, hMMax, hNLMax, hVL, hSL, hFL, hHL, hSegSum,
    hL0Hole, hLoops, hSideCyc, hVerts, hSurfs, hFaces, hHes⟩
  unfold VkPolyShellWf vkPolyOfProfExtrude
  dsimp only
  have hLoopsLen :
      ((loops.map fun lp => VkPolyLoopModel.mk 0 lp.segStart lp.segCount lp.isHole) ++
       (loops.map fun lp => VkPolyLoopModel.mk 1 (m + lp.segStart) lp.segCount lp.isHole) ++
       ((List.range m).map fun s => VkPolyLoopModel.mk (2 + s) (2 * m + 4 * s) 4 0)).length =
      2 * loops.length + m := by
    simp; omega
  have hGetLoop : ∀ idx, idx < 2 * loops.length + m →
      ((loops.map fun lp => VkPolyLoopModel.mk 0 lp.segStart lp.segCount lp.isHole) ++
       (loops.map fun lp => VkPolyLoopModel.mk 1 (m + lp.segStart) lp.segCount lp.isHole) ++
       ((List.range m).map fun s =>
          VkPolyLoopModel.mk (2 + s) (2 * m + 4 * s) 4 0)).getD idx default =
      if idx < loops.length then
        let lp := loops.getD idx default
        ⟨0, lp.segStart, lp.segCount, lp.isHole⟩
      else if idx < 2 * loops.length then
        let lp := loops.getD (idx - loops.length) default
        ⟨1, m + lp.segStart, lp.segCount, lp.isHole⟩
      else
        ⟨2 + (idx - 2 * loops.length), 2 * m + 4 * (idx - 2 * loops.length), 4, 0⟩ := by
    intro idx hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hLoopsLen]; exact hidx),
        Option.getD_some]
    by_cases h1 : idx < loops.length
    · simp only [h1, ↓reduceIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h1, Option.getD_some]
    · by_cases h2 : idx < 2 * loops.length
      · simp only [h1, h2, ↓reduceIte]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
            List.getElem_map, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega), Option.getD_some]
        simp
      · simp only [h1, h2, ↓reduceIte]
        rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
        simp [show loops.length + loops.length = 2 * loops.length by omega]
  have hGetHe : ∀ h, h < 6 * m →
      ((List.range (6 * m)).map fun h =>
        let ph := hes.getD h default
        let lid :=
          if h < m then ph.loop
          else if h < 2 * m then loops.length + ph.loop
          else 2 * loops.length + (h - 2 * m) / 4
        VkPolyHeModel.mk ph.v0 ph.v1 ph.twin ph.next ph.prev lid).getD h default =
      let ph := hes.getD h default
      let lid :=
        if h < m then ph.loop
        else if h < 2 * m then loops.length + ph.loop
        else 2 * loops.length + (h - 2 * m) / 4
      ⟨ph.v0, ph.v1, ph.twin, ph.next, ph.prev, lid⟩ := by
    intro h hh
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hh),
        Option.getD_some, List.getElem_map, List.getElem_range]
  have hWalkEq : ∀ fhe k, fhe < 6 * m →
      vkPolyHeWalk ((List.range (6 * m)).map fun h =>
        let ph := hes.getD h default
        let lid :=
          if h < m then ph.loop
          else if h < 2 * m then loops.length + ph.loop
          else 2 * loops.length + (h - 2 * m) / 4
        VkPolyHeModel.mk ph.v0 ph.v1 ph.twin ph.next ph.prev lid) fhe k =
        vkPolyProfHeWalk hes fhe k ∧
      vkPolyProfHeWalk hes fhe k < 6 * m := by
    intro fhe k hfhe
    induction k with
    | zero => exact ⟨rfl, hfhe⟩
    | succ k ih =>
      rcases ih with ⟨hEq, hLt⟩
      simp only [vkPolyHeWalk, vkPolyProfHeWalk, hEq]
      rw [hGetHe _ hLt]
      have hhh : vkPolyProfHeWalk hes fhe k < hes.length := by omega
      have hGetRaw : hes.getD (vkPolyProfHeWalk hes fhe k) default =
          hes[vkPolyProfHeWalk hes fhe k]'hhh := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhh, Option.getD_some]
      have hNxLt := (hHes _ hhh).2.2.2.2.2.1
      rw [← hGetRaw] at hNxLt
      exact ⟨rfl, hNxLt⟩
  have hMkSingleCycle : ∀ fhe nhc, fhe < 6 * m →
      (∀ k, 0 < k → k < nhc → vkPolyProfHeWalk hes fhe k ≠ fhe) →
      vkPolyProfHeWalk hes fhe nhc = fhe →
      VkPolyLoopSingleCycle ((List.range (6 * m)).map fun h =>
        let ph := hes.getD h default
        let lid :=
          if h < m then ph.loop
          else if h < 2 * m then loops.length + ph.loop
          else 2 * loops.length + (h - 2 * m) / 4
        VkPolyHeModel.mk ph.v0 ph.v1 ph.twin ph.next ph.prev lid) (6 * m) fhe nhc := by
    intro fhe nhc hfhe hNe hEnd
    refine ⟨fun k hk => ?_, ?_⟩
    · have ⟨hW, hWLt⟩ := hWalkEq fhe k hfhe
      have ⟨hW1, hW1Lt⟩ := hWalkEq fhe (k + 1) hfhe
      dsimp only
      refine ⟨fun hk0 => by rw [hW]; exact hNe k hk0 hk, ?_⟩
      change vkPolyHeWalk _ fhe (k + 1) < 6 * m
      rw [hW1]; exact hW1Lt
    · rw [(hWalkEq fhe nhc hfhe).1, hEnd]
  refine ⟨hVL, by simp [hSL], by simp, hLoopsLen, by simp,
    by omega, by unfold vkPolyMaxCount; omega,
    by omega, by unfold vkPolyMaxCount; omega,
    by omega, by unfold vkPolyMaxCount; omega,
    by omega, hNLMax,
    by omega, by unfold vkPolyMaxHes; omega,
    by omega, by unfold vkPolyCoordBound; omega,
    by omega, by omega, by omega, hVerts, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.getElem_map]
    have hiS : i < surfs.length := by simp at hi; exact hi
    have hs := hSurfs i hiS
    dsimp only [VkPolySurfModel.Wf] at hs ⊢
    refine ⟨by omega, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun h1 => by omega, fun hk => ?_⟩
    exact hs.2.2.2.2.2 (by unfold vkPolySurfPlane at hk; omega)
  · intro f hf
    simp only [List.length_map, List.length_range] at hf
    simp only [List.getElem_map, List.getElem_range]
    have hfTag : (faces.getD f default).originTag < 2 ^ 64 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hFaces f (by omega)
    by_cases hf0 : f = 0
    · subst hf0; simp only [↓reduceIte]
      refine ⟨by omega, hLPos, by omega, by omega, hfTag, ?_, ?_⟩
      · rw [hGetLoop 0 (by omega)]
        simp only [show 0 < loops.length by omega, ↓reduceIte, hL0Hole]
      · intro k hk; rw [hGetLoop (0 + k) (by omega)]; simp [hk]
    · by_cases hf1 : f = 1
      · subst hf1; simp only [hf0, ↓reduceIte]
        refine ⟨by omega, hLPos, by omega, by omega, hfTag, ?_, ?_⟩
        · rw [hGetLoop loops.length (by omega)]
          have hge : ¬ loops.length < loops.length := by omega
          have hlt : loops.length < 2 * loops.length := by omega
          simp only [hge, hlt, ↓reduceIte, Nat.sub_self, hL0Hole]
        · intro k hk; rw [hGetLoop (loops.length + k) (by omega)]
          have hge : ¬ loops.length + k < loops.length := by omega
          have hlt : loops.length + k < 2 * loops.length := by omega
          simp [hge, hlt]
      · simp only [hf0, hf1, ↓reduceIte]
        refine ⟨by omega, by omega, by omega, by omega, hfTag, ?_, ?_⟩
        · rw [hGetLoop (2 * loops.length + (f - 2)) (by omega)]
          have h1 : ¬ 2 * loops.length + (f - 2) < loops.length := by omega
          have h2 : ¬ 2 * loops.length + (f - 2) < 2 * loops.length := by omega
          simp [h1, h2]
        · intro k hk
          have hk0 : k = 0 := by omega
          subst hk0; rw [hGetLoop (2 * loops.length + (f - 2) + 0) (by omega)]
          have h1 : ¬ 2 * loops.length + (f - 2) + 0 < loops.length := by omega
          have h2 : ¬ 2 * loops.length + (f - 2) + 0 < 2 * loops.length := by omega
          simp only [h1, h2, ↓reduceIte]; omega
  · intro l hl
    have hl' : l < 2 * loops.length + m := by rw [hLoopsLen] at hl; exact hl
    have hEqL := hGetLoop l hl'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at hEqL
    rw [hEqL]
    by_cases h1 : l < loops.length
    · simp only [h1, ↓reduceIte]
      have hlp := hLoops l h1; dsimp only at hlp
      refine ⟨by omega, hlp.1, by omega, by omega, hlp.2.2.1, fun k hk => ?_, ?_⟩
      · rw [hGetHe ((loops.getD l default).segStart + k) (by omega)]
        simp only [show (loops.getD l default).segStart + k < m by omega, ↓reduceIte,
          (hlp.2.2.2.1 k hk).1]
      · exact hMkSingleCycle (loops.getD l default).segStart (loops.getD l default).segCount
          (by omega) (fun k hk0 hk => (hlp.2.2.2.1 k hk).2.2.1 hk0) hlp.2.2.2.2.1
    · by_cases h2 : l < 2 * loops.length
      · simp only [h1, h2, ↓reduceIte]
        have hlp := hLoops (l - loops.length) (by omega); dsimp only at hlp
        refine ⟨by omega, hlp.1, by omega, by omega, hlp.2.2.1, fun k hk => ?_, ?_⟩
        · rw [hGetHe (m + (loops.getD (l - loops.length) default).segStart + k) (by omega)]
          have hge : ¬ m + (loops.getD (l - loops.length) default).segStart + k < m := by omega
          have hlt : m + (loops.getD (l - loops.length) default).segStart + k < 2 * m := by omega
          simp only [hge, hlt, ↓reduceIte, (hlp.2.2.2.1 k hk).2.1]; omega
        · exact hMkSingleCycle (m + (loops.getD (l - loops.length) default).segStart)
            (loops.getD (l - loops.length) default).segCount
            (by omega) (fun k hk0 hk => (hlp.2.2.2.1 k hk).2.2.2 hk0) hlp.2.2.2.2.2
      · simp only [h1, h2, ↓reduceIte]
        have hsc := hSideCyc (l - 2 * loops.length) (by omega)
        refine ⟨by omega, by omega, by omega, by omega, by omega, fun k hk => ?_, ?_⟩
        · rw [hGetHe (2 * m + 4 * (l - 2 * loops.length) + k) (by omega)]
          have hge1 : ¬ 2 * m + 4 * (l - 2 * loops.length) + k < m := by omega
          have hge2 : ¬ 2 * m + 4 * (l - 2 * loops.length) + k < 2 * m := by omega
          simp only [hge1, hge2, ↓reduceIte]; omega
        · exact hMkSingleCycle (2 * m + 4 * (l - 2 * loops.length)) 4 (by omega) hsc.1 hsc.2
  · intro h hh
    simp only [List.length_map, List.length_range] at hh
    simp only [List.getElem_map, List.getElem_range]
    have hhh : h < hes.length := by omega
    have hRaw := hHes h hhh
    have hGetSelf : hes.getD h default = hes[h]'hhh := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhh, Option.getD_some]
    rw [hGetSelf]
    rcases hRaw with ⟨hv0, hv1, hvne, htwLt, htwNe, hnxLt, hnxNe, hpvLt, hpvNe,
      hBot, hTop, hSide, htwTw, htwV0, htwV1, hnxPv, hpvNx, hnxV0⟩
    rw [hGetHe (hes[h]'hhh).twin htwLt, hGetHe (hes[h]'hhh).next hnxLt,
        hGetHe (hes[h]'hhh).prev hpvLt]
    refine ⟨hv0, hv1, hvne, ?_, htwLt, htwNe, hnxLt, hnxNe, hpvLt, hpvNe,
      htwTw, htwV0, htwV1, hnxPv, hpvNx, hnxV0, ?_⟩
    · by_cases h1 : h < m
      · simp only [h1, ↓reduceIte]; have := (hBot h1).1; omega
      · by_cases h2 : h < 2 * m
        · simp only [h1, h2, ↓reduceIte]; have := (hTop ⟨by omega, h2⟩).1; omega
        · simp only [h1, h2, ↓reduceIte]; omega
    · by_cases h1 : h < m
      · have ⟨_, hnx1, hlpEq⟩ := hBot h1
        simp only [h1, hnx1, ↓reduceIte, hlpEq]
      · by_cases h2 : h < 2 * m
        · have ⟨_, hnxGe, hnxLt2, hlpEq⟩ := hTop ⟨by omega, h2⟩
          simp only [h1, h2, show ¬ (hes[h]'hhh).next < m by omega, hnxLt2, ↓reduceIte, hlpEq]
        · have ⟨hnxGe, hqEq⟩ := hSide (by omega)
          simp only [h1, h2, show ¬ (hes[h]'hhh).next < m by omega,
            show ¬ (hes[h]'hhh).next < 2 * m by omega, ↓reduceIte, hqEq]
  · unfold vkPolySumFaceLoops
    have hRange : List.range (2 + m) = 0 :: 1 :: (List.range m).map (· + 2) := by
      have h1 : ∀ k, List.range (k + 2) = 0 :: 1 :: (List.range k).map (· + 2) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          rw [List.range_succ, ih, List.range_succ, List.map_append]; simp
      rw [show 2 + m = m + 2 by omega, h1 m]
    rw [hRange, List.map_cons, List.map_cons, List.map_map]
    simp only [List.foldl_cons, Nat.zero_add, ↓reduceIte,
      show (1 : Nat) ≠ 0 by omega, List.foldl_map]
    rw [vk_foldl_add_shift _ _ (loops.length + loops.length)]
    rw [vk_foldl_add_congr (g := fun _ => 1) (h := fun x _ => by simp)]
    rw [vk_foldl_add_const 1 (List.range m), List.length_range]; omega
  · unfold vkPolySumLoopHes
    rw [List.foldl_append, List.foldl_append, List.foldl_map,
        vk_foldl_add_shift (fun lp : VkPolyLoopModel => lp.nHes), List.foldl_map,
        vk_foldl_add_shift (fun lp : VkPolyLoopModel => lp.nHes), List.foldl_map]
    dsimp only
    rw [hSegSum, vk_foldl_add_shift (fun _ => 4), vk_foldl_add_const 4 (List.range m),
        List.length_range]
    omega

/-! ## 4. Exact 2D Eberly Bridging & Ear-Clipping Area Conservation -/

/-- Overflow bound on `vkPolyOrient2d` (`|cross| ≤ 2^39 << 2^63`). -/
public theorem vkPoly_orient2d_bounds {a b c : VkPolyPt2Model}
    (ha : a.Bounded) (hb : b.Bounded) (hc : c.Bounded) :
    -(2 ^ 39 : Int) ≤ vkPolyOrient2d a b c ∧ vkPolyOrient2d a b c ≤ 2 ^ 39 := by
  unfold vkPolyOrient2d
  rcases ha with ⟨au0, au1, av0, av1⟩
  rcases hb with ⟨bu0, bu1, bv0, bv1⟩
  rcases hc with ⟨cu0, cu1, cv0, cv1⟩
  unfold vkPolyCoordBound at *
  have h1 := vk_int_mul_abs_bound (A := 524288) (B := 524288)
    (by omega : -(524288 : Int) ≤ b.u - a.u) (by omega)
    (by omega : -(524288 : Int) ≤ c.v - a.v) (by omega)
  have h2 := vk_int_mul_abs_bound (A := 524288) (B := 524288)
    (by omega : -(524288 : Int) ≤ b.v - a.v) (by omega)
    (by omega : -(524288 : Int) ≤ c.u - a.u) (by omega)
  omega

/-- Exact antisymmetry of shoelace edge terms: opposite bridge edges cancel identically in `ℤ`. -/
public theorem vkPoly_shoelace_edge_antisymm (a b : VkPolyPt2Model) :
    vkPolyShoelaceEdge a b + vkPolyShoelaceEdge b a = 0 := by
  unfold vkPolyShoelaceEdge; grind

/-- Exact algebraic triangle-removal identity: removing vertex `b` between `a` and `c` decreases
the shoelace ring double area by exactly `vkPolyOrient2d a b c`. -/
public theorem vkPoly_shoelace_tri_eq_orient2d (a b c : VkPolyPt2Model) :
    vkPolyShoelaceEdge a b + vkPolyShoelaceEdge b c - vkPolyShoelaceEdge a c =
      vkPolyOrient2d a b c := by
  unfold vkPolyShoelaceEdge vkPolyOrient2d; grind

/-- Exact base case: signed shoelace area of a 3-vertex ring equals `vkPolyOrient2d`. -/
public theorem vkPoly_ringArea2_tri (pts : List VkPolyPt2Model) (a b c : Nat) :
    vkPolyRingArea2 pts [a, b, c] =
      vkPolyOrient2d (pts.getD a default) (pts.getD b default) (pts.getD c default) := by
  unfold vkPolyRingArea2
  simp only [vkPolyRingArea2.go, vkPolyShoelaceEdge, vkPolyOrient2d]
  grind

/-- Helper: open path sum of shoelace edges along a non-empty list. -/
private def vkPolyPathArea2 (pts : List VkPolyPt2Model) : List Nat → Int
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
    vkPolyShoelaceEdge (pts.getD a default) (pts.getD b default) + vkPolyPathArea2 pts (b :: rest)

private theorem vkPoly_ringArea2_go_eq (pts : List VkPolyPt2Model) (r0 : Nat) :
    ∀ (xs : List Nat) (hne : xs ≠ []),
      vkPolyRingArea2.go pts r0 xs =
        vkPolyPathArea2 pts xs +
        vkPolyShoelaceEdge (pts.getD (xs.getLast hne) default) (pts.getD r0 default)
  | [], h => False.elim (h rfl)
  | [x], _ => by simp [vkPolyRingArea2.go, vkPolyPathArea2]
  | a :: b :: rest, _ => by
    have hne : b :: rest ≠ [] := List.cons_ne_nil _ _
    have ih := vkPoly_ringArea2_go_eq pts r0 (b :: rest) hne
    simp only [vkPolyRingArea2.go, vkPolyPathArea2, List.getLast_cons hne]
    omega

private theorem vkPoly_ringArea2_eq_path (pts : List VkPolyPt2Model) (r0 : Nat) (rest : List Nat)
    (hrest : rest ≠ []) :
    vkPolyRingArea2 pts (r0 :: rest) =
      vkPolyPathArea2 pts (r0 :: rest) +
      vkPolyShoelaceEdge (pts.getD (rest.getLast hrest) default) (pts.getD r0 default) := by
  cases rest with
  | nil => exact False.elim (hrest rfl)
  | cons r1 rs =>
    unfold vkPolyRingArea2
    dsimp only
    have hne : r0 :: r1 :: rs ≠ [] := List.cons_ne_nil _ _
    rw [vkPoly_ringArea2_go_eq pts r0 (r0 :: r1 :: rs) hne]
    simp

private theorem vkPoly_pathArea2_append (pts : List VkPolyPt2Model) :
    ∀ (xs ys : List Nat) (hx : xs ≠ []) (hy : ys ≠ []),
      vkPolyPathArea2 pts (xs ++ ys) =
        vkPolyPathArea2 pts xs +
        vkPolyShoelaceEdge (pts.getD (xs.getLast hx) default) (pts.getD (ys.head hy) default) +
        vkPolyPathArea2 pts ys
  | [], _, hx, _ => False.elim (hx rfl)
  | [x], y :: ys, _, _ => by simp [vkPolyPathArea2]
  | x :: x' :: xs, y :: ys, _, hy => by
    have hx' : x' :: xs ≠ [] := List.cons_ne_nil _ _
    have ih := vkPoly_pathArea2_append pts (x' :: xs) (y :: ys) hx' hy
    simp only [List.cons_append, vkPolyPathArea2, List.getLast_cons hx'] at ih ⊢
    omega

/-- Exact invariance of `vkPolyRingArea2` under cyclic list rotation. -/
public theorem vkPoly_rotateList_preserves_ringArea2 (pts : List VkPolyPt2Model)
    (xs : List Nat) (pos : Nat) (_hLen : 2 ≤ xs.length) (hPos : pos < xs.length) :
    vkPolyRingArea2 pts (vkPolyRotateList xs pos) = vkPolyRingArea2 pts xs := by
  unfold vkPolyRotateList
  by_cases h0 : pos = 0
  · subst h0; simp
  · have hA_ne : xs.take pos ≠ [] := by
      intro h; have hL := congrArg List.length h
      simp only [List.length_take, List.length_nil] at hL; omega
    have hB_ne : xs.drop pos ≠ [] := by
      intro h; have hL := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at hL; omega
    have hSplit : xs = xs.take pos ++ xs.drop pos := (List.take_append_drop pos xs).symm
    cases hA : xs.take pos with
    | nil => exact False.elim (hA_ne hA)
    | cons a0 as =>
      cases hB : xs.drop pos with
      | nil => exact False.elim (hB_ne hB)
      | cons b0 bs =>
        have hEq1 : xs = a0 :: (as ++ b0 :: bs) := by rw [hSplit, hA, hB]; rfl
        have hEq2 : b0 :: bs ++ a0 :: as = b0 :: (bs ++ a0 :: as) := rfl
        have hne1 : as ++ b0 :: bs ≠ [] := by simp
        have hne2 : bs ++ a0 :: as ≠ [] := by simp
        have hLhs : vkPolyRingArea2 pts (b0 :: bs ++ a0 :: as) =
            vkPolyPathArea2 pts (b0 :: (bs ++ a0 :: as)) +
            vkPolyShoelaceEdge (pts.getD ((bs ++ a0 :: as).getLast hne2) default)
              (pts.getD b0 default) := by
          rw [hEq2, vkPoly_ringArea2_eq_path pts b0 (bs ++ a0 :: as) hne2]
        have hRhs : vkPolyRingArea2 pts xs =
            vkPolyPathArea2 pts (a0 :: (as ++ b0 :: bs)) +
            vkPolyShoelaceEdge (pts.getD ((as ++ b0 :: bs).getLast hne1) default)
              (pts.getD a0 default) := by
          rw [hEq1, vkPoly_ringArea2_eq_path pts a0 (as ++ b0 :: bs) hne1]
        rw [hLhs, hRhs]
        have hP1 := vkPoly_pathArea2_append pts (b0 :: bs) (a0 :: as)
          (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        have hP2 := vkPoly_pathArea2_append pts (a0 :: as) (b0 :: bs)
          (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        simp only [List.cons_append, List.head_cons] at hP1 hP2
        rw [hP1, hP2]
        have hLast1 : (bs ++ a0 :: as).getLast hne2 = (a0 :: as).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
        have hLast2 : (as ++ b0 :: bs).getLast hne1 = (b0 :: bs).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
        rw [hLast1, hLast2]; omega

/-- Exact Eberly bridge-splice area identity: splicing a hole into `ring` adds `ringArea2(hole)`
because the two opposite bridge edges `(bp -> m)` and `(m -> bp)` cancel identically in `ℤ`. -/
public theorem vkPoly_spliceHole_preserves_area2 (pts : List VkPolyPt2Model)
    (ring hole : List Nat) (bPos mPos : Nat)
    (hRLen : 2 ≤ ring.length) (hHLen : 2 ≤ hole.length)
    (hB : bPos < ring.length) (hM : mPos < hole.length) :
    vkPolyRingArea2 pts (vkPolySpliceHole ring hole bPos mPos) =
      vkPolyRingArea2 pts ring + vkPolyRingArea2 pts hole := by
  have hRotEq := vkPoly_rotateList_preserves_ringArea2 pts hole mPos hHLen hM
  have hRotLen : 2 ≤ (vkPolyRotateList hole mPos).length := by simp [vkPolyRotateList]; omega
  cases hRot : vkPolyRotateList hole mPos with
  | nil => simp [hRot] at hRotLen
  | cons m0 ms =>
    cases hMs : ms with
    | nil => simp [hRot, hMs] at hRotLen
    | cons m1 ms' =>
      have hPre_ne : ring.take (bPos + 1) ≠ [] := by
        intro h; have hL := congrArg List.length h
        simp only [List.length_take, List.length_nil] at hL; omega
      have hPreLast : (ring.take (bPos + 1)).getLast hPre_ne = ring.getD bPos 0 := by
        rw [List.getLast_eq_getElem, List.getElem_take, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hB, Option.getD_some]
        congr 1; simp; omega
      let bp := ring.getD bPos 0
      unfold vkPolySpliceHole
      simp only [show vkPolyRotateList hole mPos = m0 :: m1 :: ms' by rw [hRot, hMs]]
      rw [← hRotEq, hRot, hMs]
      have hRotArea := vkPoly_ringArea2_eq_path pts m0 (m1 :: ms') (List.cons_ne_nil _ _)
      have hCancel := vkPoly_shoelace_edge_antisymm (pts.getD bp default) (pts.getD m0 default)
      cases hPre : ring.take (bPos + 1) with
      | nil => exact False.elim (hPre_ne hPre)
      | cons r0 rs =>
        have hGetLastEq : ∀ (l1 l2 : List Nat) (h1 : l1 ≠ []) (h2 : l2 ≠ []),
            l1 = l2 → l1.getLast h1 = l2.getLast h2 := by
          intro _ _ _ _ h; subst h; rfl
        have hPreLast' : (r0 :: rs).getLast (List.cons_ne_nil _ _) = bp :=
          (hGetLastEq _ _ (List.cons_ne_nil _ _) hPre_ne hPre.symm).trans hPreLast
        have hRingSplit : ring = (r0 :: rs) ++ ring.drop (bPos + 1) := by
          rw [← hPre, List.take_append_drop]
        cases hSuf : ring.drop (bPos + 1) with
        | nil =>
          have hRsNe : rs ≠ [] := by
            intro h; rw [h, hSuf, List.append_nil] at hRingSplit
            rw [hRingSplit] at hRLen; simp at hRLen
          have hRingEq : ring = r0 :: rs := by rw [hRingSplit, hSuf, List.append_nil]
          have hSplice : (r0 :: rs) ++ (m0 :: m1 :: ms') ++ [m0, bp] ++ [] =
              r0 :: (rs ++ ((m0 :: m1 :: ms') ++ [m0, bp])) := by simp [List.append_assoc]
          have hLhsS : vkPolyRingArea2 pts
              ((r0 :: rs) ++ (m0 :: m1 :: ms') ++ [m0, bp] ++ []) =
              vkPolyPathArea2 pts (r0 :: (rs ++ ((m0 :: m1 :: ms') ++ [m0, bp]))) +
              vkPolyShoelaceEdge
                (pts.getD ((rs ++ ((m0 :: m1 :: ms') ++ [m0, bp])).getLast (by simp)) default)
                (pts.getD r0 default) := by
            rw [hSplice, vkPoly_ringArea2_eq_path pts r0 _ (by simp)]
          have hRhsS : vkPolyRingArea2 pts ring =
              vkPolyPathArea2 pts (r0 :: rs) +
              vkPolyShoelaceEdge (pts.getD (rs.getLast hRsNe) default) (pts.getD r0 default) := by
            rw [hRingEq, vkPoly_ringArea2_eq_path pts r0 rs hRsNe]
          rw [hLhsS, hRhsS]
          have hP1 := vkPoly_pathArea2_append pts (r0 :: rs) ((m0 :: m1 :: ms') ++ [m0, bp])
            (List.cons_ne_nil _ _) (by simp)
          have hP2 := vkPoly_pathArea2_append pts (m0 :: m1 :: ms') [m0, bp]
            (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          have hHd1 : ((m0 :: m1 :: ms') ++ [m0, bp]).head (by simp) = m0 := rfl
          have hHd2 : ([m0, bp] : List Nat).head (List.cons_ne_nil _ _) = m0 := rfl
          change vkPolyPathArea2 pts ((r0 :: rs) ++ ((m0 :: m1 :: ms') ++ [m0, bp])) + _ = _
          rw [hP1, hP2, hHd1, hHd2, hPreLast']
          have hLastA : (rs ++ ((m0 :: m1 :: ms') ++ [m0, bp])).getLast (by simp) = bp := by
            rw [List.getLast_append_of_ne_nil _ (by simp),
                List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            rfl
          have hLastR : rs.getLast hRsNe = bp := by
            have := hPreLast'; rwa [List.getLast_cons hRsNe] at this
          have hPathM : vkPolyPathArea2 pts [m0, bp] =
              vkPolyShoelaceEdge (pts.getD m0 default) (pts.getD bp default) := by
            simp [vkPolyPathArea2]
          rw [hLastA, hLastR, hPathM, hRotArea]
          simp only [List.getLast_cons (List.cons_ne_nil m1 ms')]
          omega
        | cons s0 ss =>
          have hSufNe : s0 :: ss ≠ [] := List.cons_ne_nil _ _
          have hSplice : (r0 :: rs) ++ (m0 :: m1 :: ms') ++ [m0, bp] ++ (s0 :: ss) =
              r0 :: (rs ++ ((m0 :: m1 :: ms') ++ ([m0, bp] ++ (s0 :: ss)))) := by
            simp [List.append_assoc]
          have hRingEq : ring = r0 :: (rs ++ s0 :: ss) := by
            rw [hRingSplit, hSuf]; simp
          have hLhsS : vkPolyRingArea2 pts
              ((r0 :: rs) ++ (m0 :: m1 :: ms') ++ [m0, bp] ++ (s0 :: ss)) =
              vkPolyPathArea2 pts (r0 :: (rs ++ ((m0 :: m1 :: ms') ++ ([m0, bp] ++ (s0 :: ss))))) +
              vkPolyShoelaceEdge
                (pts.getD ((rs ++ ((m0 :: m1 :: ms') ++ ([m0, bp] ++ (s0 :: ss)))).getLast
                  (by simp)) default)
                (pts.getD r0 default) := by
            rw [hSplice, vkPoly_ringArea2_eq_path pts r0 _ (by simp)]
          have hRhsS : vkPolyRingArea2 pts ring =
              vkPolyPathArea2 pts (r0 :: (rs ++ s0 :: ss)) +
              vkPolyShoelaceEdge
                (pts.getD ((rs ++ s0 :: ss).getLast (by simp)) default) (pts.getD r0 default) := by
            rw [hRingEq, vkPoly_ringArea2_eq_path pts r0 (rs ++ s0 :: ss) (by simp)]
          rw [hLhsS, hRhsS]
          have hP1 := vkPoly_pathArea2_append pts (r0 :: rs)
            ((m0 :: m1 :: ms') ++ ([m0, bp] ++ (s0 :: ss)))
            (List.cons_ne_nil _ _) (by simp)
          have hP2 := vkPoly_pathArea2_append pts (m0 :: m1 :: ms') ([m0, bp] ++ (s0 :: ss))
            (List.cons_ne_nil _ _) (by simp)
          have hP3 := vkPoly_pathArea2_append pts [m0, bp] (s0 :: ss)
            (List.cons_ne_nil _ _) hSufNe
          have hPR := vkPoly_pathArea2_append pts (r0 :: rs) (s0 :: ss)
            (List.cons_ne_nil _ _) hSufNe
          have hHd1 : ((m0 :: m1 :: ms') ++ ([m0, bp] ++ (s0 :: ss))).head (by simp) = m0 := rfl
          have hHd2 : (([m0, bp] : List Nat) ++ (s0 :: ss)).head (by simp) = m0 := rfl
          have hHd3 : (s0 :: ss).head hSufNe = s0 := rfl
          change vkPolyPathArea2 pts ((r0 :: rs) ++ ((m0 :: m1 :: ms') ++ ([m0, bp] ++ (s0 :: ss))))
            + _ = vkPolyPathArea2 pts ((r0 :: rs) ++ (s0 :: ss)) + _ + _
          rw [hP1, hP2, hP3, hPR, hHd1, hHd2, hHd3, hPreLast']
          have hLastA : (rs ++ ((m0 :: m1 :: ms') ++ ([m0, bp] ++ (s0 :: ss)))).getLast (by simp) =
              (s0 :: ss).getLast hSufNe := by
            rw [List.getLast_append_of_ne_nil _ (by simp),
                List.getLast_append_of_ne_nil _ (by simp),
                List.getLast_append_of_ne_nil _ hSufNe]
          have hLastR : (rs ++ s0 :: ss).getLast (by simp) = (s0 :: ss).getLast hSufNe :=
            List.getLast_append_of_ne_nil _ hSufNe
          have hPathM : vkPolyPathArea2 pts [m0, bp] =
              vkPolyShoelaceEdge (pts.getD m0 default) (pts.getD bp default) := by
            simp [vkPolyPathArea2]
          have hLastM : ([m0, bp] : List Nat).getLast (List.cons_ne_nil _ _) = bp := rfl
          rw [hLastA, hLastR, hPathM, hLastM, hRotArea]
          simp only [List.getLast_cons (List.cons_ne_nil m1 ms')]
          omega

private theorem vk_list_drop_eq_cons {α : Type} (xs : List α) {k : Nat} (hk : k < xs.length) :
    xs.drop k = xs[k]'hk :: xs.drop (k + 1) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x rest ih =>
    cases k with
    | zero => simp
    | succ j =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]; exact ih (by simp at hk; omega)

/-- Exact ear-removal area conservation: removing vertex `k` (`ring.length ≥ 4`) reduces
`vkPolyRingArea2 pts ring` by exactly `vkPolyOrient2d (ring[k-1]) (ring[k]) (ring[k+1])`. -/
public theorem vkPoly_earRemove_preserves_area2 (pts : List VkPolyPt2Model)
    (ring : List Nat) (k : Nat) (hLen : 4 ≤ ring.length) (hk : k < ring.length) :
    let kp := if k = 0 then ring.length - 1 else k - 1
    let kn := if k + 1 = ring.length then 0 else k + 1
    vkPolyRingArea2 pts ring =
      vkPolyRingArea2 pts (vkPolyRemoveAt ring k) +
      vkPolyOrient2d (pts.getD (ring.getD kp 0) default)
                     (pts.getD (ring.getD k 0) default)
                     (pts.getD (ring.getD kn 0) default) := by
  dsimp only [vkPolyRemoveAt]
  by_cases hk0 : k = 0
  · subst hk0
    cases ring with
    | nil => simp at hLen
    | cons r0 rs =>
      cases rs with
      | nil => simp at hLen
      | cons r1 rs' =>
        cases rs' with
        | nil => simp at hLen
        | cons r2 rs'' =>
          have hne1 : r1 :: r2 :: rs'' ≠ [] := List.cons_ne_nil _ _
          have hne2 : r2 :: rs'' ≠ [] := List.cons_ne_nil _ _
          have hNotEnd : ¬ (0 + 1 = (r0 :: r1 :: r2 :: rs'').length) := by simp
          have hL : (r0 :: r1 :: r2 :: rs'').length - 1 = rs''.length + 2 := by simp
          simp only [↓reduceIte, hNotEnd, hL, List.take_zero, List.nil_append, List.drop_succ_cons,
            List.drop_zero]
          rw [vkPoly_ringArea2_eq_path pts r0 (r1 :: r2 :: rs'') hne1,
              vkPoly_ringArea2_eq_path pts r1 (r2 :: rs'') hne2]
          simp only [vkPolyPathArea2, List.getLast_cons hne2]
          have hLastIdx : (r0 :: r1 :: r2 :: rs'').getD (rs''.length + 2) 0 =
              (r2 :: rs'').getLast hne2 := by
            rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simp), Option.getD_some]
            simp
          have hG0 : (r0 :: r1 :: r2 :: rs'').getD 0 0 = r0 := rfl
          have hG1 : (r0 :: r1 :: r2 :: rs'').getD 1 0 = r1 := rfl
          rw [hLastIdx, hG0, hG1]
          have hTri := vkPoly_shoelace_tri_eq_orient2d
            (pts.getD ((r2 :: rs'').getLast hne2) default)
            (pts.getD r0 default) (pts.getD r1 default)
          omega
  · have hPreNe : ring.take k ≠ [] := by
      intro h; have hL := congrArg List.length h
      simp only [List.length_take, List.length_nil] at hL; omega
    have hBk : ring.drop k = ring.getD k 0 :: ring.drop (k + 1) := by
      rw [vk_list_drop_eq_cons ring hk]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hPreLast : (ring.take k).getLast hPreNe = ring.getD (k - 1) 0 := by
      rw [List.getLast_eq_getElem, List.getElem_take, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      congr 1; simp; omega
    have hRingSplit : ring = ring.take k ++ (ring.getD k 0 :: ring.drop (k + 1)) := by
      rw [← hBk, List.take_append_drop]
    cases hPre : ring.take k with
    | nil => exact False.elim (hPreNe hPre)
    | cons p0 ps =>
      have hPreLast' : (p0 :: ps).getLast (List.cons_ne_nil _ _) = ring.getD (k - 1) 0 := by
        simpa [hPre] using hPreLast
      cases hSuf : ring.drop (k + 1) with
      | nil =>
        have hEnd : k + 1 = ring.length := by
          have hL := congrArg List.length hSuf
          simp only [List.length_drop, List.length_nil] at hL; omega
        have hPsNe : ps ≠ [] := by
          intro h; rw [hPre, h, hSuf] at hRingSplit
          have hL := congrArg List.length hRingSplit
          simp at hL; omega
        have hRing0 : ring.getD 0 0 = p0 := by
          rw [hRingSplit, hPre]; rfl
        have hRm : p0 :: ps ++ [] = p0 :: ps := by simp
        let bk : Nat := ring.getD k 0
        have hEqRing : ring = p0 :: (ps ++ [bk]) := by
          rw [hRingSplit, hPre, hSuf]; simp [bk]
        simp only [hk0, hEnd, ↓reduceIte, hRing0]
        have hLhsE : vkPolyRingArea2 pts ring =
            vkPolyPathArea2 pts (p0 :: (ps ++ [bk])) +
            vkPolyShoelaceEdge (pts.getD ((ps ++ [bk]).getLast (by simp)) default)
              (pts.getD p0 default) :=
          (congrArg (vkPolyRingArea2 pts) hEqRing).trans
            (vkPoly_ringArea2_eq_path pts p0 (ps ++ [bk]) (by simp))
        have hRhsE : vkPolyRingArea2 pts (p0 :: ps ++ []) =
            vkPolyPathArea2 pts (p0 :: ps) +
            vkPolyShoelaceEdge (pts.getD (ps.getLast hPsNe) default) (pts.getD p0 default) := by
          rw [hRm, vkPoly_ringArea2_eq_path pts p0 ps hPsNe]
        rw [hLhsE, hRhsE]
        have hPA := vkPoly_pathArea2_append pts (p0 :: ps) [bk]
          (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        simp only [List.cons_append, List.head_cons] at hPA
        rw [hPA, hPreLast']
        have hLast1 : (ps ++ [bk]).getLast (by simp) = bk := by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
        have hLast2 : ps.getLast hPsNe = ring.getD (k - 1) 0 := by
          simpa [List.getLast_cons hPsNe] using hPreLast'
        rw [hLast1, hLast2]
        simp only [vkPolyPathArea2]
        have hTri := vkPoly_shoelace_tri_eq_orient2d
          (pts.getD (ring.getD (k - 1) 0) default)
          (pts.getD bk default) (pts.getD p0 default)
        change _ = _ + vkPolyOrient2d (pts.getD (ring.getD (k - 1) 0) default)
          (pts.getD bk default) (pts.getD p0 default)
        omega
      | cons s0 ss =>
        have hNotEnd : ¬ (k + 1 = ring.length) := by
          intro h; have hL := congrArg List.length hSuf
          simp only [List.length_drop, List.length_cons] at hL; omega
        have hKn : ring.getD (k + 1) 0 = s0 := by
          have hDrop := congrArg (fun l => l.head?) hSuf
          rw [List.head?_drop, List.getElem?_eq_getElem (by omega)] at hDrop
          simp only [List.head?_cons, Option.some.injEq] at hDrop
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
              hDrop]
        have hSufNe : s0 :: ss ≠ [] := List.cons_ne_nil _ _
        have hRm : p0 :: ps ++ s0 :: ss = p0 :: (ps ++ s0 :: ss) := rfl
        let bk : Nat := ring.getD k 0
        have hEqRing : ring = p0 :: (ps ++ (bk :: s0 :: ss)) := by
          rw [hRingSplit, hPre, hSuf]; simp [bk]
        simp only [hk0, hNotEnd, ↓reduceIte, hKn]
        have hLhsE : vkPolyRingArea2 pts ring =
            vkPolyPathArea2 pts (p0 :: (ps ++ (bk :: s0 :: ss))) +
            vkPolyShoelaceEdge
              (pts.getD ((ps ++ (bk :: s0 :: ss)).getLast (by simp)) default)
              (pts.getD p0 default) :=
          (congrArg (vkPolyRingArea2 pts) hEqRing).trans
            (vkPoly_ringArea2_eq_path pts p0 (ps ++ (bk :: s0 :: ss)) (by simp))
        have hRhsE : vkPolyRingArea2 pts (p0 :: ps ++ s0 :: ss) =
            vkPolyPathArea2 pts (p0 :: (ps ++ s0 :: ss)) +
            vkPolyShoelaceEdge
              (pts.getD ((ps ++ s0 :: ss).getLast (by simp)) default) (pts.getD p0 default) := by
          rw [hRm, vkPoly_ringArea2_eq_path pts p0 (ps ++ s0 :: ss) (by simp)]
        rw [hLhsE, hRhsE]
        have hPA1 := vkPoly_pathArea2_append pts (p0 :: ps) (bk :: s0 :: ss)
          (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        have hPA2 := vkPoly_pathArea2_append pts (p0 :: ps) (s0 :: ss)
          (List.cons_ne_nil _ _) hSufNe
        simp only [List.cons_append, List.head_cons] at hPA1 hPA2
        rw [hPA1, hPA2, hPreLast']
        have hLast1 : (ps ++ (bk :: s0 :: ss)).getLast (by simp) =
            (s0 :: ss).getLast hSufNe := by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hSufNe]
        have hLast2 : (ps ++ s0 :: ss).getLast (by simp) = (s0 :: ss).getLast hSufNe :=
          List.getLast_append_of_ne_nil _ hSufNe
        rw [hLast1, hLast2]
        simp only [vkPolyPathArea2]
        have hTri := vkPoly_shoelace_tri_eq_orient2d
          (pts.getD (ring.getD (k - 1) 0) default)
          (pts.getD bk default) (pts.getD s0 default)
        change _ = _ + vkPolyOrient2d (pts.getD (ring.getD (k - 1) 0) default)
          (pts.getD bk default) (pts.getD s0 default)
        omega

/-- **Theorem 3 (`vkPoly_earclip_preserves_area_and_pos`)**: passing `VkPolyEarClipOk`
guarantees every emitted triangle has strictly positive exact `orient2d > 0`, triangle count
equals `pts.length + 2 * (loops.length - 1) - 2`, and total signed triangle area equals exact
`Area2(outer) + ∑ Area2(hole_k)`. -/
public theorem vkPoly_earclip_preserves_area_and_pos {pts : List VkPolyPt2Model}
    {loops : List VkPolyLoop2Model} {tris : List VkPolyTri2Model} {totalArea2 : Int}
    (hok : VkPolyEarClipOk pts loops tris totalArea2) :
    tris.length = pts.length + 2 * (loops.length - 1) - 2 ∧
    (∀ t ∈ tris,
      0 < vkPolyOrient2d (pts.getD t.i0 default) (pts.getD t.i1 default)
                         (pts.getD t.i2 default)) ∧
    vkPolyTrisArea2 pts tris = vkPolyLoopsTotalArea2 pts loops := by
  rcases hok with ⟨hLen, hPos, hEq1, hEq2⟩
  exact ⟨hLen, fun t ht => (hPos t ht).2.2.2, by omega⟩

/-! ## 5. Exact Green-Gauss `6 * Vol` & Shell-to-BSP Soundness (`vkPoly_shell_to_bsp_sound`) -/

/-- Overflow bound on one 3×3 tetrahedral determinant (`|det| ≤ 6 * 2^54`). -/
public theorem vkPoly_det3Int_bounds {a b c : Pt3Int}
    (ha : a.Bounded) (hb : b.Bounded) (hc : c.Bounded) :
    -(6 * 2 ^ 54 : Int) ≤ vkPolyDet3Int a b c ∧ vkPolyDet3Int a b c ≤ 6 * 2 ^ 54 := by
  unfold vkPolyDet3Int
  rcases ha with ⟨ax0, ax1, ay0, ay1, az0, az1⟩
  rcases hb with ⟨bx0, bx1, by0, by1, bz0, bz1⟩
  rcases hc with ⟨cx0, cx1, cy0, cy1, cz0, cz1⟩
  unfold bsp3dCoordBound at *
  have hb1 := vk_int_mul_abs_bound (A := 262144) (B := 262144) by0 by1 cz0 cz1
  have hb2 := vk_int_mul_abs_bound (A := 262144) (B := 262144) bz0 bz1 cy0 cy1
  have hb3 := vk_int_mul_abs_bound (A := 262144) (B := 262144) bx0 bx1 cz0 cz1
  have hb4 := vk_int_mul_abs_bound (A := 262144) (B := 262144) bz0 bz1 cx0 cx1
  have hb5 := vk_int_mul_abs_bound (A := 262144) (B := 262144) bx0 bx1 cy0 cy1
  have hb6 := vk_int_mul_abs_bound (A := 262144) (B := 262144) by0 by1 cx0 cx1
  have t1 := vk_int_mul_abs_bound (A := 262144) (B := 2 * 262144 * 262144) ax0 ax1
    (by omega : -(2 * 262144 * 262144 : Int) ≤ b.y * c.z - b.z * c.y) (by omega)
  have t2 := vk_int_mul_abs_bound (A := 262144) (B := 2 * 262144 * 262144) ay0 ay1
    (by omega : -(2 * 262144 * 262144 : Int) ≤ b.x * c.z - b.z * c.x) (by omega)
  have t3 := vk_int_mul_abs_bound (A := 262144) (B := 2 * 262144 * 262144) az0 az1
    (by omega : -(2 * 262144 * 262144 : Int) ≤ b.x * c.y - b.y * c.x) (by omega)
  omega

/-- **Theorem 4 (`vkPoly_shell_to_bsp_sound`)**: passing `VkPolyShellBspOk` guarantees strictly
positive Green-Gauss volume `6*Vol > 0`, well-formed flat `Bsp3D` tree (`Bsp3DFlatWf`), exact
exterior-infinity `(+∞, +∞², +∞³)` reaching `OUT (0)`, every face on its plane with `sn=1, sp=0`,
AND exact full-`ℝ³` `SetEq3` equivalence to the convex half-space polyhedron `HspaceClosedSet3`! -/
public theorem vkPoly_shell_to_bsp_sound {sh : VkPolyShellModel} {nodes : List Bsp3DNodeModel}
    (hok : VkPolyShellBspOk sh nodes) :
    0 < vkPolyShellSignedVol6 sh ∧
    Bsp3DFlatWf nodes ∧
    vkPolyBspEvalInf nodes = 0 ∧
    VkPolyShellFacesPlanar sh ∧
    (∀ (f : Nat) (_ : f < sh.faces.length),
      let pl := (sh.surfs.getD (sh.faces.getD f default).surfId default).toPlane3D
      ∃ (px py pz : Int),
        pl.a * px + pl.b * py + pl.c * pz + pl.d * 3 = 0 ∧
        vkPolyBspEvalFaceSide nodes ⟨px, py, pz, 3, pl.a, pl.b, pl.c, -1⟩ = 1 ∧
        vkPolyBspEvalFaceSide nodes ⟨px, py, pz, 3, pl.a, pl.b, pl.c, 1⟩ = 0) ∧
    (VkPolyShellConvex sh →
      (∃ w : Pt3Real, HspaceOpenSet3 (vkPolyShellPlanes sh) w) →
      SetEq3 (flatToBspTree nodes 0).toSet3 (HspaceClosedSet3 (vkPolyShellPlanes sh))) := by
  rcases hok with ⟨hGrid, hVol, hPlanar, hWf, hInf, hSides, hConv⟩
  refine ⟨hVol, hWf, hInf, hPlanar, hSides, fun hC hSlater => ?_⟩
  rw [hConv hC]
  rcases hGrid with ⟨hShWf, _, _, hAllPl⟩
  unfold VkPolyShellWf at hShWf
  obtain ⟨_, hSL, hFL, _, _, _, _, _, _, hFPos, hFMax, _, _, _, _, _, _, _, _, _,
    _, hSurfs, hFaces, _, _⟩ := hShWf
  have hPos : 0 < (vkPolyShellPlanes sh).length := by
    unfold vkPolyShellPlanes; simp; omega
  have hMax : (vkPolyShellPlanes sh).length ≤ minkpMaxPlanes := by
    unfold vkPolyShellPlanes minkpMaxPlanes vkPolyMaxCount at *; simp; omega
  have hBnd : ∀ (i : Nat) (hi : i < (vkPolyShellPlanes sh).length),
      ((vkPolyShellPlanes sh)[i]'hi).Bounded := by
    intro i hi
    have hiF : i < sh.faces.length := by unfold vkPolyShellPlanes at hi; simp at hi; exact hi
    have hEq : (vkPolyShellPlanes sh)[i]'hi =
        (sh.surfs.getD (sh.faces[i]'hiF).surfId default).toPlane3D := by
      simp [vkPolyShellPlanes]
    rw [hEq]
    have hSurfKind := hAllPl i hiF
    have hFSpec := hFaces i hiF
    have hSidLt : (sh.faces[i]'hiF).surfId < sh.surfs.length := by omega
    have hSfGet : sh.surfs.getD (sh.faces[i]'hiF).surfId default =
        sh.surfs[(sh.faces[i]'hiF).surfId]'hSidLt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSidLt, Option.getD_some]
    rw [hSfGet] at hSurfKind ⊢
    have hSfWf := hSurfs (sh.faces[i]'hiF).surfId hSidLt
    have hPlBnd := hSfWf.2.2.2.2.2 hSurfKind
    unfold VkPolySurfModel.toPlane3D Plane3D.Bounded Plane3D.NonZero
    unfold bsp3dCoordBound bsp3dPlaneDBound
    unfold vkPolyCoordBound vkPolyPlaneDBound at hPlBnd
    split
    · dsimp only
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
      rcases hPlBnd.2.2.2.2.2.2.1 with h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
    · dsimp only
      exact ⟨hPlBnd.1, hPlBnd.2.1, hPlBnd.2.2.1, hPlBnd.2.2.2.1, hPlBnd.2.2.2.2.1,
        hPlBnd.2.2.2.2.2.1, hPlBnd.2.2.2.2.2.2.2.1, hPlBnd.2.2.2.2.2.2.2.2,
        hPlBnd.2.2.2.2.2.2.1⟩
  exact (minkp_hspace_bsp_toSet3 hPos hMax hBnd hSlater).2

/-! ## 6. Exact 3×3 Cramer Incidence & Convex Half-Space Materializer Soundness -/

/-- Overflow bound on `vkPolyCramerDet` (`|det| ≤ 6 * 2^48 < 2^51 << 2^63`). -/
public theorem vkPoly_cramer_det_bounds {p1 p2 p3 : Plane3D}
    (h1 : VkPolyHspaceBounded p1) (h2 : VkPolyHspaceBounded p2) (h3 : VkPolyHspaceBounded p3) :
    -(6 * 2 ^ 48 : Int) ≤ vkPolyCramerDet p1 p2 p3 ∧ vkPolyCramerDet p1 p2 p3 ≤ 6 * 2 ^ 48 := by
  unfold vkPolyCramerDet
  rcases h1 with ⟨a10, a11, b10, b11, c10, c11, _, _, _⟩
  rcases h2 with ⟨a20, a21, b20, b21, c20, c21, _, _, _⟩
  rcases h3 with ⟨a30, a31, b30, b31, c30, c31, _, _, _⟩
  unfold vkPolyHspaceNBound at *
  have hb1 := vk_int_mul_abs_bound (A := 65536) (B := 65536) b20 b21 c30 c31
  have hb2 := vk_int_mul_abs_bound (A := 65536) (B := 65536) b30 b31 c20 c21
  have hb3 := vk_int_mul_abs_bound (A := 65536) (B := 65536) a20 a21 c30 c31
  have hb4 := vk_int_mul_abs_bound (A := 65536) (B := 65536) a30 a31 c20 c21
  have hb5 := vk_int_mul_abs_bound (A := 65536) (B := 65536) a20 a21 b30 b31
  have hb6 := vk_int_mul_abs_bound (A := 65536) (B := 65536) a30 a31 b20 b21
  have t1 := vk_int_mul_abs_bound (A := 65536) (B := 2 * 65536 * 65536) a10 a11
    (by omega : -(2 * 65536 * 65536 : Int) ≤ p2.b * p3.c - p3.b * p2.c) (by omega)
  have t2 := vk_int_mul_abs_bound (A := 65536) (B := 2 * 65536 * 65536) b10 b11
    (by omega : -(2 * 65536 * 65536 : Int) ≤ p2.a * p3.c - p3.a * p2.c) (by omega)
  have t3 := vk_int_mul_abs_bound (A := 65536) (B := 2 * 65536 * 65536) c10 c11
    (by omega : -(2 * 65536 * 65536 : Int) ≤ p2.a * p3.b - p3.a * p2.b) (by omega)
  omega

/-- Overflow bound on `vkPolyCramerNumX/Y/Z` (`|nx,ny,nz| ≤ 6 * 2^64 < 2^67 << 2^127`). -/
public theorem vkPoly_cramer_num_bounds {p1 p2 p3 : Plane3D}
    (h1 : VkPolyHspaceBounded p1) (h2 : VkPolyHspaceBounded p2) (h3 : VkPolyHspaceBounded p3) :
    -(6 * 2 ^ 64 : Int) ≤ vkPolyCramerNumX p1 p2 p3 ∧ vkPolyCramerNumX p1 p2 p3 ≤ 6 * 2 ^ 64 ∧
    -(6 * 2 ^ 64 : Int) ≤ vkPolyCramerNumY p1 p2 p3 ∧ vkPolyCramerNumY p1 p2 p3 ≤ 6 * 2 ^ 64 ∧
    -(6 * 2 ^ 64 : Int) ≤ vkPolyCramerNumZ p1 p2 p3 ∧ vkPolyCramerNumZ p1 p2 p3 ≤ 6 * 2 ^ 64 := by
  unfold vkPolyCramerNumX vkPolyCramerNumY vkPolyCramerNumZ
  rcases h1 with ⟨a10, a11, b10, b11, c10, c11, _, d10, d11⟩
  rcases h2 with ⟨a20, a21, b20, b21, c20, c21, _, d20, d21⟩
  rcases h3 with ⟨a30, a31, b30, b31, c30, c31, _, d30, d31⟩
  unfold vkPolyHspaceNBound vkPolyHspaceDBound at *
  have mkMin : ∀ {u1 v1 u2 v2 : Int},
      -65536 ≤ u1 → u1 ≤ 65536 → -65536 ≤ v1 → v1 ≤ 65536 →
      -65536 ≤ u2 → u2 ≤ 65536 → -65536 ≤ v2 → v2 ≤ 65536 →
      -(2 * 2 ^ 32 : Int) ≤ u1 * v2 - u2 * v1 ∧ u1 * v2 - u2 * v1 ≤ 2 * 2 ^ 32 := by
    intro u1 v1 u2 v2 hu10 hu11 hv10 hv11 hu20 hu21 hv20 hv21
    have q1 := vk_int_mul_abs_bound (A := 65536) (B := 65536) hu10 hu11 hv20 hv21
    have q2 := vk_int_mul_abs_bound (A := 65536) (B := 65536) hu20 hu21 hv10 hv11
    omega
  have mkTerm : ∀ {d m : Int},
      -4294967296 ≤ d → d ≤ 4294967296 → -(2 * 2 ^ 32 : Int) ≤ m → m ≤ 2 * 2 ^ 32 →
      -(2 * 2 ^ 64 : Int) ≤ d * m ∧ d * m ≤ 2 * 2 ^ 64 := by
    intro d m hd0 hd1 hm0 hm1
    have q := vk_int_mul_abs_bound (A := 4294967296) (B := 2 * 2 ^ 32) hd0 hd1 hm0 hm1
    omega
  have m23_bc := mkMin b20 b21 c20 c21 b30 b31 c30 c31
  have m13_bc := mkMin b10 b11 c10 c11 b30 b31 c30 c31
  have m12_bc := mkMin b10 b11 c10 c11 b20 b21 c20 c21
  have m23_ac := mkMin a20 a21 c20 c21 a30 a31 c30 c31
  have m13_ac := mkMin a10 a11 c10 c11 a30 a31 c30 c31
  have m12_ac := mkMin a10 a11 c10 c11 a20 a21 c20 c21
  have m23_ab := mkMin a20 a21 b20 b21 a30 a31 b30 b31
  have m13_ab := mkMin a10 a11 b10 b11 a30 a31 b30 b31
  have m12_ab := mkMin a10 a11 b10 b11 a20 a21 b20 b21
  have hxEq : (-p1.d) * (p2.b * p3.c - p3.b * p2.c) -
      p1.b * ((-p2.d) * p3.c - (-p3.d) * p2.c) +
      p1.c * ((-p2.d) * p3.b - (-p3.d) * p2.b) =
      (-p1.d) * (p2.b * p3.c - p3.b * p2.c) +
      p2.d * (p1.b * p3.c - p3.b * p1.c) -
      p3.d * (p1.b * p2.c - p2.b * p1.c) := by grind
  have hyEq : p1.a * ((-p2.d) * p3.c - (-p3.d) * p2.c) -
      (-p1.d) * (p2.a * p3.c - p3.a * p2.c) +
      p1.c * (p2.a * (-p3.d) - p3.a * (-p2.d)) =
      p1.d * (p2.a * p3.c - p3.a * p2.c) -
      p2.d * (p1.a * p3.c - p3.a * p1.c) +
      p3.d * (p1.a * p2.c - p2.a * p1.c) := by grind
  have hzEq : p1.a * (p2.b * (-p3.d) - p3.b * (-p2.d)) -
      p1.b * (p2.a * (-p3.d) - p3.a * (-p2.d)) +
      (-p1.d) * (p2.a * p3.b - p3.a * p2.b) =
      (-p1.d) * (p2.a * p3.b - p3.a * p2.b) +
      p2.d * (p1.a * p3.b - p3.a * p1.b) -
      p3.d * (p1.a * p2.b - p2.a * p1.b) := by grind
  rw [hxEq, hyEq, hzEq]
  have tx1 := mkTerm (by omega : -4294967296 ≤ -p1.d) (by omega) m23_bc.1 m23_bc.2
  have tx2 := mkTerm d20 d21 m13_bc.1 m13_bc.2
  have tx3 := mkTerm d30 d31 m12_bc.1 m12_bc.2
  have ty1 := mkTerm d10 d11 m23_ac.1 m23_ac.2
  have ty2 := mkTerm d20 d21 m13_ac.1 m13_ac.2
  have ty3 := mkTerm d30 d31 m12_ac.1 m12_ac.2
  have tz1 := mkTerm (by omega : -4294967296 ≤ -p1.d) (by omega) m23_ab.1 m23_ab.2
  have tz2 := mkTerm d20 d21 m13_ab.1 m13_ab.2
  have tz3 := mkTerm d30 d31 m12_ab.1 m12_ab.2
  omega

/-- Exact algebraic 3×3 Cramer zero-incidence theorem in `ℤ`: `vkPolyCramerHomPt p1 p2 p3`
satisfies `eval = 0` identically on all three defining planes `p1`, `p2`, `p3`. -/
public theorem vkPoly_cramer_exact_incidence (p1 p2 p3 : Plane3D)
    (hDet : vkPolyCramerDet p1 p2 p3 ≠ 0) :
    let pt := vkPolyCramerHomPt p1 p2 p3
    0 < pt.w ∧
    evalHomPlaneInt pt (vkPolyPlaneToHom p1) = 0 ∧
    evalHomPlaneInt pt (vkPolyPlaneToHom p2) = 0 ∧
    evalHomPlaneInt pt (vkPolyPlaneToHom p3) = 0 := by
  unfold vkPolyCramerHomPt evalHomPlaneInt vkPolyPlaneToHom
  dsimp only
  by_cases hneg : vkPolyCramerDet p1 p2 p3 < 0
  · simp only [hneg, ↓reduceIte]
    unfold vkPolyCramerDet at hDet hneg
    unfold vkPolyCramerDet vkPolyCramerNumX vkPolyCramerNumY vkPolyCramerNumZ
    refine ⟨by omega, by grind, by grind, by grind⟩
  · simp only [hneg, ↓reduceIte]
    unfold vkPolyCramerDet at hDet hneg
    unfold vkPolyCramerDet vkPolyCramerNumX vkPolyCramerNumY vkPolyCramerNumZ
    refine ⟨by omega, by grind, by grind, by grind⟩

/-- Exact bridge between homogeneous integer plane evaluation and `CReal³` `evalPlaneReal`. -/
public theorem vkPoly_evalPlaneReal_homPt (p : HomPt3) (pl : Plane3D) (hp : 0 < p.w) :
    evalPlaneReal (homPtToPt3 p) pl =
      CReal.ofRat (evalHomPlaneInt p (vkPolyPlaneToHom pl) : Rat) /
      CReal.ofRat (p.w : Rat) := by
  unfold evalPlaneReal homPtToPt3 evalHomPlaneInt vkPolyPlaneToHom
  dsimp only
  have hw0 : CReal.ofRat (p.w : Rat) ≠ 0 := vk_ofRat_int_ne_zero (by omega)
  rw [vk_ofRat_int_add, vk_ofRat_int_add, vk_ofRat_int_add,
      vk_ofRat_int_mul, vk_ofRat_int_mul, vk_ofRat_int_mul, vk_ofRat_int_mul]
  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
  rw [CReal.add_mul, CReal.add_mul, CReal.add_mul]
  rw [← CReal.mul_assoc, ← CReal.mul_assoc, ← CReal.mul_assoc,
      CReal.mul_assoc (CReal.ofRat (pl.d : Rat)), CReal.mul_inv_cancel hw0, CReal.mul_one]

/-- Projectively equal positive-denominator `HomPt3` denote the exact same `CReal³` point. -/
public theorem vkPoly_homPtEq_toPt3 {p q : HomPt3} (hp : 0 < p.w) (hq : 0 < q.w)
    (heq : homPtEq p q = true) :
    homPtToPt3 p = homPtToPt3 q :=
  (homPtEq_iff_homPtToPt3_eq p q hp hq).mp heq

/-- **Theorem 5 (`vkPoly_materialize_hspaces_sound_set3`)**: passing `VkPolyMatHspacesOk`
guarantees that the emitted shell is closed 2-manifold watertight (`VkPolyShellWf`) AND EVERY
materialized vertex `v` satisfies exact `CReal³` containment in ALL `k` half-spaces
(`VkPolyInHspacePoly planes`) AND exact `CReal³` zero-incidence on its 3 non-singular Cramer
defining planes (`det ≠ 0`)! -/
public theorem vkPoly_materialize_hspaces_sound_set3 {planes : List Plane3D}
    {sh : VkPolyShellModel} (hok : VkPolyMatHspacesOk planes sh) :
    VkPolyShellWf sh ∧
    ∀ (v : Nat) (hv : v < sh.verts.length),
      let p3 := homPtToPt3 (sh.verts[v]'hv).toHomPt3
      VkPolyInHspacePoly planes p3 ∧
      ∃ i j l : Nat, i < j ∧ j < l ∧ l < planes.length ∧
        vkPolyCramerDet (planes.getD i default) (planes.getD j default)
          (planes.getD l default) ≠ 0 ∧
        evalPlaneReal p3 (planes.getD i default) = (0 : CReal) ∧
        evalPlaneReal p3 (planes.getD j default) = (0 : CReal) ∧
        evalPlaneReal p3 (planes.getD l default) = (0 : CReal) := by
  rcases hok with ⟨hWf, _, _, _, hVertWits⟩
  refine ⟨hWf, fun v hv => ?_⟩
  rcases hVertWits v hv with ⟨hwPos, ⟨i, j, l, hij, hjl, hl, hDet, hEq⟩, hFeas⟩
  have hInc := vkPoly_cramer_exact_incidence
    (planes.getD i default) (planes.getD j default) (planes.getD l default) hDet
  have hPtEq := vkPoly_homPtEq_toPt3 hwPos hInc.1 hEq
  refine ⟨?_, i, j, l, hij, hjl, hl, hDet, ?_, ?_, ?_⟩
  · intro pl hpl
    obtain ⟨m, hm, hEqPl⟩ := List.getElem_of_mem hpl
    have hGetM : planes.getD m default = pl := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some, hEqPl]
    rw [vkPoly_evalPlaneReal_homPt _ _ hwPos]
    apply vk_div_le_zero_of_le_pos
    · exact vk_ofRat_int_le_zero (hGetM ▸ hFeas m hm)
    · dsimp only [VkPolyVertModel.toHomPt3]; exact vk_ofRat_int_nonneg (by omega)
    · dsimp only [VkPolyVertModel.toHomPt3]; exact vk_ofRat_int_ne_zero (by omega)
  · rw [hPtEq, vkPoly_evalPlaneReal_homPt _ _ hInc.1, hInc.2.1]; exact vk_div_zero
  · rw [hPtEq, vkPoly_evalPlaneReal_homPt _ _ hInc.1, hInc.2.2.1]; exact vk_div_zero
  · rw [hPtEq, vkPoly_evalPlaneReal_homPt _ _ hInc.1, hInc.2.2.2]; exact vk_div_zero

/-! ## 7. End-to-End Compositional Stage V1 Soundness -/

/-- **Theorem 6 (`vkPoly_v1_pipeline_compositional_sound_set3`)**: arch-independent Stage V1a
compositional soundness theorem uniting the four formally linked polyhedral glue stages
(`ProfileProd` extrude conversion, `bridge_and_earclip_face`, `materialize_hspaces`, and
`shell_to_bsp` + `PolyBoolTotal` `bspApplyOp`):
* `ProfileProd` extrude -> `vkPolyOfProfExtrude` produces a closed 2-manifold `VkPolyShellWf`
  shell;
* `VKernelPoly.bridge_and_earclip_face` (`VkPolyEarClipOk`) emits strictly positive triangles
  conserving exact signed area (`vkPolyTrisArea2 = vkPolyLoopsTotalArea2`);
* `VKernelPoly.materialize_hspaces` (`VkPolyMatHspacesOk`) yields a watertight `VkPolyShellWf`
  shell whose every vertex lies in exact `CReal³` `VkPolyInHspacePoly hPlanes`;
* `VKernelPoly.shell_to_bsp` (`VkPolyShellBspOk`) + `PolyBoolTotal` (`bspApplyOp`) certifies
  `6 * Vol > 0` and `evalInf = 0` on both operands and preserves exact Requicha `SetEq3` for
  `UNION` / `INTER` / `DIFF`.
(`XformProd`, `MinkowskiProd`, `StepExport v2`, and `StepVerify` carry their own standalone
soundness theorems in their respective `*Math.lean` / `*Wp.lean` modules.) -/
public theorem vkPoly_v1_pipeline_compositional_sound_set3
    {pLoops : List VkPolyProfLoopModel} {mSegs : Nat}
    {pVerts : List VkPolyVertModel} {pSurfs : List VkPolyProfSurfModel}
    {pFaces : List VkPolyProfFaceModel} {pHes : List VkPolyProfHeModel}
    (hProf : VkPolyProfExtrudeValid pLoops mSegs pVerts pSurfs pFaces pHes)
    {ePts : List VkPolyPt2Model} {eLoops : List VkPolyLoop2Model}
    {eTris : List VkPolyTri2Model} {eArea2 : Int}
    (hEar : VkPolyEarClipOk ePts eLoops eTris eArea2)
    {hPlanes : List Plane3D} {mSh : VkPolyShellModel}
    (hMat : VkPolyMatHspacesOk hPlanes mSh)
    {shA shB : VkPolyShellModel} {nA nB : List Bsp3DNodeModel} (op : BoolOp)
    (hBspA : VkPolyShellBspOk shA nA) (hBspB : VkPolyShellBspOk shB nB) :
    VkPolyShellWf (vkPolyOfProfExtrude pLoops mSegs pVerts pSurfs pFaces pHes) ∧
    (∀ t ∈ eTris,
      0 < vkPolyOrient2d (ePts.getD t.i0 default) (ePts.getD t.i1 default)
                         (ePts.getD t.i2 default)) ∧
    vkPolyTrisArea2 ePts eTris = vkPolyLoopsTotalArea2 ePts eLoops ∧
    VkPolyShellWf mSh ∧
    (∀ (v : Nat) (hv : v < mSh.verts.length),
      VkPolyInHspacePoly hPlanes (homPtToPt3 (mSh.verts[v]'hv).toHomPt3)) ∧
    0 < vkPolyShellSignedVol6 shA ∧ 0 < vkPolyShellSignedVol6 shB ∧
    vkPolyBspEvalInf nA = 0 ∧ vkPolyBspEvalInf nB = 0 ∧
    SetEq3 (bspApplyOp op (flatToBspTree nA 0) (flatToBspTree nB 0)).toSet3
           (RegOp op (flatToBspTree nA 0).toSet3 (flatToBspTree nB 0).toSet3) := by
  have hProfWf := vkPoly_from_profile_prod_watertight hProf
  have hEarOk := vkPoly_earclip_preserves_area_and_pos hEar
  have hMatOk := vkPoly_materialize_hspaces_sound_set3 hMat
  have hAOk := vkPoly_shell_to_bsp_sound hBspA
  have hBOk := vkPoly_shell_to_bsp_sound hBspB
  have hAllNzA : (flatToBspTree nA 0).AllNonZero := flatToBspTree_allNonZero hAOk.2.1 hAOk.2.1.1
  have hAllNzB : (flatToBspTree nB 0).AllNonZero := flatToBspTree_allNonZero hBOk.2.1 hBOk.2.1.1
  have hBoolSet3 := bspApplyOp_toSet3 op hAllNzA hAllNzB
  exact ⟨hProfWf, hEarOk.2.1, hEarOk.2.2, hMatOk.1,
    fun v hv => (hMatOk.2 v hv).1,
    hAOk.1, hBOk.1, hAOk.2.2.1, hBOk.2.2.1, hBoolSet3⟩

#assert_std3 vkPoly_umul64_hi_exact
#assert_std3 vkPoly_mul128_hi_hackers_delight
#assert_std3 vkPoly_mul_u64_i64_hi_hackers_delight
#assert_std3 vkPoly_mul128_reconstruct
#assert_std3 vkPoly_i128_add_carry_exact
#assert_std3 vkPoly_i128_neg_exact
#assert_std3 vkPoly_check_shell_wf_sound
#assert_std3 vkPolyProfHeWalk
#assert_std3 VkPolyProfExtrudeValid
#assert_std3 vkPoly_from_profile_prod_watertight
#assert_std3 vkPoly_orient2d_bounds
#assert_std3 vkPoly_shoelace_edge_antisymm
#assert_std3 vkPoly_shoelace_tri_eq_orient2d
#assert_std3 vkPoly_ringArea2_tri
#assert_std3 vkPoly_rotateList_preserves_ringArea2
#assert_std3 vkPoly_spliceHole_preserves_area2
#assert_std3 vkPoly_earRemove_preserves_area2
#assert_std3 vkPoly_earclip_preserves_area_and_pos
#assert_std3 vkPoly_det3Int_bounds
#assert_std3 vkPoly_shell_to_bsp_sound
#assert_std3 vkPoly_cramer_det_bounds
#assert_std3 vkPoly_cramer_num_bounds
#assert_std3 vkPoly_cramer_exact_incidence
#assert_std3 vkPoly_evalPlaneReal_homPt
#assert_std3 vkPoly_homPtEq_toPt3
#assert_std3 vkPoly_materialize_hspaces_sound_set3
#assert_std3 vkPoly_v1_pipeline_compositional_sound_set3

end LeanQbe.T.Examples.BRep.Proofs
