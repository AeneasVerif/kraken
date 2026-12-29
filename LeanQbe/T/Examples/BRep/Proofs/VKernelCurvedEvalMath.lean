/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCoreMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalArrMath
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
# Mathematical Correctness Theorems for Track C `NativeBRepVKernelCurvedEval`
  (`BRep/Proofs/VKernelCurvedEvalMath.lean`)

Zero-Mathlib, `<= std3`, `0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`:
1. Exact 128-bit arithmetic, constant-time 32-step `vkceIsqrt64` (`s^2 ≤ n < (s + 1)^2`),
   exact floor/ceil division bounds, and CCW angle antisymmetry (`vkceCmpAngle`).
2. `vkce_arrange_uv_2d_euler_and_loops`: exact twin involution, bijective `next`/`prev` cycles,
   exact doubled signed area identity (`2 * Area`), total-correctness completeness, and concrete
   planar rectangle + periodic cylinder-seam witnesses.
3. `vkce_uv_point_winding_exact`: exact 3-way winding classification, universal boundary-incidence
   equivalence, & universal ring-additivity plus concrete non-convex L-polygon & multi-hole
   annulus witnesses.
4. `vkce_ssi_chain_monotone_and_residual_sound`: exact `CReal³` 5-surface residual guarantee,
   strict parameter monotonicity, exact endpoint incidence, & cubic Bernstein convex-hull AABB
   enclosure (`∀ t ∈ [0, 1]`).
5. `vkce_vol_area_divergence_exact`, `vkce_vol_area_incremental_exact`, &
   `vkce_merge_shell_vol_bounds_sound`: exact 128-bit `6 * V = Σ det(v0, v1, v2)`, incremental
   batch composition & associativity, rigorous volume/area error enclosure `V_lo ≤ V_true ≤ V_hi`,
   and universal multi-shell `BREP_WITH_VOIDS` positivity + AABB enclosure with concrete cube &
   hollow-box witnesses.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `CReal` Algebra Helpers -/

private noncomputable def vkcePowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkcePowNC x n

private noncomputable def vkceZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkcePowNC x n
  | .negSucc n => (vkcePowNC x (n + 1))⁻¹

private theorem vkce_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem vkce_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vkce_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vkce_zpow_neg (a : CReal) (n : Int) :
    vkceZPowNC a (-n) = (vkceZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkce_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkce_inv_inv (vkcePowNC a (j + 1))).symm

private noncomputable local instance : Pow CReal Nat := ⟨vkcePowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkceZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkcePowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkcePowNC a n)
  zpow_neg := vkce_zpow_neg

private theorem vkce_intCast_le_iff {a b : Int} : (a : Rat) ≤ (b : Rat) ↔ a ≤ b := by
  have h : ∀ x : Int, ((x : Rat) : Rat) = Rat.ofInt x := fun _ => rfl
  rw [h, h]
  simp only [Rat.le_iff, Rat.ofInt_num, Rat.ofInt_den, Int.natCast_one, Int.mul_one]

private theorem vkce_intCast_lt_iff {a b : Int} : (a : Rat) < (b : Rat) ↔ a < b := by
  constructor
  · intro h
    have hle : a ≤ b := vkce_intCast_le_iff.mp (Rat.le_of_lt h)
    have hne : a ≠ b := fun heq => Rat.ne_of_lt h (by subst heq; rfl)
    omega
  · intro h
    exact Rat.lt_of_le_of_ne (vkce_intCast_le_iff.mpr (by omega))
      (fun heq => by have := Rat.intCast_inj.mp heq; omega)

/-! ## 1. Core Exact 128-Bit, `isqrt64`, Floor/Ceil Div, & Angle Order Lemmas -/

public theorem vkce_umul64_hi_exact (ua ub : Nat) (hua : ua < 2 ^ 64) (hub : ub < 2 ^ 64) :
    let a0 := ua % 2 ^ 32
    let a1 := ua / 2 ^ 32
    let b0 := ub % 2 ^ 32
    let b1 := ub / 2 ^ 32
    let p00 := a0 * b0
    let p01 := a0 * b1
    let p10 := a1 * b0
    let p11 := a1 * b1
    let mid := p00 / 2 ^ 32 + p01 % 2 ^ 32 + p10 % 2 ^ 32
    (p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32) = vkceUmul64Hi ua ub ∧
    p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32 < 2 ^ 64 :=
  vkcb_umul64_hi_exact ua ub hua hub

#assert_std3 vkce_umul64_hi_exact

public theorem vkce_mul128_hi_exact (a b : BitVec 64) :
    let hi0 : BitVec 64 := BitVec.ofNat 64 (vkceUmul64Hi a.toNat b.toNat)
    let hi1 : BitVec 64 := if a.slt 0#64 then hi0 - b else hi0
    let hi2 : BitVec 64 := if b.slt 0#64 then hi1 - a else hi1
    hi2 = BitVec.ofInt 64 (vkceMul128Hi a.toInt b.toInt) ∧
    vkceInI64 (vkceMul128Hi a.toInt b.toInt) :=
  vkcb_mul128_hi_exact a b

#assert_std3 vkce_mul128_hi_exact

public theorem vkce_cmp_mul128_exact (a b c d : BitVec 64) :
    let h1 := BitVec.ofInt 64 (vkceMul128Hi a.toInt b.toInt)
    let h2 := BitVec.ofInt 64 (vkceMul128Hi c.toInt d.toInt)
    let l1 := a * b
    let l2 := c * d
    (if h1.slt h2 then BitVec.ofInt 64 (-1)
     else if h2.slt h1 then 1#64
     else if l1 < l2 then BitVec.ofInt 64 (-1)
     else if l2 < l1 then 1#64
     else 0#64) =
      BitVec.ofInt 64 (vkceCmpMul128 a.toInt b.toInt c.toInt d.toInt) :=
  vkcb_cmp_mul128_exact a b c d

#assert_std3 vkce_cmp_mul128_exact

public theorem vkce_i128_val_ofInt {v : Int} (_hv : vkceInI128 v) :
    vkabI128Val (vkabI128OfInt v) = v := by
  unfold vkabI128Val vkabI128OfInt
  dsimp only
  have hNonneg : 0 ≤ v % (2 ^ 64 : Int) := Int.emod_nonneg v (by decide)
  have hToNat : ((v % (2 ^ 64 : Int)).toNat : Int) = v % (2 ^ 64 : Int) :=
    Int.toNat_of_nonneg hNonneg
  rw [hToNat]
  have hMod : (2 ^ 64 : Int) * (v / (2 ^ 64 : Int)) + v % (2 ^ 64 : Int) = v :=
    Int.mul_ediv_add_emod v (2 ^ 64 : Int)
  have hDiff : v - v % (2 ^ 64 : Int) = (v / (2 ^ 64 : Int)) * (2 ^ 64 : Int) := by omega
  rw [hDiff, Int.mul_ediv_cancel _ (by decide : (2 ^ 64 : Int) ≠ 0)]
  omega

#assert_std3 vkce_i128_val_ofInt

public theorem vkce_i128_ofInt_range {v : Int} (hv : vkceInI128 v) :
    (vkabI128OfInt v).lo < 2 ^ 64 ∧ vkceInI64 (vkabI128OfInt v).hi := by
  unfold vkabI128OfInt
  dsimp only
  have hModLt : v % (2 ^ 64 : Int) < (2 ^ 64 : Int) := Int.emod_lt_of_pos v (by decide)
  have hModGe : 0 ≤ v % (2 ^ 64 : Int) := Int.emod_nonneg v (by decide)
  have hToNat : ((v % (2 ^ 64 : Int)).toNat : Int) = v % (2 ^ 64 : Int) :=
    Int.toNat_of_nonneg hModGe
  have hDiv : (2 ^ 64 : Int) * (v / (2 ^ 64 : Int)) + v % (2 ^ 64 : Int) = v :=
    Int.mul_ediv_add_emod v (2 ^ 64 : Int)
  have hDiff : v - ((v % (2 ^ 64 : Int)).toNat : Int) = (v / (2 ^ 64 : Int)) * (2 ^ 64 : Int) := by
    rw [hToNat]; omega
  rw [hDiff, Int.mul_ediv_cancel _ (by decide : (2 ^ 64 : Int) ≠ 0)]
  have hv1 := hv.1; have hv2 := hv.2
  refine ⟨by omega, by omega, by omega⟩

#assert_std3 vkce_i128_ofInt_range

public theorem vkce_add_i128_exact (cur : VkabI128Model) (lo : BitVec 64) (hi : BitVec 64)
    (hLo : cur.lo < 2 ^ 64) (_hHi : vkceInI64 cur.hi)
    (_hSum : vkceInI128 (vkabI128Val cur + (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))) :
    let oldLo := BitVec.ofNat 64 cur.lo
    let newLo := oldLo + lo
    let carry : Int := if newLo.toNat < lo.toNat then 1 else 0
    let target :=
      vkabI128OfInt (vkabI128Val cur + (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))
    newLo = BitVec.ofNat 64 target.lo ∧
    BitVec.ofInt 64 cur.hi + hi + BitVec.ofInt 64 carry = BitVec.ofInt 64 target.hi := by
  dsimp only
  have hOld : (BitVec.ofNat 64 cur.lo).toNat = cur.lo := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLo]
  have hNew : (BitVec.ofNat 64 cur.lo + lo).toNat = (cur.lo + lo.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add, hOld]
  have hLoLt : lo.toNat < 2 ^ 64 := lo.isLt
  have hCarry : (if (BitVec.ofNat 64 cur.lo + lo).toNat < lo.toNat then (1 : Int) else 0) =
      Int.ofNat ((cur.lo + lo.toNat) / 2 ^ 64) := by
    rw [hNew]
    by_cases hWrap : cur.lo + lo.toNat < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hWrap, Nat.div_eq_of_lt hWrap]; simp
    · have hGe : 2 ^ 64 ≤ cur.lo + lo.toNat := by omega
      have hMod : (cur.lo + lo.toNat) % 2 ^ 64 = cur.lo + lo.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt (by omega)]
      have hDiv : (cur.lo + lo.toNat) / 2 ^ 64 = 1 := by
        have h1 := Nat.div_add_mod (cur.lo + lo.toNat) (2 ^ 64)
        omega
      rw [hMod, hDiv]; simp; omega
  have hNatDiv := Nat.div_add_mod (cur.lo + lo.toNat) (2 ^ 64)
  let qInt : Int := cur.hi + hi.toInt + Int.ofNat ((cur.lo + lo.toNat) / 2 ^ 64)
  let rNat : Nat := (cur.lo + lo.toNat) % 2 ^ 64
  have hrLt : rNat < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hVal : vkabI128Val cur + (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)) =
      qInt * (2 ^ 64 : Int) + Int.ofNat rNat := by
    unfold vkabI128Val
    have h1 : (2 ^ 64 : Int) * ((cur.lo + lo.toNat) / 2 ^ 64 : Nat) +
        ((cur.lo + lo.toNat) % 2 ^ 64 : Nat) = ((cur.lo + lo.toNat : Nat) : Int) := by
      exact_mod_cast hNatDiv
    dsimp only [qInt, rNat]; grind
  have hModEq : (qInt * (2 ^ 64 : Int) + Int.ofNat rNat) % (2 ^ 64 : Int) = Int.ofNat rNat := by
    rw [Int.add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg rNat) (Int.ofNat_lt.mpr hrLt)
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [hNew, BitVec.toNat_ofNat]
    unfold vkabI128OfInt; dsimp only
    rw [hVal, hModEq]
    change rNat = rNat % 2 ^ 64
    exact (Nat.mod_eq_of_lt hrLt).symm
  · have hHiEq : (vkabI128OfInt
        (vkabI128Val cur + (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))).hi = qInt := by
      unfold vkabI128OfInt; dsimp only
      rw [hVal, hModEq]
      have hSub : qInt * (2 ^ 64 : Int) + Int.ofNat rNat - ((Int.ofNat rNat).toNat : Int) =
          qInt * (2 ^ 64 : Int) := by simp
      rw [hSub, Int.mul_ediv_cancel _ (by decide : (2 ^ 64 : Int) ≠ 0)]
    rw [hCarry, hHiEq, ← BitVec.ofInt_toInt (x := hi), BitVec.ofInt_add, BitVec.ofInt_add]

#assert_std3 vkce_add_i128_exact

public theorem vkce_sub_i128_exact (cur : VkabI128Model) (lo : BitVec 64) (hi : BitVec 64)
    (hLo : cur.lo < 2 ^ 64) (_hHi : vkceInI64 cur.hi)
    (_hDiff : vkceInI128 (vkabI128Val cur - (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))) :
    let oldLo := BitVec.ofNat 64 cur.lo
    let newLo := oldLo - lo
    let brw : Int := if oldLo.toNat < lo.toNat then 1 else 0
    let target :=
      vkabI128OfInt (vkabI128Val cur - (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))
    newLo = BitVec.ofNat 64 target.lo ∧
    BitVec.ofInt 64 cur.hi - hi - BitVec.ofInt 64 brw = BitVec.ofInt 64 target.hi := by
  dsimp only
  have hOld : (BitVec.ofNat 64 cur.lo).toNat = cur.lo := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLo]
  have hLoLt : lo.toNat < 2 ^ 64 := lo.isLt
  let rNat : Nat := if cur.lo < lo.toNat then cur.lo + 2 ^ 64 - lo.toNat else cur.lo - lo.toNat
  have hrLt : rNat < 2 ^ 64 := by dsimp only [rNat]; split <;> omega
  have hSubNat : (BitVec.ofNat 64 cur.lo - lo).toNat = rNat := by
    rw [BitVec.toNat_sub, hOld]
    dsimp only [rNat]
    split
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have : 2 ^ 64 - lo.toNat + cur.lo = (cur.lo - lo.toNat) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hBrw : (if (BitVec.ofNat 64 cur.lo).toNat < lo.toNat then (1 : Int) else 0) =
      if cur.lo < lo.toNat then 1 else 0 := by rw [hOld]
  let qInt : Int := cur.hi - hi.toInt - (if cur.lo < lo.toNat then 1 else 0)
  have hVal : vkabI128Val cur - (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)) =
      qInt * (2 ^ 64 : Int) + Int.ofNat rNat := by
    unfold vkabI128Val; dsimp only [qInt, rNat]; split <;> grind
  have hModEq : (qInt * (2 ^ 64 : Int) + Int.ofNat rNat) % (2 ^ 64 : Int) = Int.ofNat rNat := by
    rw [Int.add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg rNat) (Int.ofNat_lt.mpr hrLt)
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [hSubNat, BitVec.toNat_ofNat]
    unfold vkabI128OfInt; dsimp only
    rw [hVal, hModEq]
    change rNat = rNat % 2 ^ 64
    exact (Nat.mod_eq_of_lt hrLt).symm
  · have hHiEq : (vkabI128OfInt
        (vkabI128Val cur - (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))).hi = qInt := by
      unfold vkabI128OfInt; dsimp only
      rw [hVal, hModEq]
      have hSub : qInt * (2 ^ 64 : Int) + Int.ofNat rNat - ((Int.ofNat rNat).toNat : Int) =
          qInt * (2 ^ 64 : Int) := by simp
      rw [hSub, Int.mul_ediv_cancel _ (by decide : (2 ^ 64 : Int) ≠ 0)]
    have hBvSub : ∀ a b : Int,
        BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := fun a b => by
      rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]
    rw [hBrw, hHiEq, ← BitVec.ofInt_toInt (x := hi), hBvSub, hBvSub]

#assert_std3 vkce_sub_i128_exact

private theorem vkce_isqrt64_loop_inv (k : Nat) (n r rem : Nat)
    (hEq : rem + r * r * 4 ^ k = n) (hLt : rem < (2 * r + 1) * 4 ^ k) :
    let ans := vkceIsqrt64Loop k (r * 4 ^ k) rem (if k = 0 then 0 else 4 ^ (k - 1))
    ans * ans ≤ n ∧ n < (ans + 1) * (ans + 1) := by
  induction k generalizing r rem with
  | zero =>
    dsimp only [vkceIsqrt64Loop]
    simp only [Nat.pow_zero, Nat.mul_one] at hEq hLt ⊢
    constructor
    · omega
    · have : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
        calc (r + 1) * (r + 1) = r * (r + 1) + 1 * (r + 1) := Nat.add_mul r 1 (r + 1)
          _ = r * r + r + (r + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.one_mul]
          _ = r * r + 2 * r + 1 := by omega
      omega
  | succ k' ih =>
    dsimp only [vkceIsqrt64Loop, vkceIsqrt64Step]
    have hNe : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
    simp only [hNe, ↓reduceIte, Nat.add_sub_cancel]
    have hPow : 4 ^ (k' + 1) = 4 * 4 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    have hResHalf : (r * 4 ^ (k' + 1)) / 2 = (2 * r) * 4 ^ k' := by
      rw [hPow]
      have : r * (4 * 4 ^ k') = 2 * ((2 * r) * 4 ^ k') := by
        calc r * (4 * 4 ^ k') = (r * 4) * 4 ^ k' := (Nat.mul_assoc _ _ _).symm
          _ = (2 * (2 * r)) * 4 ^ k' := by congr 1; omega
          _ = 2 * ((2 * r) * 4 ^ k') := Nat.mul_assoc _ _ _
      rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hBitDiv : 4 ^ k' / 4 = if k' = 0 then 0 else 4 ^ (k' - 1) := by
      cases k' with
      | zero => rfl
      | succ k'' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.pow_succ]
        exact Nat.mul_div_left (4 ^ k'') (by decide : 0 < 4)
    have hT : r * 4 ^ (k' + 1) + 4 ^ k' = (4 * r + 1) * 4 ^ k' := by
      rw [hPow]
      calc r * (4 * 4 ^ k') + 4 ^ k' = (4 * r) * 4 ^ k' + 1 * 4 ^ k' := by
            rw [Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm r 4]
        _ = (4 * r + 1) * 4 ^ k' := (Nat.add_mul (4 * r) 1 (4 ^ k')).symm
    have h4r : (2 * r) * (2 * r) = 4 * (r * r) := by
      calc (2 * r) * (2 * r) = 2 * (r * (2 * r)) := Nat.mul_assoc 2 r (2 * r)
        _ = 2 * (2 * (r * r)) := by congr 1; rw [Nat.mul_comm r (2 * r), Nat.mul_assoc]
        _ = 4 * (r * r) := by rw [← Nat.mul_assoc]
    have h2r1 : (2 * r + 1) * (2 * r + 1) = 4 * (r * r) + 4 * r + 1 := by
      calc (2 * r + 1) * (2 * r + 1)
          = (2 * r) * (2 * r + 1) + 1 * (2 * r + 1) := Nat.add_mul _ _ _
        _ = (2 * r) * (2 * r) + (2 * r) * 1 + (2 * r + 1) := by rw [Nat.mul_add, Nat.one_mul]
        _ = 4 * (r * r) + 4 * r + 1 := by rw [h4r]; omega
    rw [hResHalf, hBitDiv]
    split
    · rename_i hGe
      have hRes' : 2 * r * 4 ^ k' + 4 ^ k' = (2 * r + 1) * 4 ^ k' := by
        calc 2 * r * 4 ^ k' + 4 ^ k' = 2 * r * 4 ^ k' + 1 * 4 ^ k' := by rw [Nat.one_mul]
          _ = (2 * r + 1) * 4 ^ k' := (Nat.add_mul (2 * r) 1 (4 ^ k')).symm
      rw [hRes']
      refine ih (2 * r + 1) (rem - (r * 4 ^ (k' + 1) + 4 ^ k')) ?_ ?_
      · rw [hT, h2r1]
        have hEq' : rem + (4 * (r * r)) * 4 ^ k' = n := by
          rw [hPow] at hEq
          have : r * r * (4 * 4 ^ k') = (4 * (r * r)) * 4 ^ k' := by
            rw [← Nat.mul_assoc, Nat.mul_comm (r * r) 4]
          omega
        have hDist : (4 * (r * r) + 4 * r + 1) * 4 ^ k' =
            (4 * (r * r)) * 4 ^ k' + (4 * r + 1) * 4 ^ k' := by
          rw [Nat.add_assoc, Nat.add_mul]
        rw [hDist]
        have hGe' : (4 * r + 1) * 4 ^ k' ≤ rem := by rw [← hT]; exact hGe
        omega
      · rw [hT]
        have hLt' : rem < (8 * r + 4) * 4 ^ k' := by
          rw [hPow] at hLt
          have : (2 * r + 1) * (4 * 4 ^ k') = (8 * r + 4) * 4 ^ k' := by
            rw [← Nat.mul_assoc]; congr 1; omega
          omega
        have hSplit : (8 * r + 4) * 4 ^ k' =
            (4 * r + 1) * 4 ^ k' + (2 * (2 * r + 1) + 1) * 4 ^ k' := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
    · rename_i hNotGe
      refine ih (2 * r) rem ?_ ?_
      · rw [h4r]; rw [hPow] at hEq
        have : r * r * (4 * 4 ^ k') = 4 * (r * r) * 4 ^ k' := by
          rw [← Nat.mul_assoc, Nat.mul_comm (r * r) 4]
        omega
      · have hLt' : rem < (4 * r + 1) * 4 ^ k' := by rw [← hT]; omega
        have : 2 * (2 * r) + 1 = 4 * r + 1 := by omega
        rw [this]; exact hLt'

/-- **Exact 64-Bit Integer Square Root Theorem (`vkce_isqrt64_exact`)**:
For EVERY `n < 2 ^ 64`, `vkceIsqrt64 n` is the exact floor square root `s^2 ≤ n < (s + 1)^2`. -/
public theorem vkce_isqrt64_exact (n : Nat) (hn : n < 2 ^ 64) :
    vkceIsqrt64 n * vkceIsqrt64 n ≤ n ∧
    n < (vkceIsqrt64 n + 1) * (vkceIsqrt64 n + 1) := by
  have h := vkce_isqrt64_loop_inv 32 n 0 n (by simp) (by
    have h4 : (4 : Nat) ^ 32 = 2 ^ 64 := by decide
    simp [h4, hn])
  simpa [vkceIsqrt64, show (4 : Nat) ^ 31 = 2 ^ 62 by decide] using h

#assert_std3 vkce_isqrt64_exact

/-- **Exact Floor/Ceil Division Enclosure (`vkce_floor_ceil_div_exact`)**:
For all `num : Int` and `den > 0`, `⌊num/den⌋ * den ≤ num ≤ ⌈num/den⌉ * den`. -/
public theorem vkce_floor_ceil_div_exact (num : Int) (den : Nat) (hDen : 0 < den) :
    vkceFloorDiv num den * (den : Int) ≤ num ∧
    num ≤ vkceCeilDiv num den * (den : Int) := by
  have hFloor : ∀ z : Int, vkceFloorDiv z den * (den : Int) ≤ z ∧
      z < (vkceFloorDiv z den + 1) * (den : Int) := by
    intro z
    unfold vkceFloorDiv
    split
    · rename_i hGe
      have hz : (z.toNat : Int) = z := Int.toNat_of_nonneg hGe
      have hDiv : (den : Int) * (z.toNat / den : Nat) + (z.toNat % den : Nat) = z := by
        have h1 : den * (z.toNat / den) + z.toNat % den = z.toNat := Nat.div_add_mod z.toNat den
        have h2 : ((den * (z.toNat / den) + z.toNat % den : Nat) : Int) = (z.toNat : Int) := by
          exact_mod_cast h1
        rw [hz, Int.natCast_add, Int.natCast_mul] at h2; exact h2
      have hMod : z.toNat % den < den := Nat.mod_lt z.toNat hDen
      have hComm : ((z.toNat / den : Nat) : Int) * (den : Int) =
          (den : Int) * ((z.toNat / den : Nat) : Int) := Int.mul_comm _ _
      have hOf : Int.ofNat (z.toNat / den) = ((z.toNat / den : Nat) : Int) := rfl
      rw [hOf]
      constructor
      · omega
      · rw [Int.add_mul, Int.one_mul]; omega
    · rename_i hLt
      have hz : ((-z).toNat : Int) = -z := Int.toNat_of_nonneg (by omega)
      let m := (-z).toNat + den - 1
      have hDiv : (den : Int) * (m / den : Nat) + (m % den : Nat) = -z + (den : Int) - 1 := by
        have h1 : den * (m / den) + m % den = m := Nat.div_add_mod m den
        have h2 : ((den * (m / den) + m % den : Nat) : Int) = (m : Int) := by exact_mod_cast h1
        have hm : (m : Int) = -z + (den : Int) - 1 := by dsimp only [m]; omega
        rw [hm, Int.natCast_add, Int.natCast_mul] at h2; exact h2
      have hMod : m % den < den := Nat.mod_lt m hDen
      have hNeg : -((m / den : Nat) : Int) * (den : Int) =
          -((den : Int) * ((m / den : Nat) : Int)) := by
        rw [Int.neg_mul, Int.mul_comm]
      have hOf : Int.ofNat (m / den) = ((m / den : Nat) : Int) := rfl
      change -Int.ofNat (m / den) * (den : Int) ≤ z ∧ z < (-Int.ofNat (m / den) + 1) * (den : Int)
      rw [hOf]
      constructor
      · omega
      · rw [Int.add_mul, Int.one_mul]; omega
  have h1 := hFloor num
  have h2 := hFloor (-num)
  refine ⟨h1.1, ?_⟩
  unfold vkceCeilDiv
  have : -vkceFloorDiv (-num) den * (den : Int) = -(vkceFloorDiv (-num) den * (den : Int)) :=
    Int.neg_mul _ _
  omega

#assert_std3 vkce_floor_ceil_div_exact

/-- Exact antisymmetry of `vkceCmpAngle`. -/
public theorem vkce_cmp_angle_antisymm (du1 dv1 du2 dv2 : Int) :
    vkceCmpAngle du1 dv1 du2 dv2 = -vkceCmpAngle du2 dv2 du1 dv1 := by
  unfold vkceCmpAngle vkceCmpMul128 vkceIntSign
  have hSub : du2 * dv1 - dv2 * du1 = -(du1 * dv2 - dv1 * du2) := by
    have h1 : du2 * dv1 = dv1 * du2 := Int.mul_comm _ _
    have h2 : dv2 * du1 = du1 * dv2 := Int.mul_comm _ _
    omega
  rw [hSub]
  by_cases h1 : vkceHalfPlane du1 dv1 < vkceHalfPlane du2 dv2
  · have h2 : ¬ vkceHalfPlane du2 dv2 < vkceHalfPlane du1 dv1 := by omega
    simp [h1, h2]
  · by_cases h2 : vkceHalfPlane du2 dv2 < vkceHalfPlane du1 dv1
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      by_cases hPos : 0 < du1 * dv2 - dv1 * du2
      · have hA : ¬ du1 * dv2 - dv1 * du2 < 0 := by omega
        have hB : -(du1 * dv2 - dv1 * du2) < 0 := by omega
        rw [ite_eq_right hA, ite_eq_left hPos, ite_eq_left hB]; rfl
      · by_cases hNeg : du1 * dv2 - dv1 * du2 < 0
        · have hA : ¬ -(du1 * dv2 - dv1 * du2) < 0 := by omega
          have hB : 0 < -(du1 * dv2 - dv1 * du2) := by omega
          rw [ite_eq_left hNeg, ite_eq_right hA, ite_eq_left hB]
        · have hZ : du1 * dv2 - dv1 * du2 = 0 := by omega
          simp [hZ]

#assert_std3 vkce_cmp_angle_antisymm

/-! ## 2. Layer 1: UV Planar Arrangement & Multi-Hole Winding Theorems -/

@[expose] public def vkceGoTrap (start : Int × Int) : Int × Int → List (Int × Int) → Int
  | prev, [] => (prev.1 - start.1) * (prev.2 + start.2)
  | prev, cur :: rest => (prev.1 - cur.1) * (prev.2 + cur.2) + vkceGoTrap start cur rest

@[expose] public def vkceGoShoe (start : Int × Int) : Int × Int → List (Int × Int) → Int
  | prev, [] => prev.1 * start.2 - prev.2 * start.1
  | prev, cur :: rest => (prev.1 * cur.2 - prev.2 * cur.1) + vkceGoShoe start cur rest

/-- Exact telescoping identity: for any closed planar polyline, the periodic-safe doubled area
`Σ (u_a - u_b)(v_a + v_b)` equals the Shoelace formula `Σ (u_a * v_b - v_a * u_b)`! -/
public theorem vkce_trapezoid_eq_shoelace (start : Int × Int) (l : List (Int × Int)) :
    vkceGoTrap start start l = vkceGoShoe start start l := by
  suffices h : ∀ (prev : Int × Int) (xs : List (Int × Int)),
      vkceGoTrap start prev xs = vkceGoShoe start prev xs + (prev.1 * prev.2 - start.1 * start.2) by
    have := h start l
    omega
  intro prev xs
  induction xs generalizing prev with
  | nil => dsimp only [vkceGoTrap, vkceGoShoe]; grind
  | cons c r ih => dsimp only [vkceGoTrap, vkceGoShoe]; have hRec := ih c; grind

#assert_std3 vkce_trapezoid_eq_shoelace

/-- Concrete planar 4x3 CCW rectangle witness segments. -/
public def witVkceRectSegs : List VkceUvSegModel :=
  [ ⟨0, 0, 4, 0, 1, 0⟩
  , ⟨4, 0, 4, 3, 2, 0⟩
  , ⟨4, 3, 0, 3, 3, 0⟩
  , ⟨0, 3, 0, 0, 4, 0⟩ ]

/-- Concrete periodic cylinder-seam witness segments (`u_period = 10`, `[0, 10] × [5, 15]`). -/
public def witVkceCylSeamSegs : List VkceUvSegModel :=
  [ ⟨0, 5, 10, 5, 1, 0⟩
  , ⟨0, 5, 0, 15, 2, 0⟩
  , ⟨10, 15, 0, 15, 3, 0⟩ ]

/-- **UV Planar Arrangement Universal DCEL Soundness, Completeness, & Concrete Witnesses
(`vkce_arrange_uv_2d_euler_and_loops`)**:
1. **Universal DCEL Soundness**: for ANY `desc`, `segs`, `vertCap`, whenever
   `(rc, verts, hes, loops) := vkceArrangeUv2dEval desc segs vertCap` returns `rc = vkceOk (1)`:
   - exact counts `hes.length = 2 * segs.length`, `verts.length ≤ vertCap`,
     `loops.length ≤ desc.loopCap`,
   - exact fixed-point-free twin involution `twin[twin[h]] = h ∧ twin[h] ≠ h`,
   - exact bijective DCEL cycles `prev[next[h]] = h ∧ next[prev[h]] = h` on all half-edges,
   - exact loop orientation sign `lp.areaSgn = vkceIntSign (vkabI128Val lp.area2)` for every loop!
2. **Total-Correctness Completeness**: whenever `segs` are valid, pairwise non-crossing, and
   the three pipeline stages succeed within capacity, `vkceArrangeUv2dEval` returns `rc = vkceOk`.
3. **Concrete planar 4×3 rectangle witness**: `V=4, E=4, H=8, F=2, V-E+F=2`, areas `{+24, -24}`.
4. **Concrete periodic cylinder-seam witness (`u_period = 10`)**: `V=2, H=6`, area `+200`. -/
public theorem vkce_arrange_uv_2d_euler_and_loops :
    (∀ (desc : VkceUvArrDescModel) (segs : List VkceUvSegModel) (vertCap : Nat),
      let (rc, verts, hes, loops) := vkceArrangeUv2dEval desc segs vertCap
      rc = vkceOk →
      hes.length = 2 * segs.length ∧ verts.length ≤ vertCap ∧ loops.length ≤ desc.loopCap ∧
      (∀ h < hes.length,
        let he := hes.getD h default
        he.twin < hes.length ∧ (hes.getD he.twin default).twin = h ∧ he.twin ≠ h ∧
        he.next < hes.length ∧ he.prev < hes.length ∧
        (hes.getD he.next default).prev = h ∧ (hes.getD he.prev default).next = h) ∧
      (∀ lp ∈ loops, lp.areaSgn = vkceIntSign (vkabI128Val lp.area2))) ∧
    (∀ (desc : VkceUvArrDescModel) (segs : List VkceUvSegModel) (vertCap : Nat),
      1 ≤ desc.nSegs → desc.nSegs ≤ vkceMaxSegs → desc.nSegs = segs.length →
      0 ≤ desc.uPeriod → desc.uPeriod ≤ vkceUvBound →
      2 * desc.nSegs ≤ desc.heCap → 1 ≤ desc.loopCap →
      (∀ s ∈ segs, VkceUvSegValid desc.uPeriod s) →
      VkceSegsPairwiseNoncrossing desc.uPeriod segs →
      (∃ verts hes0 hes1 hes2 loops,
        vkceBuildInitHes segs desc.uPeriod vertCap = some (verts, hes0) ∧
        vkceLinkAllVerts segs hes0 verts.length = some hes1 ∧
        vkceTraceAllLoops segs hes1 desc.loopCap = some (hes2, loops)) →
      (vkceArrangeUv2dEval desc segs vertCap).1 = vkceOk) ∧
    (let res := vkceArrangeUv2dEval ⟨4, 0, 8, 4⟩ witVkceRectSegs 8
     let (rc, verts, hes, loops) := res
     rc = vkceOk ∧ verts.length = 4 ∧ hes.length = 8 ∧ loops.length = 2 ∧
     verts.length + loops.length = 4 + 2 ∧
     (∀ h ∈ List.range 8,
       let he := hes.getD h default
       (hes.getD he.twin default).twin = h ∧ he.twin ≠ h ∧
       (hes.getD he.next default).prev = h ∧ (hes.getD he.prev default).next = h) ∧
     vkabI128Val (loops.getD 0 default).area2 = 24 ∧
     (loops.getD 0 default).areaSgn = 1 ∧
     vkabI128Val (loops.getD 1 default).area2 = -24 ∧
     (loops.getD 1 default).areaSgn = -1) ∧
    (let res := vkceArrangeUv2dEval ⟨3, 10, 6, 4⟩ witVkceCylSeamSegs 6
     let (rc, verts, hes, loops) := res
     rc = vkceOk ∧ verts.length = 2 ∧ hes.length = 6 ∧
     (∀ h ∈ List.range 6,
       let he := hes.getD h default
       (hes.getD he.twin default).twin = h ∧ he.twin ≠ h ∧
       (hes.getD he.next default).prev = h ∧ (hes.getD he.prev default).next = h) ∧
     (loops.any fun lp => vkabI128Val lp.area2 == 200 && lp.areaSgn == 1) = true) := by
  refine ⟨vkce_arrange_uv_2d_ok_inv, ?_, by decide, by decide⟩
  · intro desc segs vertCap hn1 hn2 hnLen hu1 hu2 hHe hLp hSegs hNonCross
      ⟨verts, hes0, hes1, hes2, loops, hBuild, hLink, hTrace⟩
    unfold vkceArrangeUv2dEval
    have h1 : ¬(desc.nSegs = 0 ∨ vkceMaxSegs < desc.nSegs ∨ desc.nSegs ≠ segs.length) := by omega
    have h2 : ¬(desc.uPeriod < 0 ∨ vkceUvBound < desc.uPeriod) := by omega
    have h3 : ¬(desc.heCap < 2 * desc.nSegs ∨ desc.loopCap = 0) := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    have hAllSeg : (segs.all fun s =>
        decide (vkceInUv s.u0) && decide (vkceInUv s.v0) &&
        decide (vkceInUv s.u1) && decide (vkceInUv s.v1) &&
        !(s.u0 == s.u1 && s.v0 == s.v1) &&
        (if decide (0 < desc.uPeriod) then
           decide (0 ≤ s.u0) && decide (s.u0 ≤ desc.uPeriod) &&
           decide (0 ≤ s.u1) && decide (s.u1 ≤ desc.uPeriod)
         else true)) = true := by
      rw [List.all_eq_true]
      intro s hs
      obtain ⟨hu0, hv0, hu1, hv1, hNe, hPer⟩ := hSegs s hs
      have hNeB : (!(s.u0 == s.u1 && s.v0 == s.v1)) = true := by
        cases hEq1 : (s.u0 == s.u1) <;> cases hEq2 : (s.v0 == s.v1) <;> simp_all
      have hPerB : (if decide (0 < desc.uPeriod) then
          decide (0 ≤ s.u0) && decide (s.u0 ≤ desc.uPeriod) &&
          decide (0 ≤ s.u1) && decide (s.u1 ≤ desc.uPeriod)
        else true) = true := by
        by_cases hp : 0 < desc.uPeriod
        · obtain ⟨a, b, c, d⟩ := hPer hp
          simp [hp, a, b, c, d]
        · simp [hp]
      have hu0B : decide (vkceInUv s.u0) = true := decide_eq_true hu0
      have hv0B : decide (vkceInUv s.v0) = true := decide_eq_true hv0
      have hu1B : decide (vkceInUv s.u1) = true := decide_eq_true hu1
      have hv1B : decide (vkceInUv s.v1) = true := decide_eq_true hv1
      simp only [hu0B, hv0B, hu1B, hv1B, hNeB, hPerB, Bool.and_true]
    have hAllNC : ((List.range desc.nSegs).all fun i =>
        (List.range desc.nSegs).all fun j =>
          if i < j then
            vkceSegsNoncrossingB (segs.getD i default) (segs.getD j default) desc.uPeriod
          else true) = true := by
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      rw [List.all_eq_true]
      intro j hj
      rw [List.mem_range] at hj
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte]
        have hi' : i < segs.length := by omega
        have hj' : j < segs.length := by omega
        have hgi : segs.getD i default = segs[i] := by simp [List.getD, hi']
        have hgj : segs.getD j default = segs[j] := by simp [List.getD, hj']
        rw [hgi, hgj]
        exact hNonCross i j hi' hj' hij
      · simp [hij]
    rw [hAllSeg, hAllNC, hBuild]; dsimp only; rw [hLink]; dsimp only; rw [hTrace]; rfl

#assert_std3 vkce_arrange_uv_2d_euler_and_loops

/-- Concrete non-convex L-polygon vertices (CCW, 6 vertices). -/
public def witVkceLPolyPts : List VkceUvPtModel :=
  [⟨0, 0⟩, ⟨10, 0⟩, ⟨10, 4⟩, ⟨4, 4⟩, ⟨4, 10⟩, ⟨0, 10⟩]

/-- Concrete multi-hole annulus (outer CCW `[0,10]^2` + CW hole `[3,7]^2`). -/
public def witVkceAnnulusPts : List VkceUvPtModel :=
  [ ⟨0, 0⟩, ⟨10, 0⟩, ⟨10, 10⟩, ⟨0, 10⟩
  , ⟨3, 3⟩, ⟨3, 7⟩, ⟨7, 7⟩, ⟨7, 3⟩ ]

public def witVkceAnnulusRings : List VkceUvRingSpanModel :=
  [⟨0, 4⟩, ⟨4, 4⟩]

private theorem vkce_ringWind_none_iff (pts : List VkceUvPtModel) (r : VkceUvRingSpanModel)
    (q : VkceUvPtModel) :
    vkceRingWindEval pts r q = none ↔
      ∃ k < r.count,
        let nxt := if k + 1 = r.count then 0 else k + 1
        let a := pts.getD (r.start + k) default
        let b := pts.getD (r.start + nxt) default
        vkcePtOnClosedSegB a.u a.v b.u b.v q.u q.v = true := by
  have hGo : ∀ (fuel k : Nat) (w : Int), fuel + k = r.count →
      (vkceRingWindEval.go pts r q fuel k w = none ↔
        ∃ j, k ≤ j ∧ j < r.count ∧
          let nxt := if j + 1 = r.count then 0 else j + 1
          let a := pts.getD (r.start + j) default
          let b := pts.getD (r.start + nxt) default
          vkcePtOnClosedSegB a.u a.v b.u b.v q.u q.v = true) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k w hSum; unfold vkceRingWindEval.go
      constructor
      · intro h; cases h
      · rintro ⟨_, h1, h2, _⟩; omega
    | succ f ih =>
      intro k w hSum; unfold vkceRingWindEval.go; dsimp only
      by_cases hOn : vkcePtOnClosedSegB
          (pts.getD (r.start + k) default).u (pts.getD (r.start + k) default).v
          (pts.getD (r.start + if k + 1 = r.count then 0 else k + 1) default).u
          (pts.getD (r.start + if k + 1 = r.count then 0 else k + 1) default).v q.u q.v = true
      · rw [ite_eq_left hOn]
        exact ⟨fun _ => ⟨k, Nat.le_refl _, by omega, hOn⟩, fun _ => rfl⟩
      · rw [ite_eq_right hOn, ih (k + 1) _ (by omega)]
        constructor
        · rintro ⟨j, hjk, hjr, hon⟩; exact ⟨j, by omega, hjr, hon⟩
        · rintro ⟨j, hjk, hjr, hon⟩
          by_cases hEq : j = k
          · subst hEq; exact absurd hon hOn
          · exact ⟨j, by omega, hjr, hon⟩
  have h := hGo r.count 0 0 (Nat.add_zero _)
  unfold vkceRingWindEval
  constructor
  · intro hn; obtain ⟨j, _, hj, ho⟩ := h.mp hn; exact ⟨j, hj, ho⟩
  · rintro ⟨j, hj, ho⟩; exact h.mpr ⟨j, Nat.zero_le _, hj, ho⟩

private theorem vkce_foldlM_option_shift {α : Type} (f : Int → α → Option Int)
    (hShift : ∀ a b x, f (a + b) x = (f b x).map (a + ·)) (l : List α) (a b : Int) :
    l.foldlM f (a + b) = (l.foldlM f b).map (a + ·) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldlM_cons, hShift, Option.bind_eq_bind]
    cases hFx : f b x with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.bind_some]
      exact ih c

private theorem vkce_foldlM_option_shift0 {α : Type} (f : Int → α → Option Int)
    (hShift : ∀ a b x, f (a + b) x = (f b x).map (a + ·)) (l : List α) (a : Int) :
    l.foldlM f a = (l.foldlM f 0).map (a + ·) := by
  have h := vkce_foldlM_option_shift f hShift l a 0
  rw [Int.add_zero] at h; exact h

/-- **Exact 2D Point-in-UV-Loop Winding, Boundary-Incidence, & Ring-Additivity Theorem
(`vkce_uv_point_winding_exact`)**:
1. Exact three-way classification partition (`ON_BOUNDARY = 2`, `INSIDE = 1`, `OUTSIDE = 0`).
2. Universal boundary-incidence equivalence: `vkceMultiRingWindEval pts rings q = none` iff `q`
   lies on at least one closed edge of some ring in `rings`.
3. Universal ring-additivity: `vkceMultiRingWindEval pts (r1 ++ r2) q = some w` iff both ring
   lists are off-boundary and their winding numbers sum to `w`.
4. Concrete non-convex L-polygon & multi-hole annulus witnesses. -/
public theorem vkce_uv_point_winding_exact :
    (∀ pts rings q,
      let (rc, w) := vkceUvPointWindingRes pts rings q
      (vkceMultiRingWindEval pts rings q = none ↔ rc = vkceWindOnBoundary) ∧
      (∀ w0, vkceMultiRingWindEval pts rings q = some w0 →
        w = w0 ∧ rc = if w0 ≠ 0 then vkceWindInside else vkceWindOutside)) ∧
    (∀ pts rings q,
      vkceMultiRingWindEval pts rings q = none ↔
        ∃ r ∈ rings, ∃ k < r.count,
          let nxt := if k + 1 = r.count then 0 else k + 1
          let a := pts.getD (r.start + k) default
          let b := pts.getD (r.start + nxt) default
          vkcePtOnClosedSegB a.u a.v b.u b.v q.u q.v = true) ∧
    (∀ pts r1 r2 q w,
      vkceMultiRingWindEval pts (r1 ++ r2) q = some w ↔
        ∃ w1 w2, vkceMultiRingWindEval pts r1 q = some w1 ∧
          vkceMultiRingWindEval pts r2 q = some w2 ∧ w = w1 + w2) ∧
    (vkceUvPointWindingRes witVkceLPolyPts [⟨0, 6⟩] ⟨8, 2⟩ = (vkceWindInside, 1) ∧
     vkceUvPointWindingRes witVkceLPolyPts [⟨0, 6⟩] ⟨2, 8⟩ = (vkceWindInside, 1) ∧
     vkceUvPointWindingRes witVkceLPolyPts [⟨0, 6⟩] ⟨7, 7⟩ = (vkceWindOutside, 0) ∧
     vkceUvPointWindingRes witVkceLPolyPts [⟨0, 6⟩] ⟨4, 4⟩ = (vkceWindOnBoundary, 0) ∧
     vkceUvPointWindingRes witVkceLPolyPts [⟨0, 6⟩] ⟨5, 0⟩ = (vkceWindOnBoundary, 0)) ∧
    (vkceUvPointWindingRes witVkceAnnulusPts witVkceAnnulusRings ⟨1, 5⟩ = (vkceWindInside, 1) ∧
     vkceUvPointWindingRes witVkceAnnulusPts witVkceAnnulusRings ⟨5, 5⟩ = (vkceWindOutside, 0) ∧
     vkceUvPointWindingRes witVkceAnnulusPts witVkceAnnulusRings ⟨3, 5⟩ =
       (vkceWindOnBoundary, 0) ∧
     vkceUvPointWindingRes witVkceAnnulusPts witVkceAnnulusRings ⟨12, 5⟩ =
       (vkceWindOutside, 0)) := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · intro pts rings q
    unfold vkceUvPointWindingRes
    cases hm : vkceMultiRingWindEval pts rings q with
    | none => refine ⟨by simp, fun _ h => by cases h⟩
    | some w0 =>
      refine ⟨?_, fun w1 hw => ?_⟩
      · constructor
        · intro h; cases h
        · intro h; split at h <;> simp [vkceWindInside, vkceWindOutside, vkceWindOnBoundary] at h
      · injection hw with hEq; subst hEq; exact ⟨rfl, rfl⟩
  · intro pts rings q
    induction rings with
    | nil => simp [vkceMultiRingWindEval]
    | cons r rest ih =>
      unfold vkceMultiRingWindEval
      cases hR : vkceRingWindEval pts r q with
      | none =>
        simp only [List.foldlM_cons, hR, Option.bind_eq_bind, Option.bind_none]
        have hOn := (vkce_ringWind_none_iff pts r q).mp hR
        exact ⟨fun _ => ⟨r, List.mem_cons_self .., hOn⟩, fun _ => trivial⟩
      | some dw =>
        simp only [List.foldlM_cons, hR, Option.bind_eq_bind, Option.bind_some]
        rw [show (0 : Int) + dw = dw + 0 by omega,
          vkce_foldlM_option_shift _ (fun a b x => by
            cases vkceRingWindEval pts x q with
            | none => rfl
            | some d => simp only [Option.map_some, Option.some.injEq]; omega)]
        have hNotOn : ¬ ∃ k < r.count,
            let nxt := if k + 1 = r.count then 0 else k + 1
            let a := pts.getD (r.start + k) default
            let b := pts.getD (r.start + nxt) default
            vkcePtOnClosedSegB a.u a.v b.u b.v q.u q.v = true := by
          intro hEx; have hN := (vkce_ringWind_none_iff pts r q).mpr hEx; rw [hR] at hN; cases hN
        change (vkceMultiRingWindEval pts rest q).map (dw + ·) = none ↔ _
        constructor
        · intro hM
          have hRestN : vkceMultiRingWindEval pts rest q = none := by
            cases hE : vkceMultiRingWindEval pts rest q <;> simp [hE] at hM; rfl
          obtain ⟨r', hr', hEx⟩ := ih.mp hRestN
          exact ⟨r', List.mem_cons_of_mem r hr', hEx⟩
        · rintro ⟨r', hr', hEx⟩
          rcases List.mem_cons.mp hr' with rfl | hIn
          · exact absurd hEx hNotOn
          · rw [ih.mpr ⟨r', hIn, hEx⟩]; rfl
  · intro pts r1 r2 q w
    unfold vkceMultiRingWindEval
    rw [List.foldlM_append]
    simp only [Option.bind_eq_bind]
    cases h1 : vkceMultiRingWindEval pts r1 q with
    | none =>
      unfold vkceMultiRingWindEval at h1; rw [h1]; simp only [Option.bind_none]
      constructor
      · intro h; cases h
      · rintro ⟨_, _, h, _, _⟩; cases h
    | some w1 =>
      unfold vkceMultiRingWindEval at h1; rw [h1]; simp only [Option.bind_some]
      rw [vkce_foldlM_option_shift0 _ (fun a b x => by
          cases vkceRingWindEval pts x q with
          | none => rfl
          | some d => simp only [Option.map_some, Option.some.injEq]; omega)]
      change (vkceMultiRingWindEval pts r2 q).map (w1 + ·) = some w ↔
        ∃ w1' w2, some w1 = some w1' ∧ vkceMultiRingWindEval pts r2 q = some w2 ∧ w = w1' + w2
      cases h2 : vkceMultiRingWindEval pts r2 q with
      | none =>
        constructor
        · intro h; cases h
        · rintro ⟨_, _, _, h, _⟩; cases h
      | some w2 =>
        simp only [Option.map_some, Option.some.injEq]
        constructor
        · intro hw; exact ⟨w1, w2, rfl, rfl, hw.symm⟩
        · rintro ⟨a, b, ha, hb, hw⟩; cases ha; cases hb; exact hw.symm

#assert_std3 vkce_uv_point_winding_exact

/-! ## 3. Layer 2: SSI Monotone Chain, 5-Surface Residual, & Cubic Bezier Convex Hull -/

private theorem vkce_creal_inv_pos {d : CReal} (hd : (0 : CReal) < d) :
    (0 : CReal) ≤ d⁻¹ := by
  have hdNe : d ≠ (0 : CReal) := hd.2.symm
  rcases CReal.le_total (0 : CReal) d⁻¹ with hGe | hLe
  · exact hGe
  · exfalso
    have hProd : d⁻¹ * d ≤ (0 : CReal) * d := CReal.mul_le_mul_of_nonneg_right hLe hd.1
    rw [CReal.mul_comm, CReal.mul_inv_cancel hdNe, CReal.zero_mul] at hProd
    have h01 : (0 : CReal) < (1 : CReal) := (vkce_ofRat_lt_iff 0 1).mpr (by decide)
    exact h01.2 (CReal.le_antisymm h01.1 hProd)

private theorem vkce_creal_le_of_mul_le_pos {a b d : CReal} (hd : (0 : CReal) < d)
    (h : a * d ≤ b) : a ≤ b / d := by
  have hdNe : d ≠ (0 : CReal) := hd.2.symm
  have hInv := vkce_creal_inv_pos hd
  have hMul := CReal.mul_le_mul_of_nonneg_right h hInv
  rw [CReal.mul_assoc, CReal.mul_inv_cancel hdNe, CReal.mul_one, ← CReal.div_eq_mul_inv] at hMul
  exact hMul

private theorem vkce_creal_div_le_of_le_mul_pos {a b d : CReal} (hd : (0 : CReal) < d)
    (h : a ≤ b * d) : a / d ≤ b := by
  have hdNe : d ≠ (0 : CReal) := hd.2.symm
  have hInv := vkce_creal_inv_pos hd
  have hMul := CReal.mul_le_mul_of_nonneg_right h hInv
  rw [CReal.mul_assoc, CReal.mul_inv_cancel hdNe, CReal.mul_one, ← CReal.div_eq_mul_inv] at hMul
  exact hMul

private theorem vkce_ofRat_int_le {a b : Int} (h : a ≤ b) :
    CReal.ofRat (a : Rat) ≤ CReal.ofRat (b : Rat) :=
  (CReal.ofRat_le_iff (a : Rat) (b : Rat)).mpr (vkce_intCast_le_iff.mpr h)

/-- **Cubic Bernstein Convex-Hull AABB Enclosure Theorem (`vkce_cubic_bezier_convex_hull_aabb`)**:
For any 4 points `p0, p1, p2, p3 : Pt3` enclosed in integer AABB `[minX..maxZ]` and ANY parameter
`t ∈ [0, 1]` in `CReal`, the exact cubic Bezier curve point `vkceCubicBezierReal p0 p1 p2 p3 t`
lies inside `[minX..maxZ]`! -/
public theorem vkce_cubic_bezier_convex_hull_aabb (p0 p1 p2 p3 : Pt3)
    (minX minY minZ maxX maxY maxZ : Int) (t : CReal)
    (ht0 : (0 : CReal) ≤ t) (ht1 : t ≤ (1 : CReal))
    (h0 : vkcePtInAabbReal minX minY minZ maxX maxY maxZ p0)
    (h1 : vkcePtInAabbReal minX minY minZ maxX maxY maxZ p1)
    (h2 : vkcePtInAabbReal minX minY minZ maxX maxY maxZ p2)
    (h3 : vkcePtInAabbReal minX minY minZ maxX maxY maxZ p3) :
    vkcePtInAabbReal minX minY minZ maxX maxY maxZ (vkceCubicBezierReal p0 p1 p2 p3 t) := by
  let s : CReal := (1 : CReal) - t
  have hs0 : (0 : CReal) ≤ s := by
    have hAdd := CReal.add_le_add_right (-t) ht1
    rw [CReal.add_neg_cancel, ← CReal.sub_eq_add_neg] at hAdd
    exact hAdd
  have hst : s + t = (1 : CReal) := by
    dsimp only [s]; rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]
  let b0 : CReal := s * s * s
  let b1 : CReal := (3 : CReal) * s * s * t
  let b2 : CReal := (3 : CReal) * s * t * t
  let b3 : CReal := t * t * t
  have h3pos : (0 : CReal) ≤ (3 : CReal) :=
    (CReal.ofRat_le_iff 0 3).mpr (by decide)
  have hb0 : (0 : CReal) ≤ b0 :=
    CReal.mul_nonneg (CReal.mul_nonneg hs0 hs0) hs0
  have hb1 : (0 : CReal) ≤ b1 :=
    CReal.mul_nonneg (CReal.mul_nonneg (CReal.mul_nonneg h3pos hs0) hs0) ht0
  have hb2 : (0 : CReal) ≤ b2 :=
    CReal.mul_nonneg (CReal.mul_nonneg (CReal.mul_nonneg h3pos hs0) ht0) ht0
  have hb3 : (0 : CReal) ≤ b3 :=
    CReal.mul_nonneg (CReal.mul_nonneg ht0 ht0) ht0
  have hPart : b0 + b1 + b2 + b3 = (1 : CReal) := by
    have hCube : (s + t) * (s + t) * (s + t) = b0 + b1 + b2 + b3 := by
      dsimp only [b0, b1, b2, b3]; grind
    rw [← hCube, hst, CReal.one_mul, CReal.one_mul]
  have hComb : ∀ (lo hi x0 x1 x2 x3 : CReal),
      lo ≤ x0 → x0 ≤ hi → lo ≤ x1 → x1 ≤ hi → lo ≤ x2 → x2 ≤ hi → lo ≤ x3 → x3 ≤ hi →
      lo ≤ b0 * x0 + b1 * x1 + b2 * x2 + b3 * x3 ∧
      b0 * x0 + b1 * x1 + b2 * x2 + b3 * x3 ≤ hi := by
    intro lo hi x0 x1 x2 x3 l0 u0 l1 u1 l2 u2 l3 u3
    have ml0 := CReal.mul_le_mul_of_nonneg_left l0 hb0
    have ml1 := CReal.mul_le_mul_of_nonneg_left l1 hb1
    have ml2 := CReal.mul_le_mul_of_nonneg_left l2 hb2
    have ml3 := CReal.mul_le_mul_of_nonneg_left l3 hb3
    have mu0 := CReal.mul_le_mul_of_nonneg_left u0 hb0
    have mu1 := CReal.mul_le_mul_of_nonneg_left u1 hb1
    have mu2 := CReal.mul_le_mul_of_nonneg_left u2 hb2
    have mu3 := CReal.mul_le_mul_of_nonneg_left u3 hb3
    have hLoSum : (b0 + b1 + b2 + b3) * lo = b0 * lo + b1 * lo + b2 * lo + b3 * lo := by grind
    have hHiSum : (b0 + b1 + b2 + b3) * hi = b0 * hi + b1 * hi + b2 * hi + b3 * hi := by grind
    have hAddLe : ∀ {x1 y1 x2 y2 : CReal}, x1 ≤ y1 → x2 ≤ y2 → x1 + x2 ≤ y1 + y2 :=
      fun h1 h2 => CReal.le_trans (CReal.add_le_add_right _ h1) (CReal.add_le_add_left _ h2)
    constructor
    · have h1 := hAddLe (hAddLe (hAddLe ml0 ml1) ml2) ml3
      rw [← hLoSum, hPart, CReal.one_mul] at h1; exact h1
    · have h2 := hAddLe (hAddLe (hAddLe mu0 mu1) mu2) mu3
      rw [← hHiSum, hPart, CReal.one_mul] at h2; exact h2
  obtain ⟨hx0l, hx0u, hy0l, hy0u, hz0l, hz0u⟩ := h0
  obtain ⟨hx1l, hx1u, hy1l, hy1u, hz1l, hz1u⟩ := h1
  obtain ⟨hx2l, hx2u, hy2l, hy2u, hz2l, hz2u⟩ := h2
  obtain ⟨hx3l, hx3u, hy3l, hy3u, hz3l, hz3u⟩ := h3
  have hx := hComb _ _ _ _ _ _ hx0l hx0u hx1l hx1u hx2l hx2u hx3l hx3u
  have hy := hComb _ _ _ _ _ _ hy0l hy0u hy1l hy1u hy2l hy2u hy3l hy3u
  have hz := hComb _ _ _ _ _ _ hz0l hz0u hz1l hz1u hz2l hz2u hz3l hz3u
  exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩

#assert_std3 vkce_cubic_bezier_convex_hull_aabb

private theorem vkce_samplesAabb_fold_encloses (pts : List VkceSsiSampleModel)
    (mnX mnY mnZ mxX mxY mxZ : Int) :
    let res := pts.foldl (fun (a, b, c, d, e, f) p =>
      let fx := vkceFloorDiv p.xQ p.q
      let fy := vkceFloorDiv p.yQ p.q
      let fz := vkceFloorDiv p.zQ p.q
      let cx := vkceCeilDiv p.xQ p.q
      let cy := vkceCeilDiv p.yQ p.q
      let cz := vkceCeilDiv p.zQ p.q
      (if fx < a then fx else a, if fy < b then fy else b, if fz < c then fz else c,
       if d < cx then cx else d, if e < cy then cy else e, if f < cz then cz else f))
      (mnX, mnY, mnZ, mxX, mxY, mxZ)
    res.1 ≤ mnX ∧ res.2.1 ≤ mnY ∧ res.2.2.1 ≤ mnZ ∧
    mxX ≤ res.2.2.2.1 ∧ mxY ≤ res.2.2.2.2.1 ∧ mxZ ≤ res.2.2.2.2.2 ∧
    ∀ p ∈ pts,
      res.1 ≤ vkceFloorDiv p.xQ p.q ∧ vkceCeilDiv p.xQ p.q ≤ res.2.2.2.1 ∧
      res.2.1 ≤ vkceFloorDiv p.yQ p.q ∧ vkceCeilDiv p.yQ p.q ≤ res.2.2.2.2.1 ∧
      res.2.2.1 ≤ vkceFloorDiv p.zQ p.q ∧ vkceCeilDiv p.zQ p.q ≤ res.2.2.2.2.2 := by
  induction pts generalizing mnX mnY mnZ mxX mxY mxZ with
  | nil => simp
  | cons p rest ih =>
    dsimp only [List.foldl]
    have hRec := ih
      (if vkceFloorDiv p.xQ p.q < mnX then vkceFloorDiv p.xQ p.q else mnX)
      (if vkceFloorDiv p.yQ p.q < mnY then vkceFloorDiv p.yQ p.q else mnY)
      (if vkceFloorDiv p.zQ p.q < mnZ then vkceFloorDiv p.zQ p.q else mnZ)
      (if mxX < vkceCeilDiv p.xQ p.q then vkceCeilDiv p.xQ p.q else mxX)
      (if mxY < vkceCeilDiv p.yQ p.q then vkceCeilDiv p.yQ p.q else mxY)
      (if mxZ < vkceCeilDiv p.zQ p.q then vkceCeilDiv p.zQ p.q else mxZ)
    obtain ⟨r1, r2, r3, r4, r5, r6, hMem⟩ := hRec
    have hMin : ∀ a b : Int, (if a < b then a else b) ≤ a ∧ (if a < b then a else b) ≤ b := by
      intro a b; split <;> omega
    have hMax : ∀ a b : Int, a ≤ (if a < b then b else a) ∧ b ≤ (if a < b then b else a) := by
      intro a b; split <;> omega
    have h1 := hMin (vkceFloorDiv p.xQ p.q) mnX
    have h2 := hMin (vkceFloorDiv p.yQ p.q) mnY
    have h3 := hMin (vkceFloorDiv p.zQ p.q) mnZ
    have h4 := hMax mxX (vkceCeilDiv p.xQ p.q)
    have h5 := hMax mxY (vkceCeilDiv p.yQ p.q)
    have h6 := hMax mxZ (vkceCeilDiv p.zQ p.q)
    dsimp only at r1 r2 r3 r4 r5 r6
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hIn
    · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact hMem q hIn

private theorem vkce_sample_in_aabb_of_floor_ceil {p : VkceSsiSampleModel}
    {mnX mnY mnZ mxX mxY mxZ : Int} (hq : 0 < p.q)
    (hxL : mnX ≤ vkceFloorDiv p.xQ p.q) (hxU : vkceCeilDiv p.xQ p.q ≤ mxX)
    (hyL : mnY ≤ vkceFloorDiv p.yQ p.q) (hyU : vkceCeilDiv p.yQ p.q ≤ mxY)
    (hzL : mnZ ≤ vkceFloorDiv p.zQ p.q) (hzU : vkceCeilDiv p.zQ p.q ≤ mxZ) :
    vkcePtInAabbReal mnX mnY mnZ mxX mxY mxZ (vkceSampleReal p) := by
  have hAxis : ∀ (lo hi num : Int),
      lo ≤ vkceFloorDiv num p.q → vkceCeilDiv num p.q ≤ hi →
      CReal.ofRat (lo : Rat) ≤ CReal.ofRat (num : Rat) / CReal.ofRat ((p.q : Int) : Rat) ∧
      CReal.ofRat (num : Rat) / CReal.ofRat ((p.q : Int) : Rat) ≤ CReal.ofRat (hi : Rat) := by
    intro lo hi num hL hU
    have hFC := vkce_floor_ceil_div_exact num p.q hq
    have hqInt : (0 : Int) < (p.q : Int) := by omega
    have hLoMul : lo * (p.q : Int) ≤ num := by
      have : lo * (p.q : Int) ≤ vkceFloorDiv num p.q * (p.q : Int) :=
        Int.mul_le_mul_of_nonneg_right hL (by omega)
      omega
    have hHiMul : num ≤ hi * (p.q : Int) := by
      have : vkceCeilDiv num p.q * (p.q : Int) ≤ hi * (p.q : Int) :=
        Int.mul_le_mul_of_nonneg_right hU (by omega)
      omega
    have hqPos : (0 : CReal) < CReal.ofRat ((p.q : Int) : Rat) :=
      (vkce_ofRat_lt_iff 0 ((p.q : Int) : Rat)).mpr (vkce_intCast_lt_iff.mpr hqInt)
    have hLReal : CReal.ofRat (lo : Rat) * CReal.ofRat ((p.q : Int) : Rat) ≤
        CReal.ofRat (num : Rat) := by
      rw [← CReal.ofRat_mul, ← Rat.intCast_mul]
      exact vkce_ofRat_int_le hLoMul
    have hUReal : CReal.ofRat (num : Rat) ≤
        CReal.ofRat (hi : Rat) * CReal.ofRat ((p.q : Int) : Rat) := by
      rw [← CReal.ofRat_mul, ← Rat.intCast_mul]
      exact vkce_ofRat_int_le hHiMul
    exact ⟨vkce_creal_le_of_mul_le_pos hqPos hLReal,
           vkce_creal_div_le_of_le_mul_pos hqPos hUReal⟩
  have hx := hAxis mnX mxX p.xQ hxL hxU
  have hy := hAxis mnY mxY p.yQ hyL hyU
  have hz := hAxis mnZ mxZ p.zQ hzL hzU
  exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩

/-- **SSI Monotone Chain, 5-Surface `CReal³` Residual, & Cubic Bezier Convex-Hull Soundness
(`vkce_ssi_chain_monotone_and_residual_sound`)**:
Whenever `VkceSsiChainCertOk sa sb pts cfg eps bz` holds:
1. Every sample `pts[k]` satisfies exact `CReal³` implicit surface residual bounds
   `|F_sa(p_k)| ≤ tol_a_num / tol_a_den ∧ |F_sb(p_k)| ≤ tol_b_num / tol_b_den` across ALL 5
   surfaces (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`).
2. Parameters `pts[k].t` are strictly monotone (`i < j → pts[i].t < pts[j].t`, zero reversals!).
3. Every sample `pts[k]` lies inside the certified output AABB `out = vkceSsiChainCertOut`.
4. When `cfg.hasBezier = 1`, for EVERY `t ∈ [0, 1]` in `CReal`, the exact cubic Bezier curve
   `vkceCubicBezierReal P0 P1 P2 P3 t` lies inside the certified output AABB `out`! -/
public theorem vkce_ssi_chain_monotone_and_residual_sound
    (sa sb : VkabSurfModel) (pts eps bz : List VkceSsiSampleModel)
    (cfg : VkceSsiCertCfgModel)
    (hCert : VkceSsiChainCertOk sa sb pts cfg eps bz) :
    let out := vkceSsiChainCertOut pts cfg bz;
    (∀ k, (hk : k < pts.length) →
      let pR := vkceSampleReal pts[k];
      let taR : CReal := CReal.ofRat (cfg.tolANum : Rat) / CReal.ofRat (cfg.tolADen : Rat);
      let tbR : CReal := CReal.ofRat (cfg.tolBNum : Rat) / CReal.ofRat (cfg.tolBDen : Rat);
      -taR ≤ vkabSurfEvalReal sa pR ∧ vkabSurfEvalReal sa pR ≤ taR ∧
      -tbR ≤ vkabSurfEvalReal sb pR ∧ vkabSurfEvalReal sb pR ≤ tbR ∧
      vkcePtInAabbReal out.minX out.minY out.minZ out.maxX out.maxY out.maxZ pR) ∧
    (∀ i j, (hi : i < pts.length) → (hj : j < pts.length) → i < j → pts[i].t < pts[j].t) ∧
    (cfg.hasBezier = 1 → ∀ t : CReal, (0 : CReal) ≤ t → t ≤ (1 : CReal) →
      vkcePtInAabbReal out.minX out.minY out.minZ out.maxX out.maxY out.maxZ
        (vkceCubicBezierReal (vkceSampleReal bz[0]!) (vkceSampleReal bz[1]!)
          (vkceSampleReal bz[2]!) (vkceSampleReal bz[3]!) t)) := by
  obtain ⟨hn2, _, hnLen, htaN, htaD1, htaD2, htbN, htbD1, htbD2, _, _, _, _,
    hSa, hSb, hPts, hStep, _, hBez⟩ := hCert
  have hAabbPts : ∀ p ∈ pts,
      let (mnX, mnY, mnZ, mxX, mxY, mxZ) := vkceSamplesAabb pts
      mnX ≤ vkceFloorDiv p.xQ p.q ∧ vkceCeilDiv p.xQ p.q ≤ mxX ∧
      mnY ≤ vkceFloorDiv p.yQ p.q ∧ vkceCeilDiv p.yQ p.q ≤ mxY ∧
      mnZ ≤ vkceFloorDiv p.zQ p.q ∧ vkceCeilDiv p.zQ p.q ≤ mxZ := by
    cases hPtsEq : pts with
    | nil => simp [hPtsEq] at hnLen; omega
    | cons p0 rest =>
      intro p hp
      unfold vkceSamplesAabb
      have hF := vkce_samplesAabb_fold_encloses rest
        (vkceFloorDiv p0.xQ p0.q) (vkceFloorDiv p0.yQ p0.q) (vkceFloorDiv p0.zQ p0.q)
        (vkceCeilDiv p0.xQ p0.q) (vkceCeilDiv p0.yQ p0.q) (vkceCeilDiv p0.zQ p0.q)
      rcases List.mem_cons.mp hp with rfl | hIn
      · exact ⟨hF.1, hF.2.2.2.1, hF.2.1, hF.2.2.2.2.1, hF.2.2.1, hF.2.2.2.2.2.1⟩
      · exact hF.2.2.2.2.2.2 p hIn
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨_, _, _, hTolA, hTolB⟩ := hPts k hk
    have hRa := vkcb_surf_tol_ok_q_real_iff hSa (by omega : 0 < cfg.tolADen) hTolA
    have hRb := vkcb_surf_tol_ok_q_real_iff hSb (by omega : 0 < cfg.tolBDen) hTolB
    refine ⟨hRa.1, hRa.2, hRb.1, hRb.2, ?_⟩
    have hInS := hAabbPts pts[k] (List.getElem_mem hk)
    have hqPos : 0 < pts[k].q := by have := hTolA.1; dsimp [vkceSampleToVkcb] at this; omega
    dsimp only [vkceSsiChainCertOut]
    by_cases hb : cfg.hasBezier = 1
    · simp only [hb, ↓reduceIte]
      obtain ⟨_, _, _, _, hSub⟩ := hBez hb
      exact vkce_sample_in_aabb_of_floor_ceil hqPos
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [hb, ↓reduceIte]
      exact vkce_sample_in_aabb_of_floor_ceil hqPos
        hInS.1 hInS.2.1 hInS.2.2.1 hInS.2.2.2.1 hInS.2.2.2.2.1 hInS.2.2.2.2.2
  · intro i j hi hj hij
    induction j with
    | zero => omega
    | succ j' ih =>
      have hStepJ := (hStep j' hj).1
      by_cases hEq : i = j'
      · subst hEq; exact hStepJ
      · have hPrev := ih (by omega) (by omega)
        omega
  · intro hb t ht0 ht1
    obtain ⟨hbLen, hBzRng, _, _, _⟩ := hBez hb
    dsimp only [vkceSsiChainCertOut]
    simp only [hb, ↓reduceIte]
    have hTake : bz.take 4 = [bz[0]!, bz[1]!, bz[2]!, bz[3]!] := by
      match bz, hbLen with
      | c0 :: c1 :: c2 :: c3 :: _, _ => rfl
    have hAabbBz : ∀ p ∈ bz.take 4,
        let (mnX, mnY, mnZ, mxX, mxY, mxZ) := vkceSamplesAabb (bz.take 4)
        mnX ≤ vkceFloorDiv p.xQ p.q ∧ vkceCeilDiv p.xQ p.q ≤ mxX ∧
        mnY ≤ vkceFloorDiv p.yQ p.q ∧ vkceCeilDiv p.yQ p.q ≤ mxY ∧
        mnZ ≤ vkceFloorDiv p.zQ p.q ∧ vkceCeilDiv p.zQ p.q ≤ mxZ := by
      rw [hTake]
      intro p hp
      unfold vkceSamplesAabb
      have hF := vkce_samplesAabb_fold_encloses [bz[1]!, bz[2]!, bz[3]!]
        (vkceFloorDiv bz[0]!.xQ bz[0]!.q) (vkceFloorDiv bz[0]!.yQ bz[0]!.q)
        (vkceFloorDiv bz[0]!.zQ bz[0]!.q) (vkceCeilDiv bz[0]!.xQ bz[0]!.q)
        (vkceCeilDiv bz[0]!.yQ bz[0]!.q) (vkceCeilDiv bz[0]!.zQ bz[0]!.q)
      rcases List.mem_cons.mp hp with rfl | hIn
      · exact ⟨hF.1, hF.2.2.2.1, hF.2.1, hF.2.2.2.2.1, hF.2.2.1, hF.2.2.2.2.2.1⟩
      · exact hF.2.2.2.2.2.2 p hIn
    have hCtrlIn : ∀ j < 4,
        let (mnX, mnY, mnZ, mxX, mxY, mxZ) := vkceSamplesAabb (bz.take 4)
        vkcePtInAabbReal mnX mnY mnZ mxX mxY mxZ (vkceSampleReal (bz.getD j default)) := by
      intro j hj
      have hMem : bz.getD j default ∈ bz.take 4 := by
        rw [hTake]
        match bz, hbLen, j, hj with
        | c0 :: c1 :: c2 :: c3 :: _, _, 0, _ => simp
        | c0 :: c1 :: c2 :: c3 :: _, _, 1, _ => simp
        | c0 :: c1 :: c2 :: c3 :: _, _, 2, _ => simp
        | c0 :: c1 :: c2 :: c3 :: _, _, 3, _ => simp
      have hEnc := hAabbBz _ hMem
      have hqPos : 0 < (bz.getD j default).q := by have := (hBzRng j hj).1; omega
      exact vkce_sample_in_aabb_of_floor_ceil hqPos
        hEnc.1 hEnc.2.1 hEnc.2.2.1 hEnc.2.2.2.1 hEnc.2.2.2.2.1 hEnc.2.2.2.2.2
    have hGet0 : bz[0]! = bz.getD 0 default := by
      match bz, hbLen with | _ :: _ :: _ :: _ :: _, _ => rfl
    have hGet1 : bz[1]! = bz.getD 1 default := by
      match bz, hbLen with | _ :: _ :: _ :: _ :: _, _ => rfl
    have hGet2 : bz[2]! = bz.getD 2 default := by
      match bz, hbLen with | _ :: _ :: _ :: _ :: _, _ => rfl
    have hGet3 : bz[3]! = bz.getD 3 default := by
      match bz, hbLen with | _ :: _ :: _ :: _ :: _, _ => rfl
    rw [hGet0, hGet1, hGet2, hGet3]
    exact vkce_cubic_bezier_convex_hull_aabb _ _ _ _ _ _ _ _ _ _ t ht0 ht1
      (hCtrlIn 0 (by decide)) (hCtrlIn 1 (by decide))
      (hCtrlIn 2 (by decide)) (hCtrlIn 3 (by decide))

#assert_std3 vkce_ssi_chain_monotone_and_residual_sound

/-! ## 4. Layer 3: Gauss-Divergence Volume/Area & Multi-Shell Merger Theorems -/

public theorem vkce_tri_det_bound {t : VkceTri3Model} (ht : VkceTri3Valid t) :
    -(2 ^ 45 : Int) ≤ vkceTriDet t ∧ vkceTriDet t ≤ (2 ^ 45 : Int) := by
  obtain ⟨hx0, hy0, hz0, hx1, hy1, hz1, hx2, hy2, hz2, _⟩ := ht
  unfold vkceTriDet
  have hProd : ∀ a b : Int, -16384 ≤ a → a ≤ 16384 → -16384 ≤ b → b ≤ 16384 →
      -(16384 * 16384 : Int) ≤ a * b ∧ a * b ≤ (16384 * 16384 : Int) := by
    intro a b ha1 ha2 hb1 hb2
    have h1 : a.natAbs ≤ 16384 := by omega
    have h2 : b.natAbs ≤ 16384 := by omega
    have hm : a.natAbs * b.natAbs ≤ 16384 * 16384 := Nat.mul_le_mul h1 h2
    have hab : (a * b).natAbs = a.natAbs * b.natAbs := Int.natAbs_mul a b
    omega
  have hc1 := hProd t.y1 t.z2 hy1.1 hy1.2 hz2.1 hz2.2
  have hc2 := hProd t.z1 t.y2 hz1.1 hz1.2 hy2.1 hy2.2
  have hc3 := hProd t.z1 t.x2 hz1.1 hz1.2 hx2.1 hx2.2
  have hc4 := hProd t.x1 t.z2 hx1.1 hx1.2 hz2.1 hz2.2
  have hc5 := hProd t.x1 t.y2 hx1.1 hx1.2 hy2.1 hy2.2
  have hc6 := hProd t.y1 t.x2 hy1.1 hy1.2 hx2.1 hx2.2
  have hTerm : ∀ u c : Int, -16384 ≤ u → u ≤ 16384 →
      -(2 * 16384 * 16384 : Int) ≤ c → c ≤ (2 * 16384 * 16384 : Int) →
      -(2 ^ 43 : Int) ≤ u * c ∧ u * c ≤ (2 ^ 43 : Int) := by
    intro u c hu1 hu2 hc1' hc2'
    have h1 : u.natAbs ≤ 16384 := by omega
    have h2 : c.natAbs ≤ 2 * 16384 * 16384 := by omega
    have hm : u.natAbs * c.natAbs ≤ 16384 * (2 * 16384 * 16384) := Nat.mul_le_mul h1 h2
    have hab : (u * c).natAbs = u.natAbs * c.natAbs := Int.natAbs_mul u c
    omega
  have ht1 := hTerm t.x0 (t.y1 * t.z2 - t.z1 * t.y2) hx0.1 hx0.2 (by omega) (by omega)
  have ht2 := hTerm t.y0 (t.z1 * t.x2 - t.x1 * t.z2) hy0.1 hy0.2 (by omega) (by omega)
  have ht3 := hTerm t.z0 (t.x1 * t.y2 - t.y1 * t.x2) hz0.1 hz0.2 (by omega) (by omega)
  omega

#assert_std3 vkce_tri_det_bound

public theorem vkce_tri_normSq_bound {t : VkceTri3Model} (ht : VkceTri3Valid t) :
    vkceTriNormSq t < 2 ^ 64 ∧ vkceTriArea2Lo t ≤ 2 ^ 32 ∧ vkceTriArea2Ceil t ≤ 2 ^ 32 ∧
    vkceTriVol6Err t < 2 ^ 50 ∧ vkceTriArea2Hi t < 2 ^ 36 := by
  obtain ⟨hx0, hy0, hz0, hx1, hy1, hz1, hx2, hy2, hz2, hEps⟩ := ht
  have hDiff : ∀ u v : Int, -16384 ≤ u → u ≤ 16384 → -16384 ≤ v → v ≤ 16384 →
      (u - v).natAbs ≤ 32768 := by intro u v _ _ _ _; omega
  have hax := hDiff t.x1 t.x0 hx1.1 hx1.2 hx0.1 hx0.2
  have hay := hDiff t.y1 t.y0 hy1.1 hy1.2 hy0.1 hy0.2
  have haz := hDiff t.z1 t.z0 hz1.1 hz1.2 hz0.1 hz0.2
  have hbx := hDiff t.x2 t.x0 hx2.1 hx2.2 hx0.1 hx0.2
  have hby := hDiff t.y2 t.y0 hy2.1 hy2.2 hy0.1 hy0.2
  have hbz := hDiff t.z2 t.z0 hz2.1 hz2.2 hz0.1 hz0.2
  have hCross : ∀ a1 b2 a2 b1 : Int,
      a1.natAbs ≤ 32768 → b2.natAbs ≤ 32768 → a2.natAbs ≤ 32768 → b1.natAbs ≤ 32768 →
      (a1 * b2 - a2 * b1).natAbs ≤ 2 ^ 31 := by
    intro a1 b2 a2 b1 ha1 hb2 ha2 hb1
    have h1 : (a1 * b2).natAbs ≤ 32768 * 32768 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha1 hb2
    have h2 : (a2 * b1).natAbs ≤ 32768 * 32768 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha2 hb1
    omega
  have hnx := hCross (t.y1 - t.y0) (t.z2 - t.z0) (t.z1 - t.z0) (t.y2 - t.y0) hay hbz haz hby
  have hny := hCross (t.z1 - t.z0) (t.x2 - t.x0) (t.x1 - t.x0) (t.z2 - t.z0) haz hbx hax hbz
  have hnz := hCross (t.x1 - t.x0) (t.y2 - t.y0) (t.y1 - t.y0) (t.x2 - t.x0) hax hby hay hbx
  have hSq : ∀ c : Int, c.natAbs ≤ 2 ^ 31 → 0 ≤ c * c ∧ c * c ≤ (2 ^ 62 : Int) := by
    intro c hc
    have h1 : (c * c).natAbs ≤ 2 ^ 31 * 2 ^ 31 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hc hc
    have hnn : 0 ≤ c * c := by
      by_cases h0 : 0 ≤ c
      · exact Int.mul_nonneg h0 h0
      · have hNeg := Int.mul_nonneg (by omega : 0 ≤ -c) (by omega : 0 ≤ -c); grind
    omega
  have hsx := hSq _ hnx; have hsy := hSq _ hny; have hsz := hSq _ hnz
  have hNsqLt : vkceTriNormSq t < 2 ^ 64 := by
    unfold vkceTriNormSq; dsimp only; omega
  have hSqrt := vkce_isqrt64_exact (vkceTriNormSq t) hNsqLt
  have hLoLe : vkceTriArea2Lo t ≤ 2 ^ 32 := by
    unfold vkceTriArea2Lo
    exact Classical.byContradiction fun hGt => by
      have hGe : 2 ^ 32 + 1 ≤ vkceIsqrt64 (vkceTriNormSq t) := by omega
      have hSqGe : (2 ^ 32 + 1) * (2 ^ 32 + 1) ≤
          vkceIsqrt64 (vkceTriNormSq t) * vkceIsqrt64 (vkceTriNormSq t) :=
        Nat.mul_le_mul hGe hGe
      omega
  have hCeilLe : vkceTriArea2Ceil t ≤ 2 ^ 32 := by
    unfold vkceTriArea2Ceil
    dsimp only
    by_cases hStrict : vkceIsqrt64 (vkceTriNormSq t) * vkceIsqrt64 (vkceTriNormSq t) <
        vkceTriNormSq t
    · rw [ite_eq_left hStrict]
      exact Classical.byContradiction fun hGt => by
        unfold vkceTriArea2Lo at hLoLe
        have hEq : vkceIsqrt64 (vkceTriNormSq t) = 2 ^ 32 := by omega
        rw [hEq] at hStrict; omega
    · rw [ite_eq_right hStrict]; exact hLoLe
  have hErrLt : vkceTriVol6Err t < 2 ^ 50 := by
    unfold vkceTriVol6Err
    rw [Nat.mul_assoc]
    have h1 : t.epsChord * vkceTriArea2Ceil t ≤ 16384 * 2 ^ 32 :=
      Nat.mul_le_mul hEps hCeilLe
    omega
  have hHiLt : vkceTriArea2Hi t < 2 ^ 36 := by
    unfold vkceTriArea2Hi; dsimp only
    rw [Nat.mul_assoc]
    have hL1 : (t.x1 - t.x0).natAbs + (t.y1 - t.y0).natAbs + (t.z1 - t.z0).natAbs +
        (t.x2 - t.x0).natAbs + (t.y2 - t.y0).natAbs + (t.z2 - t.z0).natAbs ≤ 6 * 32768 := by omega
    have hMul : t.epsChord * ((t.x1 - t.x0).natAbs + (t.y1 - t.y0).natAbs +
        (t.z1 - t.z0).natAbs + (t.x2 - t.x0).natAbs + (t.y2 - t.y0).natAbs +
        (t.z2 - t.z0).natAbs) ≤ 16384 * (6 * 32768) := Nat.mul_le_mul hEps hL1
    omega
  exact ⟨hNsqLt, hLoLe, hCeilLe, hErrLt, hHiLt⟩

#assert_std3 vkce_tri_normSq_bound

/-- Concrete closed unit-10 cube `[0, 10]^3` (`12` outward-oriented triangles, `eps_chord = 0`). -/
public def witVkceCube10Tris : List VkceTri3Model :=
  [ ⟨0, 0, 0, 0, 10, 0, 10, 10, 0, 0⟩, ⟨0, 0, 0, 10, 10, 0, 10, 0, 0, 0⟩
  , ⟨0, 0, 10, 10, 0, 10, 10, 10, 10, 0⟩, ⟨0, 0, 10, 10, 10, 10, 0, 10, 10, 0⟩
  , ⟨0, 0, 0, 10, 0, 0, 10, 0, 10, 0⟩, ⟨0, 0, 0, 10, 0, 10, 0, 0, 10, 0⟩
  , ⟨0, 10, 0, 0, 10, 10, 10, 10, 10, 0⟩, ⟨0, 10, 0, 10, 10, 10, 10, 10, 0, 0⟩
  , ⟨0, 0, 0, 0, 0, 10, 0, 10, 10, 0⟩, ⟨0, 0, 0, 0, 10, 10, 0, 10, 0, 0⟩
  , ⟨10, 0, 0, 10, 10, 0, 10, 10, 10, 0⟩, ⟨10, 0, 0, 10, 10, 10, 10, 0, 10, 0⟩ ]

/-- **Exact Gauss-Divergence 128-Bit Volume & Error-Bracket Soundness Theorem
(`vkce_vol_area_divergence_exact`)**:
1. For ANY valid triangle mesh `tris` (`tris.length ≤ 16384`),
   `acc = vkceAccPolyVolArea init tris 1`
   satisfies exact `6 * V = Σ det(v0, v1, v2)`, exact `area2Sq = Σ ||n_i||^2`, rigorous volume
   error enclosure `vol6Lo ≤ v6True ≤ vol6Hi`, and exact per-triangle square-root enclosure.
2. Concrete `[0, 10]^3` closed cube witness (`12` triangles): exact `6 * V = 6000` (`V = 1000`),
   exact `2 * Area = 1200` (`Area = 600`), exact `vol6Lo = vol6Hi = 6000`! -/
public theorem vkce_vol_area_divergence_exact :
    (∀ (init : VkceVolAreaAccModel) (tris : List VkceTri3Model) (v6True : Int),
      tris.length ≤ vkceMaxTris →
      (∀ t ∈ tris, VkceTri3Valid t) →
      let v6Sum := tris.foldl (fun a t => a + vkceTriDet t) 0
      let errSum := tris.foldl (fun a t => a + (vkceTriVol6Err t : Int)) 0
      let sqSum := tris.foldl (fun a t => a + (vkceTriNormSq t : Int)) 0
      let acc := vkceAccPolyVolArea init tris 1
      vkabI128Val acc.vol6 = v6Sum ∧
      vkabI128Val acc.area2Sq = sqSum ∧
      vkabI128Val acc.vol6Err = errSum ∧
      0 ≤ errSum ∧
      vkabI128Val acc.vol6Lo = v6Sum - errSum ∧
      vkabI128Val acc.vol6Hi = v6Sum + errSum ∧
      (-errSum ≤ v6True - v6Sum ∧ v6True - v6Sum ≤ errSum →
        vkabI128Val acc.vol6Lo ≤ v6True ∧ v6True ≤ vkabI128Val acc.vol6Hi) ∧
      (∀ t ∈ tris,
        vkceTriArea2Lo t * vkceTriArea2Lo t ≤ vkceTriNormSq t ∧
        vkceTriNormSq t ≤ vkceTriArea2Ceil t * vkceTriArea2Ceil t)) ∧
    (let acc := vkceAccPolyVolArea default witVkceCube10Tris 1
     vkabI128Val acc.vol6 = 6000 ∧
     vkabI128Val acc.vol6Lo = 6000 ∧
     vkabI128Val acc.vol6Hi = 6000 ∧
     vkabI128Val acc.area2Lo = 1200 ∧
     vkabI128Val acc.area2Hi = 1200 ∧
     acc.nTris = 12) := by
  refine ⟨?_, by decide⟩
  intro init tris v6True hLen hValid
  have hFoldBnd : ∀ (l : List VkceTri3Model) (f : VkceTri3Model → Int) (B acc0 : Int),
      0 ≤ B → (∀ t ∈ l, -B ≤ f t ∧ f t ≤ B) →
      acc0 - (l.length : Int) * B ≤ l.foldl (fun a t => a + f t) acc0 ∧
      l.foldl (fun a t => a + f t) acc0 ≤ acc0 + (l.length : Int) * B := by
    intro l f B acc0 hB hf
    induction l generalizing acc0 with
    | nil => simp
    | cons t rest ih =>
      simp only [List.foldl, List.length_cons]
      have ht := hf t (List.mem_cons_self ..)
      have hr := ih (acc0 + f t) (fun x hx => hf x (List.mem_cons_of_mem t hx))
      have hMul : ((rest.length + 1 : Nat) : Int) * B = (rest.length : Int) * B + B := by
        rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      omega
  have hFoldNN : ∀ (l : List VkceTri3Model) (f : VkceTri3Model → Int) (acc0 : Int),
      0 ≤ acc0 → (∀ t ∈ l, 0 ≤ f t) →
      0 ≤ l.foldl (fun a t => a + f t) acc0 := by
    intro l f acc0 h0 hf
    induction l generalizing acc0 with
    | nil => exact h0
    | cons t rest ih =>
      exact ih (acc0 + f t) (by have := hf t (List.mem_cons_self ..); omega)
        (fun x hx => hf x (List.mem_cons_of_mem t hx))
  have hV6 := hFoldBnd tris vkceTriDet (2 ^ 45) 0 (by decide)
    (fun t ht => vkce_tri_det_bound (hValid t ht))
  have hErr := hFoldBnd tris (fun t => (vkceTriVol6Err t : Int)) (2 ^ 50) 0 (by decide)
    (fun t ht => by have := (vkce_tri_normSq_bound (hValid t ht)).2.2.2.1; omega)
  have hSq := hFoldBnd tris (fun t => (vkceTriNormSq t : Int)) (2 ^ 64) 0 (by decide)
    (fun t ht => by have := (vkce_tri_normSq_bound (hValid t ht)).1; omega)
  have hErrNN := hFoldNN tris (fun t => (vkceTriVol6Err t : Int)) 0 (by omega)
    (fun t _ => by omega)
  have hLenI : (tris.length : Int) ≤ 16384 := by
    change tris.length ≤ 16384 at hLen; omega
  have hInV6 : vkceInI128 (tris.foldl (fun a t => a + vkceTriDet t) 0) := by
    have h1 : (tris.length : Int) * (2 ^ 45 : Int) ≤ 16384 * (2 ^ 45 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    constructor <;> omega
  have hInErr : vkceInI128 (tris.foldl (fun a t => a + (vkceTriVol6Err t : Int)) 0) := by
    have h1 : (tris.length : Int) * (2 ^ 50 : Int) ≤ 16384 * (2 ^ 50 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    constructor <;> omega
  have hInSq : vkceInI128 (tris.foldl (fun a t => a + (vkceTriNormSq t : Int)) 0) := by
    have h1 : (tris.length : Int) * (2 ^ 64 : Int) ≤ 16384 * (2 ^ 64 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    constructor <;> omega
  have hInLo : vkceInI128 (tris.foldl (fun a t => a + vkceTriDet t) 0 -
      tris.foldl (fun a t => a + (vkceTriVol6Err t : Int)) 0) := by
    have h1 : (tris.length : Int) * (2 ^ 45 : Int) ≤ 16384 * (2 ^ 45 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    have h2 : (tris.length : Int) * (2 ^ 50 : Int) ≤ 16384 * (2 ^ 50 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    constructor <;> omega
  have hInHi : vkceInI128 (tris.foldl (fun a t => a + vkceTriDet t) 0 +
      tris.foldl (fun a t => a + (vkceTriVol6Err t : Int)) 0) := by
    have h1 : (tris.length : Int) * (2 ^ 45 : Int) ≤ 16384 * (2 ^ 45 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    have h2 : (tris.length : Int) * (2 ^ 50 : Int) ≤ 16384 * (2 ^ 50 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    constructor <;> omega
  dsimp only [vkceAccPolyVolArea]
  simp only [↓reduceIte]
  rw [vkce_i128_val_ofInt hInV6, vkce_i128_val_ofInt hInSq, vkce_i128_val_ofInt hInErr,
      vkce_i128_val_ofInt hInLo, vkce_i128_val_ofInt hInHi]
  refine ⟨rfl, rfl, rfl, hErrNN, rfl, rfl, fun ⟨hL, hU⟩ => ⟨by omega, by omega⟩, fun t ht => ?_⟩
  have hNsq := (vkce_tri_normSq_bound (hValid t ht)).1
  have hSqE := vkce_isqrt64_exact (vkceTriNormSq t) hNsq
  refine ⟨hSqE.1, ?_⟩
  unfold vkceTriArea2Ceil; dsimp only
  by_cases hStrict : vkceIsqrt64 (vkceTriNormSq t) * vkceIsqrt64 (vkceTriNormSq t) <
      vkceTriNormSq t
  · rw [ite_eq_left hStrict]; omega
  · rw [ite_eq_right hStrict]; omega

#assert_std3 vkce_vol_area_divergence_exact

/-- **Incremental Batch-Composition & Associativity Theorem (`vkce_vol_area_incremental_exact`)**:
1. For ANY in-range accumulator `acc0` (`VkceAccInRange acc0`, 64-bit low limbs) and valid batch
   `tris` (`tris.length ≤ vkceMaxTris`), `acc = vkceAccPolyVolArea acc0 tris 0` adds exact 128-bit
   `vol6`, `vol6Err`, `area2Sq`, `area2Lo`, `area2Hi`, updates `[vol6Lo, vol6Hi]` & `nTris`, and
   preserves exact volume error-bracket enclosure.
2. **Exact Batch Associativity**: accumulating `t1` (`reset = 1`) followed by `t2` (`reset = 0`)
   yields the bit-for-bit identical 128-bit accumulator as accumulating `t1 ++ t2` (`reset = 1`)! -/
public theorem vkce_vol_area_incremental_exact :
    (∀ (acc0 : VkceVolAreaAccModel) (tris : List VkceTri3Model) (v6True : Int),
      VkceAccInRange acc0 →
      acc0.vol6.lo < 2 ^ 64 → acc0.vol6Err.lo < 2 ^ 64 → acc0.area2Sq.lo < 2 ^ 64 →
      acc0.area2Lo.lo < 2 ^ 64 → acc0.area2Hi.lo < 2 ^ 64 →
      tris.length ≤ vkceMaxTris → (∀ t ∈ tris, VkceTri3Valid t) →
      let acc := vkceAccPolyVolArea acc0 tris 0
      let v6Sum := tris.foldl (fun a t => a + vkceTriDet t) (vkabI128Val acc0.vol6)
      let errSum := tris.foldl (fun a t => a + (vkceTriVol6Err t : Int)) (vkabI128Val acc0.vol6Err)
      let sqSum := tris.foldl (fun a t => a + (vkceTriNormSq t : Int)) (vkabI128Val acc0.area2Sq)
      let loSum := tris.foldl (fun a t => a + (vkceTriArea2Lo t : Int)) (vkabI128Val acc0.area2Lo)
      let hiSum := tris.foldl (fun a t => a + (vkceTriArea2Hi t : Int)) (vkabI128Val acc0.area2Hi)
      vkabI128Val acc.vol6 = v6Sum ∧
      vkabI128Val acc.vol6Err = errSum ∧
      vkabI128Val acc.area2Sq = sqSum ∧
      vkabI128Val acc.area2Lo = loSum ∧
      vkabI128Val acc.area2Hi = hiSum ∧
      vkabI128Val acc.vol6Lo = v6Sum - errSum ∧
      vkabI128Val acc.vol6Hi = v6Sum + errSum ∧
      acc.nTris = acc0.nTris + tris.length ∧
      (-errSum ≤ v6True - v6Sum ∧ v6True - v6Sum ≤ errSum →
        vkabI128Val acc.vol6Lo ≤ v6True ∧ v6True ≤ vkabI128Val acc.vol6Hi)) ∧
    (∀ (init : VkceVolAreaAccModel) (t1 t2 : List VkceTri3Model),
      t1.length + t2.length ≤ vkceMaxTris →
      (∀ t ∈ t1, VkceTri3Valid t) → (∀ t ∈ t2, VkceTri3Valid t) →
      vkceAccPolyVolArea (vkceAccPolyVolArea init t1 1) t2 0 =
        vkceAccPolyVolArea init (t1 ++ t2) 1) := by
  have hFoldBnd : ∀ (l : List VkceTri3Model) (f : VkceTri3Model → Int) (B acc0 : Int),
      0 ≤ B → (∀ t ∈ l, -B ≤ f t ∧ f t ≤ B) →
      acc0 - (l.length : Int) * B ≤ l.foldl (fun a t => a + f t) acc0 ∧
      l.foldl (fun a t => a + f t) acc0 ≤ acc0 + (l.length : Int) * B := by
    intro l f B acc0 hB hf
    induction l generalizing acc0 with
    | nil => simp
    | cons t rest ih =>
      simp only [List.foldl, List.length_cons]
      have ht := hf t (List.mem_cons_self ..)
      have hr := ih (acc0 + f t) (fun x hx => hf x (List.mem_cons_of_mem t hx))
      have hMul : ((rest.length + 1 : Nat) : Int) * B = (rest.length : Int) * B + B := by
        rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      omega
  have hI128Bnd : ∀ (x : VkabI128Model), -vkceShellHiMax ≤ x.hi → x.hi ≤ vkceShellHiMax →
      x.lo < 2 ^ 64 → -(2 ^ 115 : Int) ≤ vkabI128Val x ∧ vkabI128Val x ≤ (2 ^ 115 : Int) := by
    intro x h1 h2 hlo
    unfold vkabI128Val vkceShellHiMax at *; omega
  constructor
  · intro acc0 tris v6True hRng hLo1 hLo2 hLo3 hLo4 hLo5 hLen hValid
    obtain ⟨hv1, hv2, he1, he2, hs1, hs2, hl1, hl2, hh1, hh2⟩ := hRng
    have hbV := hI128Bnd acc0.vol6 hv1 hv2 hLo1
    have hbE := hI128Bnd acc0.vol6Err (by unfold vkceShellHiMax at *; omega) he2 hLo2
    have hbS := hI128Bnd acc0.area2Sq (by unfold vkceShellHiMax at *; omega) hs2 hLo3
    have hbL := hI128Bnd acc0.area2Lo (by unfold vkceShellHiMax at *; omega) hl2 hLo4
    have hbH := hI128Bnd acc0.area2Hi (by unfold vkceShellHiMax at *; omega) hh2 hLo5
    have hV6 := hFoldBnd tris vkceTriDet (2 ^ 45) (vkabI128Val acc0.vol6) (by decide)
      (fun t ht => vkce_tri_det_bound (hValid t ht))
    have hErr := hFoldBnd tris (fun t => (vkceTriVol6Err t : Int)) (2 ^ 50)
      (vkabI128Val acc0.vol6Err) (by decide)
      (fun t ht => by have := (vkce_tri_normSq_bound (hValid t ht)).2.2.2.1; omega)
    have hSq := hFoldBnd tris (fun t => (vkceTriNormSq t : Int)) (2 ^ 64)
      (vkabI128Val acc0.area2Sq) (by decide)
      (fun t ht => by have := (vkce_tri_normSq_bound (hValid t ht)).1; omega)
    have hLo := hFoldBnd tris (fun t => (vkceTriArea2Lo t : Int)) (2 ^ 32)
      (vkabI128Val acc0.area2Lo) (by decide)
      (fun t ht => by have := (vkce_tri_normSq_bound (hValid t ht)).2.1; omega)
    have hHi := hFoldBnd tris (fun t => (vkceTriArea2Hi t : Int)) (2 ^ 36)
      (vkabI128Val acc0.area2Hi) (by decide)
      (fun t ht => by have := (vkce_tri_normSq_bound (hValid t ht)).2.2.2.2; omega)
    have hLenI : (tris.length : Int) ≤ 16384 := by unfold vkceMaxTris at hLen; omega
    have hM1 : (tris.length : Int) * (2 ^ 64 : Int) ≤ 16384 * (2 ^ 64 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    have hM2 : (tris.length : Int) * (2 ^ 50 : Int) ≤ 16384 * (2 ^ 50 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    have hM3 : (tris.length : Int) * (2 ^ 45 : Int) ≤ 16384 * (2 ^ 45 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    have hM4 : (tris.length : Int) * (2 ^ 36 : Int) ≤ 16384 * (2 ^ 36 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    have hM5 : (tris.length : Int) * (2 ^ 32 : Int) ≤ 16384 * (2 ^ 32 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    dsimp only [vkceAccPolyVolArea]; simp only [Nat.zero_ne_one, ↓reduceIte]
    rw [vkce_i128_val_ofInt (by constructor <;> omega),
        vkce_i128_val_ofInt (by constructor <;> omega),
        vkce_i128_val_ofInt (by constructor <;> omega),
        vkce_i128_val_ofInt (by constructor <;> omega),
        vkce_i128_val_ofInt (by constructor <;> omega),
        vkce_i128_val_ofInt (by constructor <;> omega),
        vkce_i128_val_ofInt (by constructor <;> omega)]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, fun ⟨hL, hU⟩ => ⟨by omega, by omega⟩⟩
  · intro init t1 t2 hLen hV1 hV2
    have hLenI : (t1.length : Int) ≤ 16384 := by unfold vkceMaxTris at hLen; omega
    have hV6 := hFoldBnd t1 vkceTriDet (2 ^ 45) 0 (by decide)
      (fun t ht => vkce_tri_det_bound (hV1 t ht))
    have hErr := hFoldBnd t1 (fun t => (vkceTriVol6Err t : Int)) (2 ^ 50) 0 (by decide)
      (fun t ht => by have := (vkce_tri_normSq_bound (hV1 t ht)).2.2.2.1; omega)
    have hSq := hFoldBnd t1 (fun t => (vkceTriNormSq t : Int)) (2 ^ 64) 0 (by decide)
      (fun t ht => by have := (vkce_tri_normSq_bound (hV1 t ht)).1; omega)
    have hLo := hFoldBnd t1 (fun t => (vkceTriArea2Lo t : Int)) (2 ^ 32) 0 (by decide)
      (fun t ht => by have := (vkce_tri_normSq_bound (hV1 t ht)).2.1; omega)
    have hHi := hFoldBnd t1 (fun t => (vkceTriArea2Hi t : Int)) (2 ^ 36) 0 (by decide)
      (fun t ht => by have := (vkce_tri_normSq_bound (hV1 t ht)).2.2.2.2; omega)
    have hM1 : (t1.length : Int) * (2 ^ 64 : Int) ≤ 16384 * (2 ^ 64 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    have hM2 : (t1.length : Int) * (2 ^ 50 : Int) ≤ 16384 * (2 ^ 50 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    have hM3 : (t1.length : Int) * (2 ^ 45 : Int) ≤ 16384 * (2 ^ 45 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    have hM4 : (t1.length : Int) * (2 ^ 36 : Int) ≤ 16384 * (2 ^ 36 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    have hM5 : (t1.length : Int) * (2 ^ 32 : Int) ≤ 16384 * (2 ^ 32 : Int) :=
      Int.mul_le_mul_of_nonneg_right hLenI (by decide)
    dsimp only [vkceAccPolyVolArea]
    simp only [↓reduceIte, Nat.zero_ne_one, List.foldl_append, List.length_append, Nat.zero_add]
    rw [vkce_i128_val_ofInt (by constructor <;> omega),
        vkce_i128_val_ofInt (by constructor <;> omega),
        vkce_i128_val_ofInt (by constructor <;> omega),
        vkce_i128_val_ofInt (by constructor <;> omega),
        vkce_i128_val_ofInt (by constructor <;> omega)]

#assert_std3 vkce_vol_area_incremental_exact

/-- Concrete hollow-box (`BREP_WITH_VOIDS`) witness: `[0, 10]^3` outer + `[2, 8]^3` cavity. -/
@[expose] public def witVkceHollowBoxShells : List VkceShellDescModel :=
  [ { vol6 := vkabI128OfInt 6000, vol6Err := vkabI128OfInt 0
      area2Lo := vkabI128OfInt 1200, area2Hi := vkabI128OfInt 1200
      minX := 0, minY := 0, minZ := 0, maxX := 10, maxY := 10, maxZ := 10
      isCavity := 0, pad := 0 }
  , { vol6 := vkabI128OfInt (-1296), vol6Err := vkabI128OfInt 0
      area2Lo := vkabI128OfInt 432, area2Hi := vkabI128OfInt 432
      minX := 2, minY := 2, minZ := 2, maxX := 8, maxY := 8, maxZ := 8
      isCavity := 1, pad := 0 } ]

private theorem vkce_merge_pass1_inv
    (shells : List VkceShellDescModel)
    (v6 err al ah mnX mnY mnZ mxX mxY mxZ : Int) (nOut nCav : Nat)
    {v6' err' al' ah' mnX' mnY' mnZ' mxX' mxY' mxZ' : Int} {nOut' nCav' : Nat}
    (hLo : ∀ sh ∈ shells, sh.vol6.lo < 2 ^ 64 ∧ sh.vol6Err.lo < 2 ^ 64 ∧
      sh.area2Lo.lo < 2 ^ 64 ∧ sh.area2Hi.lo < 2 ^ 64)
    (hAlAh : al ≤ ah)
    (hBnd0 : -((nOut + nCav : Nat) : Int) * (2 ^ 115 : Int) ≤ v6 ∧
      v6 ≤ ((nOut + nCav : Nat) : Int) * (2 ^ 115 : Int) ∧
      0 ≤ err ∧ err ≤ ((nOut + nCav : Nat) : Int) * (2 ^ 115 : Int) ∧
      0 ≤ al ∧ al ≤ ((nOut + nCav : Nat) : Int) * (2 ^ 115 : Int) ∧
      0 ≤ ah ∧ ah ≤ ((nOut + nCav : Nat) : Int) * (2 ^ 115 : Int))
    (hEq : vkceMergeShellsEval.pass1 v6 err al ah mnX mnY mnZ mxX mxY mxZ nOut nCav shells =
      (vkceOk, v6', err', al', ah', mnX', mnY', mnZ', mxX', mxY', mxZ', nOut', nCav')) :
    v6' = shells.foldl (fun a sh => a + vkabI128Val sh.vol6) v6 ∧
    err' = shells.foldl (fun a sh => a + vkabI128Val sh.vol6Err) err ∧
    al' = shells.foldl (fun a sh => a + vkabI128Val sh.area2Lo) al ∧
    ah' = shells.foldl (fun a sh => a + vkabI128Val sh.area2Hi) ah ∧
    al' ≤ ah' ∧ nOut' + nCav' = nOut + nCav + shells.length ∧
    -((nOut' + nCav' : Nat) : Int) * (2 ^ 115 : Int) ≤ v6' ∧
    v6' ≤ ((nOut' + nCav' : Nat) : Int) * (2 ^ 115 : Int) ∧
    0 ≤ err' ∧ err' ≤ ((nOut' + nCav' : Nat) : Int) * (2 ^ 115 : Int) ∧
    0 ≤ al' ∧ al' ≤ ((nOut' + nCav' : Nat) : Int) * (2 ^ 115 : Int) ∧
    0 ≤ ah' ∧ ah' ≤ ((nOut' + nCav' : Nat) : Int) * (2 ^ 115 : Int) ∧
    (0 < nOut → mnX' ≤ mnX ∧ mxX ≤ mxX' ∧ mnY' ≤ mnY ∧ mxY ≤ mxY' ∧
      mnZ' ≤ mnZ ∧ mxZ ≤ mxZ') ∧
    (∀ sh ∈ shells, sh.isCavity ≤ 1 ∧ (sh.isCavity = 0 →
      mnX' ≤ sh.minX ∧ sh.maxX ≤ mxX' ∧ mnY' ≤ sh.minY ∧ sh.maxY ≤ mxY' ∧
      mnZ' ≤ sh.minZ ∧ sh.maxZ ≤ mxZ')) := by
  induction shells generalizing v6 err al ah mnX mnY mnZ mxX mxY mxZ nOut nCav with
  | nil =>
    unfold vkceMergeShellsEval.pass1 at hEq
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hEq
    exact ⟨rfl, rfl, rfl, rfl, hAlAh, by simp, hBnd0.1, hBnd0.2.1, hBnd0.2.2.1, hBnd0.2.2.2.1,
      hBnd0.2.2.2.2.1, hBnd0.2.2.2.2.2.1, hBnd0.2.2.2.2.2.2.1, hBnd0.2.2.2.2.2.2.2,
      fun _ => ⟨Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _,
        Int.le_refl _, Int.le_refl _⟩, fun _ h => by cases h⟩
  | cons sh rest ih =>
    unfold vkceMergeShellsEval.pass1 at hEq; dsimp only at hEq
    split at hEq
    · simp only [Prod.mk.injEq, vkceErrDegenerate, vkceOk] at hEq; omega
    · rename_i hRngB
      have hRngT : (decide (sh.isCavity ≤ 1) &&
           decide (-vkceShellHiMax ≤ sh.vol6.hi) && decide (sh.vol6.hi ≤ vkceShellHiMax) &&
           decide (0 ≤ sh.vol6Err.hi) && decide (sh.vol6Err.hi ≤ vkceShellHiMax) &&
           decide (0 ≤ sh.area2Lo.hi) && decide (sh.area2Lo.hi ≤ vkceShellHiMax) &&
           decide (0 ≤ sh.area2Hi.hi) && decide (sh.area2Hi.hi ≤ vkceShellHiMax) &&
           decide (vkabI128Val sh.area2Lo ≤ vkabI128Val sh.area2Hi) &&
           decide (vkceInUv sh.minX) && decide (vkceInUv sh.minY) &&
           decide (vkceInUv sh.minZ) && decide (vkceInUv sh.maxX) &&
           decide (vkceInUv sh.maxY) && decide (vkceInUv sh.maxZ) &&
           decide (sh.minX ≤ sh.maxX) && decide (sh.minY ≤ sh.maxY) &&
           decide (sh.minZ ≤ sh.maxZ)) = true := by
        cases hE : (decide (sh.isCavity ≤ 1) && _) <;> simp_all
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hRngT
      have hLoSh := hLo sh (List.mem_cons_self ..)
      have hLoR : ∀ x ∈ rest, x.vol6.lo < 2 ^ 64 ∧ x.vol6Err.lo < 2 ^ 64 ∧
          x.area2Lo.lo < 2 ^ 64 ∧ x.area2Hi.lo < 2 ^ 64 :=
        fun x hx => hLo x (List.mem_cons_of_mem sh hx)
      have hV6S : -(2 ^ 115 : Int) ≤ vkabI128Val sh.vol6 ∧
          vkabI128Val sh.vol6 ≤ (2 ^ 115 : Int) := by
        unfold vkabI128Val vkceShellHiMax at *; omega
      have hErS : 0 ≤ vkabI128Val sh.vol6Err ∧ vkabI128Val sh.vol6Err ≤ (2 ^ 115 : Int) := by
        unfold vkabI128Val vkceShellHiMax at *; omega
      have hAlS : 0 ≤ vkabI128Val sh.area2Lo ∧ vkabI128Val sh.area2Lo ≤ (2 ^ 115 : Int) := by
        unfold vkabI128Val vkceShellHiMax at *; omega
      have hAhS : 0 ≤ vkabI128Val sh.area2Hi ∧ vkabI128Val sh.area2Hi ≤ (2 ^ 115 : Int) := by
        unfold vkabI128Val vkceShellHiMax at *; omega
      have hStepMul : ∀ k : Nat, ((k + 1 : Nat) : Int) * (2 ^ 115 : Int) =
          (k : Int) * (2 ^ 115 : Int) + (2 ^ 115 : Int) := fun k => by
        rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      by_cases hCav0 : sh.isCavity = 0
      · rw [ite_eq_left hCav0] at hEq
        by_cases hVLe : vkabI128Val sh.vol6 ≤ 0
        · rw [ite_eq_left hVLe] at hEq
          simp only [Prod.mk.injEq, vkceErrCertFail, vkceOk] at hEq; omega
        · rw [ite_eq_right hVLe] at hEq
          have hB1 : -(((nOut + 1 + nCav : Nat) : Int)) * (2 ^ 115 : Int) ≤
              v6 + vkabI128Val sh.vol6 ∧
            v6 + vkabI128Val sh.vol6 ≤ ((nOut + 1 + nCav : Nat) : Int) * (2 ^ 115 : Int) ∧
            0 ≤ err + vkabI128Val sh.vol6Err ∧
            err + vkabI128Val sh.vol6Err ≤ ((nOut + 1 + nCav : Nat) : Int) * (2 ^ 115 : Int) ∧
            0 ≤ al + vkabI128Val sh.area2Lo ∧
            al + vkabI128Val sh.area2Lo ≤ ((nOut + 1 + nCav : Nat) : Int) * (2 ^ 115 : Int) ∧
            0 ≤ ah + vkabI128Val sh.area2Hi ∧
            ah + vkabI128Val sh.area2Hi ≤ ((nOut + 1 + nCav : Nat) : Int) * (2 ^ 115 : Int) := by
            rw [show nOut + 1 + nCav = (nOut + nCav) + 1 by omega, Int.neg_mul, hStepMul]
            have h0 := hBnd0; rw [Int.neg_mul] at h0
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          have hRec := ih (v6 + vkabI128Val sh.vol6) (err + vkabI128Val sh.vol6Err)
            (al + vkabI128Val sh.area2Lo) (ah + vkabI128Val sh.area2Hi)
            (if nOut = 0 then sh.minX else if sh.minX < mnX then sh.minX else mnX)
            (if nOut = 0 then sh.minY else if sh.minY < mnY then sh.minY else mnY)
            (if nOut = 0 then sh.minZ else if sh.minZ < mnZ then sh.minZ else mnZ)
            (if nOut = 0 then sh.maxX else if mxX < sh.maxX then sh.maxX else mxX)
            (if nOut = 0 then sh.maxY else if mxY < sh.maxY then sh.maxY else mxY)
            (if nOut = 0 then sh.maxZ else if mxZ < sh.maxZ then sh.maxZ else mxZ)
            (nOut + 1) nCav hLoR (by omega) hB1 hEq
          have hMon := hRec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
          refine ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2.1,
            by simp only [List.length_cons]; omega,
            hRec.2.2.2.2.2.2.1, hRec.2.2.2.2.2.2.2.1, hRec.2.2.2.2.2.2.2.2.1,
            hRec.2.2.2.2.2.2.2.2.2.1, hRec.2.2.2.2.2.2.2.2.2.2.1,
            hRec.2.2.2.2.2.2.2.2.2.2.2.1, hRec.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hRec.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · intro hPos
            have hn0 : nOut ≠ 0 := by omega
            simp only [hn0, ↓reduceIte] at hMon
            exact ⟨by split at hMon <;> omega, by split at hMon <;> omega,
              by split at hMon <;> omega, by split at hMon <;> omega,
              by split at hMon <;> omega, by split at hMon <;> omega⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hIn
            · refine ⟨by omega, fun _ => ?_⟩
              by_cases hn0 : nOut = 0
              · simp only [hn0, ↓reduceIte] at hMon; exact hMon
              · simp only [hn0, ↓reduceIte] at hMon
                exact ⟨by split at hMon <;> omega, by split at hMon <;> omega,
                  by split at hMon <;> omega, by split at hMon <;> omega,
                  by split at hMon <;> omega, by split at hMon <;> omega⟩
            · exact hRec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s hIn
      · rw [ite_eq_right hCav0] at hEq
        by_cases hVGe : 0 ≤ vkabI128Val sh.vol6
        · rw [ite_eq_left hVGe] at hEq
          simp only [Prod.mk.injEq, vkceErrCertFail, vkceOk] at hEq; omega
        · rw [ite_eq_right hVGe] at hEq
          have hB2 : -(((nOut + (nCav + 1) : Nat) : Int)) * (2 ^ 115 : Int) ≤
              v6 + vkabI128Val sh.vol6 ∧
            v6 + vkabI128Val sh.vol6 ≤ ((nOut + (nCav + 1) : Nat) : Int) * (2 ^ 115 : Int) ∧
            0 ≤ err + vkabI128Val sh.vol6Err ∧
            err + vkabI128Val sh.vol6Err ≤ ((nOut + (nCav + 1) : Nat) : Int) * (2 ^ 115 : Int) ∧
            0 ≤ al + vkabI128Val sh.area2Lo ∧
            al + vkabI128Val sh.area2Lo ≤ ((nOut + (nCav + 1) : Nat) : Int) * (2 ^ 115 : Int) ∧
            0 ≤ ah + vkabI128Val sh.area2Hi ∧
            ah + vkabI128Val sh.area2Hi ≤ ((nOut + (nCav + 1) : Nat) : Int) * (2 ^ 115 : Int) := by
            rw [show nOut + (nCav + 1) = (nOut + nCav) + 1 by omega, Int.neg_mul, hStepMul]
            have h0 := hBnd0; rw [Int.neg_mul] at h0
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          have hRec := ih (v6 + vkabI128Val sh.vol6) (err + vkabI128Val sh.vol6Err)
            (al + vkabI128Val sh.area2Lo) (ah + vkabI128Val sh.area2Hi)
            mnX mnY mnZ mxX mxY mxZ nOut (nCav + 1) hLoR (by omega) hB2 hEq
          refine ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2.1,
            by simp only [List.length_cons]; omega,
            hRec.2.2.2.2.2.2.1, hRec.2.2.2.2.2.2.2.1, hRec.2.2.2.2.2.2.2.2.1,
            hRec.2.2.2.2.2.2.2.2.2.1, hRec.2.2.2.2.2.2.2.2.2.2.1,
            hRec.2.2.2.2.2.2.2.2.2.2.2.1, hRec.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hRec.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
          intro s hs
          rcases List.mem_cons.mp hs with rfl | hIn
          · exact ⟨by omega, fun h0 => absurd h0 hCav0⟩
          · exact hRec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s hIn

/-- **Universal Multi-Shell `BREP_WITH_VOIDS` Merger Soundness & Concrete Witnesses
(`vkce_merge_shell_vol_bounds_sound`)**:
1. **Universal Soundness**: for ANY list `shells` (with valid 64-bit low limbs), whenever
   `(rc, res) := vkceMergeShellsEval shells` succeeds (`rc = vkceOk`):
   - `1 ≤ res.nOuter ∧ res.nOuter + res.nCavity = shells.length`,
   - exact strict signed-volume positivity `0 < vkabI128Val res.totalVol6`,
   - exact 128-bit totals `totalVol6 = Σ vol6`, `totalVol6Lo = totalVol6 - Σ vol6Err`,
     `totalVol6Hi = totalVol6 + Σ vol6Err`, `totalArea2Lo = Σ area2Lo ≤ Σ area2Hi = totalArea2Hi`,
   - exact 3D AABB enclosure for EVERY shell (both outer AND cavity shells) inside `[min..max]`.
2. **Concrete hollow-box witness (`[0, 10]^3 \ [2, 8]^3`)**: `6*V = 4704 > 0`, `2*Area = 1632`,
   `nOuter = 1`, `nCavity = 1`, tight `[0, 10]^3` AABB.
3. **Concrete oversized-cavity rejection**: fails closed with `rc = 6` (`ERR_CERT_FAIL`). -/
public theorem vkce_merge_shell_vol_bounds_sound :
    (∀ (shells : List VkceShellDescModel),
      (∀ sh ∈ shells, sh.vol6.lo < 2 ^ 64 ∧ sh.vol6Err.lo < 2 ^ 64 ∧
        sh.area2Lo.lo < 2 ^ 64 ∧ sh.area2Hi.lo < 2 ^ 64) →
      let (rc, res) := vkceMergeShellsEval shells
      rc = vkceOk →
      1 ≤ res.nOuter ∧ res.nOuter + res.nCavity = shells.length ∧
      0 < vkabI128Val res.totalVol6 ∧
      vkabI128Val res.totalVol6 = shells.foldl (fun a sh => a + vkabI128Val sh.vol6) 0 ∧
      vkabI128Val res.totalVol6Lo =
        vkabI128Val res.totalVol6 - shells.foldl (fun a sh => a + vkabI128Val sh.vol6Err) 0 ∧
      vkabI128Val res.totalVol6Hi =
        vkabI128Val res.totalVol6 + shells.foldl (fun a sh => a + vkabI128Val sh.vol6Err) 0 ∧
      vkabI128Val res.totalArea2Lo = shells.foldl (fun a sh => a + vkabI128Val sh.area2Lo) 0 ∧
      vkabI128Val res.totalArea2Hi = shells.foldl (fun a sh => a + vkabI128Val sh.area2Hi) 0 ∧
      vkabI128Val res.totalArea2Lo ≤ vkabI128Val res.totalArea2Hi ∧
      (∀ sh ∈ shells,
        res.minX ≤ sh.minX ∧ sh.maxX ≤ res.maxX ∧
        res.minY ≤ sh.minY ∧ sh.maxY ≤ res.maxY ∧
        res.minZ ≤ sh.minZ ∧ sh.maxZ ≤ res.maxZ)) ∧
    (let (rc, res) := vkceMergeShellsEval witVkceHollowBoxShells
     rc = vkceOk ∧
     vkabI128Val res.totalVol6 = 4704 ∧
     0 < vkabI128Val res.totalVol6 ∧
     vkabI128Val res.totalVol6Lo = 4704 ∧
     vkabI128Val res.totalVol6Hi = 4704 ∧
     vkabI128Val res.totalArea2Lo = 1632 ∧
     vkabI128Val res.totalArea2Hi = 1632 ∧
     res.minX = 0 ∧ res.minY = 0 ∧ res.minZ = 0 ∧
     res.maxX = 10 ∧ res.maxY = 10 ∧ res.maxZ = 10 ∧
     res.nOuter = 1 ∧ res.nCavity = 1) ∧
    (let badCav : List VkceShellDescModel :=
       [ { vol6 := vkabI128OfInt 1000, vol6Err := vkabI128OfInt 0
           area2Lo := vkabI128OfInt 600, area2Hi := vkabI128OfInt 600
           minX := 0, minY := 0, minZ := 0, maxX := 10, maxY := 10, maxZ := 10
           isCavity := 0, pad := 0 }
       , { vol6 := vkabI128OfInt (-2000), vol6Err := vkabI128OfInt 0
           area2Lo := vkabI128OfInt 800, area2Hi := vkabI128OfInt 800
           minX := 1, minY := 1, minZ := 1, maxX := 9, maxY := 9, maxZ := 9
           isCavity := 1, pad := 0 } ]
     (vkceMergeShellsEval badCav).1 = vkceErrCertFail) := by
  refine ⟨?_, by decide, by decide⟩
  intro shells hLo
  unfold vkceMergeShellsEval
  by_cases hBadL : shells.isEmpty ∨ vkceMaxShells < shells.length
  · rw [ite_eq_left hBadL]; intro h; simp [vkceErrDegenerate, vkceOk] at h
  · rw [ite_eq_right hBadL]
    have hLenLe : shells.length ≤ vkceMaxShells := by omega
    cases hP : vkceMergeShellsEval.pass1 0 0 0 0 0 0 0 0 0 0 0 0 shells with
    | mk rc1 rest1 =>
      rcases rest1 with ⟨v6, err, al, ah, mnX, mnY, mnZ, mxX, mxY, mxZ, nOut, nCav⟩
      dsimp only
      by_cases hRc1 : rc1 ≠ vkceOk
      · rw [ite_eq_left hRc1]; intro h; exact absurd h hRc1
      · rw [ite_eq_right hRc1]
        have hRcEq : rc1 = vkceOk := Classical.byContradiction hRc1
        subst hRcEq
        have hP1 := vkce_merge_pass1_inv shells 0 0 0 0 0 0 0 0 0 0 0 0 hLo (Int.le_refl _)
          (by simp) hP
        by_cases hPos : nOut = 0 ∨ v6 ≤ 0
        · rw [ite_eq_left hPos]; intro h; simp [vkceErrCertFail, vkceOk] at h
        · rw [ite_eq_right hPos]
          by_cases hCavF : (!(shells.all fun sh =>
              if sh.isCavity = 1 then
                decide (mnX ≤ sh.minX) && decide (sh.maxX ≤ mxX) &&
                decide (mnY ≤ sh.minY) && decide (sh.maxY ≤ mxY) &&
                decide (mnZ ≤ sh.minZ) && decide (sh.maxZ ≤ mxZ)
              else true)) = true
          · rw [ite_eq_left hCavF]; intro h; simp [vkceErrCertFail, vkceOk] at h
          · rw [ite_eq_right hCavF]; intro _
            have hCavT : (shells.all fun sh =>
                if sh.isCavity = 1 then
                  decide (mnX ≤ sh.minX) && decide (sh.maxX ≤ mxX) &&
                  decide (mnY ≤ sh.minY) && decide (sh.maxY ≤ mxY) &&
                  decide (mnZ ≤ sh.minZ) && decide (sh.maxZ ≤ mxZ)
                else true) = true := by
              cases hE : (shells.all fun sh =>
                if sh.isCavity = 1 then
                  decide (mnX ≤ sh.minX) && decide (sh.maxX ≤ mxX) &&
                  decide (mnY ≤ sh.minY) && decide (sh.maxY ≤ mxY) &&
                  decide (mnZ ≤ sh.minZ) && decide (sh.maxZ ≤ mxZ)
                else true) with
              | true => rfl
              | false => rw [hE] at hCavF; exact absurd rfl hCavF
            have hSumLe : ((nOut + nCav : Nat) : Int) ≤ 1024 := by
              unfold vkceMaxShells at hLenLe; omega
            have hBndM : ((nOut + nCav : Nat) : Int) * (2 ^ 115 : Int) ≤ 1024 * (2 ^ 115 : Int) :=
              Int.mul_le_mul_of_nonneg_right hSumLe (by decide)
            have hV6Neg : -(1024 * (2 ^ 115 : Int)) ≤ v6 := by
              have h0 := hP1.2.2.2.2.2.2.1; rw [Int.neg_mul] at h0; omega
            have hInV6 : vkceInI128 v6 := ⟨by omega, by omega⟩
            have hInLo : vkceInI128 (v6 - err) := ⟨by omega, by omega⟩
            have hInHi : vkceInI128 (v6 + err) := ⟨by omega, by omega⟩
            have hInAl : vkceInI128 al := ⟨by omega, by omega⟩
            have hInAh : vkceInI128 ah := ⟨by omega, by omega⟩
            dsimp only
            rw [vkce_i128_val_ofInt hInV6, vkce_i128_val_ofInt hInLo, vkce_i128_val_ofInt hInHi,
              vkce_i128_val_ofInt hInAl, vkce_i128_val_ofInt hInAh]
            refine ⟨by omega, by omega, by omega, hP1.1, by rw [← hP1.2.1], by rw [← hP1.2.1],
              hP1.2.2.1, hP1.2.2.2.1, hP1.2.2.2.2.1, fun sh hsh => ?_⟩
            have hShInfo := hP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 sh hsh
            by_cases hC0 : sh.isCavity = 0
            · exact hShInfo.2 hC0
            · have hC1 : sh.isCavity = 1 := by omega
              have hElem := (List.all_eq_true.mp hCavT) sh hsh
              simp only [hC1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hElem
              exact ⟨hElem.1.1.1.1.1, hElem.1.1.1.1.2, hElem.1.1.1.2, hElem.1.1.2,
                hElem.1.2, hElem.2⟩

#assert_std3 vkce_merge_shell_vol_bounds_sound

end LeanQbe.T.Examples.BRep.Proofs
