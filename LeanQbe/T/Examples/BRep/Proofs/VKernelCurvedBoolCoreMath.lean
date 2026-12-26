/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Ref.VKernelCurvedBool
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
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
# Core Mathematical Soundness & Exact `i128` / `CReal³` Bridges for `NativeBRepVKernelCurvedBool`
  (`BRep/Proofs/VKernelCurvedBoolCoreMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `0` ISA imports,
`100%` `#assert_std3`, strict `vkcb*` / `Vkcb*` prefix):
1. Exact 128-bit arithmetic, subtraction, unsigned abs-bound equivalence, and overflow-safe
   `i64`/`i128` domain bounds for Layers 1–3.
2. **`vkcb_plane_quadric_conic_poly_eq`**, **`vkcb_plane_quadric_conic_exact`**, and
   **`vkcb_plane_quadric_conic_disc_exact`**: exact polynomial identity
   `Q_2(u, v) = F_Q(o_P + u U_P + v V_P)` in `CReal` AND exact discriminant
   `sign(B^2 - 4AC) = discSgn` across all 3 quadrics (`Cylinder`, `Cone`, `Sphere`).
3. Exact 5-surface rational-to-`CReal` bridges (`vkcb_surf_eval_raw_q_real_eq`,
   `vkcb_surf_tol_ok_q_real_iff`), 5-surface Weierstrass chart incidence
   (`vkcb_chart_on_surf_real`, `vkcb_lift_uv_hom_eq_chart_real`), and rational CSG equivalence
   (`vkcb_classify_csg_q_eq_real`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` Setup -/

private noncomputable def vkcbPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkcbPowNC x n

private noncomputable def vkcbZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkcbPowNC x n
  | .negSucc n => (vkcbPowNC x (n + 1))⁻¹

private theorem vkcb_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem vkcb_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem vkcb_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vkcb_ofRat_lt_iff 0 1).mpr (by decide)

private theorem vkcb_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vkcb_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vkcb_zpow_neg (a : CReal) (n : Int) :
    vkcbZPowNC a (-n) = (vkcbZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkcb_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkcb_inv_inv (vkcbPowNC a (j + 1))).symm

private theorem vkcb_mul_lt_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem vkcb_mul_lt_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vkcb_mul_lt_left h hc

private noncomputable local instance : Pow CReal Nat := ⟨vkcbPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkcbZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkcbPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkcbPowNC a n)
  zpow_neg := vkcb_zpow_neg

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

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vkcb_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vkcb_zero_lt_one
  mul_lt_mul_of_pos_left := vkcb_mul_lt_left
  mul_lt_mul_of_pos_right := vkcb_mul_lt_right

private theorem vkcb_ofI_add (a b : Int) :
    CReal.ofRat ((a + b : Int) : Rat) = CReal.ofRat (a : Rat) + CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_add, CReal.ofRat_add]

private theorem vkcb_ofI_sub (a b : Int) :
    CReal.ofRat ((a - b : Int) : Rat) = CReal.ofRat (a : Rat) - CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_sub, CReal.ofRat_sub]

private theorem vkcb_ofI_mul (a b : Int) :
    CReal.ofRat ((a * b : Int) : Rat) = CReal.ofRat (a : Rat) * CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_mul, CReal.ofRat_mul]

private theorem vkcb_intCast_le_iff {a b : Int} : (a : Rat) ≤ (b : Rat) ↔ a ≤ b := by
  have h : ∀ x : Int, ((x : Rat) : Rat) = Rat.ofInt x := fun _ => rfl
  rw [h, h]
  simp only [Rat.le_iff, Rat.ofInt_num, Rat.ofInt_den, Int.natCast_one, Int.mul_one]

private theorem vkcb_intCast_lt_iff {a b : Int} : (a : Rat) < (b : Rat) ↔ a < b := by
  constructor
  · intro h
    have hle : a ≤ b := vkcb_intCast_le_iff.mp (Rat.le_of_lt h)
    have hne : a ≠ b := fun heq => Rat.ne_of_lt h (by subst heq; rfl)
    omega
  · intro h
    exact Rat.lt_of_le_of_ne (vkcb_intCast_le_iff.mpr (by omega))
      (fun heq => by have := Rat.intCast_inj.mp heq; omega)

private theorem vkcb_ofI_pos {a : Int} (h : 0 < a) : (0 : CReal) < CReal.ofRat (a : Rat) :=
  (vkcb_ofRat_lt_iff 0 (a : Rat)).mpr (vkcb_intCast_lt_iff.mpr h)

private theorem vkcb_int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ -a := by omega
    have h2 := Int.mul_nonneg h1 h1
    grind

private theorem vkcb_int_mul_bound {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have h1 : 0 ≤ (A - a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (A + a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (A - a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (A + a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  grind

private theorem vkcb_int_sq_bound {a A : Int} (ha : -A ≤ a ∧ a ≤ A) :
    0 ≤ a * a ∧ a * a ≤ A * A := by
  have h1 : 0 ≤ (A - a) * (A + a) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ a * a := vkcb_int_sq_nonneg a
  grind

private theorem vkcb_sq_le_implies_bound {a B : Int} (hB : 0 ≤ B) (h : a * a ≤ B * B) :
    -B ≤ a ∧ a ≤ B := by
  constructor
  · exact Classical.byContradiction fun hlt => by
      have h1 : 0 < -B - a := by omega
      have h2 : 0 < B - a := by omega
      have h3 : 0 < (-B - a) * (B - a) := Int.mul_pos h1 h2
      grind
  · exact Classical.byContradiction fun hgt => by
      have h3 : 0 < (a - B) * (a + B) := Int.mul_pos (by omega) (by omega)
      grind

private theorem vkcb_norm_comp_bounds {ux uy uz sc : Int} (hsc : 0 ≤ sc)
    (h : ux * ux + uy * uy + uz * uz = sc * sc) :
    (-sc ≤ ux ∧ ux ≤ sc) ∧ (-sc ≤ uy ∧ uy ≤ sc) ∧ (-sc ≤ uz ∧ uz ≤ sc) := by
  have hx0 : 0 ≤ ux * ux := vkcb_int_sq_nonneg ux
  have hy0 : 0 ≤ uy * uy := vkcb_int_sq_nonneg uy
  have hz0 : 0 ≤ uz * uz := vkcb_int_sq_nonneg uz
  exact ⟨vkcb_sq_le_implies_bound hsc (by omega),
         vkcb_sq_le_implies_bound hsc (by omega),
         vkcb_sq_le_implies_bound hsc (by omega)⟩

/-! ## 1. Exact 128-Bit Arithmetic & Overflow-Safe Domain Bounds -/

public theorem vkcb_umul64_hi_exact (ua ub : Nat) (hua : ua < 2 ^ 64) (hub : ub < 2 ^ 64) :
    let a0 := ua % 2 ^ 32
    let a1 := ua / 2 ^ 32
    let b0 := ub % 2 ^ 32
    let b1 := ub / 2 ^ 32
    let p00 := a0 * b0
    let p01 := a0 * b1
    let p10 := a1 * b0
    let p11 := a1 * b1
    let mid := p00 / 2 ^ 32 + p01 % 2 ^ 32 + p10 % 2 ^ 32
    (p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32) = vkcbUmul64Hi ua ub ∧
    p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32 < 2 ^ 64 :=
  vkab_umul64_hi_exact ua ub hua hub

public theorem vkcb_mul128_hi_exact (a b : BitVec 64) :
    let hi0 : BitVec 64 := BitVec.ofNat 64 (vkcbUmul64Hi a.toNat b.toNat)
    let hi1 : BitVec 64 := if a.slt 0#64 then hi0 - b else hi0
    let hi2 : BitVec 64 := if b.slt 0#64 then hi1 - a else hi1
    hi2 = BitVec.ofInt 64 (vkcbMul128Hi a.toInt b.toInt) ∧
    vkcbInI64 (vkcbMul128Hi a.toInt b.toInt) :=
  vkab_mul128_hi_exact a b

public theorem vkcb_cmp_mul128_exact (a b c d : BitVec 64) :
    let h1 := BitVec.ofInt 64 (vkcbMul128Hi a.toInt b.toInt)
    let h2 := BitVec.ofInt 64 (vkcbMul128Hi c.toInt d.toInt)
    let l1 := a * b
    let l2 := c * d
    (if h1.slt h2 then BitVec.ofInt 64 (-1)
     else if h2.slt h1 then 1#64
     else if l1 < l2 then BitVec.ofInt 64 (-1)
     else if l2 < l1 then 1#64
     else 0#64) =
      BitVec.ofInt 64 (vkcbCmpMul128 a.toInt b.toInt c.toInt d.toInt) := by
  have h := congrArg (BitVec.ofInt 64) (vkab_cmp_mul128_exact a b c d)
  change (if (BitVec.ofInt 64 (vkcbMul128Hi a.toInt b.toInt)).slt
          (BitVec.ofInt 64 (vkcbMul128Hi c.toInt d.toInt)) then BitVec.ofInt 64 (-1)
    else if (BitVec.ofInt 64 (vkcbMul128Hi c.toInt d.toInt)).slt
          (BitVec.ofInt 64 (vkcbMul128Hi a.toInt b.toInt)) then BitVec.ofInt 64 1
    else if a * b < c * d then BitVec.ofInt 64 (-1)
    else if c * d < a * b then BitVec.ofInt 64 1
    else BitVec.ofInt 64 0) = BitVec.ofInt 64 (vkcbCmpMul128 a.toInt b.toInt c.toInt d.toInt)
  have hEq : vkcbCmpMul128 a.toInt b.toInt c.toInt d.toInt =
      vkabCmpMul128 a.toInt b.toInt c.toInt d.toInt := rfl
  rw [hEq, ← h]
  change (if (BitVec.ofInt 64 (vkabMul128Hi a.toInt b.toInt)).slt
          (BitVec.ofInt 64 (vkabMul128Hi c.toInt d.toInt)) then BitVec.ofInt 64 (-1)
    else if (BitVec.ofInt 64 (vkabMul128Hi c.toInt d.toInt)).slt
          (BitVec.ofInt 64 (vkabMul128Hi a.toInt b.toInt)) then BitVec.ofInt 64 1
    else if a * b < c * d then BitVec.ofInt 64 (-1)
    else if c * d < a * b then BitVec.ofInt 64 1
    else BitVec.ofInt 64 0) = _
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

private theorem vkcb_mul_decomp (a b : BitVec 64) :
    a.toInt * b.toInt = vkcbMul128Hi a.toInt b.toInt * (2 ^ 64 : Int) + ((a * b).toNat : Int) := by
  have hMod : ((a * b).toNat : Int) = (a.toInt * b.toInt) % (2 ^ 64 : Int) := by
    have h1 : (a * b).toInt = (a.toInt * b.toInt).bmod (2 ^ 64) := BitVec.toInt_mul a b
    have h2 : ((a * b).toNat : Int) % (2 ^ 64 : Int) = (a * b).toInt % (2 ^ 64 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]
      split
      · rfl
      · omega
    have h3 : (a.toInt * b.toInt).bmod (2 ^ 64) % (2 ^ 64 : Int) =
        (a.toInt * b.toInt) % (2 ^ 64 : Int) := by
      rw [Int.bmod_def]; split <;> omega
    have hlt : (a * b).toNat < 2 ^ 64 := (a * b).isLt
    have h4 : ((a * b).toNat : Int) % (2 ^ 64 : Int) = ((a * b).toNat : Int) := by omega
    rw [← h4, h2, h1, h3]
  unfold vkcbMul128Hi
  rw [hMod]
  have h1 : (a.toInt * b.toInt) % (2 ^ 64 : Int) +
      (2 ^ 64 : Int) * ((a.toInt * b.toInt).ediv (2 ^ 64 : Int)) = a.toInt * b.toInt :=
    Int.emod_add_mul_ediv (a.toInt * b.toInt) (2 ^ 64 : Int)
  rw [Int.mul_comm (2 ^ 64 : Int)] at h1
  omega

public theorem vkcb_sub_mul128_exact (a b c d : BitVec 64)
    (hlo : -(2 ^ 127 : Int) ≤ a.toInt * b.toInt - c.toInt * d.toInt)
    (hhi : a.toInt * b.toInt - c.toInt * d.toInt < 2 ^ 127) :
    let l1 := a * b
    let h1 := BitVec.ofInt 64 (vkcbMul128Hi a.toInt b.toInt)
    let l2 := c * d
    let h2 := BitVec.ofInt 64 (vkcbMul128Hi c.toInt d.toInt)
    let lo := l1 - l2
    let brw : BitVec 64 := if l1 < l2 then 1#64 else 0#64
    let hi := h1 - h2 - brw
    let res := vkabI128OfInt (a.toInt * b.toInt - c.toInt * d.toInt)
    lo = BitVec.ofNat 64 res.lo ∧ hi = BitVec.ofInt 64 res.hi ∧
    res.lo < 2 ^ 64 ∧ vkcbInI64 res.hi := by
  have hd1 := vkcb_mul_decomp a b
  have hd2 := vkcb_mul_decomp c d
  let v : Int := a.toInt * b.toInt - c.toInt * d.toInt
  let r := vkabI128OfInt v
  have h1 := vkab_i128OfInt_val (v := v) hlo hhi
  have hLoLt : r.lo < 2 ^ 64 := by dsimp only [r, vkabI128OfInt]; omega
  have hHiIn : vkcbInI64 r.hi := by unfold vkcbInI64; dsimp only [r, vkabI128Val] at h1 ⊢; omega
  have hl1 : (a * b).toNat < 2 ^ 64 := (a * b).isLt
  have hl2 : (c * d).toNat < 2 ^ 64 := (c * d).isLt
  have hModEq : ((a * b - c * d).toNat : Int) = (r.lo : Int) := by
    have hsub : (a * b - c * d).toNat =
        if (a * b).toNat < (c * d).toNat then 2 ^ 64 + (a * b).toNat - (c * d).toNat
        else (a * b).toNat - (c * d).toNat := by
      rw [BitVec.toNat_sub]; split <;> omega
    dsimp only [r, v, vkabI128Val] at h1 ⊢
    split at hsub <;> omega
  have hLoBv : a * b - c * d = BitVec.ofNat 64 r.lo := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLoLt]; omega
  have hHiInt : vkcbMul128Hi a.toInt b.toInt - vkcbMul128Hi c.toInt d.toInt -
      (if a * b < c * d then (1 : Int) else 0) = r.hi := by
    have hltIff : (a * b < c * d) ↔ (a * b).toNat < (c * d).toNat := Iff.rfl
    dsimp only [r, v, vkabI128Val] at h1 ⊢
    by_cases hlt : (a * b).toNat < (c * d).toNat
    · have hlt' : a * b < c * d := hltIff.mpr hlt
      simp only [hlt', ↓reduceIte]
      have hsub : (a * b - c * d).toNat = 2 ^ 64 + (a * b).toNat - (c * d).toNat := by
        rw [BitVec.toNat_sub]; omega
      omega
    · have hlt' : ¬ a * b < c * d := fun h => hlt (hltIff.mp h)
      simp only [hlt', ↓reduceIte]
      have hsub : (a * b - c * d).toNat = (a * b).toNat - (c * d).toNat := by
        rw [BitVec.toNat_sub]; omega
      omega
  have hSubBv : ∀ x y : Int, BitVec.ofInt 64 x - BitVec.ofInt 64 y = BitVec.ofInt 64 (x - y) := by
    intro x y; rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]
  have hHiBv : BitVec.ofInt 64 (vkcbMul128Hi a.toInt b.toInt) -
      BitVec.ofInt 64 (vkcbMul128Hi c.toInt d.toInt) -
      (if a * b < c * d then 1#64 else 0#64) = BitVec.ofInt 64 r.hi := by
    rw [← hHiInt]
    split
    · change BitVec.ofInt 64 _ - BitVec.ofInt 64 _ - BitVec.ofInt 64 1 = _
      rw [hSubBv, hSubBv]
    · change BitVec.ofInt 64 _ - BitVec.ofInt 64 _ - BitVec.ofInt 64 0 = _
      rw [hSubBv, hSubBv]
  exact ⟨hLoBv, hHiBv, hLoLt, hHiIn⟩

public theorem vkcb_abs_i128_le_rhs_iff (v : Int) (tolDen rhs : Nat)
    (hlo : -(2 ^ 127 : Int) ≤ v) (hhi : v < 2 ^ 127)
    (hden1 : 1 ≤ tolDen) (hden64 : tolDen < 2 ^ 64) (hrhs64 : rhs < 2 ^ 64) :
    let r := vkabI128OfInt v
    let lo : BitVec 64 := BitVec.ofNat 64 r.lo
    let hi : BitVec 64 := BitVec.ofInt 64 r.hi
    let alo : BitVec 64 := if hi.slt 0#64 then 0#64 - lo else lo
    let ahi : BitVec 64 :=
      if hi.slt 0#64 then (0#64 - hi) - (if lo ≠ 0#64 then 1#64 else 0#64) else hi
    (ahi = 0#64 ∧ alo.toNat ≤ rhs ∧
      vkcbUmul64Hi alo.toNat tolDen = 0 ∧ (alo * BitVec.ofNat 64 tolDen).toNat ≤ rhs) ↔
      v.natAbs * tolDen ≤ rhs := by
  let r := vkabI128OfInt v
  have hval : r.hi * (2 ^ 64 : Int) + (r.lo : Int) = v := (vkab_i128OfInt_val hlo hhi).1
  have hLoLt : r.lo < 2 ^ 64 := (vkab_i128OfInt_val hlo hhi).2.1
  have hHiIn : vkcbInI64 r.hi := (vkab_i128OfInt_val hlo hhi).2.2
  have hHiToInt : (BitVec.ofInt 64 r.hi).toInt = r.hi :=
    BitVec.toInt_ofInt_eq_self (by decide) hHiIn.1 hHiIn.2
  have hSlt : (BitVec.ofInt 64 r.hi).slt 0#64 = true ↔ r.hi < 0 := by
    rw [BitVec.slt, decide_eq_true_eq, hHiToInt]; rfl
  have hLoToNat : (BitVec.ofNat 64 r.lo).toNat = r.lo := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLoLt]
  let lo : BitVec 64 := BitVec.ofNat 64 r.lo
  let hi : BitVec 64 := BitVec.ofInt 64 r.hi
  let alo : BitVec 64 := if hi.slt 0#64 then 0#64 - lo else lo
  let ahi : BitVec 64 :=
    if hi.slt 0#64 then (0#64 - hi) - (if lo ≠ 0#64 then 1#64 else 0#64) else hi
  have hAbs : v.natAbs = ahi.toNat * 2 ^ 64 + alo.toNat := by
    dsimp only [alo, ahi, lo, hi]
    by_cases hneg : r.hi < 0
    · have hst : (BitVec.ofInt 64 r.hi).slt 0#64 = true := hSlt.mpr hneg
      simp only [hst, ↓reduceIte]
      have hHiBnd : 0 < -r.hi ∧ -r.hi ≤ 2 ^ 63 := by unfold vkcbInI64 at hHiIn; omega
      have hHiNat : (0#64 - BitVec.ofInt 64 r.hi).toNat = (-r.hi).toNat := by
        have h1 : (0#64 - BitVec.ofInt 64 r.hi) = BitVec.ofInt 64 (-r.hi) := by
          rw [BitVec.sub_eq_add_neg, BitVec.zero_add, ← BitVec.ofInt_neg]
        rw [h1, BitVec.toNat_ofInt]
        have hmod : (-r.hi) % ((2 ^ 64 : Nat) : Int) = -r.hi := by omega
        rw [hmod]
      by_cases hlo0 : r.lo = 0
      · have hloBv : BitVec.ofNat 64 r.lo = 0#64 := by rw [hlo0]
        simp only [hloBv, ne_eq, not_true_eq_false, ↓reduceIte, BitVec.sub_zero]
        rw [hHiNat]
        have hVeq : v = r.hi * (2 ^ 64 : Int) := by omega
        have hNatNeg : v.natAbs = (-v).toNat := by omega
        have hNegEq : -v = (-r.hi) * (2 ^ 64 : Int) := by rw [hVeq]; grind
        have hToNatMul : ((-r.hi) * (2 ^ 64 : Int)).toNat = (-r.hi).toNat * 2 ^ 64 := by
          have h1 : (-r.hi) = ((-r.hi).toNat : Int) := by omega
          conv => lhs; rw [h1]
          rw [show (2 ^ 64 : Int) = ((2 ^ 64 : Nat) : Int) from rfl, ← Int.natCast_mul,
            Int.toNat_natCast]
        have hZ : (0#64 : BitVec 64).toNat = 0 := rfl
        rw [hNatNeg, hNegEq, hToNatMul, hZ, Nat.add_zero]
      · have hloBv : BitVec.ofNat 64 r.lo ≠ 0#64 := fun h => by
          have := congrArg BitVec.toNat h; rw [hLoToNat] at this; exact hlo0 this
        simp only [hloBv, ne_eq, not_false_eq_true, ↓reduceIte]
        have hAlo : (0#64 - BitVec.ofNat 64 r.lo).toNat = 2 ^ 64 - r.lo := by
          rw [BitVec.toNat_sub, hLoToNat]; change (2 ^ 64 - r.lo + 0) % 2 ^ 64 = _; omega
        have hAhi : (0#64 - BitVec.ofInt 64 r.hi - 1#64).toNat = (-r.hi).toNat - 1 := by
          rw [BitVec.toNat_sub, hHiNat]
          change (2 ^ 64 - 1 + (-r.hi).toNat) % 2 ^ 64 = _; omega
        rw [hAlo, hAhi]
        have hVneg : v < 0 := by omega
        have hNatNeg : v.natAbs = (-v).toNat := by omega
        have hNegEq : -v = ((-r.hi - 1) * (2 ^ 64 : Int)) + ((2 ^ 64 - r.lo : Nat) : Int) := by
          have h1 : ((2 ^ 64 - r.lo : Nat) : Int) = (2 ^ 64 : Int) - (r.lo : Int) := by omega
          rw [h1]; omega
        have hToNat : ((-r.hi - 1) * (2 ^ 64 : Int) + ((2 ^ 64 - r.lo : Nat) : Int)).toNat =
            ((-r.hi).toNat - 1) * 2 ^ 64 + (2 ^ 64 - r.lo) := by
          have h1 : (-r.hi - 1 : Int) = (((-r.hi).toNat - 1 : Nat) : Int) := by omega
          rw [h1, show (2 ^ 64 : Int) = ((2 ^ 64 : Nat) : Int) from rfl,
            ← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]
        rw [hNatNeg, hNegEq, hToNat]
    · have hsf : (BitVec.ofInt 64 r.hi).slt 0#64 = false := by
        cases h : (BitVec.ofInt 64 r.hi).slt 0#64
        · rfl
        · exact absurd (hSlt.mp h) hneg
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, hLoToNat]
      have hHiNN : 0 ≤ r.hi ∧ r.hi < 2 ^ 63 := by unfold vkcbInI64 at hHiIn; omega
      have hHiNat : (BitVec.ofInt 64 r.hi).toNat = r.hi.toNat := by
        rw [BitVec.toNat_ofInt]; omega
      rw [hHiNat]
      have hVpos : v = ((r.hi.toNat * 2 ^ 64 + r.lo : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_mul]
        have h1 : (r.hi.toNat : Int) = r.hi := by omega
        rw [h1]; exact hval.symm
      rw [hVpos, Int.natAbs_natCast]
  have hProd : (alo * BitVec.ofNat 64 tolDen).toNat = (alo.toNat * tolDen) % 2 ^ 64 := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hden64]
  have hDivMod : alo.toNat * tolDen =
      vkcbUmul64Hi alo.toNat tolDen * 2 ^ 64 + (alo.toNat * tolDen) % 2 ^ 64 := by
    unfold vkcbUmul64Hi; omega
  change (ahi = 0#64 ∧ alo.toNat ≤ rhs ∧
      vkcbUmul64Hi alo.toNat tolDen = 0 ∧ (alo * BitVec.ofNat 64 tolDen).toNat ≤ rhs) ↔
      v.natAbs * tolDen ≤ rhs
  constructor
  · rintro ⟨hAhi0, _, hUm0, hMulLe⟩
    have hAhiNat : ahi.toNat = 0 := by rw [hAhi0]; rfl
    rw [hAbs, hAhiNat, Nat.zero_mul, Nat.zero_add, hDivMod, hUm0, Nat.zero_mul, Nat.zero_add]
    rwa [hProd] at hMulLe
  · intro hLe
    have hAbsLe : v.natAbs ≤ rhs := by
      have : v.natAbs * 1 ≤ v.natAbs * tolDen := Nat.mul_le_mul_left _ hden1
      omega
    have hAhiNat : ahi.toNat = 0 := Classical.byContradiction fun hne => by
      have h1 : 1 ≤ ahi.toNat := Nat.pos_of_ne_zero hne
      have := Nat.mul_le_mul_right (2 ^ 64) h1
      omega
    have hAhi0 : ahi = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [hAhiNat, BitVec.toNat_ofNat]
    have hAloEq : v.natAbs = alo.toNat := by
      rw [hAbs, hAhiNat, Nat.zero_mul, Nat.zero_add]
    have hAloLe : alo.toNat ≤ rhs := by omega
    rw [hAloEq] at hLe
    have hUm0 : vkcbUmul64Hi alo.toNat tolDen = 0 := by unfold vkcbUmul64Hi; omega
    have hMulLe : (alo * BitVec.ofNat 64 tolDen).toNat ≤ rhs := by rw [hProd]; omega
    exact ⟨hAhi0, hAloLe, hUm0, hMulLe⟩

/-- Overflow-safe bounds for all intermediate `i64` / `i128` quantities in Layer 2/3 evaluation. -/
public theorem vkcb_surf_local_q_bounds {s : VkabSurfModel} {px py pz : Int} {q : Nat}
    (hV : VkcbSurfEvalQValid s px py pz q) :
    let qi : Int := (q : Int)
    let dx := px - qi * s.cx
    let dy := py - qi * s.cy
    let dz := pz - qi * s.cz
    let (lx, ly, lz) := vkcbSurfLocalQ s px py pz q
    let qsc : Int := qi * (s.frameScale : Int)
    let qsr1 := qsc * s.r1
    let qsr2 := qsc * s.r2
    let rho2 := lx * lx + ly * ly
    let lz2 := lz * lz
    let d2 := rho2 + lz2
    let qv := d2 + qsr1 * qsr1 - qsr2 * qsr2
    (-32768 * qi ≤ dx ∧ dx ≤ 32768 * qi) ∧
    (-32768 * qi ≤ dy ∧ dy ≤ 32768 * qi) ∧
    (-32768 * qi ≤ dz ∧ dz ≤ 32768 * qi) ∧
    (-3 * 2 ^ 28 ≤ lx ∧ lx ≤ 3 * 2 ^ 28) ∧
    (-3 * 2 ^ 28 ≤ ly ∧ ly ≤ 3 * 2 ^ 28) ∧
    (-3 * 2 ^ 28 ≤ lz ∧ lz ≤ 3 * 2 ^ 28) ∧
    (1 ≤ qsc ∧ qsc ≤ 8192) ∧
    (-(2 ^ 27 : Int) ≤ qsr1 ∧ qsr1 ≤ 2 ^ 27) ∧
    (-(2 ^ 27 : Int) ≤ qsr2 ∧ qsr2 ≤ 2 ^ 27) ∧
    (0 ≤ rho2 ∧ rho2 ≤ 18 * 2 ^ 56) ∧
    (0 ≤ lz2 ∧ lz2 ≤ 9 * 2 ^ 56) ∧
    (0 ≤ d2 ∧ d2 ≤ 27 * 2 ^ 56) ∧
    (-28 * 2 ^ 56 ≤ qv ∧ qv ≤ 28 * 2 ^ 56) ∧
    -(2 ^ 127 : Int) ≤ vkcbSurfEvalRawQ s px py pz q ∧
    vkcbSurfEvalRawQ s px py pz q < 2 ^ 127 := by
  rcases hV with ⟨hS, hq1, hqMax, hqs, hpx, hpy, hpz⟩
  rcases hS with ⟨_, _, hsc1, hscMax, hcx, hcy, hcz, _, _, _, _, _, _,
    _, _, _, hr1, hr2, hu2, hv2, hw2, _, _, _, _, _, _, _⟩
  unfold vkabInCoord vkabCoordBound vkcbInScaledQ vkcbCoordBound at *
  let qi : Int := (q : Int)
  let sc : Int := (s.frameScale : Int)
  have hqi : 1 ≤ qi ∧ qi ≤ 4096 := by dsimp [qi]; unfold vkcbMaxQ at hqMax; omega
  have hsci : 1 ≤ sc ∧ sc ≤ 1024 := by dsimp [sc]; unfold vkabFrameScaleMax at hscMax; omega
  have hqsi : 1 ≤ qi * sc ∧ qi * sc ≤ 8192 := by
    constructor
    · exact Int.mul_le_mul hqi.1 hsci.1 (by omega) (by omega)
    · dsimp [qi, sc]; rw [← Int.natCast_mul]; unfold vkcbMaxQS at hqs; exact Int.ofNat_le.mpr hqs
  have hqcx := vkcb_int_mul_bound (a := qi) (b := s.cx) (A := qi) (B := 16384)
    (by omega) hcx
  have hqcy := vkcb_int_mul_bound (a := qi) (b := s.cy) (A := qi) (B := 16384)
    (by omega) hcy
  have hqcz := vkcb_int_mul_bound (a := qi) (b := s.cz) (A := qi) (B := 16384)
    (by omega) hcz
  have hdx : -32768 * qi ≤ px - qi * s.cx ∧ px - qi * s.cx ≤ 32768 * qi := by
    dsimp [qi, vkcbCoordBound] at hpx hqcx ⊢; omega
  have hdy : -32768 * qi ≤ py - qi * s.cy ∧ py - qi * s.cy ≤ 32768 * qi := by
    dsimp [qi, vkcbCoordBound] at hpy hqcy ⊢; omega
  have hdz : -32768 * qi ≤ pz - qi * s.cz ∧ pz - qi * s.cz ≤ 32768 * qi := by
    dsimp [qi, vkcbCoordBound] at hpz hqcz ⊢; omega
  have hdx' : -(32768 * qi) ≤ px - qi * s.cx ∧ px - qi * s.cx ≤ 32768 * qi := by omega
  have hdy' : -(32768 * qi) ≤ py - qi * s.cy ∧ py - qi * s.cy ≤ 32768 * qi := by omega
  have hdz' : -(32768 * qi) ≤ pz - qi * s.cz ∧ pz - qi * s.cz ≤ 32768 * qi := by omega
  obtain ⟨hux, huy, huz⟩ := vkcb_norm_comp_bounds (by omega) hu2
  obtain ⟨hvx, hvy, hvz⟩ := vkcb_norm_comp_bounds (by omega) hv2
  obtain ⟨hwx, hwy, hwz⟩ := vkcb_norm_comp_bounds (by omega) hw2
  have h32 : 32768 * qi * sc ≤ 2 ^ 28 := by grind
  have hlx : -3 * 2 ^ 28 ≤ (px - qi * s.cx) * s.ux + (py - qi * s.cy) * s.uy +
      (pz - qi * s.cz) * s.uz ∧
      (px - qi * s.cx) * s.ux + (py - qi * s.cy) * s.uy +
      (pz - qi * s.cz) * s.uz ≤ 3 * 2 ^ 28 := by
    have m1 := vkcb_int_mul_bound hdx' hux
    have m2 := vkcb_int_mul_bound hdy' huy
    have m3 := vkcb_int_mul_bound hdz' huz
    grind
  have hly : -3 * 2 ^ 28 ≤ (px - qi * s.cx) * s.vx + (py - qi * s.cy) * s.vy +
      (pz - qi * s.cz) * s.vz ∧
      (px - qi * s.cx) * s.vx + (py - qi * s.cy) * s.vy +
      (pz - qi * s.cz) * s.vz ≤ 3 * 2 ^ 28 := by
    have m1 := vkcb_int_mul_bound hdx' hvx
    have m2 := vkcb_int_mul_bound hdy' hvy
    have m3 := vkcb_int_mul_bound hdz' hvz
    grind
  have hlz : -3 * 2 ^ 28 ≤ (px - qi * s.cx) * s.wx + (py - qi * s.cy) * s.wy +
      (pz - qi * s.cz) * s.wz ∧
      (px - qi * s.cx) * s.wx + (py - qi * s.cy) * s.wy +
      (pz - qi * s.cz) * s.wz ≤ 3 * 2 ^ 28 := by
    have m1 := vkcb_int_mul_bound hdx' hwx
    have m2 := vkcb_int_mul_bound hdy' hwy
    have m3 := vkcb_int_mul_bound hdz' hwz
    grind
  have hqsr1 : -(2 ^ 27 : Int) ≤ (qi * sc) * s.r1 ∧ (qi * sc) * s.r1 ≤ 2 ^ 27 := by
    have m := vkcb_int_mul_bound (a := qi * sc) (b := s.r1) (A := 8192) (B := 16384)
      (by omega) hr1
    omega
  have hqsr2 : -(2 ^ 27 : Int) ≤ (qi * sc) * s.r2 ∧ (qi * sc) * s.r2 ≤ 2 ^ 27 := by
    have m := vkcb_int_mul_bound (a := qi * sc) (b := s.r2) (A := 8192) (B := 16384)
      (by omega) hr2
    omega
  let lx := (px - qi * s.cx) * s.ux + (py - qi * s.cy) * s.uy + (pz - qi * s.cz) * s.uz
  let ly := (px - qi * s.cx) * s.vx + (py - qi * s.cy) * s.vy + (pz - qi * s.cz) * s.vz
  let lz := (px - qi * s.cx) * s.wx + (py - qi * s.cy) * s.wy + (pz - qi * s.cz) * s.wz
  have hlx2 := vkcb_int_sq_bound (a := lx) (A := 3 * 2 ^ 28) (by omega)
  have hly2 := vkcb_int_sq_bound (a := ly) (A := 3 * 2 ^ 28) (by omega)
  have hlz2 := vkcb_int_sq_bound (a := lz) (A := 3 * 2 ^ 28) (by omega)
  have hr1s2 := vkcb_int_sq_bound hqsr1
  have hr2s2 := vkcb_int_sq_bound hqsr2
  have hrho2 : 0 ≤ lx * lx + ly * ly ∧ lx * lx + ly * ly ≤ 18 * 2 ^ 56 := by omega
  have hd2 : 0 ≤ lx * lx + ly * ly + lz * lz ∧ lx * lx + ly * ly + lz * lz ≤ 27 * 2 ^ 56 := by
    omega
  have hqv : -28 * 2 ^ 56 ≤ lx * lx + ly * ly + lz * lz +
      ((qi * sc) * s.r1) * ((qi * sc) * s.r1) - ((qi * sc) * s.r2) * ((qi * sc) * s.r2) ∧
      lx * lx + ly * ly + lz * lz +
      ((qi * sc) * s.r1) * ((qi * sc) * s.r1) - ((qi * sc) * s.r2) * ((qi * sc) * s.r2) ≤
      28 * 2 ^ 56 := by omega
  have hraw : -(2 ^ 127 : Int) ≤ vkcbSurfEvalRawQ s px py pz q ∧
      vkcbSurfEvalRawQ s px py pz q < 2 ^ 127 := by
    have hSub127 : ∀ {x y B1 B2 : Int}, (-B1 ≤ x ∧ x ≤ B1) → (-B2 ≤ y ∧ y ≤ B2) →
        B1 + B2 < 2 ^ 127 → -(2 ^ 127 : Int) ≤ x - y ∧ x - y < 2 ^ 127 := by
      intro x y B1 B2 hx hy hB; omega
    have hFit127 : ∀ {x B : Int}, (-B ≤ x ∧ x ≤ B) → B < 2 ^ 127 →
        -(2 ^ 127 : Int) ≤ x ∧ x < 2 ^ 127 := by intro x B hx hB; omega
    have hLocEq : vkcbSurfLocalQ s px py pz q = (lx, ly, lz) := rfl
    unfold vkcbSurfEvalRawQ
    rw [hLocEq]
    dsimp only
    split
    · exact hFit127 (B := 3 * 2 ^ 28) ⟨by omega, by omega⟩ (by decide)
    · split
      · exact hSub127 (B1 := 18 * 2 ^ 56) (B2 := 2 ^ 27 * 2 ^ 27)
          ⟨by omega, hrho2.2⟩ ⟨by dsimp [qi, sc] at hr1s2; omega, hr1s2.2⟩ (by decide)
      · split
        · have hr12 := vkcb_int_sq_bound hr1
          have hr22 := vkcb_int_sq_bound hr2
          have t1 := vkcb_int_mul_bound (a := s.r2 * s.r2) (b := lx * lx + ly * ly)
            (A := 16384 * 16384) (B := 18 * 2 ^ 56) ⟨by omega, hr22.2⟩ ⟨by omega, hrho2.2⟩
          have t2 := vkcb_int_mul_bound (a := s.r1 * s.r1) (b := lz * lz)
            (A := 16384 * 16384) (B := 9 * 2 ^ 56) ⟨by omega, hr12.2⟩ ⟨by omega, hlz2.2⟩
          exact hSub127 t1 t2 (by decide)
        · split
          · exact hSub127 (B1 := 27 * 2 ^ 56) (B2 := 2 ^ 27 * 2 ^ 27)
              ⟨by omega, hd2.2⟩ ⟨by dsimp [qi, sc] at hr1s2; omega, hr1s2.2⟩ (by decide)
          · have hqv2 := vkcb_int_sq_bound (A := 28 * 2 ^ 56)
              (a := (lx * lx + ly * ly) + lz * lz + ((qi * sc) * s.r1) * ((qi * sc) * s.r1) -
                ((qi * sc) * s.r2) * ((qi * sc) * s.r2)) ⟨by omega, by omega⟩
            have h4r : -(4 * (2 ^ 27 * 2 ^ 27)) ≤ 4 * (((qi * sc) * s.r1) * ((qi * sc) * s.r1)) ∧
                4 * (((qi * sc) * s.r1) * ((qi * sc) * s.r1)) ≤ 4 * (2 ^ 27 * 2 ^ 27) :=
              ⟨by omega, by omega⟩
            have htr := vkcb_int_mul_bound
              (a := 4 * (((qi * sc) * s.r1) * ((qi * sc) * s.r1)))
              (b := lx * lx + ly * ly) h4r ⟨by omega, hrho2.2⟩
            have hqvNN := hqv2.1
            have hqvUB := hqv2.2
            dsimp only [qi, sc] at hqvNN hqvUB htr
            exact hSub127 ⟨by omega, hqvUB⟩ htr (by decide)
  exact ⟨hdx, hdy, hdz, hlx, hly, hlz, hqsi, hqsr1, hqsr2, hrho2, hlz2, hd2, hqv, hraw.1, hraw.2⟩

/-- Overflow-safe bounds for all intermediate `i64` / `i128` quantities in
`brep_vkcb_plane_quadric_conic`. -/
public theorem vkcb_conic_intermediate_bounds {pl q : VkabSurfModel}
    (hV : VkcbPlaneQuadricValid pl q) :
    let t := vkcbPlaneQuadricConicInts pl q;
    -(2 ^ 127 : Int) ≤ t.1 ∧ t.1 < 2 ^ 127 ∧
    -(2 ^ 127 : Int) ≤ t.2.1 ∧ t.2.1 < 2 ^ 127 ∧
    -(2 ^ 127 : Int) ≤ t.2.2.1 ∧ t.2.2.1 < 2 ^ 127 ∧
    -(2 ^ 127 : Int) ≤ t.2.2.2.1 ∧ t.2.2.2.1 < 2 ^ 127 ∧
    -(2 ^ 127 : Int) ≤ t.2.2.2.2.1 ∧ t.2.2.2.2.1 < 2 ^ 127 ∧
    -(2 ^ 127 : Int) ≤ t.2.2.2.2.2.1 ∧ t.2.2.2.2.2.1 < 2 ^ 127 ∧
    -(3 * 2 ^ 25 : Int) ≤ t.2.2.2.2.2.2.2.2 ∧ t.2.2.2.2.2.2.2.2 ≤ 3 * 2 ^ 25 := by
  rcases hV with ⟨hPl, _, hQ, _⟩
  rcases hPl with ⟨_, _, hps1, hpsM, hpcx, hpcy, hpcz, hpux, hpuy, hpuz, hpvx, hpvy, hpvz,
    hpwx, hpwy, hpwz, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hQ with ⟨_, _, hqs1, hqsM, hqcx, hqcy, hqcz, hqux, hquy, hquz, hqvx, hqvy, hqvz,
    hqwx, hqwy, hqwz, hqr1, hqr2, _, _, _, _, _, _, _, _, _, _⟩
  unfold vkabInCoord vkabInFrame vkabCoordBound vkabFrameScaleMax vkabFrameScaleMaxI at *
  have hdx : -32768 ≤ pl.cx - q.cx ∧ pl.cx - q.cx ≤ 32768 := by omega
  have hdy : -32768 ≤ pl.cy - q.cy ∧ pl.cy - q.cy ≤ 32768 := by omega
  have hdz : -32768 ≤ pl.cz - q.cz ∧ pl.cz - q.cz ≤ 32768 := by omega
  have hdotFF : ∀ a1 a2 a3 b1 b2 b3 : Int,
      (-1024 ≤ a1 ∧ a1 ≤ 1024) → (-1024 ≤ a2 ∧ a2 ≤ 1024) → (-1024 ≤ a3 ∧ a3 ≤ 1024) →
      (-1024 ≤ b1 ∧ b1 ≤ 1024) → (-1024 ≤ b2 ∧ b2 ≤ 1024) → (-1024 ≤ b3 ∧ b3 ≤ 1024) →
      -(3 * 2 ^ 20) ≤ a1 * b1 + a2 * b2 + a3 * b3 ∧ a1 * b1 + a2 * b2 + a3 * b3 ≤ 3 * 2 ^ 20 := by
    intro a1 a2 a3 b1 b2 b3 ha1 ha2 ha3 hb1 hb2 hb3
    have m1 := vkcb_int_mul_bound ha1 hb1
    have m2 := vkcb_int_mul_bound ha2 hb2
    have m3 := vkcb_int_mul_bound ha3 hb3
    omega
  have hdotDF : ∀ a1 a2 a3 b1 b2 b3 : Int,
      (-32768 ≤ a1 ∧ a1 ≤ 32768) → (-32768 ≤ a2 ∧ a2 ≤ 32768) → (-32768 ≤ a3 ∧ a3 ≤ 32768) →
      (-1024 ≤ b1 ∧ b1 ≤ 1024) → (-1024 ≤ b2 ∧ b2 ≤ 1024) → (-1024 ≤ b3 ∧ b3 ≤ 1024) →
      -(3 * 2 ^ 25) ≤ a1 * b1 + a2 * b2 + a3 * b3 ∧ a1 * b1 + a2 * b2 + a3 * b3 ≤ 3 * 2 ^ 25 := by
    intro a1 a2 a3 b1 b2 b3 ha1 ha2 ha3 hb1 hb2 hb3
    have m1 := vkcb_int_mul_bound ha1 hb1
    have m2 := vkcb_int_mul_bound ha2 hb2
    have m3 := vkcb_int_mul_bound ha3 hb3
    omega
  have hax := hdotFF _ _ _ _ _ _ hpux hpuy hpuz hqux hquy hquz
  have hay := hdotFF _ _ _ _ _ _ hpux hpuy hpuz hqvx hqvy hqvz
  have haz := hdotFF _ _ _ _ _ _ hpux hpuy hpuz hqwx hqwy hqwz
  have hbx := hdotFF _ _ _ _ _ _ hpvx hpvy hpvz hqux hquy hquz
  have hby := hdotFF _ _ _ _ _ _ hpvx hpvy hpvz hqvx hqvy hqvz
  have hbz := hdotFF _ _ _ _ _ _ hpvx hpvy hpvz hqwx hqwy hqwz
  have hcx := hdotDF _ _ _ _ _ _ hdx hdy hdz hqux hquy hquz
  have hcy := hdotDF _ _ _ _ _ _ hdx hdy hdz hqvx hqvy hqvz
  have hcz := hdotDF _ _ _ _ _ _ hdx hdy hdz hqwx hqwy hqwz
  have hhs := hdotDF _ _ _ _ _ _ hdx hdy hdz hpwx hpwy hpwz
  have hr1s := vkcb_int_mul_bound (a := (q.frameScale : Int)) (b := q.r1) (A := 1024) (B := 16384)
    (by omega) hqr1
  have hr1s2 := vkcb_int_sq_bound hr1s
  have hr1_2 := vkcb_int_sq_bound hqr1
  have hr2_2 := vkcb_int_sq_bound hqr2
  have hax2 := vkcb_int_sq_bound hax; have hay2 := vkcb_int_sq_bound hay
  have haz2 := vkcb_int_sq_bound haz; have hbx2 := vkcb_int_sq_bound hbx
  have hby2 := vkcb_int_sq_bound hby; have hbz2 := vkcb_int_sq_bound hbz
  have hcx2 := vkcb_int_sq_bound hcx; have hcy2 := vkcb_int_sq_bound hcy
  have hcz2 := vkcb_int_sq_bound hcz
  have habx := vkcb_int_mul_bound hax hbx; have haby := vkcb_int_mul_bound hay hby
  have habz := vkcb_int_mul_bound haz hbz
  have hacx := vkcb_int_mul_bound hax hcx; have hacy := vkcb_int_mul_bound hay hcy
  have hacz := vkcb_int_mul_bound haz hcz
  have hbcx := vkcb_int_mul_bound hbx hcx; have hbcy := vkcb_int_mul_bound hby hcy
  have hbcz := vkcb_int_mul_bound hbz hcz
  clear hps1 hpsM hpcx hpcy hpcz hpux hpuy hpuz hpvx hpvy hpvz hpwx hpwy hpwz
    hqs1 hqsM hqcx hqcy hqcz hqux hquy hquz hqvx hqvy hqvz hqwx hqwy hqwz hqr1 hqr2
    hdx hdy hdz hdotFF hdotDF hax hay haz hbx hby hbz hcx hcy hcz hr1s
  have hSum2 : ∀ {x y B : Int}, (0 ≤ x ∧ x ≤ B) → (0 ≤ y ∧ y ≤ B) → -(2 * B) ≤ x + y ∧
    x + y ≤ 2 * B := by
    intro x y B hx hy; omega
  have hSum3 : ∀ {x y z B : Int}, (0 ≤ x ∧ x ≤ B) → (0 ≤ y ∧ y ≤ B) → (0 ≤ z ∧ z ≤ B) →
      -(3 * B) ≤ x + y + z ∧ x + y + z ≤ 3 * B := by intro x y z B hx hy hz; omega
  have hSubB : ∀ {x y B1 B2 : Int}, (-B1 ≤ x ∧ x ≤ B1) → (-B2 ≤ y ∧ y ≤ B2) → B1 + B2 < 2 ^ 127 →
      -(2 ^ 127 : Int) ≤ x - y ∧ x - y < 2 ^ 127 := by intro x y B1 B2 hx hy hB; omega
  have hFit : ∀ {x B : Int}, (-B ≤ x ∧ x ≤ B) → B < 2 ^ 127 →
      -(2 ^ 127 : Int) ≤ x ∧ x < 2 ^ 127 := by intro x B hx hB; omega
  have hR1 : -(16384 * 16384) ≤ q.r1 * q.r1 ∧ q.r1 * q.r1 ≤ 16384 * 16384 := ⟨by omega, hr1_2.2⟩
  have hR2 : -(16384 * 16384) ≤ q.r2 * q.r2 ∧ q.r2 * q.r2 ≤ 16384 * 16384 := ⟨by omega, hr2_2.2⟩
  have hBnd2 : ∀ {x y B : Int}, (-B ≤ x ∧ x ≤ B) → (-B ≤ y ∧ y ≤ B) →
      -(4 * B) ≤ 2 * (x + y) ∧ 2 * (x + y) ≤ 4 * B := by intro x y B hx hy; omega
  have hBnd1 : ∀ {x B : Int}, (-B ≤ x ∧ x ≤ B) → -(2 * B) ≤ 2 * x ∧ 2 * x ≤ 2 * B := by
    intro x B hx; omega
  have hBnd3 : ∀ {x y z B : Int}, (-B ≤ x ∧ x ≤ B) → (-B ≤ y ∧ y ≤ B) → (-B ≤ z ∧ z ≤ B) →
      -(6 * B) ≤ 2 * (x + y + z) ∧ 2 * (x + y + z) ≤ 6 * B := by intro x y z B hx hy hz; omega
  unfold vkcbPlaneQuadricConicInts
  dsimp only
  split
  · have bA := hFit (hSum2 hax2 hay2) (by decide)
    have bB := hFit (hBnd2 habx haby) (by decide)
    have bC := hFit (hSum2 hbx2 hby2) (by decide)
    have bD := hFit (hBnd2 hacx hacy) (by decide)
    have bE := hFit (hBnd2 hbcx hbcy) (by decide)
    have bF := hSubB (hSum2 hcx2 hcy2) ⟨by omega, hr1s2.2⟩ (by decide)
    split <;> exact ⟨bA.1, bA.2, bB.1, bB.2, bC.1, bC.2, bD.1, bD.2, bE.1, bE.2, bF.1, bF.2,
      hhs.1, hhs.2⟩
  · split
    · have bA := hSubB (vkcb_int_mul_bound hR2 (hSum2 hax2 hay2))
        (vkcb_int_mul_bound hR1 ⟨by omega, haz2.2⟩) (by decide)
      have bB := hSubB (vkcb_int_mul_bound hR2 (hBnd2 habx haby))
        (vkcb_int_mul_bound hR1 (hBnd1 habz)) (by decide)
      have bC := hSubB (vkcb_int_mul_bound hR2 (hSum2 hbx2 hby2))
        (vkcb_int_mul_bound hR1 ⟨by omega, hbz2.2⟩) (by decide)
      have bD := hSubB (vkcb_int_mul_bound hR2 (hBnd2 hacx hacy))
        (vkcb_int_mul_bound hR1 (hBnd1 hacz)) (by decide)
      have bE := hSubB (vkcb_int_mul_bound hR2 (hBnd2 hbcx hbcy))
        (vkcb_int_mul_bound hR1 (hBnd1 hbcz)) (by decide)
      have bF := hSubB (vkcb_int_mul_bound hR2 (hSum2 hcx2 hcy2))
        (vkcb_int_mul_bound hR1 ⟨by omega, hcz2.2⟩) (by decide)
      exact ⟨bA.1, bA.2, bB.1, bB.2, bC.1, bC.2, bD.1, bD.2, bE.1, bE.2, bF.1, bF.2, hhs.1, hhs.2⟩
    · have bA := hFit (hSum3 hax2 hay2 haz2) (by decide)
      have bB := hFit (hBnd3 habx haby habz) (by decide)
      have bC := hFit (hSum3 hbx2 hby2 hbz2) (by decide)
      have bD := hFit (hBnd3 hacx hacy hacz) (by decide)
      have bE := hFit (hBnd3 hbcx hbcy hbcz) (by decide)
      have bF := hSubB (hSum3 hcx2 hcy2 hcz2) ⟨by omega, hr1s2.2⟩ (by decide)
      exact ⟨bA.1, bA.2, bB.1, bB.2, bC.1, bC.2, bD.1, bD.2, bE.1, bE.2, bF.1, bF.2, hhs.1, hhs.2⟩

/-! ## 2. Layer 1 Flagship: Exact Plane-Quadric Conic Algebraic Identity & Discriminant -/

private theorem vkcb_frame_cross_one {ux uy uz vx vy vz wx wy wz sc : Int}
    (hu : ux * ux + uy * uy + uz * uz = sc * sc)
    (hv : vx * vx + vy * vy + vz * vz = sc * sc)
    (hw : wx * wx + wy * wy + wz * wz = sc * sc)
    (huv : ux * vx + uy * vy + uz * vz = 0)
    (hdet : (uy * vz - uz * vy) * wx + (uz * vx - ux * vz) * wy +
      (ux * vy - uy * vx) * wz = sc * sc * sc) :
    uy * vz - uz * vy = sc * wx ∧ uz * vx - ux * vz = sc * wy ∧ ux * vy - uy * vx = sc * wz := by
  let px := uy * vz - uz * vy
  let py := uz * vx - ux * vz
  let pz := ux * vy - uy * vx
  have hLag : px * px + py * py + pz * pz =
      (ux * ux + uy * uy + uz * uz) * (vx * vx + vy * vy + vz * vz) -
      (ux * vx + uy * vy + uz * vz) * (ux * vx + uy * vy + uz * vz) := by
    dsimp [px, py, pz]; grind
  have hP2 : px * px + py * py + pz * pz = sc * sc * (sc * sc) := by rw [hLag, hu, hv, huv]; grind
  have hDot : px * (sc * wx) + py * (sc * wy) + pz * (sc * wz) = sc * sc * (sc * sc) := by
    have : px * (sc * wx) + py * (sc * wy) + pz * (sc * wz) =
        sc * (px * wx + py * wy + pz * wz) := by grind
    rw [this]; dsimp [px, py, pz]; rw [hdet]; grind
  have hW2 : (sc * wx) * (sc * wx) + (sc * wy) * (sc * wy) + (sc * wz) * (sc * wz) =
      sc * sc * (sc * sc) := by
    have : (sc * wx) * (sc * wx) + (sc * wy) * (sc * wy) + (sc * wz) * (sc * wz) =
        sc * sc * (wx * wx + wy * wy + wz * wz) := by grind
    rw [this, hw]
  have hSum : (px - sc * wx) * (px - sc * wx) + (py - sc * wy) * (py - sc * wy) +
      (pz - sc * wz) * (pz - sc * wz) = 0 := by
    have hExp : (px - sc * wx) * (px - sc * wx) + (py - sc * wy) * (py - sc * wy) +
        (pz - sc * wz) * (pz - sc * wz) =
        (px * px + py * py + pz * pz) - 2 * (px * (sc * wx) + py * (sc * wy) + pz * (sc * wz)) +
        ((sc * wx) * (sc * wx) + (sc * wy) * (sc * wy) + (sc * wz) * (sc * wz)) := by grind
    rw [hExp, hP2, hDot, hW2]; omega
  have h1 := vkcb_int_sq_nonneg (px - sc * wx)
  have h2 := vkcb_int_sq_nonneg (py - sc * wy)
  have h3 := vkcb_int_sq_nonneg (pz - sc * wz)
  have e1 : (px - sc * wx) * (px - sc * wx) = 0 := by omega
  have e2 : (py - sc * wy) * (py - sc * wy) = 0 := by omega
  have e3 : (pz - sc * wz) * (pz - sc * wz) = 0 := by omega
  have z1 : px - sc * wx = 0 := (Int.mul_eq_zero.mp e1).elim id id
  have z2 : py - sc * wy = 0 := (Int.mul_eq_zero.mp e2).elim id id
  have z3 : pz - sc * wz = 0 := (Int.mul_eq_zero.mp e3).elim id id
  exact ⟨by omega, by omega, by omega⟩

private theorem vkcb_frame_cross_eq {ux uy uz vx vy vz wx wy wz sc : Int}
    (hu : ux * ux + uy * uy + uz * uz = sc * sc)
    (hv : vx * vx + vy * vy + vz * vz = sc * sc)
    (hw : wx * wx + wy * wy + wz * wz = sc * sc)
    (huv : ux * vx + uy * vy + uz * vz = 0)
    (hvw : vx * wx + vy * wy + vz * wz = 0)
    (hwu : wx * ux + wy * uy + wz * uz = 0)
    (hdet : (uy * vz - uz * vy) * wx + (uz * vx - ux * vz) * wy +
      (ux * vy - uy * vx) * wz = sc * sc * sc) :
    (uy * vz - uz * vy = sc * wx ∧ uz * vx - ux * vz = sc * wy ∧ ux * vy - uy * vx = sc * wz) ∧
    (vy * wz - vz * wy = sc * ux ∧ vz * wx - vx * wz = sc * uy ∧ vx * wy - vy * wx = sc * uz) ∧
    (wy * uz - wz * uy = sc * vx ∧ wz * ux - wx * uz = sc * vy ∧ wx * uy - wy * ux = sc * vz) := by
  have hdet2 : (vy * wz - vz * wy) * ux + (vz * wx - vx * wz) * uy +
      (vx * wy - vy * wx) * uz = sc * sc * sc := by grind
  have hdet3 : (wy * uz - wz * uy) * vx + (wz * ux - wx * uz) * vy +
      (wx * uy - wy * ux) * vz = sc * sc * sc := by grind
  exact ⟨vkcb_frame_cross_one hu hv hw huv hdet,
         vkcb_frame_cross_one hv hw hu hvw hdet2,
         vkcb_frame_cross_one hw hu hv hwu hdet3⟩

/-- **Exact Polynomial Identity for Layer 1 (`CReal`)**: For EVERY valid plane `pl` and EVERY
quadric `q ∈ {Cylinder, Cone, Sphere}` in arbitrary right-handed `SO(3)` frames, the 6-coefficient
conic `vkcbPlaneQuadricConic pl q` evaluates identically to `F_q(o_P + u U_P +
  v V_P)` in `CReal`! -/
public theorem vkcb_plane_quadric_conic_poly_eq {pl q : VkabSurfModel}
    (hV : VkcbPlaneQuadricValid pl q) (u v : CReal) :
    vkcbEvalConicReal (vkcbPlaneQuadricConic pl q) u v =
      vkabSurfEvalReal q (vkcbPlanePointReal pl u v) := by
  have hBnd := vkcb_conic_intermediate_bounds hV
  rcases hV with ⟨_, _, _, hQk⟩
  unfold vkcbEvalConicReal vkcbPlaneQuadricConic
  generalize hInts : vkcbPlaneQuadricConicInts pl q = tup at hBnd ⊢
  rcases tup with ⟨cA, cB, cC, cD, cE, cF, k, ds, hs⟩
  dsimp only at hBnd ⊢
  rw [(vkab_i128OfInt_val hBnd.1 hBnd.2.1).1,
      (vkab_i128OfInt_val hBnd.2.2.1 hBnd.2.2.2.1).1,
      (vkab_i128OfInt_val hBnd.2.2.2.2.1 hBnd.2.2.2.2.2.1).1,
      (vkab_i128OfInt_val hBnd.2.2.2.2.2.2.1 hBnd.2.2.2.2.2.2.2.1).1,
      (vkab_i128OfInt_val hBnd.2.2.2.2.2.2.2.2.1 hBnd.2.2.2.2.2.2.2.2.2.1).1,
      (vkab_i128OfInt_val hBnd.2.2.2.2.2.2.2.2.2.2.1 hBnd.2.2.2.2.2.2.2.2.2.2.2.1).1]
  unfold vkabSurfEvalReal vkcbPlanePointReal
  unfold vkcbPlaneQuadricConicInts at hInts
  let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
  let ax := ofI (pl.ux * q.ux + pl.uy * q.uy + pl.uz * q.uz)
  let ay := ofI (pl.ux * q.vx + pl.uy * q.vy + pl.uz * q.vz)
  let az := ofI (pl.ux * q.wx + pl.uy * q.wy + pl.uz * q.wz)
  let bx := ofI (pl.vx * q.ux + pl.vy * q.uy + pl.vz * q.uz)
  let by_ := ofI (pl.vx * q.vx + pl.vy * q.vy + pl.vz * q.vz)
  let bz := ofI (pl.vx * q.wx + pl.vy * q.wy + pl.vz * q.wz)
  let cx := ofI ((pl.cx - q.cx) * q.ux + (pl.cy - q.cy) * q.uy + (pl.cz - q.cz) * q.uz)
  let cy := ofI ((pl.cx - q.cx) * q.vx + (pl.cy - q.cy) * q.vy + (pl.cz - q.cz) * q.vz)
  let cz := ofI ((pl.cx - q.cx) * q.wx + (pl.cy - q.cy) * q.wy + (pl.cz - q.cz) * q.wz)
  have hlx : (ofI pl.cx + u * ofI pl.ux + v * ofI pl.vx - ofI q.cx) * ofI q.ux +
      (ofI pl.cy + u * ofI pl.uy + v * ofI pl.vy - ofI q.cy) * ofI q.uy +
      (ofI pl.cz + u * ofI pl.uz + v * ofI pl.vz - ofI q.cz) * ofI q.uz =
      ax * u + bx * v + cx := by
    dsimp [ax, bx, cx, ofI]; simp only [vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul]; grind
  have hly : (ofI pl.cx + u * ofI pl.ux + v * ofI pl.vx - ofI q.cx) * ofI q.vx +
      (ofI pl.cy + u * ofI pl.uy + v * ofI pl.vy - ofI q.cy) * ofI q.vy +
      (ofI pl.cz + u * ofI pl.uz + v * ofI pl.vz - ofI q.cz) * ofI q.vz =
      ay * u + by_ * v + cy := by
    dsimp [ay, by_, cy, ofI]; simp only [vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul]; grind
  have hlz : (ofI pl.cx + u * ofI pl.ux + v * ofI pl.vx - ofI q.cx) * ofI q.wx +
      (ofI pl.cy + u * ofI pl.uy + v * ofI pl.vy - ofI q.cy) * ofI q.wy +
      (ofI pl.cz + u * ofI pl.uz + v * ofI pl.vz - ofI q.cz) * ofI q.wz =
      az * u + bz * v + cz := by
    dsimp [az, bz, cz, ofI]; simp only [vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul]; grind
  have h2R : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
  rcases hQk with hCyl | hCone | hSph
  · simp only [hCyl, vkabSurfCylinder, vkabSurfPlane, Nat.reduceEqDiff, ↓reduceIte] at hInts ⊢
    change _ = (let lx := _; let ly := _; (lx * lx + ly * ly) - _)
    dsimp only
    rw [hlx, hly]
    have hExp : ∀ (a1 a2 b1 b2 c1 c2 r : CReal),
        (a1 * a1 + a2 * a2) * (u * u) +
        ((2 : CReal) * (a1 * b1 + a2 * b2)) * (u * v) +
        (b1 * b1 + b2 * b2) * (v * v) +
        ((2 : CReal) * (a1 * c1 + a2 * c2)) * u +
        ((2 : CReal) * (b1 * c1 + b2 * c2)) * v +
        ((c1 * c1 + c2 * c2) - r * r) =
        ((a1 * u + b1 * v + c1) * (a1 * u + b1 * v + c1) +
         (a2 * u + b2 * v + c2) * (a2 * u + b2 * v + c2)) - r * r := by
      intro a1 a2 b1 b2 c1 c2 r; grind
    split at hInts <;> (
      simp only [Prod.mk.injEq] at hInts
      rcases hInts with ⟨hA, hB, hC, hD, hE, hF, _, _, _⟩
      subst hA hB hC hD hE hF
      have hRes := hExp ax ay bx by_ cx cy (ofI (q.frameScale : Int) * ofI q.r1)
      dsimp only [ax, ay, bx, by_, cx, cy, ofI] at hRes ⊢
      simp only [vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul, h2R] at hRes ⊢
      exact hRes)
  · simp only [hCone, vkabSurfCylinder, vkabSurfPlane, vkabSurfCone,
      Nat.reduceEqDiff, ↓reduceIte] at hInts ⊢
    change _ = (let lx := _; let ly := _; let lz := _; _ * (lx * lx + ly * ly) - _ * (lz * lz))
    dsimp only
    rw [hlx, hly, hlz]
    simp only [Prod.mk.injEq] at hInts
    rcases hInts with ⟨hA, hB, hC, hD, hE, hF, _, _, _⟩
    subst hA hB hC hD hE hF
    have hExp : ∀ (a1 a2 a3 b1 b2 b3 c1 c2 c3 r1 r2 : CReal),
        ((r2 * r2) * (a1 * a1 + a2 * a2) - (r1 * r1) * (a3 * a3)) * (u * u) +
        ((r2 * r2) * ((2 : CReal) * (a1 * b1 + a2 * b2)) -
          (r1 * r1) * ((2 : CReal) * (a3 * b3))) * (u * v) +
        ((r2 * r2) * (b1 * b1 + b2 * b2) - (r1 * r1) * (b3 * b3)) * (v * v) +
        ((r2 * r2) * ((2 : CReal) * (a1 * c1 + a2 * c2)) -
          (r1 * r1) * ((2 : CReal) * (a3 * c3))) * u +
        ((r2 * r2) * ((2 : CReal) * (b1 * c1 + b2 * c2)) -
          (r1 * r1) * ((2 : CReal) * (b3 * c3))) * v +
        ((r2 * r2) * (c1 * c1 + c2 * c2) - (r1 * r1) * (c3 * c3)) =
        (r2 * r2) * ((a1 * u + b1 * v + c1) * (a1 * u + b1 * v + c1) +
                     (a2 * u + b2 * v + c2) * (a2 * u + b2 * v + c2)) -
        (r1 * r1) * ((a3 * u + b3 * v + c3) * (a3 * u + b3 * v + c3)) := by
      intro a1 a2 a3 b1 b2 b3 c1 c2 c3 r1 r2; grind
    have hRes := hExp ax ay az bx by_ bz cx cy cz (ofI q.r1) (ofI q.r2)
    dsimp only [ax, ay, az, bx, by_, bz, cx, cy, cz, ofI] at hRes ⊢
    simp only [vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul, h2R] at hRes ⊢
    exact hRes
  · simp only [hSph, vkabSurfCylinder, vkabSurfPlane, vkabSurfCone, vkabSurfSphere,
      Nat.reduceEqDiff, ↓reduceIte] at hInts ⊢
    change _ = (let lx := _; let ly := _; let lz := _; (lx * lx + ly * ly + lz * lz) - _)
    dsimp only
    rw [hlx, hly, hlz]
    simp only [Prod.mk.injEq] at hInts
    rcases hInts with ⟨hA, hB, hC, hD, hE, hF, _, _, _⟩
    subst hA hB hC hD hE hF
    have hExp : ∀ (a1 a2 a3 b1 b2 b3 c1 c2 c3 r : CReal),
        (a1 * a1 + a2 * a2 + a3 * a3) * (u * u) +
        ((2 : CReal) * (a1 * b1 + a2 * b2 + a3 * b3)) * (u * v) +
        (b1 * b1 + b2 * b2 + b3 * b3) * (v * v) +
        ((2 : CReal) * (a1 * c1 + a2 * c2 + a3 * c3)) * u +
        ((2 : CReal) * (b1 * c1 + b2 * c2 + b3 * c3)) * v +
        ((c1 * c1 + c2 * c2 + c3 * c3) - r * r) =
        ((a1 * u + b1 * v + c1) * (a1 * u + b1 * v + c1) +
         (a2 * u + b2 * v + c2) * (a2 * u + b2 * v + c2) +
         (a3 * u + b3 * v + c3) * (a3 * u + b3 * v + c3)) - r * r := by
      intro a1 a2 a3 b1 b2 b3 c1 c2 c3 r; grind
    have hRes := hExp ax ay az bx by_ bz cx cy cz (ofI (q.frameScale : Int) * ofI q.r1)
    dsimp only [ax, ay, az, bx, by_, bz, cx, cy, cz, ofI] at hRes ⊢
    simp only [vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul, h2R] at hRes ⊢
    exact hRes

/-- **Flagship Theorem 1 (`vkcb_plane_quadric_conic_exact`)**: Exact zero-set equivalence
`Q_2(u, v) = 0 ↔ F_Q(o_P + u U_P + v V_P) = 0` in `CReal³` across ALL 3 quadrics! -/
public theorem vkcb_plane_quadric_conic_exact {pl q : VkabSurfModel}
    (hV : VkcbPlaneQuadricValid pl q) (u v : CReal) :
    vkcbEvalConicReal (vkcbPlaneQuadricConic pl q) u v = (0 : CReal) ↔
      vkabSurfEvalReal q (vkcbPlanePointReal pl u v) = (0 : CReal) := by
  rw [vkcb_plane_quadric_conic_poly_eq hV u v]

private theorem vkcb_intSign_mul_pos {k x : Int} (hk : 0 < k) :
    vkcbIntSign (k * x) = vkcbIntSign x := by
  unfold vkcbIntSign
  by_cases hx0 : x < 0
  · have : k * x < 0 := Int.mul_neg_of_pos_of_neg hk hx0
    simp only [hx0, this, ↓reduceIte]
  · by_cases hx1 : 0 < x
    · have h2 : 0 < k * x := Int.mul_pos hk hx1
      have h1 : ¬ k * x < 0 := by omega
      simp only [hx0, hx1, h1, h2, ↓reduceIte]
    · have hx : x = 0 := by omega
      subst hx; simp

private theorem vkcb_lagrange_dot_cross (u1 u2 u3 v1 v2 v3 a1 a2 a3 b1 b2 b3 : Int) :
    (u1 * a1 + u2 * a2 + u3 * a3) * (v1 * b1 + v2 * b2 + v3 * b3) -
    (u1 * b1 + u2 * b2 + u3 * b3) * (v1 * a1 + v2 * a2 + v3 * a3) =
    (u2 * v3 - u3 * v2) * (a2 * b3 - a3 * b2) +
    (u3 * v1 - u1 * v3) * (a3 * b1 - a1 * b3) +
    (u1 * v2 - u2 * v1) * (a1 * b2 - a2 * b1) := by grind

private theorem vkcb_cone_disc_poly (r1 r2 ax ay az bx by_ bz : Int) :
    (r2 * r2 * (2 * (ax * bx + ay * by_)) - r1 * r1 * (2 * (az * bz))) *
    (r2 * r2 * (2 * (ax * bx + ay * by_)) - r1 * r1 * (2 * (az * bz))) -
    4 * (r2 * r2 * (ax * ax + ay * ay) - r1 * r1 * (az * az)) *
        (r2 * r2 * (bx * bx + by_ * by_) - r1 * r1 * (bz * bz)) =
    4 * (r2 * r2) *
      ((r1 * r1) * ((ay * bz - az * by_) * (ay * bz - az * by_) +
        (az * bx - ax * bz) * (az * bx - ax * bz)) -
       (r2 * r2) * ((ax * by_ - ay * bx) * (ax * by_ - ay * bx))) := by grind

private theorem vkcb_sph_disc_poly (ax ay az bx by_ bz : Int) :
    (2 * (ax * bx + ay * by_ + az * bz)) * (2 * (ax * bx + ay * by_ + az * bz)) -
    4 * (ax * ax + ay * ay + az * az) * (bx * bx + by_ * by_ + bz * bz) =
    -(4 * ((ay * bz - az * by_) * (ay * bz - az * by_) +
           (az * bx - ax * bz) * (az * bx - ax * bz) +
           (ax * by_ - ay * bx) * (ax * by_ - ay * bx))) := by grind

private theorem vkcb_cramer3_poly (ex ey ez ux uy uz vx vy vz wx wy wz : Int) :
    ex * ((uy * vz - uz * vy) * wx + (uz * vx - ux * vz) * wy + (ux * vy - uy * vx) * wz) =
      (ex * ux + ey * uy + ez * uz) * (vy * wz - vz * wy) +
      (ex * vx + ey * vy + ez * vz) * (wy * uz - wz * uy) +
      (ex * wx + ey * wy + ez * wz) * (uy * vz - uz * vy) ∧
    ey * ((uy * vz - uz * vy) * wx + (uz * vx - ux * vz) * wy + (ux * vy - uy * vx) * wz) =
      (ex * ux + ey * uy + ez * uz) * (vz * wx - vx * wz) +
      (ex * vx + ey * vy + ez * vz) * (wz * ux - wx * uz) +
      (ex * wx + ey * wy + ez * wz) * (uz * vx - ux * vz) ∧
    ez * ((uy * vz - uz * vy) * wx + (uz * vx - ux * vz) * wy + (ux * vy - uy * vx) * wz) =
      (ex * ux + ey * uy + ez * uz) * (vx * wy - vy * wx) +
      (ex * vx + ey * vy + ez * vz) * (wx * uy - wy * ux) +
      (ex * wx + ey * wy + ez * wz) * (ux * vy - uy * vx) :=
  ⟨by grind, by grind, by grind⟩

private theorem vkcb_orth_reconstruct {ux uy uz vx vy vz wx wy wz sc a b c : Int} (hsc : 0 < sc)
    (hu : ux * ux + uy * uy + uz * uz = sc * sc)
    (hv : vx * vx + vy * vy + vz * vz = sc * sc)
    (hw : wx * wx + wy * wy + wz * wz = sc * sc)
    (huv : ux * vx + uy * vy + uz * vz = 0)
    (hvw : vx * wx + vy * wy + vz * wz = 0)
    (hwu : wx * ux + wy * uy + wz * uz = 0)
    (hdet : (uy * vz - uz * vy) * wx + (uz * vx - ux * vz) * wy +
      (ux * vy - uy * vx) * wz = sc * sc * sc) :
    let rx := a * ux + b * uy + c * uz
    let ry := a * vx + b * vy + c * vz
    let rz := a * wx + b * wy + c * wz
    rx * ux + ry * vx + rz * wx = sc * sc * a ∧
    rx * uy + ry * vy + rz * wy = sc * sc * b ∧
    rx * uz + ry * vz + rz * wz = sc * sc * c := by
  let rx := a * ux + b * uy + c * uz
  let ry := a * vx + b * vy + c * vz
  let rz := a * wx + b * wy + c * wz
  let ex := rx * ux + ry * vx + rz * wx - sc * sc * a
  let ey := rx * uy + ry * vy + rz * wy - sc * sc * b
  let ez := rx * uz + ry * vz + rz * wz - sc * sc * c
  have heU : ex * ux + ey * uy + ez * uz = 0 := by
    have h1 : ∀ t1 t2 t3 s2 : Int,
        (t1 * ux + t2 * vx + t3 * wx - s2 * a) * ux +
        (t1 * uy + t2 * vy + t3 * wy - s2 * b) * uy +
        (t1 * uz + t2 * vz + t3 * wz - s2 * c) * uz =
        t1 * (ux * ux + uy * uy + uz * uz) + t2 * (ux * vx + uy * vy + uz * vz) +
        t3 * (wx * ux + wy * uy + wz * uz) - s2 * (a * ux + b * uy + c * uz) := by
      intro t1 t2 t3 s2; grind
    dsimp [ex, ey, ez]; rw [h1 rx ry rz (sc * sc), hu, huv, hwu]; dsimp [rx]; grind
  have heV : ex * vx + ey * vy + ez * vz = 0 := by
    have h1 : ∀ t1 t2 t3 s2 : Int,
        (t1 * ux + t2 * vx + t3 * wx - s2 * a) * vx +
        (t1 * uy + t2 * vy + t3 * wy - s2 * b) * vy +
        (t1 * uz + t2 * vz + t3 * wz - s2 * c) * vz =
        t1 * (ux * vx + uy * vy + uz * vz) + t2 * (vx * vx + vy * vy + vz * vz) +
        t3 * (vx * wx + vy * wy + vz * wz) - s2 * (a * vx + b * vy + c * vz) := by
      intro t1 t2 t3 s2; grind
    dsimp [ex, ey, ez]; rw [h1 rx ry rz (sc * sc), huv, hv, hvw]; dsimp [ry]; grind
  have heW : ex * wx + ey * wy + ez * wz = 0 := by
    have h1 : ∀ t1 t2 t3 s2 : Int,
        (t1 * ux + t2 * vx + t3 * wx - s2 * a) * wx +
        (t1 * uy + t2 * vy + t3 * wy - s2 * b) * wy +
        (t1 * uz + t2 * vz + t3 * wz - s2 * c) * wz =
        t1 * (wx * ux + wy * uy + wz * uz) + t2 * (vx * wx + vy * wy + vz * wz) +
        t3 * (wx * wx + wy * wy + wz * wz) - s2 * (a * wx + b * wy + c * wz) := by
      intro t1 t2 t3 s2; grind
    dsimp [ex, ey, ez]; rw [h1 rx ry rz (sc * sc), hwu, hvw, hw]; dsimp [rz]; grind
  have ⟨hc1, hc2, hc3⟩ := vkcb_cramer3_poly ex ey ez ux uy uz vx vy vz wx wy wz
  rw [hdet, heU, heV, heW] at hc1 hc2 hc3
  have hsc3 : sc * sc * sc ≠ 0 := by have := Int.mul_pos (Int.mul_pos hsc hsc) hsc; omega
  have hex0 : ex = 0 := (Int.mul_eq_zero.mp (by omega : ex * (sc * sc * sc) = 0)).elim id (fun h =>
    absurd h hsc3)
  have hey0 : ey = 0 := (Int.mul_eq_zero.mp (by omega : ey * (sc * sc * sc) = 0)).elim id (fun h =>
    absurd h hsc3)
  have hez0 : ez = 0 := (Int.mul_eq_zero.mp (by omega : ez * (sc * sc * sc) = 0)).elim id (fun h =>
    absurd h hsc3)
  dsimp [ex, ey, ez] at hex0 hey0 hez0
  exact ⟨Int.sub_eq_zero.mp hex0, Int.sub_eq_zero.mp hey0, Int.sub_eq_zero.mp hez0⟩

private theorem vkcb_orth_dot_eq {ux uy uz vx vy vz wx wy wz sc a1 b1 c1 a2 b2 c2 : Int}
    (hsc : 0 < sc)
    (hu : ux * ux + uy * uy + uz * uz = sc * sc) (hv : vx * vx + vy * vy + vz * vz = sc * sc)
    (hw : wx * wx + wy * wy + wz * wz = sc * sc) (huv : ux * vx + uy * vy + uz * vz = 0)
    (hvw : vx * wx + vy * wy + vz * wz = 0) (hwu : wx * ux + wy * uy + wz * uz = 0)
    (hdet : (uy * vz - uz * vy) * wx + (uz * vx - ux * vz) * wy +
      (ux * vy - uy * vx) * wz = sc * sc * sc) :
    (a1 * ux + b1 * uy + c1 * uz) * (a2 * ux + b2 * uy + c2 * uz) +
    (a1 * vx + b1 * vy + c1 * vz) * (a2 * vx + b2 * vy + c2 * vz) +
    (a1 * wx + b1 * wy + c1 * wz) * (a2 * wx + b2 * wy + c2 * wz) =
    sc * sc * (a1 * a2 + b1 * b2 + c1 * c2) := by
  have ⟨r1, r2, r3⟩ := vkcb_orth_reconstruct (a := a1) (b := b1) (c := c1)
    hsc hu hv hw huv hvw hwu hdet
  have h1 : ∀ t1 t2 t3 : Int,
      (t1 * ux + t2 * vx + t3 * wx) * a2 + (t1 * uy + t2 * vy + t3 * wy) * b2 +
      (t1 * uz + t2 * vz + t3 * wz) * c2 =
      t1 * (a2 * ux + b2 * uy + c2 * uz) + t2 * (a2 * vx + b2 * vy + c2 * vz) +
      t3 * (a2 * wx + b2 * wy + c2 * wz) := by intro t1 t2 t3; grind
  have h2 := h1 (a1 * ux + b1 * uy + c1 * uz) (a1 * vx + b1 * vy + c1 * vz)
    (a1 * wx + b1 * wy + c1 * wz)
  rw [r1, r2, r3] at h2; grind

private theorem vkcb_orth_norm_sq {ux uy uz vx vy vz wx wy wz sc a b c : Int} (hsc : 0 < sc)
    (hu : ux * ux + uy * uy + uz * uz = sc * sc)
    (hv : vx * vx + vy * vy + vz * vz = sc * sc)
    (hw : wx * wx + wy * wy + wz * wz = sc * sc)
    (huv : ux * vx + uy * vy + uz * vz = 0)
    (hvw : vx * wx + vy * wy + vz * wz = 0)
    (hwu : wx * ux + wy * uy + wz * uz = 0)
    (hdet : (uy * vz - uz * vy) * wx + (uz * vx - ux * vz) * wy +
      (ux * vy - uy * vx) * wz = sc * sc * sc) :
    (a * ux + b * uy + c * uz) * (a * ux + b * uy + c * uz) +
    (a * vx + b * vy + c * vz) * (a * vx + b * vy + c * vz) +
    (a * wx + b * wy + c * wz) * (a * wx + b * wy + c * wz) =
    sc * sc * (a * a + b * b + c * c) :=
  vkcb_orth_dot_eq hsc hu hv hw huv hvw hwu hdet

/-- **Exact Discriminant Classification Theorem (`vkcb_plane_quadric_conic_disc_exact`)**:
Proves `sign(B^2 - 4*A*C) = conic.discSgn` identically for ALL 3 quadrics (`Cylinder`, `Cone`,
`Sphere`) in arbitrary right-handed `SO(3)` integer frames via the Cauchy-Binet cross-product
identity! -/
public theorem vkcb_plane_quadric_conic_disc_exact {pl q : VkabSurfModel}
    (hV : VkcbPlaneQuadricValid pl q) :
    let c := vkcbPlaneQuadricConic pl q
    vkcbIntSign (vkabI128Val c.b * vkabI128Val c.b - 4 * vkabI128Val c.a * vkabI128Val c.c) =
      c.discSgn := by
  have hBnd := vkcb_conic_intermediate_bounds hV
  rcases hV with ⟨hPl, _, hQ, hQk⟩
  rcases hPl with ⟨_, _, hps1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hpu2, hpv2, hpw2, hpuv, hpvw, hpwu, hpdet, _, _, _⟩
  rcases hQ with ⟨_, _, hqs1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hqu2, hqv2, hqw2, hquv, hqvw, hqwu, hqdet, _, hqConeR, _⟩
  have hsp : (0 : Int) < (pl.frameScale : Int) := by omega
  have hsq : (0 : Int) < (q.frameScale : Int) := by omega
  have hCrossP := vkcb_frame_cross_eq hpu2 hpv2 hpw2 hpuv hpvw hpwu hpdet
  have hCrossQ := vkcb_frame_cross_eq hqu2 hqv2 hqw2 hquv hqvw hqwu hqdet
  let ax := pl.ux * q.ux + pl.uy * q.uy + pl.uz * q.uz
  let ay := pl.ux * q.vx + pl.uy * q.vy + pl.uz * q.vz
  let az := pl.ux * q.wx + pl.uy * q.wy + pl.uz * q.wz
  let bx := pl.vx * q.ux + pl.vy * q.uy + pl.vz * q.uz
  let by_ := pl.vx * q.vx + pl.vy * q.vy + pl.vz * q.vz
  let bz := pl.vx * q.wx + pl.vy * q.wy + pl.vz * q.wz
  let nx := pl.wx * q.ux + pl.wy * q.uy + pl.wz * q.uz
  let ny := pl.wx * q.vx + pl.wy * q.vy + pl.wz * q.vz
  let nz := pl.wx * q.wx + pl.wy * q.wy + pl.wz * q.wz
  have hCBz : ax * by_ - ay * bx = (pl.frameScale : Int) * (q.frameScale : Int) * nz := by
    have ⟨⟨p1, p2, p3⟩, _, _⟩ := hCrossP
    have ⟨⟨q1, q2, q3⟩, _, _⟩ := hCrossQ
    have hId := vkcb_lagrange_dot_cross pl.ux pl.uy pl.uz pl.vx pl.vy pl.vz
      q.ux q.uy q.uz q.vx q.vy q.vz
    change ax * by_ - ay * bx = _ at hId
    rw [hId, p1, p2, p3, q1, q2, q3]
    have hFac : ∀ s1 s2 w1 w2 w3 x1 x2 x3 : Int,
        (s1 * w1) * (s2 * x1) + (s1 * w2) * (s2 * x2) + (s1 * w3) * (s2 * x3) =
        s1 * s2 * (w1 * x1 + w2 * x2 + w3 * x3) := by intro s1 s2 w1 w2 w3 x1 x2 x3; grind
    exact hFac _ _ _ _ _ _ _ _
  have hCBx : ay * bz - az * by_ = (pl.frameScale : Int) * (q.frameScale : Int) * nx := by
    have ⟨⟨p1, p2, p3⟩, _, _⟩ := hCrossP
    have ⟨_, ⟨q1, q2, q3⟩, _⟩ := hCrossQ
    have hId := vkcb_lagrange_dot_cross pl.ux pl.uy pl.uz pl.vx pl.vy pl.vz
      q.vx q.vy q.vz q.wx q.wy q.wz
    change ay * bz - az * by_ = _ at hId
    rw [hId, p1, p2, p3, q1, q2, q3]
    have hFac : ∀ s1 s2 w1 w2 w3 x1 x2 x3 : Int,
        (s1 * w1) * (s2 * x1) + (s1 * w2) * (s2 * x2) + (s1 * w3) * (s2 * x3) =
        s1 * s2 * (w1 * x1 + w2 * x2 + w3 * x3) := by intro s1 s2 w1 w2 w3 x1 x2 x3; grind
    exact hFac _ _ _ _ _ _ _ _
  have hCBy : az * bx - ax * bz = (pl.frameScale : Int) * (q.frameScale : Int) * ny := by
    have ⟨⟨p1, p2, p3⟩, _, _⟩ := hCrossP
    have ⟨_, _, ⟨q1, q2, q3⟩⟩ := hCrossQ
    have hId := vkcb_lagrange_dot_cross pl.ux pl.uy pl.uz pl.vx pl.vy pl.vz
      q.wx q.wy q.wz q.ux q.uy q.uz
    change az * bx - ax * bz = _ at hId
    rw [hId, p1, p2, p3, q1, q2, q3]
    have hFac : ∀ s1 s2 w1 w2 w3 x1 x2 x3 : Int,
        (s1 * w1) * (s2 * x1) + (s1 * w2) * (s2 * x2) + (s1 * w3) * (s2 * x3) =
        s1 * s2 * (w1 * x1 + w2 * x2 + w3 * x3) := by intro s1 s2 w1 w2 w3 x1 x2 x3; grind
    exact hFac _ _ _ _ _ _ _ _
  unfold vkcbPlaneQuadricConic
  generalize hInts : vkcbPlaneQuadricConicInts pl q = tup at hBnd ⊢
  rcases tup with ⟨cA, cB, cC, cD, cE, cF, k, ds, hs⟩
  dsimp only at hBnd ⊢
  rw [(vkab_i128OfInt_val hBnd.1 hBnd.2.1).1,
      (vkab_i128OfInt_val hBnd.2.2.1 hBnd.2.2.2.1).1,
      (vkab_i128OfInt_val hBnd.2.2.2.2.1 hBnd.2.2.2.2.2.1).1]
  unfold vkcbPlaneQuadricConicInts at hInts
  rcases hQk with hCyl | hCone | hSph
  · simp only [hCyl, vkabSurfCylinder, ↓reduceIte] at hInts
    have hId : cB * cB - 4 * cA * cC =
        -(4 * ((pl.frameScale : Int) * (pl.frameScale : Int)) *
          ((q.frameScale : Int) * (q.frameScale : Int)) * (nz * nz)) := by
      have hSq : ∀ x1 x2 y1 y2 : Int,
          (2 * (x1 * y1 + x2 * y2)) * (2 * (x1 * y1 + x2 * y2)) -
          4 * (x1 * x1 + x2 * x2) * (y1 * y1 + y2 * y2) =
          -(4 * ((x1 * y2 - x2 * y1) * (x1 * y2 - x2 * y1))) := by intro x1 x2 y1 y2; grind
      have hSq0 := hSq ax ay bx by_
      have hMul : ∀ s1 s2 z : Int,
          -(4 * ((s1 * s2 * z) * (s1 * s2 * z))) = -(4 * (s1 * s1) * (s2 * s2) * (z * z)) := by
        intro s1 s2 z; grind
      split at hInts
      · simp only [Prod.mk.injEq] at hInts; rcases hInts with ⟨hA, hB, hC, _, _, _, _, _, _⟩
        subst hA hB hC
        change (2 * (ax * bx + ay * by_)) * (2 * (ax * bx + ay * by_)) -
          4 * (ax * ax + ay * ay) * (bx * bx + by_ * by_) = _
        rw [hSq0, hCBz]; exact hMul _ _ _
      · simp only [Prod.mk.injEq] at hInts; rcases hInts with ⟨hA, hB, hC, _, _, _, _, _, _⟩
        subst hA hB hC
        change (2 * (ax * bx + ay * by_)) * (2 * (ax * bx + ay * by_)) -
          4 * (ax * ax + ay * ay) * (bx * bx + by_ * by_) = _
        rw [hSq0, hCBz]; exact hMul _ _ _
    split at hInts
    · rename_i hnz
      simp only [Prod.mk.injEq] at hInts; rcases hInts with ⟨_, _, _, _, _, _, _, hds, _⟩
      subst hds
      rw [hId]
      have hnz2 : 0 < nz * nz := by
        have h0 := vkcb_int_sq_nonneg nz
        have hne : nz * nz ≠ 0 := fun h => hnz ((Int.mul_eq_zero.mp h).elim id id)
        omega
      have hpos : 0 < 4 * ((pl.frameScale : Int) * (pl.frameScale : Int)) *
          ((q.frameScale : Int) * (q.frameScale : Int)) * (nz * nz) :=
        Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (Int.mul_pos hsp hsp))
          (Int.mul_pos hsq hsq)) hnz2
      unfold vkcbIntSign; split <;> omega
    · rename_i hnz
      have hnz0 : nz = 0 := Classical.byContradiction fun h => hnz h
      simp only [Prod.mk.injEq] at hInts; rcases hInts with ⟨_, _, _, _, _, _, _, hds, _⟩
      subst hds
      rw [hId, hnz0]; simp [vkcbIntSign]
  · simp only [hCone, vkabSurfCylinder, vkabSurfCone,
      Nat.reduceEqDiff, ↓reduceIte] at hInts
    simp only [Prod.mk.injEq] at hInts; rcases hInts with ⟨hA, hB, hC, _, _, _, _, hds, _⟩
    subst hA hB hC hds
    have ⟨_, hr2Pos⟩ := hqConeR hCone
    have hPosK : 0 < 4 * ((pl.frameScale : Int) * (pl.frameScale : Int)) *
        ((q.frameScale : Int) * (q.frameScale : Int)) * (q.r2 * q.r2) :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (Int.mul_pos hsp hsp))
        (Int.mul_pos hsq hsq)) (Int.mul_pos hr2Pos hr2Pos)
    have hAlg := vkcb_cone_disc_poly q.r1 q.r2 ax ay az bx by_ bz
    have hMul : ∀ s1 s2 r1 r2 x y z : Int,
        4 * (r2 * r2) * ((r1 * r1) * ((s1 * s2 * x) * (s1 * s2 * x) +
          (s1 * s2 * y) * (s1 * s2 * y)) - (r2 * r2) * ((s1 * s2 * z) * (s1 * s2 * z))) =
        (4 * (s1 * s1) * (s2 * s2) * (r2 * r2)) * ((r1 * r1) * (x * x + y * y) -
          (r2 * r2) * (z * z)) := by
      intro s1 s2 r1 r2 x y z; grind
    have hId : (q.r2 * q.r2 * (2 * (ax * bx + ay * by_)) - q.r1 * q.r1 * (2 * (az * bz))) *
        (q.r2 * q.r2 * (2 * (ax * bx + ay * by_)) - q.r1 * q.r1 * (2 * (az * bz))) -
        4 * (q.r2 * q.r2 * (ax * ax + ay * ay) - q.r1 * q.r1 * (az * az)) *
            (q.r2 * q.r2 * (bx * bx + by_ * by_) - q.r1 * q.r1 * (bz * bz)) =
        (4 * ((pl.frameScale : Int) * (pl.frameScale : Int)) *
          ((q.frameScale : Int) * (q.frameScale : Int)) * (q.r2 * q.r2)) *
        ((q.r1 * q.r1) * (nx * nx + ny * ny) - (q.r2 * q.r2) * (nz * nz)) := by
      rw [hAlg, hCBx, hCBy, hCBz]; exact hMul _ _ _ _ _ _ _
    change vkcbIntSign ((q.r2 * q.r2 * (2 * (ax * bx + ay * by_)) - q.r1 * q.r1 * (2 * (az * bz))) *
        (q.r2 * q.r2 * (2 * (ax * bx + ay * by_)) - q.r1 * q.r1 * (2 * (az * bz))) -
        4 * (q.r2 * q.r2 * (ax * ax + ay * ay) - q.r1 * q.r1 * (az * az)) *
            (q.r2 * q.r2 * (bx * bx + by_ * by_) - q.r1 * q.r1 * (bz * bz))) =
      -vkcbCmpMul128 (q.r2 * q.r2) (nz * nz) (q.r1 * q.r1) (nx * nx + ny * ny)
    rw [hId, vkcb_intSign_mul_pos hPosK]
    unfold vkcbCmpMul128 vkcbIntSign
    split <;> (try split) <;> (try split) <;> omega
  · simp only [hSph, vkabSurfCylinder, vkabSurfCone, vkabSurfSphere,
      Nat.reduceEqDiff, ↓reduceIte] at hInts
    simp only [Prod.mk.injEq] at hInts; rcases hInts with ⟨hA, hB, hC, _, _, _, _, hds, _⟩
    subst hA hB hC hds
    have hAlg := vkcb_sph_disc_poly ax ay az bx by_ bz
    have hMul : ∀ s1 s2 x y z : Int,
        -(4 * ((s1 * s2 * x) * (s1 * s2 * x) + (s1 * s2 * y) * (s1 * s2 * y) +
          (s1 * s2 * z) * (s1 * s2 * z))) =
        -(4 * (s1 * s1) * (s2 * s2) * (x * x + y * y + z * z)) := by
      intro s1 s2 x y z; grind
    have hId : (2 * (ax * bx + ay * by_ + az * bz)) * (2 * (ax * bx + ay * by_ + az * bz)) -
        4 * (ax * ax + ay * ay + az * az) * (bx * bx + by_ * by_ + bz * bz) =
        -(4 * ((pl.frameScale : Int) * (pl.frameScale : Int)) *
          ((q.frameScale : Int) * (q.frameScale : Int)) *
          (nx * nx + ny * ny + nz * nz)) := by
      rw [hAlg, hCBx, hCBy, hCBz]; exact hMul _ _ _ _ _
    have hN2 : nx * nx + ny * ny + nz * nz =
        ((pl.frameScale : Int) * (pl.frameScale : Int)) *
        ((q.frameScale : Int) * (q.frameScale : Int)) := by
      have h1 := vkcb_orth_norm_sq (a := pl.wx) (b := pl.wy) (c := pl.wz)
        hsq hqu2 hqv2 hqw2 hquv hqvw hqwu hqdet
      rw [hpw2] at h1; dsimp [nx, ny, nz]; rw [h1]; exact Int.mul_comm _ _
    change vkcbIntSign ((2 * (ax * bx + ay * by_ + az * bz)) * (2 * (ax * bx + ay * by_ +
      az * bz)) -
        4 * (ax * ax + ay * ay + az * az) * (bx * bx + by_ * by_ + bz * bz)) = -1
    rw [hId, hN2]
    have hp2 := Int.mul_pos hsp hsp
    have hq2 := Int.mul_pos hsq hsq
    have hpos : 0 < 4 * ((pl.frameScale : Int) * (pl.frameScale : Int)) *
        ((q.frameScale : Int) * (q.frameScale : Int)) *
        (((pl.frameScale : Int) * (pl.frameScale : Int)) *
         ((q.frameScale : Int) * (q.frameScale : Int))) :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hp2) hq2) (Int.mul_pos hp2 hq2)
    unfold vkcbIntSign; split <;> omega

private theorem vkcb_creal_sq_nonneg (x : CReal) : (0 : CReal) ≤ x * x := by
  rcases CReal.le_total (0 : CReal) x with h | h
  · simpa [CReal.mul_zero] using CReal.mul_le_mul_of_nonneg_left h h
  · have hneg : (0 : CReal) ≤ -x := by
      have := CReal.add_le_add_left (-x) h; rwa [CReal.neg_add_cancel, CReal.add_zero] at this
    have hp : (0 : CReal) ≤ (-x) * (-x) := by
      simpa [CReal.mul_zero] using CReal.mul_le_mul_of_nonneg_left hneg hneg
    rwa [show (-x) * (-x) = x * x from by grind] at hp

private theorem vkcb_creal_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  simpa [CReal.mul_zero] using vkcb_mul_lt_left hb ha

private theorem vkcb_creal_add_pos_of_nonneg_pos {a b : CReal}
    (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) < b) : (0 : CReal) < a + b := by
  refine ⟨CReal.add_nonneg ha hb.1, fun heq => ?_⟩
  have hba : b ≤ (0 : CReal) := by
    have h1 := CReal.add_le_add_right b ha
    rw [CReal.zero_add, ← heq] at h1; exact h1
  exact hb.2 (CReal.le_antisymm hb.1 hba)

private theorem vkcb_conic_empty_cs_ne0 {sq sp hs r1 : Int} {lx ly lz nx ny nz : CReal}
    (hsq : 0 < sq) (hGt : (sp * r1) * (sp * r1) < hs * hs)
    (hN2 : nx * nx + ny * ny + nz * nz =
      (CReal.ofRat (sq : Rat) * CReal.ofRat (sq : Rat)) *
      (CReal.ofRat (sp : Rat) * CReal.ofRat (sp : Rat)))
    (hDp : lx * nx + ly * ny + lz * nz =
      (CReal.ofRat (sq : Rat) * CReal.ofRat (sq : Rat)) * CReal.ofRat (hs : Rat)) :
    (lx * lx + ly * ly + lz * lz) -
      (CReal.ofRat (sq : Rat) * CReal.ofRat (r1 : Rat)) *
      (CReal.ofRat (sq : Rat) * CReal.ofRat (r1 : Rat)) ≠ (0 : CReal) := by
  let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
  let q2 := ofI sq * ofI sq
  let p2 := ofI sp * ofI sp
  have hQ2Pos : (0 : CReal) < q2 := vkcb_creal_mul_pos (vkcb_ofI_pos hsq) (vkcb_ofI_pos hsq)
  have hCS : (0 : CReal) ≤ q2 * (p2 * (lx * lx + ly * ly + lz * lz) - q2 * (ofI hs * ofI hs)) := by
    have hLag : (lx * lx + ly * ly + lz * lz) * (nx * nx + ny * ny + nz * nz) -
        (lx * nx + ly * ny + lz * nz) * (lx * nx + ly * ny + lz * nz) =
        (lx * ny - ly * nx) * (lx * ny - ly * nx) +
        (ly * nz - lz * ny) * (ly * nz - lz * ny) +
        (lz * nx - lx * nz) * (lz * nx - lx * nz) := by grind
    rw [hN2, hDp] at hLag
    have hEq : q2 * (p2 * (lx * lx + ly * ly + lz * lz) - q2 * (ofI hs * ofI hs)) =
        (lx * ny - ly * nx) * (lx * ny - ly * nx) +
        (ly * nz - lz * ny) * (ly * nz - lz * ny) +
        (lz * nx - lx * nz) * (lz * nx - lx * nz) := by dsimp [q2, p2, ofI] at hLag ⊢; grind
    rw [hEq]
    exact CReal.add_nonneg (CReal.add_nonneg (vkcb_creal_sq_nonneg _) (vkcb_creal_sq_nonneg _))
      (vkcb_creal_sq_nonneg _)
  have hGtR : (0 : CReal) < ofI hs * ofI hs - (ofI sp * ofI r1) * (ofI sp * ofI r1) := by
    have hpos := vkcb_ofI_pos (by omega : 0 < hs * hs - (sp * r1) * (sp * r1))
    dsimp [ofI]; simp only [vkcb_ofI_sub, vkcb_ofI_mul] at hpos; exact hpos
  have hLt0 := vkcb_creal_add_pos_of_nonneg_pos hCS
    (vkcb_creal_mul_pos (vkcb_creal_mul_pos hQ2Pos hQ2Pos) hGtR)
  have hId : q2 * (p2 * ((lx * lx + ly * ly + lz * lz) -
      (ofI sq * ofI r1) * (ofI sq * ofI r1))) =
      q2 * (p2 * (lx * lx + ly * ly + lz * lz) - q2 * (ofI hs * ofI hs)) +
      q2 * q2 * (ofI hs * ofI hs - (ofI sp * ofI r1) * (ofI sp * ofI r1)) := by
    dsimp [q2, p2, ofI]; grind
  rw [← hId] at hLt0
  intro hz; rw [hz, CReal.mul_zero, CReal.mul_zero] at hLt0; exact hLt0.2 rfl

/-- **Geometric Conic `kind` Soundness Theorem (`vkcb_plane_quadric_conic_kind_sound`)**:
Companion to `vkcb_plane_quadric_conic_disc_exact`:
1. If `c.kind = vkcbConicEmpty`, then `∀ u v : CReal, vkcbEvalConicReal c u v ≠ 0` (the plane and
   quadric are strictly disjoint over `CReal³` via exact Cauchy-Schwarz distance certification).
2. If `c.kind = vkcbConicCircle`, then `vkabI128Val c.a = vkabI128Val c.c ∧ vkabI128Val c.b = 0`
   (isotropic circular quadratic form on the plane's orthonormal `(U_P, V_P)` frame). -/
public theorem vkcb_plane_quadric_conic_kind_sound {pl q : VkabSurfModel}
    (hV : VkcbPlaneQuadricValid pl q) :
    let c := vkcbPlaneQuadricConic pl q
    (c.kind = vkcbConicEmpty → ∀ u v : CReal, vkcbEvalConicReal c u v ≠ (0 : CReal)) ∧
    (c.kind = vkcbConicCircle →
      vkabI128Val c.a = vkabI128Val c.c ∧ vkabI128Val c.b = 0) := by
  have hBnd := vkcb_conic_intermediate_bounds hV
  have hEx := fun u v => vkcb_plane_quadric_conic_exact hV u v
  rcases hV with ⟨hPl, _, hQ, hQk⟩
  rcases hPl with ⟨_, _, hps1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hpu2, hpv2, hpw2, hpuv, hpvw, hpwu, hpdet, _, _, _⟩
  rcases hQ with ⟨_, _, hqs1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hqu2, hqv2, hqw2, hquv, hqvw, hqwu, hqdet, _, _, _⟩
  have hsp : (0 : Int) < (pl.frameScale : Int) := by omega
  have hsq : (0 : Int) < (q.frameScale : Int) := by omega
  let ax := pl.ux * q.ux + pl.uy * q.uy + pl.uz * q.uz
  let ay := pl.ux * q.vx + pl.uy * q.vy + pl.uz * q.vz
  let az := pl.ux * q.wx + pl.uy * q.wy + pl.uz * q.wz
  let bx := pl.vx * q.ux + pl.vy * q.uy + pl.vz * q.uz
  let by_ := pl.vx * q.vx + pl.vy * q.vy + pl.vz * q.vz
  let bz := pl.vx * q.wx + pl.vy * q.wy + pl.vz * q.wz
  let nx := pl.wx * q.ux + pl.wy * q.uy + pl.wz * q.uz
  let ny := pl.wx * q.vx + pl.wy * q.vy + pl.wz * q.vz
  let nz := pl.wx * q.wx + pl.wy * q.wy + pl.wz * q.wz
  let hs := (pl.cx - q.cx) * pl.wx + (pl.cy - q.cy) * pl.wy + (pl.cz - q.cz) * pl.wz
  have hRecW := vkcb_orth_reconstruct (a := pl.wx) (b := pl.wy) (c := pl.wz)
    hsq hqu2 hqv2 hqw2 hquv hqvw hqwu hqdet
  have hA2 : ax * ax + ay * ay + az * az =
      ((q.frameScale : Int) * (q.frameScale : Int)) *
      ((pl.frameScale : Int) * (pl.frameScale : Int)) := by
    have h := vkcb_orth_norm_sq (a := pl.ux) (b := pl.uy) (c := pl.uz)
      hsq hqu2 hqv2 hqw2 hquv hqvw hqwu hqdet; rwa [hpu2] at h
  have hB2 : bx * bx + by_ * by_ + bz * bz =
      ((q.frameScale : Int) * (q.frameScale : Int)) *
      ((pl.frameScale : Int) * (pl.frameScale : Int)) := by
    have h := vkcb_orth_norm_sq (a := pl.vx) (b := pl.vy) (c := pl.vz)
      hsq hqu2 hqv2 hqw2 hquv hqvw hqwu hqdet; rwa [hpv2] at h
  have hAB : ax * bx + ay * by_ + az * bz = 0 := by
    have h := vkcb_orth_dot_eq (a1 := pl.ux) (b1 := pl.uy) (c1 := pl.uz)
      (a2 := pl.vx) (b2 := pl.vy) (c2 := pl.vz) hsq hqu2 hqv2 hqw2 hquv hqvw hqwu hqdet
    rw [hpuv, Int.mul_zero] at h; exact h
  have hN2 : nx * nx + ny * ny + nz * nz =
      ((q.frameScale : Int) * (q.frameScale : Int)) *
      ((pl.frameScale : Int) * (pl.frameScale : Int)) := by
    have h := vkcb_orth_norm_sq (a := pl.wx) (b := pl.wy) (c := pl.wz)
      hsq hqu2 hqv2 hqw2 hquv hqvw hqwu hqdet; rwa [hpw2] at h
  have hAzBzZero : nx = 0 → ny = 0 → az = 0 ∧ bz = 0 := by
    intro hnx0 hny0
    have hnzNe : nz ≠ 0 := fun h0 => by
      have hpos : 0 < ((q.frameScale : Int) * (q.frameScale : Int)) *
          ((pl.frameScale : Int) * (pl.frameScale : Int)) :=
        Int.mul_pos (Int.mul_pos hsq hsq) (Int.mul_pos hsp hsp)
      rw [hnx0, hny0, h0] at hN2; omega
    rcases hRecW with ⟨rw1, rw2, rw3⟩
    change nx * q.ux + ny * q.vx + nz * q.wx = _ at rw1
    change nx * q.uy + ny * q.vy + nz * q.wy = _ at rw2
    change nx * q.uz + ny * q.vz + nz * q.wz = _ at rw3
    rw [hnx0, hny0] at rw1 rw2 rw3
    simp only [Int.zero_mul, Int.zero_add] at rw1 rw2 rw3
    have h1 : nz * az = ((q.frameScale : Int) * (q.frameScale : Int)) *
        (pl.wx * pl.ux + pl.wy * pl.uy + pl.wz * pl.uz) := by
      have h0 : nz * az = pl.ux * (nz * q.wx) + pl.uy * (nz * q.wy) + pl.uz * (nz * q.wz) := by
        dsimp [az]; grind
      rw [h0, rw1, rw2, rw3]; grind
    have h2 : nz * bz = ((q.frameScale : Int) * (q.frameScale : Int)) *
        (pl.vx * pl.wx + pl.vy * pl.wy + pl.vz * pl.wz) := by
      have h0 : nz * bz = pl.vx * (nz * q.wx) + pl.vy * (nz * q.wy) + pl.vz * (nz * q.wz) := by
        dsimp [bz]; grind
      rw [h0, rw1, rw2, rw3]; grind
    rw [hpwu, Int.mul_zero] at h1; rw [hpvw, Int.mul_zero] at h2
    exact ⟨(Int.mul_eq_zero.mp h1).elim (fun h => absurd h hnzNe) id,
           (Int.mul_eq_zero.mp h2).elim (fun h => absurd h hnzNe) id⟩
  have hDotProj : ∀ u v : CReal,
      let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
      let p := vkcbPlanePointReal pl u v
      let dxR := p.1 - ofI q.cx; let dyR := p.2.1 - ofI q.cy; let dzR := p.2.2 - ofI q.cz
      let lxR := dxR * ofI q.ux + dyR * ofI q.uy + dzR * ofI q.uz
      let lyR := dxR * ofI q.vx + dyR * ofI q.vy + dzR * ofI q.vz
      let lzR := dxR * ofI q.wx + dyR * ofI q.wy + dzR * ofI q.wz
      lxR * ofI nx + lyR * ofI ny + lzR * ofI nz =
        (ofI (q.frameScale : Int) * ofI (q.frameScale : Int)) * ofI hs := by
    intro u v
    let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
    rcases hRecW with ⟨rw1, rw2, rw3⟩
    have hr1 : ofI nx * ofI q.ux + ofI ny * ofI q.vx + ofI nz * ofI q.wx =
        (ofI (q.frameScale : Int) * ofI (q.frameScale : Int)) * ofI pl.wx := by
      dsimp [ofI]; simp only [← vkcb_ofI_mul, ← vkcb_ofI_add]; exact congrArg ofI rw1
    have hr2 : ofI nx * ofI q.uy + ofI ny * ofI q.vy + ofI nz * ofI q.wy =
        (ofI (q.frameScale : Int) * ofI (q.frameScale : Int)) * ofI pl.wy := by
      dsimp [ofI]; simp only [← vkcb_ofI_mul, ← vkcb_ofI_add]; exact congrArg ofI rw2
    have hr3 : ofI nx * ofI q.uz + ofI ny * ofI q.vz + ofI nz * ofI q.wz =
        (ofI (q.frameScale : Int) * ofI (q.frameScale : Int)) * ofI pl.wz := by
      dsimp [ofI]; simp only [← vkcb_ofI_mul, ← vkcb_ofI_add]; exact congrArg ofI rw3
    have hU0 : ofI pl.ux * ofI pl.wx + ofI pl.uy * ofI pl.wy + ofI pl.uz * ofI pl.wz = 0 := by
      have : pl.ux * pl.wx + pl.uy * pl.wy + pl.uz * pl.wz = 0 := by grind
      dsimp [ofI]; simp only [← vkcb_ofI_mul, ← vkcb_ofI_add, this]; rfl
    have hV0 : ofI pl.vx * ofI pl.wx + ofI pl.vy * ofI pl.wy + ofI pl.vz * ofI pl.wz = 0 := by
      dsimp [ofI]; simp only [← vkcb_ofI_mul, ← vkcb_ofI_add, hpvw]; rfl
    have hHsR : (ofI pl.cx - ofI q.cx) * ofI pl.wx + (ofI pl.cy - ofI q.cy) * ofI pl.wy +
        (ofI pl.cz - ofI q.cz) * ofI pl.wz = ofI hs := by
      dsimp [ofI, hs]; simp only [vkcb_ofI_add, vkcb_ofI_mul, vkcb_ofI_sub]
    dsimp only [vkcbPlanePointReal]
    have hStep1 : ∀ dxR dyR dzR : CReal,
        (dxR * ofI q.ux + dyR * ofI q.uy + dzR * ofI q.uz) * ofI nx +
        (dxR * ofI q.vx + dyR * ofI q.vy + dzR * ofI q.vz) * ofI ny +
        (dxR * ofI q.wx + dyR * ofI q.wy + dzR * ofI q.wz) * ofI nz =
        dxR * (ofI nx * ofI q.ux + ofI ny * ofI q.vx + ofI nz * ofI q.wx) +
        dyR * (ofI nx * ofI q.uy + ofI ny * ofI q.vy + ofI nz * ofI q.wy) +
        dzR * (ofI nx * ofI q.uz + ofI ny * ofI q.vz + ofI nz * ofI q.wz) := by
      intro dxR dyR dzR; grind
    rw [hStep1, hr1, hr2, hr3]
    have hStep2 : ∀ s2 : CReal,
        (ofI pl.cx + u * ofI pl.ux + v * ofI pl.vx - ofI q.cx) * (s2 * ofI pl.wx) +
        (ofI pl.cy + u * ofI pl.uy + v * ofI pl.vy - ofI q.cy) * (s2 * ofI pl.wy) +
        (ofI pl.cz + u * ofI pl.uz + v * ofI pl.vz - ofI q.cz) * (s2 * ofI pl.wz) =
        s2 * (((ofI pl.cx - ofI q.cx) * ofI pl.wx + (ofI pl.cy - ofI q.cy) * ofI pl.wy +
               (ofI pl.cz - ofI q.cz) * ofI pl.wz) +
              u * (ofI pl.ux * ofI pl.wx + ofI pl.uy * ofI pl.wy + ofI pl.uz * ofI pl.wz) +
              v * (ofI pl.vx * ofI pl.wx + ofI pl.vy * ofI pl.wy + ofI pl.vz * ofI pl.wz)) := by
      intro s2; grind
    rw [hStep2, hHsR, hU0, hV0]; grind
  have hN2R : CReal.ofRat (nx : Rat) * CReal.ofRat (nx : Rat) +
      CReal.ofRat (ny : Rat) * CReal.ofRat (ny : Rat) +
      CReal.ofRat (nz : Rat) * CReal.ofRat (nz : Rat) =
      (CReal.ofRat ((q.frameScale : Int) : Rat) * CReal.ofRat ((q.frameScale : Int) : Rat)) *
      (CReal.ofRat ((pl.frameScale : Int) : Rat) * CReal.ofRat ((pl.frameScale : Int) : Rat)) := by
    simp only [← vkcb_ofI_mul, ← vkcb_ofI_add]
    exact congrArg (fun z : Int => CReal.ofRat (z : Rat)) hN2
  unfold vkcbPlaneQuadricConic
  generalize hInts : vkcbPlaneQuadricConicInts pl q = tup at hBnd ⊢
  rcases tup with ⟨cA, cB, cC, cD, cE, cF, k, ds, hs0⟩
  dsimp only at hBnd ⊢
  have hAv : vkabI128Val (vkabI128OfInt cA) = cA := (vkab_i128OfInt_val hBnd.1 hBnd.2.1).1
  have hBv : vkabI128Val (vkabI128OfInt cB) = cB := (vkab_i128OfInt_val hBnd.2.2.1 hBnd.2.2.2.1).1
  have hCv : vkabI128Val (vkabI128OfInt cC) = cC :=
    (vkab_i128OfInt_val hBnd.2.2.2.2.1 hBnd.2.2.2.2.2.1).1
  have hEmptyZero : ∀ u v : CReal,
      vkabSurfEvalReal q (vkcbPlanePointReal pl u v) ≠ (0 : CReal) →
      vkcbEvalConicReal (VkcbConic2DModel.mk (vkabI128OfInt cA) (vkabI128OfInt cB)
        (vkabI128OfInt cC) (vkabI128OfInt cD) (vkabI128OfInt cE) (vkabI128OfInt cF)
        k ds hs0 (if vkcbConicCircle ≤ k then 1 else 0)) u v ≠ (0 : CReal) := fun u v hne hz => by
    have h1 := hEx u v; unfold vkcbPlaneQuadricConic at h1; rw [hInts] at h1; exact hne (h1.mp hz)
  unfold vkcbPlaneQuadricConicInts at hInts
  rcases hQk with hCyl | hCone | hSph
  · simp only [hCyl, vkabSurfCylinder, ↓reduceIte] at hInts
    split at hInts
    · simp only [Prod.mk.injEq] at hInts
      rcases hInts with ⟨rfl, rfl, rfl, _, _, _, rfl, _, _⟩
      refine ⟨(fun h => by split at h <;> cases h), fun h => ?_⟩
      rw [hAv, hBv, hCv]
      split at h
      · rename_i hn0; have ⟨haz0, hbz0⟩ := hAzBzZero hn0.1 hn0.2
        change ax * ax + ay * ay = bx * bx + by_ * by_ ∧ 2 * (ax * bx + ay * by_) = 0
        rw [haz0] at hA2 hAB; rw [hbz0] at hB2 hAB; omega
      · cases h
    · rename_i hnz
      have hnz0 : nz = 0 := Classical.byContradiction fun h => hnz h
      simp only [Prod.mk.injEq] at hInts
      rcases hInts with ⟨rfl, rfl, rfl, _, _, _, rfl, _, _⟩
      refine ⟨fun hEmp u v => hEmptyZero u v ?_, fun h => by
        split at h
        · cases h
        · split at h <;> cases h⟩
      have hGt : ((pl.frameScale : Int) * q.r1) * ((pl.frameScale : Int) * q.r1) < hs * hs := by
        split at hEmp
        · cases hEmp
        · split at hEmp
          · cases hEmp
          · rename_i h1 h2; dsimp only [hs]; omega
      unfold vkabSurfEvalReal
      simp only [hCyl, vkabSurfPlane, vkabSurfCylinder, Nat.reduceEqDiff, ↓reduceIte]
      have hDp := hDotProj u v; dsimp only at hDp
      have hNe := vkcb_conic_empty_cs_ne0 (lz := (0 : CReal)) hsq hGt hN2R
        (by rw [hnz0] at hDp ⊢; change _ + _ + (0 : CReal) * (0 : CReal) = _
            change _ + _ + _ * (0 : CReal) = _ at hDp; simpa [CReal.mul_zero] using hDp)
      simpa [CReal.zero_mul, CReal.add_zero] using hNe
  · simp only [hCone, vkabSurfCylinder, vkabSurfCone, Nat.reduceEqDiff, ↓reduceIte] at hInts
    simp only [Prod.mk.injEq] at hInts
    rcases hInts with ⟨rfl, rfl, rfl, _, _, _, rfl, _, _⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · split at h
      · split at h
        · split at h <;> cases h
        · split at h <;> cases h
      · split at h
        · cases h
        · split at h <;> cases h
    · rw [hAv, hBv, hCv]
      split at h
      · split at h
        · split at h
          · rename_i hn0; have ⟨haz0, hbz0⟩ := hAzBzZero hn0.1 hn0.2
            change q.r2 * q.r2 * (ax * ax + ay * ay) - q.r1 * q.r1 * (az * az) =
              q.r2 * q.r2 * (bx * bx + by_ * by_) - q.r1 * q.r1 * (bz * bz) ∧
              q.r2 * q.r2 * (2 * (ax * bx + ay * by_)) - q.r1 * q.r1 * (2 * (az * bz)) = 0
            have h1 : ax * ax + ay * ay = bx * bx + by_ * by_ := by
              rw [haz0] at hA2; rw [hbz0] at hB2; omega
            have h2 : ax * bx + ay * by_ = 0 := by rw [haz0, hbz0] at hAB; omega
            rw [h1, h2, haz0, hbz0]; exact ⟨rfl, by grind⟩
          · cases h
        · split at h <;> cases h
      · split at h
        · cases h
        · split at h <;> cases h
  · simp only [hSph, vkabSurfCylinder, vkabSurfCone, vkabSurfSphere,
      Nat.reduceEqDiff, ↓reduceIte] at hInts
    simp only [Prod.mk.injEq] at hInts
    rcases hInts with ⟨rfl, rfl, rfl, _, _, _, rfl, _, _⟩
    refine ⟨fun hEmp u v => hEmptyZero u v ?_, fun _ => ?_⟩
    · have hGt : ((pl.frameScale : Int) * q.r1) * ((pl.frameScale : Int) * q.r1) < hs * hs := by
        split at hEmp
        · cases hEmp
        · split at hEmp
          · cases hEmp
          · rename_i h1 h2; dsimp only [hs]; omega
      unfold vkabSurfEvalReal
      simp only [hSph, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone, vkabSurfSphere,
        Nat.reduceEqDiff, ↓reduceIte]
      exact vkcb_conic_empty_cs_ne0 hsq hGt hN2R (hDotProj u v)
    · rw [hAv, hBv, hCv]
      change ax * ax + ay * ay + az * az = bx * bx + by_ * by_ + bz * bz ∧
        2 * (ax * bx + ay * by_ + az * bz) = 0
      rw [hA2, hB2, hAB]; exact ⟨rfl, rfl⟩

/-! ## 3. Rational-to-`CReal` Bridges & 5-Surface Weierstrass Chart Incidence -/

/-- Exact `CReal` scaling identity for `vkcbSurfEvalRawQ` across ALL 5 analytic surfaces. -/
public theorem vkcb_surf_eval_raw_q_real_eq (s : VkabSurfModel) (px py pz : Int) {q : Nat}
    (hk : s.kind ≤ vkabSurfTorus) (hq : 0 < q) :
    CReal.ofRat (vkcbSurfEvalRawQ s px py pz q : Rat) =
      CReal.ofRat ((vkcbQScale s.kind q : Int) : Rat) *
        vkabSurfEvalReal s (vkcbRatPt3Real px py pz q) := by
  have hqPos : (0 : CReal) < CReal.ofRat ((q : Int) : Rat) := vkcb_ofI_pos (by omega)
  have hqNe : CReal.ofRat ((q : Int) : Rat) ≠ (0 : CReal) := fun h => hqPos.2 h.symm
  let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
  let qR := ofI (q : Int)
  let dxR := ofI px / qR - ofI s.cx
  let dyR := ofI py / qR - ofI s.cy
  let dzR := ofI pz / qR - ofI s.cz
  let lxR := dxR * ofI s.ux + dyR * ofI s.uy + dzR * ofI s.uz
  let lyR := dxR * ofI s.vx + dyR * ofI s.vy + dzR * ofI s.vz
  let lzR := dxR * ofI s.wx + dyR * ofI s.wy + dzR * ofI s.wz
  let lxI := (px - (q : Int) * s.cx) * s.ux + (py - (q : Int) * s.cy) * s.uy +
      (pz - (q : Int) * s.cz) * s.uz
  let lyI := (px - (q : Int) * s.cx) * s.vx + (py - (q : Int) * s.cy) * s.vy +
      (pz - (q : Int) * s.cz) * s.vz
  let lzI := (px - (q : Int) * s.cx) * s.wx + (py - (q : Int) * s.cy) * s.wy +
      (pz - (q : Int) * s.cz) * s.wz
  have hlx : ofI lxI = qR * lxR := by
    dsimp [lxI, lxR, dxR, dyR, dzR, qR, ofI]; simp only [vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul]
    grind
  have hly : ofI lyI = qR * lyR := by
    dsimp [lyI, lyR, dxR, dyR, dzR, qR, ofI]; simp only [vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul]
    grind
  have hlz : ofI lzI = qR * lzR := by
    dsimp [lzI, lzR, dxR, dyR, dzR, qR, ofI]; simp only [vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul]
    grind
  unfold vkcbSurfEvalRawQ vkcbSurfLocalQ vkcbQScale vkabSurfEvalReal vkcbRatPt3Real
  dsimp only
  by_cases h0 : s.kind = vkabSurfPlane
  · simp only [h0, ↓reduceIte]; exact hlz
  · simp only [h0, ↓reduceIte]
    by_cases h1 : s.kind = vkabSurfCylinder
    · simp only [h1, vkabSurfCylinder, vkabSurfTorus, Nat.reduceEqDiff, ↓reduceIte, Int.natCast_mul]
      change ofI ((lxI * lxI + lyI * lyI) - (((q : Int) * (s.frameScale : Int)) * s.r1) *
          (((q : Int) * (s.frameScale : Int)) * s.r1)) =
        ofI ((q : Int) * (q : Int)) * ((lxR * lxR + lyR * lyR) -
          (ofI (s.frameScale : Int) * ofI s.r1) * (ofI (s.frameScale : Int) * ofI s.r1))
      simp only [ofI, vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul]
      change ofI lxI * ofI lxI + ofI lyI * ofI lyI - _ = _
      rw [hlx, hly]; dsimp [qR, ofI]; grind
    · simp only [h1, ↓reduceIte]
      by_cases h2 : s.kind = vkabSurfCone
      · simp only [h2, vkabSurfCone, vkabSurfTorus, Nat.reduceEqDiff, ↓reduceIte, Int.natCast_mul]
        change ofI ((s.r2 * s.r2) * (lxI * lxI + lyI * lyI) - (s.r1 * s.r1) * (lzI * lzI)) =
          ofI ((q : Int) * (q : Int)) *
          ((ofI s.r2 * ofI s.r2) * (lxR * lxR + lyR * lyR) - (ofI s.r1 * ofI s.r1) * (lzR * lzR))
        simp only [ofI, vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul]
        change (ofI s.r2 * ofI s.r2) * (ofI lxI * ofI lxI + ofI lyI * ofI lyI) -
            (ofI s.r1 * ofI s.r1) * (ofI lzI * ofI lzI) = _
        rw [hlx, hly, hlz]; dsimp [qR, ofI]; grind
      · simp only [h2, ↓reduceIte]
        by_cases h3 : s.kind = vkabSurfSphere
        · simp only [h3, vkabSurfSphere, vkabSurfTorus, Nat.reduceEqDiff, ↓reduceIte,
            Int.natCast_mul]
          change ofI ((lxI * lxI + lyI * lyI + lzI * lzI) -
              (((q : Int) * (s.frameScale : Int)) * s.r1) *
              (((q : Int) * (s.frameScale : Int)) * s.r1)) =
            ofI ((q : Int) * (q : Int)) * ((lxR * lxR + lyR * lyR + lzR * lzR) -
              (ofI (s.frameScale : Int) * ofI s.r1) * (ofI (s.frameScale : Int) * ofI s.r1))
          simp only [ofI, vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul]
          change ofI lxI * ofI lxI + ofI lyI * ofI lyI + ofI lzI * ofI lzI - _ = _
          rw [hlx, hly, hlz]; dsimp [qR, ofI]; grind
        · have h4 : s.kind = vkabSurfTorus := by
            unfold vkabSurfPlane vkabSurfCylinder vkabSurfCone vkabSurfSphere vkabSurfTorus at *
            omega
          simp only [h4, vkabSurfSphere, vkabSurfTorus, Nat.reduceEqDiff, ↓reduceIte,
            Int.natCast_mul]
          let sr1R := ofI (s.frameScale : Int) * ofI s.r1
          let sr2R := ofI (s.frameScale : Int) * ofI s.r2
          let rho2I := lxI * lxI + lyI * lyI
          let lz2I := lzI * lzI
          let qsr1I := ((q : Int) * (s.frameScale : Int)) * s.r1
          let qsr2I := ((q : Int) * (s.frameScale : Int)) * s.r2
          let qvI := rho2I + lz2I + qsr1I * qsr1I - qsr2I * qsr2I
          let rho2R := lxR * lxR + lyR * lyR
          let qvR := rho2R + lzR * lzR + sr1R * sr1R - sr2R * sr2R
          have hrho : ofI rho2I = qR * qR * rho2R := by
            dsimp [rho2I, rho2R]; simp only [ofI, vkcb_ofI_add, vkcb_ofI_mul]
            change ofI lxI * ofI lxI + ofI lyI * ofI lyI = _; rw [hlx, hly]; grind
          have hlz2 : ofI lz2I = qR * qR * (lzR * lzR) := by
            dsimp [lz2I]; simp only [ofI, vkcb_ofI_mul]; change ofI lzI * ofI lzI = _; rw [hlz]
            grind
          have hqsr1 : ofI qsr1I = qR * sr1R := by
            dsimp [qsr1I, sr1R, qR, ofI]; simp only [vkcb_ofI_mul]; grind
          have hqsr2 : ofI qsr2I = qR * sr2R := by
            dsimp [qsr2I, sr2R, qR, ofI]; simp only [vkcb_ofI_mul]; grind
          have hqv : ofI qvI = qR * qR * qvR := by
            dsimp [qvI, qvR]
            simp only [ofI, vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul]
            change ofI rho2I + ofI lz2I + ofI qsr1I * ofI qsr1I - ofI qsr2I * ofI qsr2I = _
            rw [hrho, hlz2, hqsr1, hqsr2]; grind
          change ofI (qvI * qvI - 4 * (qsr1I * qsr1I) * rho2I) =
            ofI (((q : Int) * (q : Int)) * ((q : Int) * (q : Int))) *
            (qvR * qvR - (ofI 4 * (sr1R * sr1R)) * rho2R)
          simp only [ofI, vkcb_ofI_sub, vkcb_ofI_mul]
          change ofI qvI * ofI qvI - ofI 4 * (ofI qsr1I * ofI qsr1I) * ofI rho2I = _
          rw [hqv, hrho, hqsr1]
          have hT : ∀ q x y z : CReal,
              (q * q * x) * (q * q * x) - ofI 4 * ((q * y) * (q * y)) * (q * q * z) =
              q * q * (q * q) * (x * x - ofI 4 * (y * y) * z) := by intro q x y z; grind
          exact hT qR qvR sr1R rho2R

private theorem vkcb_creal_mul_pos_lt_zero {c v : CReal} (hc : (0 : CReal) < c) :
    c * v < (0 : CReal) ↔ v < (0 : CReal) := by
  constructor
  · intro h
    exact Classical.byContradiction fun hn => by
      have hge : (0 : CReal) ≤ v := by grind
      have := CReal.mul_le_mul_of_nonneg_left hge hc.1
      rw [CReal.mul_zero] at this; grind
  · intro h
    have := vkcb_mul_lt_left h hc
    rwa [CReal.mul_zero] at this

private theorem vkcb_creal_mul_pos_pos {c v : CReal} (hc : (0 : CReal) < c) :
    (0 : CReal) < c * v ↔ (0 : CReal) < v := by
  constructor
  · intro h
    exact Classical.byContradiction fun hn => by
      have hle : v ≤ (0 : CReal) := by grind
      have := CReal.mul_le_mul_of_nonneg_left hle hc.1
      rw [CReal.mul_zero] at this; grind
  · intro h
    have := vkcb_mul_lt_left h hc
    rwa [CReal.mul_zero] at this

private theorem vkcb_creal_div_eq_div {a b c d : CReal} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) : a / b = c / d := by
  have h1 : (a / b) * (b * d) = a * d := by grind
  have h2 : (c / d) * (b * d) = c * b := by grind
  have hbd : b * d ≠ 0 := fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hb hd
  have h3 : (a / b - c / d) * (b * d) = 0 := by rw [CReal.sub_mul, h1, h2, h, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h3 with heq | h0
  · exact CReal.sub_eq_zero_iff.mp heq
  · exact absurd h0 hbd

private theorem vkcb_creal_loc_proj (cx cy cz a1 a2 a3 u1 u2 u3 v1 v2 v3 w1 w2 w3 x1 x2 x3 sc w0 :
  CReal)
    (hsc : sc ≠ 0) (hw0 : w0 ≠ 0)
    (h1 : u1 * x1 + u2 * x2 + u3 * x3 = sc * sc)
    (h2 : v1 * x1 + v2 * x2 + v3 * x3 = 0)
    (h3 : w1 * x1 + w2 * x2 + w3 * x3 = 0) :
    let d := w0 * sc
    let px := cx + (a1 * u1 + a2 * v1 + a3 * w1) / d
    let py := cy + (a1 * u2 + a2 * v2 + a3 * w2) / d
    let pz := cz + (a1 * u3 + a2 * v3 + a3 * w3) / d
    (px - cx) * x1 + (py - cy) * x2 + (pz - cz) * x3 = sc * (a1 / w0) := by
  have hNum : (a1 * u1 + a2 * v1 + a3 * w1) * x1 +
      (a1 * u2 + a2 * v2 + a3 * w2) * x2 +
      (a1 * u3 + a2 * v3 + a3 * w3) * x3 =
      a1 * (u1 * x1 + u2 * x2 + u3 * x3) +
      a2 * (v1 * x1 + v2 * x2 + v3 * x3) +
      a3 * (w1 * x1 + w2 * x2 + w3 * x3) := by grind
  have hSub : ∀ t1 t2 t3 c1 c2 c3 d : CReal,
      (c1 + t1 / d - c1) * x1 + (c2 + t2 / d - c2) * x2 + (c3 + t3 / d - c3) * x3 =
      (t1 * x1 + t2 * x2 + t3 * x3) / d := by
    intro t1 t2 t3 c1 c2 c3 d; grind
  dsimp only
  rw [hSub, hNum, h1, h2, h3]
  have hSimp : (a1 * (sc * sc) + a2 * 0 + a3 * 0) / (w0 * sc) = sc * (a1 / w0) := by grind
  exact hSimp

private theorem vkcb_creal_torus_zero (sc r1 r2 u v : CReal)
    (hpu : (1 : CReal) + u * u ≠ 0) (hpv : (1 : CReal) + v * v ≠ 0) :
    let pu := (1 : CReal) + u * u
    let mu := (1 : CReal) - u * u
    let pv := (1 : CReal) + v * v
    let mv := (1 : CReal) - v * v
    let reff := r1 * pv + r2 * mv
    let lx := sc * (reff * mu / (pu * pv))
    let ly := sc * (reff * (2 * u) / (pu * pv))
    let lz := sc * (r2 * (2 * v) * pu / (pu * pv))
    let rho2 := lx * lx + ly * ly
    let qv := rho2 + lz * lz + (sc * r1) * (sc * r1) - (sc * r2) * (sc * r2)
    qv * qv - (4 : CReal) * (sc * r1 * (sc * r1)) * rho2 = 0 := by
  let pu := (1 : CReal) + u * u
  let mu := (1 : CReal) - u * u
  let pv := (1 : CReal) + v * v
  let mv := (1 : CReal) - v * v
  let reff := r1 * pv + r2 * mv
  have hmu : mu * mu + (2 * u) * (2 * u) = pu * pu := by dsimp [mu, pu]; grind
  have hmv : mv * mv + (2 * v) * (2 * v) = pv * pv := by dsimp [mv, pv]; grind
  have hRho : (sc * (reff * mu / (pu * pv))) * (sc * (reff * mu / (pu * pv))) +
      (sc * (reff * (2 * u) / (pu * pv))) * (sc * (reff * (2 * u) / (pu * pv))) =
      sc * sc * (reff * reff / (pv * pv)) := by
    have h1 : ∀ a b p q : CReal, p ≠ 0 → q ≠ 0 → a * a + b * b = p * p →
        (sc * (reff * a / (p * q))) * (sc * (reff * a / (p * q))) +
        (sc * (reff * b / (p * q))) * (sc * (reff * b / (p * q))) =
        sc * sc * (reff * reff / (q * q)) := by
      intro a b p q hp hq hab; grind
    exact h1 mu (2 * u) pu pv hpu hpv hmu
  have hR2 : reff * reff + (r2 * (2 * v)) * (r2 * (2 * v)) +
      (r1 * r1 - r2 * r2) * (pv * pv) = (2 : CReal) * r1 * pv * reff := by
    have h1 : (r1 * pv + r2 * mv) * (r1 * pv + r2 * mv) + (r2 * (2 * v)) * (r2 * (2 * v)) +
        (r1 * r1 - r2 * r2) * (pv * pv) =
        r1 * r1 * (2 * pv * pv) + 2 * r1 * r2 * pv * mv + r2 * r2 * (mv * mv + (2 * v) * (2 * v) -
          pv * pv) := by
      grind
    dsimp [reff]; rw [h1, hmv]; grind
  have hLz : (sc * (r2 * (2 * v) * pu / (pu * pv))) * (sc * (r2 * (2 * v) * pu / (pu * pv))) =
      sc * sc * ((r2 * (2 * v)) * (r2 * (2 * v)) / (pv * pv)) := by
    have h1 : ∀ x p q : CReal, p ≠ 0 → q ≠ 0 →
        (sc * (x * p / (p * q))) * (sc * (x * p / (p * q))) = sc * sc * (x * x / (q * q)) := by
      intro x p q hp hq; grind
    exact h1 (r2 * (2 * v)) pu pv hpu hpv
  have hD2 : sc * sc * (reff * reff / (pv * pv)) +
      sc * sc * ((r2 * (2 * v)) * (r2 * (2 * v)) / (pv * pv)) +
      (sc * r1) * (sc * r1) - (sc * r2) * (sc * r2) =
      sc * sc * ((2 : CReal) * r1 * reff / pv) := by
    have h1 : ∀ A B q : CReal, q ≠ 0 →
        A + B + (r1 * r1 - r2 * r2) * (q * q) = (2 : CReal) * r1 * q * reff →
        sc * sc * (A / (q * q)) + sc * sc * (B / (q * q)) +
        (sc * r1) * (sc * r1) - (sc * r2) * (sc * r2) = sc * sc * ((2 : CReal) * r1 * reff / q) :=
          by
      intro A B q hq heq
      have hq2 : q * q ≠ 0 := fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hq hq
      have hMul : (sc * sc * (A / (q * q)) + sc * sc * (B / (q * q)) +
          (sc * r1) * (sc * r1) - (sc * r2) * (sc * r2)) * (q * q) =
          (sc * sc * ((2 : CReal) * r1 * reff / q)) * (q * q) := by
        have hL : (sc * sc * (A / (q * q)) + sc * sc * (B / (q * q)) +
            (sc * r1) * (sc * r1) - (sc * r2) * (sc * r2)) * (q * q) =
            sc * sc * (A + B + (r1 * r1 - r2 * r2) * (q * q)) := by grind
        have hR : (sc * sc * ((2 : CReal) * r1 * reff / q)) * (q * q) =
            sc * sc * ((2 : CReal) * r1 * q * reff) := by grind
        rw [hL, hR, heq]
      have h0 : (sc * sc * (A / (q * q)) + sc * sc * (B / (q * q)) +
          (sc * r1) * (sc * r1) - (sc * r2) * (sc * r2) -
          sc * sc * ((2 : CReal) * r1 * reff / q)) * (q * q) = 0 := by
        rw [CReal.sub_mul, hMul, CReal.sub_self]
      exact CReal.sub_eq_zero_iff.mp ((CReal.mul_eq_zero_iff.mp h0).elim id (fun h => absurd h hq2))
    exact h1 (reff * reff) ((r2 * (2 * v)) * (r2 * (2 * v))) pv hpv hR2
  dsimp only
  rw [hRho, hLz, hD2]
  have hFin : ∀ q : CReal, q ≠ 0 →
      (sc * sc * ((2 : CReal) * r1 * reff / q)) * (sc * sc * ((2 : CReal) * r1 * reff / q)) -
      (4 : CReal) * (sc * r1 * (sc * r1)) * (sc * sc * (reff * reff / (q * q))) = 0 := by
    intro q hq
    have hq2 : q * q ≠ 0 := fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hq hq
    have hM : ((sc * sc * ((2 : CReal) * r1 * reff / q)) * (sc * sc * ((2 : CReal) * r1 *
      reff / q)) -
        (4 : CReal) * (sc * r1 * (sc * r1)) * (sc * sc * (reff * reff / (q * q)))) * (q * q) = 0 :=
          by grind
    exact (CReal.mul_eq_zero_iff.mp hM).elim id (fun h => absurd h hq2)
  exact hFin pv hpv

/-- Exact `CReal` residual bound certified by `VkcbSurfTolOkQ` across ALL 5 analytic surfaces. -/
public theorem vkcb_surf_tol_ok_q_real_iff {s : VkabSurfModel} {pt : VkcbCurveSampleModel}
    {tolNum tolDen : Nat} (hS : VkabSurfValid s) (hDen : 0 < tolDen)
    (hTol : VkcbSurfTolOkQ s pt tolNum tolDen) :
    let eps : CReal := CReal.ofRat (tolNum : Rat) / CReal.ofRat (tolDen : Rat);
    let v : CReal := vkabSurfEvalReal s (vkcbRatPt3Real pt.xQ pt.yQ pt.zQ pt.q);
    -eps ≤ v ∧ v ≤ eps := by
  rcases hTol with ⟨hq1, _, _, _, _, _, hLe⟩
  have hqPos : 0 < pt.q := by omega
  have hScPos : 0 < vkcbQScale s.kind pt.q := by
    unfold vkcbQScale
    split
    · exact hqPos
    · split
      · exact Nat.mul_pos (Nat.mul_pos hqPos hqPos) (Nat.mul_pos hqPos hqPos)
      · exact Nat.mul_pos hqPos hqPos
  have hEq := vkcb_surf_eval_raw_q_real_eq s pt.xQ pt.yQ pt.zQ hS.2.1 hqPos
  let raw := vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q
  let qs : Int := (vkcbQScale s.kind pt.q : Int)
  have hLeInt : -((tolNum : Int) * qs) ≤ raw * (tolDen : Int) ∧
      raw * (tolDen : Int) ≤ (tolNum : Int) * qs := by
    have hNat : ((raw.natAbs * tolDen : Nat) : Int) ≤
        ((tolNum * vkcbQScale s.kind pt.q : Nat) : Int) := Int.ofNat_le.mpr hLe
    simp only [Int.natCast_mul] at hNat
    have hAbs : -(raw.natAbs : Int) ≤ raw ∧ raw ≤ (raw.natAbs : Int) := by omega
    have h1 := Int.mul_le_mul_of_nonneg_right hAbs.1 (by omega : (0 : Int) ≤ (tolDen : Int))
    have h2 := Int.mul_le_mul_of_nonneg_right hAbs.2 (by omega : (0 : Int) ≤ (tolDen : Int))
    grind
  have hQsPosR : (0 : CReal) < CReal.ofRat (qs : Rat) := vkcb_ofI_pos (by omega)
  have hDenPosR : (0 : CReal) < CReal.ofRat ((tolDen : Int) : Rat) := vkcb_ofI_pos (by omega)
  have hC1 : CReal.ofRat ((-((tolNum : Int) * qs) : Int) : Rat) ≤
      CReal.ofRat ((raw * (tolDen : Int) : Int) : Rat) :=
    (CReal.ofRat_le_iff _ _).mpr (vkcb_intCast_le_iff.mpr hLeInt.1)
  have hC2 : CReal.ofRat ((raw * (tolDen : Int) : Int) : Rat) ≤
      CReal.ofRat (((tolNum : Int) * qs : Int) : Rat) :=
    (CReal.ofRat_le_iff _ _).mpr (vkcb_intCast_le_iff.mpr hLeInt.2)
  rw [Rat.intCast_neg, CReal.ofRat_neg, vkcb_ofI_mul, vkcb_ofI_mul] at hC1
  rw [vkcb_ofI_mul, vkcb_ofI_mul] at hC2
  dsimp only [raw, qs] at hC1 hC2
  rw [hEq] at hC1 hC2
  have hDenCast : CReal.ofRat (tolDen : Rat) = CReal.ofRat ((tolDen : Int) : Rat) := rfl
  have hNumCast : CReal.ofRat (tolNum : Rat) = CReal.ofRat ((tolNum : Int) : Rat) := rfl
  dsimp only
  rw [hDenCast, hNumCast]
  have hMulPos : (0 : CReal) < CReal.ofRat (qs : Rat) * CReal.ofRat ((tolDen : Int) : Rat) := by
    have := vkcb_mul_lt_left hDenPosR hQsPosR; rwa [CReal.mul_zero] at this
  have hne : CReal.ofRat ((tolDen : Int) : Rat) ≠ (0 : CReal) := fun h => hDenPosR.2 h.symm
  let vR := vkabSurfEvalReal s (vkcbRatPt3Real pt.xQ pt.yQ pt.zQ pt.q)
  let tN := CReal.ofRat ((tolNum : Int) : Rat)
  let tD := CReal.ofRat ((tolDen : Int) : Rat)
  let qS := CReal.ofRat (qs : Rat)
  have h1' : -(tN * qS) ≤ (qS * vR) * tD := hC1
  have h2' : (qS * vR) * tD ≤ tN * qS := hC2
  have hAlg1 : (qS * tD) * (-(tN / tD)) = -(tN * qS) := by grind
  have hAlg2 : (qS * tD) * (tN / tD) = tN * qS := by grind
  have hAlg3 : (qS * tD) * vR = (qS * vR) * tD := by grind
  constructor
  · exact Classical.byContradiction fun hlt => by
      have hgt : vR < -(tN / tD) := by grind
      have hmul := vkcb_mul_lt_left hgt hMulPos
      rw [hAlg1, hAlg3] at hmul; grind
  · exact Classical.byContradiction fun hlt => by
      have hgt : tN / tD < vR := by grind
      have hmul := vkcb_mul_lt_left hgt hMulPos
      rw [hAlg2, hAlg3] at hmul; grind

private theorem vkcb_creal_cyl_zero (s0 r0 u0 : CReal) (hne : (1 : CReal) + u0 * u0 ≠ 0) :
    (s0 * (r0 * (1 - u0 * u0) / (1 + u0 * u0))) * (s0 * (r0 * (1 - u0 * u0) / (1 + u0 * u0))) +
    (s0 * (2 * r0 * u0 / (1 + u0 * u0))) * (s0 * (2 * r0 * u0 / (1 + u0 * u0))) -
    (s0 * r0) * (s0 * r0) = 0 := by
  have h2 : ((1 : CReal) + u0 * u0) * ((1 : CReal) + u0 * u0) ≠ 0 :=
    fun h => (CReal.mul_eq_zero_iff.mp h).elim hne hne
  have hM : (((s0 * (r0 * (1 - u0 * u0) / (1 + u0 * u0))) * (s0 * (r0 * (1 - u0 * u0) / (1 +
    u0 * u0))) +
    (s0 * (2 * r0 * u0 / (1 + u0 * u0))) * (s0 * (2 * r0 * u0 / (1 + u0 * u0))) -
    (s0 * r0) * (s0 * r0)) * (((1 : CReal) + u0 * u0) * ((1 : CReal) + u0 * u0))) = 0 := by grind
  exact (CReal.mul_eq_zero_iff.mp hM).elim id (fun h => absurd h h2)

private theorem vkcb_creal_cone_zero (s0 r1 r2 u0 v0 : CReal) (hne : (1 : CReal) + u0 * u0 ≠ 0) :
    (r2 * r2) * ((s0 * (r1 * v0 * (1 - u0 * u0) / (1 + u0 * u0))) *
                 (s0 * (r1 * v0 * (1 - u0 * u0) / (1 + u0 * u0))) +
                 (s0 * (2 * r1 * v0 * u0 / (1 + u0 * u0))) *
                 (s0 * (2 * r1 * v0 * u0 / (1 + u0 * u0)))) -
    (r1 * r1) * ((s0 * (r2 * v0 * (1 + u0 * u0) / (1 + u0 * u0))) *
                 (s0 * (r2 * v0 * (1 + u0 * u0) / (1 + u0 * u0)))) = 0 := by
  have h2 : ((1 : CReal) + u0 * u0) * ((1 : CReal) + u0 * u0) ≠ 0 :=
    fun h => (CReal.mul_eq_zero_iff.mp h).elim hne hne
  have hM : (((r2 * r2) * ((s0 * (r1 * v0 * (1 - u0 * u0) / (1 + u0 * u0))) *
                 (s0 * (r1 * v0 * (1 - u0 * u0) / (1 + u0 * u0))) +
                 (s0 * (2 * r1 * v0 * u0 / (1 + u0 * u0))) *
                 (s0 * (2 * r1 * v0 * u0 / (1 + u0 * u0)))) -
    (r1 * r1) * ((s0 * (r2 * v0 * (1 + u0 * u0) / (1 + u0 * u0))) *
                 (s0 * (r2 * v0 * (1 + u0 * u0) / (1 + u0 * u0))))) *
    (((1 : CReal) + u0 * u0) * ((1 : CReal) + u0 * u0))) = 0 := by grind
  exact (CReal.mul_eq_zero_iff.mp hM).elim id (fun h => absurd h h2)

private theorem vkcb_creal_sph_zero (s0 r0 u0 v0 : CReal)
    (hne : (1 : CReal) + u0 * u0 + v0 * v0 ≠ 0) :
    (s0 * (2 * r0 * u0 / (1 + u0 * u0 + v0 * v0))) *
    (s0 * (2 * r0 * u0 / (1 + u0 * u0 + v0 * v0))) +
    (s0 * (2 * r0 * v0 / (1 + u0 * u0 + v0 * v0))) *
    (s0 * (2 * r0 * v0 / (1 + u0 * u0 + v0 * v0))) +
    (s0 * (r0 * (1 - u0 * u0 - v0 * v0) / (1 + u0 * u0 + v0 * v0))) *
    (s0 * (r0 * (1 - u0 * u0 - v0 * v0) / (1 + u0 * u0 + v0 * v0))) -
    (s0 * r0) * (s0 * r0) = 0 := by
  have h2 : ((1 : CReal) + u0 * u0 + v0 * v0) * ((1 : CReal) + u0 * u0 + v0 * v0) ≠ 0 :=
    fun h => (CReal.mul_eq_zero_iff.mp h).elim hne hne
  have hM : (((s0 * (2 * r0 * u0 / (1 + u0 * u0 + v0 * v0))) *
    (s0 * (2 * r0 * u0 / (1 + u0 * u0 + v0 * v0))) +
    (s0 * (2 * r0 * v0 / (1 + u0 * u0 + v0 * v0))) *
    (s0 * (2 * r0 * v0 / (1 + u0 * u0 + v0 * v0))) +
    (s0 * (r0 * (1 - u0 * u0 - v0 * v0) / (1 + u0 * u0 + v0 * v0))) *
    (s0 * (r0 * (1 - u0 * u0 - v0 * v0) / (1 + u0 * u0 + v0 * v0))) -
    (s0 * r0) * (s0 * r0)) *
    (((1 : CReal) + u0 * u0 + v0 * v0) * ((1 : CReal) + u0 * u0 + v0 * v0))) = 0 := by grind
  exact (CReal.mul_eq_zero_iff.mp hM).elim id (fun h => absurd h h2)

private theorem vkcb_creal_lift_comb (w s c0 b1 b2 b3 k1 k2 k3 y1 y2 y3 w' : CReal)
    (hw : w ≠ 0) (hs : s ≠ 0) (hw' : w' ≠ 0)
    (e1 : b1 / w = k1 / w') (e2 : b2 / w = k2 / w') (e3 : b3 / w = k3 / w') :
    (w * s * c0 + b1 * y1 + b2 * y2 + b3 * y3) / (w * s) =
    c0 + (k1 * y1 + k2 * y2 + k3 * y3) / (w' * s) := by
  have hS1 : (w * s * c0 + b1 * y1 + b2 * y2 + b3 * y3) / (w * s) =
      c0 + ((b1 / w) * y1 + (b2 / w) * y2 + (b3 / w) * y3) / s := by clear e1 e2 e3; grind
  have hS2 : c0 + ((k1 / w') * y1 + (k2 / w') * y2 + (k3 / w') * y3) / s =
      c0 + (k1 * y1 + k2 * y2 + k3 * y3) / (w' * s) := by clear e1 e2 e3 hS1; grind
  rw [hS1, e1, e2, e3, hS2]

private theorem vkcb_creal_lift_cyl (q x y r : CReal) (hq : q ≠ 0) :
    (r * q * (q * q - x * x)) * (1 + (x / q) * (x / q)) =
      (r * (1 - (x / q) * (x / q))) * (q * (q * q + x * x)) ∧
    (2 * r * (q * q) * x) * (1 + (x / q) * (x / q)) =
      (2 * r * (x / q)) * (q * (q * q + x * x)) ∧
    (y * (q * q + x * x)) * (1 + (x / q) * (x / q)) =
      ((y / q) * (1 + (x / q) * (x / q))) * (q * (q * q + x * x)) :=
  ⟨by grind, by grind, by grind⟩

private theorem vkcb_creal_lift_cone (q x y r1 r2 : CReal) (hq : q ≠ 0) :
    (r1 * y * (q * q - x * x)) * (1 + (x / q) * (x / q)) =
      (r1 * (y / q) * (1 - (x / q) * (x / q))) * (q * (q * q + x * x)) ∧
    (2 * r1 * y * q * x) * (1 + (x / q) * (x / q)) =
      (2 * r1 * (y / q) * (x / q)) * (q * (q * q + x * x)) ∧
    (r2 * y * (q * q + x * x)) * (1 + (x / q) * (x / q)) =
      (r2 * (y / q) * (1 + (x / q) * (x / q))) * (q * (q * q + x * x)) :=
  ⟨by grind, by grind, by grind⟩

private theorem vkcb_creal_lift_sph (q x y r : CReal) (hq : q ≠ 0) :
    (2 * r * q * x) * (1 + (x / q) * (x / q) + (y / q) * (y / q)) =
      (2 * r * (x / q)) * (q * q + x * x + y * y) ∧
    (2 * r * q * y) * (1 + (x / q) * (x / q) + (y / q) * (y / q)) =
      (2 * r * (y / q)) * (q * q + x * x + y * y) ∧
    (r * (q * q - x * x - y * y)) * (1 + (x / q) * (x / q) + (y / q) * (y / q)) =
      (r * (1 - (x / q) * (x / q) - (y / q) * (y / q))) * (q * q + x * x + y * y) :=
  ⟨by grind, by grind, by grind⟩

private theorem vkcb_creal_lift_tor (q x y a b : CReal) (hq : q ≠ 0) :
    ((a * (q * q + y * y) + b * (q * q - y * y)) * (q * q - x * x)) *
      ((1 + (x / q) * (x / q)) * (1 + (y / q) * (y / q))) =
    ((a * (1 + (y / q) * (y / q)) + b * (1 - (y / q) * (y / q))) * (1 - (x / q) * (x / q))) *
      ((q * q + x * x) * (q * q + y * y)) ∧
    ((a * (q * q + y * y) + b * (q * q - y * y)) * (2 * q * x)) *
      ((1 + (x / q) * (x / q)) * (1 + (y / q) * (y / q))) =
    ((a * (1 + (y / q) * (y / q)) + b * (1 - (y / q) * (y / q))) * (2 * (x / q))) *
      ((q * q + x * x) * (q * q + y * y)) ∧
    (b * (2 * q * y) * (q * q + x * x)) *
      ((1 + (x / q) * (x / q)) * (1 + (y / q) * (y / q))) =
    (b * (2 * (y / q)) * (1 + (x / q) * (x / q))) *
      ((q * q + x * x) * (q * q + y * y)) := by
  have hpx : q * q + x * x = (q * q) * (1 + (x / q) * (x / q)) := by grind
  have hmx : q * q - x * x = (q * q) * (1 - (x / q) * (x / q)) := by grind
  have hpy : q * q + y * y = (q * q) * (1 + (y / q) * (y / q)) := by grind
  have hmy : q * q - y * y = (q * q) * (1 - (y / q) * (y / q)) := by grind
  have hqx : 2 * q * x = (q * q) * (2 * (x / q)) := by grind
  have hqy : 2 * q * y = (q * q) * (2 * (y / q)) := by grind
  rw [hpx, hmx, hpy, hmy, hqx, hqy]
  exact ⟨by grind, by grind, by grind⟩

/-- Exact Weierstrass chart incidence: EVERY point `vkcbChartReal s u v` lies IDENTICALLY on
surface `s` (`F_s(chart_s(u, v)) = 0` in `CReal`) for ALL 5 analytic surfaces! -/
public theorem vkcb_chart_on_surf_real {s : VkabSurfModel} (hS : VkabSurfValid s) (u v : CReal) :
    vkabSurfEvalReal s (vkcbChartReal s u v) = (0 : CReal) := by
  rcases hS with ⟨_, _, hsc1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hu2, hv2, hw2, huv, hvw, hwu, _, _, _, _⟩
  let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
  let sc := ofI (s.frameScale : Int)
  have hscPos : (0 : CReal) < sc := vkcb_ofI_pos (by omega)
  have hscNe : sc ≠ (0 : CReal) := fun h => hscPos.2 h.symm
  have hU2 : ofI s.ux * ofI s.ux + ofI s.uy * ofI s.uy + ofI s.uz * ofI s.uz = sc * sc := by
    have h := congrArg (fun z : Int => CReal.ofRat (z : Rat)) hu2
    simpa only [ofI, sc, vkcb_ofI_add, vkcb_ofI_mul] using h
  have hV2 : ofI s.vx * ofI s.vx + ofI s.vy * ofI s.vy + ofI s.vz * ofI s.vz = sc * sc := by
    have h := congrArg (fun z : Int => CReal.ofRat (z : Rat)) hv2
    simpa only [ofI, sc, vkcb_ofI_add, vkcb_ofI_mul] using h
  have hW2 : ofI s.wx * ofI s.wx + ofI s.wy * ofI s.wy + ofI s.wz * ofI s.wz = sc * sc := by
    have h := congrArg (fun z : Int => CReal.ofRat (z : Rat)) hw2
    simpa only [ofI, sc, vkcb_ofI_add, vkcb_ofI_mul] using h
  have hUV : ofI s.ux * ofI s.vx + ofI s.uy * ofI s.vy + ofI s.uz * ofI s.vz = (0 : CReal) := by
    have h := congrArg (fun z : Int => CReal.ofRat (z : Rat)) huv
    rw [vkcb_ofI_add, vkcb_ofI_add, vkcb_ofI_mul, vkcb_ofI_mul, vkcb_ofI_mul] at h; exact h
  have hVU : ofI s.vx * ofI s.ux + ofI s.vy * ofI s.uy + ofI s.vz * ofI s.uz = (0 : CReal) := by
    rw [CReal.mul_comm (ofI s.vx), CReal.mul_comm (ofI s.vy), CReal.mul_comm (ofI s.vz)]; exact hUV
  have hVW : ofI s.vx * ofI s.wx + ofI s.vy * ofI s.wy + ofI s.vz * ofI s.wz = (0 : CReal) := by
    have h := congrArg (fun z : Int => CReal.ofRat (z : Rat)) hvw
    rw [vkcb_ofI_add, vkcb_ofI_add, vkcb_ofI_mul, vkcb_ofI_mul, vkcb_ofI_mul] at h; exact h
  have hWV : ofI s.wx * ofI s.vx + ofI s.wy * ofI s.vy + ofI s.wz * ofI s.vz = (0 : CReal) := by
    rw [CReal.mul_comm (ofI s.wx), CReal.mul_comm (ofI s.wy), CReal.mul_comm (ofI s.wz)]; exact hVW
  have hWU : ofI s.wx * ofI s.ux + ofI s.wy * ofI s.uy + ofI s.wz * ofI s.uz = (0 : CReal) := by
    have h := congrArg (fun z : Int => CReal.ofRat (z : Rat)) hwu
    rw [vkcb_ofI_add, vkcb_ofI_add, vkcb_ofI_mul, vkcb_ofI_mul, vkcb_ofI_mul] at h; exact h
  have hUW : ofI s.ux * ofI s.wx + ofI s.uy * ofI s.wy + ofI s.uz * ofI s.wz = (0 : CReal) := by
    rw [CReal.mul_comm (ofI s.ux), CReal.mul_comm (ofI s.uy), CReal.mul_comm (ofI s.uz)]; exact hWU
  have hLoc : ∀ (a1 a2 a3 w0 : CReal), w0 ≠ 0 →
      let d := w0 * sc
      let px := ofI s.cx + (a1 * ofI s.ux + a2 * ofI s.vx + a3 * ofI s.wx) / d
      let py := ofI s.cy + (a1 * ofI s.uy + a2 * ofI s.vy + a3 * ofI s.wy) / d
      let pz := ofI s.cz + (a1 * ofI s.uz + a2 * ofI s.vz + a3 * ofI s.wz) / d
      (px - ofI s.cx) * ofI s.ux + (py - ofI s.cy) * ofI s.uy + (pz - ofI s.cz) * ofI s.uz =
        sc * (a1 / w0) ∧
      (px - ofI s.cx) * ofI s.vx + (py - ofI s.cy) * ofI s.vy + (pz - ofI s.cz) * ofI s.vz =
        sc * (a2 / w0) ∧
      (px - ofI s.cx) * ofI s.wx + (py - ofI s.cy) * ofI s.wy + (pz - ofI s.cz) * ofI s.wz =
        sc * (a3 / w0) := by
    intro a1 a2 a3 w0 hw0
    refine ⟨vkcb_creal_loc_proj _ _ _ a1 a2 a3 _ _ _ _ _ _ _ _ _ _ _ _ sc w0 hscNe hw0 hU2 hVU hWU,
            ?_, ?_⟩
    · have h2 := vkcb_creal_loc_proj (ofI s.cx) (ofI s.cy) (ofI s.cz) a2 a1 a3
        (ofI s.vx) (ofI s.vy) (ofI s.vz) (ofI s.ux) (ofI s.uy) (ofI s.uz)
        (ofI s.wx) (ofI s.wy) (ofI s.wz) (ofI s.vx) (ofI s.vy) (ofI s.vz) sc w0 hscNe hw0 hV2 hUV
          hWV
      have hc1 : a1 * ofI s.ux + a2 * ofI s.vx + a3 * ofI s.wx = a2 * ofI s.vx + a1 * ofI s.ux +
        a3 * ofI s.wx := by grind
      have hc2 : a1 * ofI s.uy + a2 * ofI s.vy + a3 * ofI s.wy = a2 * ofI s.vy + a1 * ofI s.uy +
        a3 * ofI s.wy := by grind
      have hc3 : a1 * ofI s.uz + a2 * ofI s.vz + a3 * ofI s.wz = a2 * ofI s.vz + a1 * ofI s.uz +
        a3 * ofI s.wz := by grind
      dsimp only at h2 ⊢; rw [hc1, hc2, hc3]; exact h2
    · have h3 := vkcb_creal_loc_proj (ofI s.cx) (ofI s.cy) (ofI s.cz) a3 a1 a2
        (ofI s.wx) (ofI s.wy) (ofI s.wz) (ofI s.ux) (ofI s.uy) (ofI s.uz)
        (ofI s.vx) (ofI s.vy) (ofI s.vz) (ofI s.wx) (ofI s.wy) (ofI s.wz) sc w0 hscNe hw0 hW2 hUW
          hVW
      have hc1 : a1 * ofI s.ux + a2 * ofI s.vx + a3 * ofI s.wx = a3 * ofI s.wx + a1 * ofI s.ux +
        a2 * ofI s.vx := by grind
      have hc2 : a1 * ofI s.uy + a2 * ofI s.vy + a3 * ofI s.wy = a3 * ofI s.wy + a1 * ofI s.uy +
        a2 * ofI s.vy := by grind
      have hc3 : a1 * ofI s.uz + a2 * ofI s.vz + a3 * ofI s.wz = a3 * ofI s.wz + a1 * ofI s.uz +
        a2 * ofI s.vz := by grind
      dsimp only at h3 ⊢; rw [hc1, hc2, hc3]; exact h3
  have hSqNN : ∀ x : CReal, (0 : CReal) ≤ x * x := fun x => by
    rcases CReal.le_total (0 : CReal) x with h | h
    · have := CReal.mul_le_mul_of_nonneg_left h h; rwa [CReal.mul_zero] at this
    · have hn : (0 : CReal) ≤ -x := by grind
      have := CReal.mul_le_mul_of_nonneg_left hn hn; grind
  have hPuNe : (1 : CReal) + u * u ≠ (0 : CReal) := by have := hSqNN u; grind
  have hPvNe : (1 : CReal) + v * v ≠ (0 : CReal) := by have := hSqNN v; grind
  have hSphNe : (1 : CReal) + u * u + v * v ≠ (0 : CReal) := by
    have := hSqNN u; have := hSqNN v; grind
  have hTorNe : ((1 : CReal) + u * u) * ((1 : CReal) + v * v) ≠ (0 : CReal) :=
    fun h => (CReal.mul_eq_zero_iff.mp h).elim hPuNe hPvNe
  unfold vkabSurfEvalReal vkcbChartReal
  dsimp only
  by_cases h0 : s.kind = vkabSurfPlane
  · simp only [h0, ↓reduceIte]
    have ⟨_, _, hz⟩ := hLoc u v 0 1 CReal.one_ne_zero
    rw [hz]; clear hLoc hU2 hV2 hW2 hUV hVU hVW hWV hWU hUW; grind
  · simp only [h0, ↓reduceIte]
    by_cases h1 : s.kind = vkabSurfCylinder
    · simp only [h1, ↓reduceIte]
      have ⟨hx, hy, _⟩ := hLoc (ofI s.r1 * (1 - u * u)) (2 * ofI s.r1 * u) (v * (1 + u * u))
        (1 + u * u) hPuNe
      rw [hx, hy]; exact vkcb_creal_cyl_zero sc (ofI s.r1) u hPuNe
    · simp only [h1, ↓reduceIte]
      by_cases h2 : s.kind = vkabSurfCone
      · simp only [h2, ↓reduceIte]
        have ⟨hx, hy, hz⟩ := hLoc (ofI s.r1 * v * (1 - u * u)) (2 * ofI s.r1 * v * u)
          (ofI s.r2 * v * (1 + u * u)) (1 + u * u) hPuNe
        rw [hx, hy, hz]; exact vkcb_creal_cone_zero sc (ofI s.r1) (ofI s.r2) u v hPuNe
      · simp only [h2, ↓reduceIte]
        by_cases h3 : s.kind = vkabSurfSphere
        · simp only [h3, ↓reduceIte]
          have ⟨hx, hy, hz⟩ := hLoc (2 * ofI s.r1 * u) (2 * ofI s.r1 * v)
            (ofI s.r1 * (1 - u * u - v * v)) (1 + u * u + v * v) hSphNe
          rw [hx, hy, hz]; exact vkcb_creal_sph_zero sc (ofI s.r1) u v hSphNe
        · simp only [h3, ↓reduceIte]
          let pu := (1 : CReal) + u * u
          let mu := (1 : CReal) - u * u
          let pv := (1 : CReal) + v * v
          let mv := (1 : CReal) - v * v
          let reff := ofI s.r1 * pv + ofI s.r2 * mv
          have ⟨hx, hy, hz⟩ := hLoc (reff * mu) (reff * (2 * u)) (ofI s.r2 * (2 * v) * pu)
            (pu * pv) hTorNe
          rw [hx, hy, hz]
          exact vkcb_creal_torus_zero sc (ofI s.r1) (ofI s.r2) u v hPuNe hPvNe

/-- Exact rational lifting agreement: the pure-GPR integer lift `vkcbLiftUvHom s c` embeds to the
EXACT `CReal³` Weierstrass chart point `vkcbChartReal s (uNum/qUv) (vNum/qUv)` for ALL 5 surfaces!
  -/
public theorem vkcb_lift_uv_hom_eq_chart_real {s : VkabSurfModel} {c : VkcbUvCellModel}
    (hS : VkabSurfValid s) (hq : 0 < c.qUv) :
    let (px, py, pz, q3) := vkcbLiftUvHom s c;
    let uR : CReal := CReal.ofRat (c.uNum : Rat) / CReal.ofRat ((c.qUv : Int) : Rat);
    let vR : CReal := CReal.ofRat (c.vNum : Rat) / CReal.ofRat ((c.qUv : Int) : Rat);
    vkcbRatPt3Real px py pz q3 = vkcbChartReal s uR vR := by
  let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
  let qR := ofI (c.qUv : Int)
  let uI := ofI c.uNum
  let vI := ofI c.vNum
  let r1R := ofI s.r1
  let r2R := ofI s.r2
  let scR := ofI (s.frameScale : Int)
  have hscPos : (0 : CReal) < scR := vkcb_ofI_pos (by have := hS.2.2.1; omega)
  have hscNe : scR ≠ (0 : CReal) := fun h => hscPos.2 h.symm
  have hqPos : (0 : CReal) < qR := vkcb_ofI_pos (by omega)
  have hqNe : qR ≠ (0 : CReal) := fun h => hqPos.2 h.symm
  have hq2Pos : (0 : Int) < (c.qUv : Int) * (c.qUv : Int) := Int.mul_pos (by omega) (by omega)
  have hu2NN : (0 : Int) ≤ c.uNum * c.uNum := vkcb_int_sq_nonneg c.uNum
  have hv2NN : (0 : Int) ≤ c.vNum * c.vNum := vkcb_int_sq_nonneg c.vNum
  have hToNatPu : (((((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum).toNat : Nat) : Int)) =
      (c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum := by omega
  have hToNatPv : (((((c.qUv : Int) * (c.qUv : Int) + c.vNum * c.vNum).toNat : Nat) : Int)) =
      (c.qUv : Int) * (c.qUv : Int) + c.vNum * c.vNum := by omega
  have hToNatSph : (((((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum +
    c.vNum * c.vNum).toNat : Nat) : Int)) =
      (c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum + c.vNum * c.vNum := by omega
  have hPuNe : qR * qR + uI * uI ≠ 0 := by
    have hPos : (0 : CReal) < ofI ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum) :=
      vkcb_ofI_pos (by omega)
    dsimp [ofI] at hPos; rw [vkcb_ofI_add, vkcb_ofI_mul, vkcb_ofI_mul] at hPos
    exact fun h => hPos.2 h.symm
  have hPvNe : qR * qR + vI * vI ≠ 0 := by
    have hPos : (0 : CReal) < ofI ((c.qUv : Int) * (c.qUv : Int) + c.vNum * c.vNum) :=
      vkcb_ofI_pos (by omega)
    dsimp [ofI] at hPos; rw [vkcb_ofI_add, vkcb_ofI_mul, vkcb_ofI_mul] at hPos
    exact fun h => hPos.2 h.symm
  have hSphNe : qR * qR + uI * uI + vI * vI ≠ 0 := by
    have hPos : (0 : CReal) < ofI ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum +
      c.vNum * c.vNum) :=
      vkcb_ofI_pos (by omega)
    dsimp [ofI] at hPos
    rw [vkcb_ofI_add, vkcb_ofI_add, vkcb_ofI_mul, vkcb_ofI_mul, vkcb_ofI_mul] at hPos
    exact fun h => hPos.2 h.symm
  have hPuR : (1 : CReal) + (uI / qR) * (uI / qR) ≠ 0 := by
    have h : ((1 : CReal) + (uI / qR) * (uI / qR)) * (qR * qR) = qR * qR + uI * uI := by grind
    intro h0; rw [h0, CReal.zero_mul] at h; exact hPuNe h.symm
  have hPvR : (1 : CReal) + (vI / qR) * (vI / qR) ≠ 0 := by
    have h : ((1 : CReal) + (vI / qR) * (vI / qR)) * (qR * qR) = qR * qR + vI * vI := by grind
    intro h0; rw [h0, CReal.zero_mul] at h; exact hPvNe h.symm
  have hSphR : (1 : CReal) + (uI / qR) * (uI / qR) + (vI / qR) * (vI / qR) ≠ 0 := by
    have h : ((1 : CReal) + (uI / qR) * (uI / qR) + (vI / qR) * (vI / qR)) * (qR * qR) =
        qR * qR + uI * uI + vI * vI := by grind
    intro h0; rw [h0, CReal.zero_mul] at h; exact hSphNe h.symm
  have hTorR : ((1 : CReal) + (uI / qR) * (uI / qR)) * ((1 : CReal) + (vI / qR) * (vI / qR)) ≠ 0 :=
    fun h => (CReal.mul_eq_zero_iff.mp h).elim hPuR hPvR
  have hComb : ∀ (a1I a2I a3I : Int) (w0I : Nat) (a1R a2R a3R w0R : CReal),
      0 < w0I → w0R ≠ 0 →
      ofI a1I / ofI (w0I : Int) = a1R / w0R →
      ofI a2I / ofI (w0I : Int) = a2R / w0R →
      ofI a3I / ofI (w0I : Int) = a3R / w0R →
      let q3 := w0I * s.frameScale
      let px := (q3 : Int) * s.cx + a1I * s.ux + a2I * s.vx + a3I * s.wx
      let py := (q3 : Int) * s.cy + a1I * s.uy + a2I * s.vy + a3I * s.wy
      let pz := (q3 : Int) * s.cz + a1I * s.uz + a2I * s.vz + a3I * s.wz
      vkcbRatPt3Real px py pz q3 =
      ( ofI s.cx + (a1R * ofI s.ux + a2R * ofI s.vx + a3R * ofI s.wx) / (w0R * scR)
      , ofI s.cy + (a1R * ofI s.uy + a2R * ofI s.vy + a3R * ofI s.wy) / (w0R * scR)
      , ofI s.cz + (a1R * ofI s.uz + a2R * ofI s.vz + a3R * ofI s.wz) / (w0R * scR) ) := by
    intro a1I a2I a3I w0I a1R a2R a3R w0R hw0Pos hw0R h1 h2 h3
    have hw0Ne : ofI (w0I : Int) ≠ 0 := fun h =>
      (vkcb_ofI_pos (a := (w0I : Int)) (by omega)).2 h.symm
    have hOne : ∀ (cc x1 x2 x3 : CReal),
        (ofI (w0I : Int) * scR * cc + ofI a1I * x1 + ofI a2I * x2 +
          ofI a3I * x3) / (ofI (w0I : Int) * scR) =
        cc + (a1R * x1 + a2R * x2 + a3R * x3) / (w0R * scR) := fun cc x1 x2 x3 =>
      vkcb_creal_lift_comb (ofI (w0I : Int)) scR cc (ofI a1I) (ofI a2I) (ofI a3I) a1R a2R a3R
        x1 x2 x3 w0R hw0Ne hscNe hw0R h1 h2 h3
    unfold vkcbRatPt3Real; dsimp only
    simp only [Int.natCast_mul, vkcb_ofI_add, vkcb_ofI_mul]
    exact Prod.ext (hOne _ _ _ _) (Prod.ext (hOne _ _ _ _) (hOne _ _ _ _))
  clear hS hscPos hqPos
  unfold vkcbLiftUvHom vkcbChartReal
  dsimp only
  by_cases h0 : s.kind = vkabSurfPlane
  · simp only [h0, ↓reduceIte]
    have hDiv1 : ∀ x : CReal, x / (1 : CReal) = x := fun x => by
      rw [CReal.div_eq_mul_inv, vkcb_inv_one, CReal.mul_one]
    have hZ0 : (0 : CReal) / qR = (0 : CReal) := by rw [CReal.div_eq_mul_inv, CReal.zero_mul]
    exact hComb _ _ _ _ _ _ _ _ hq CReal.one_ne_zero
      (by rw [hDiv1]) (by rw [hDiv1]) (by rw [hDiv1]; exact hZ0)
  · simp only [h0, ↓reduceIte]
    by_cases h1 : s.kind = vkabSurfCylinder
    · simp only [h1, ↓reduceIte]
      have hwNe : qR * (qR * qR + uI * uI) ≠ 0 := fun h =>
        (CReal.mul_eq_zero_iff.mp h).elim hqNe hPuNe
      have ⟨hC1, hC2, hC3⟩ := vkcb_creal_lift_cyl qR uI vI r1R hqNe
      exact hComb _ _ _ _ _ _ _ _ (Nat.mul_pos hq (by omega)) hPuR
        (by simp only [Int.natCast_mul, hToNatPu, ofI, vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul]
            exact vkcb_creal_div_eq_div hwNe hPuR hC1)
        (by simp only [Int.natCast_mul, hToNatPu, ofI, vkcb_ofI_add, vkcb_ofI_mul]
            exact vkcb_creal_div_eq_div hwNe hPuR hC2)
        (by simp only [Int.natCast_mul, hToNatPu, ofI, vkcb_ofI_add, vkcb_ofI_mul]
            exact vkcb_creal_div_eq_div hwNe hPuR hC3)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : s.kind = vkabSurfCone
      · simp only [h2, ↓reduceIte]
        have hwNe : qR * (qR * qR + uI * uI) ≠ 0 := fun h =>
          (CReal.mul_eq_zero_iff.mp h).elim hqNe hPuNe
        have ⟨hK1, hK2, hK3⟩ := vkcb_creal_lift_cone qR uI vI r1R r2R hqNe
        exact hComb _ _ _ _ _ _ _ _ (Nat.mul_pos hq (by omega)) hPuR
          (by simp only [Int.natCast_mul, hToNatPu, ofI, vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul]
              exact vkcb_creal_div_eq_div hwNe hPuR hK1)
          (by simp only [Int.natCast_mul, hToNatPu, ofI, vkcb_ofI_add, vkcb_ofI_mul]
              exact vkcb_creal_div_eq_div hwNe hPuR hK2)
          (by simp only [Int.natCast_mul, hToNatPu, ofI, vkcb_ofI_add, vkcb_ofI_mul]
              exact vkcb_creal_div_eq_div hwNe hPuR hK3)
      · simp only [h2, ↓reduceIte]
        by_cases h3 : s.kind = vkabSurfSphere
        · simp only [h3, ↓reduceIte]
          have ⟨hS1, hS2, hS3⟩ := vkcb_creal_lift_sph qR uI vI r1R hqNe
          exact hComb _ _ _ _ _ _ _ _ (by omega) hSphR
            (by simp only [hToNatSph, ofI, vkcb_ofI_add, vkcb_ofI_mul]
                exact vkcb_creal_div_eq_div hSphNe hSphR hS1)
            (by simp only [hToNatSph, ofI, vkcb_ofI_add, vkcb_ofI_mul]
                exact vkcb_creal_div_eq_div hSphNe hSphR hS2)
            (by simp only [hToNatSph, ofI, vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul]
                exact vkcb_creal_div_eq_div hSphNe hSphR hS3)
        · simp only [h3, ↓reduceIte]
          have hwNe : (qR * qR + uI * uI) * (qR * qR + vI * vI) ≠ 0 :=
            fun h => (CReal.mul_eq_zero_iff.mp h).elim hPuNe hPvNe
          have ⟨hT1, hT2, hT3⟩ := vkcb_creal_lift_tor qR uI vI r1R r2R hqNe
          exact hComb _ _ _ _ _ _ _ _ (Nat.mul_pos (by omega) (by omega)) hTorR
            (by simp only [Int.natCast_mul, hToNatPu, hToNatPv, ofI, vkcb_ofI_add, vkcb_ofI_sub,
              vkcb_ofI_mul]
                exact vkcb_creal_div_eq_div hwNe hTorR hT1)
            (by simp only [Int.natCast_mul, hToNatPu, hToNatPv, ofI, vkcb_ofI_add, vkcb_ofI_sub,
              vkcb_ofI_mul]
                exact vkcb_creal_div_eq_div hwNe hTorR hT2)
            (by simp only [Int.natCast_mul, hToNatPu, hToNatPv, ofI, vkcb_ofI_add, vkcb_ofI_mul]
                exact vkcb_creal_div_eq_div hwNe hTorR hT3)

/-- Exact CSG classification agreement between integer rational `vkcbClassifyCsgQ` and `CReal³`
`vkcbClassifyCsgReal`. -/
public theorem vkcb_classify_csg_q_eq_real {sol : VkabSolidDescModel} {px py pz : Int} {q : Nat}
    (hq : 0 < q) (hSol : VkcbSolidDescValidForQ sol q) :
    vkcbClassifyCsgQ sol px py pz q = vkcbClassifyCsgReal sol (vkcbRatPt3Real px py pz q) := by
  have hqPosR : (0 : CReal) < CReal.ofRat ((q : Int) : Rat) := vkcb_ofI_pos (by omega)
  have hqNeR : CReal.ofRat ((q : Int) : Rat) ≠ 0 := fun h => hqPosR.2 h.symm
  have hStep : ∀ (k : Nat) (hk : k < sol.nodes.length) (acc : List Int),
      vkcbEvalCsgNodeStepQ sol.surfs px py pz q acc (sol.nodes[k]'hk) =
      vkcbEvalCsgNodeRealStep sol.surfs (vkcbRatPt3Real px py pz q) acc (sol.nodes[k]'hk) := by
    intro k hk acc
    have ⟨_, hSurf⟩ := hSol.2.2.2.2 k hk
    unfold vkcbEvalCsgNodeStepQ vkcbEvalCsgNodeRealStep
    by_cases hop : (sol.nodes[k]'hk).op = vkabCsgLeaf
    · simp only [hop, ↓reduceIte]
      have ⟨hS, _⟩ := hSurf hop
      let nd := sol.nodes[k]'hk
      let s := sol.surfs.getD nd.leftIdx default
      have hScPos : 0 < vkcbQScale s.kind q := by
        unfold vkcbQScale; split
        · exact hq
        · split
          · exact Nat.mul_pos (Nat.mul_pos hq hq) (Nat.mul_pos hq hq)
          · exact Nat.mul_pos hq hq
      have hScPosR : (0 : CReal) < CReal.ofRat ((vkcbQScale s.kind q : Int) : Rat) :=
        vkcb_ofI_pos (by omega)
      have hEq := vkcb_surf_eval_raw_q_real_eq s px py pz hS.2.1 hq
      have hSign : vkcbIntSign (vkcbSurfEvalRawQ s px py pz q) =
          (open Classical in
            let v := vkabSurfEvalReal s (vkcbRatPt3Real px py pz q)
            if v < 0 then -1 else if 0 < v then 1 else 0) := by
        unfold vkcbIntSign
        let r := vkcbSurfEvalRawQ s px py pz q
        let v := vkabSurfEvalReal s (vkcbRatPt3Real px py pz q)
        have hLt : r < 0 ↔ v < (0 : CReal) := by
          constructor
          · intro h
            have hR : CReal.ofRat (r : Rat) < (0 : CReal) :=
              (vkcb_ofRat_lt_iff (r : Rat) 0).mpr (vkcb_intCast_lt_iff.mpr h)
            dsimp [r] at hR; rw [hEq] at hR
            exact (vkcb_creal_mul_pos_lt_zero hScPosR).mp hR
          · intro h
            have hR : CReal.ofRat (r : Rat) < (0 : CReal) := by
              dsimp [r]; rw [hEq]; exact (vkcb_creal_mul_pos_lt_zero hScPosR).mpr h
            exact vkcb_intCast_lt_iff.mp ((vkcb_ofRat_lt_iff (r : Rat) 0).mp hR)
        have hGt : 0 < r ↔ (0 : CReal) < v := by
          constructor
          · intro h
            have hR : (0 : CReal) < CReal.ofRat (r : Rat) := vkcb_ofI_pos h
            dsimp [r] at hR; rw [hEq] at hR
            exact (vkcb_creal_mul_pos_pos hScPosR).mp hR
          · intro h
            have hR : (0 : CReal) < CReal.ofRat (r : Rat) := by
              dsimp [r]; rw [hEq]; exact (vkcb_creal_mul_pos_pos hScPosR).mpr h
            exact vkcb_intCast_lt_iff.mp ((vkcb_ofRat_lt_iff 0 (r : Rat)).mp hR)
        by_cases h1 : r < 0
        · have h1' : v < 0 := hLt.mp h1
          dsimp only [r] at h1; dsimp only [v] at h1'
          simp only [h1, h1', ↓reduceIte]
        · by_cases h2 : 0 < r
          · have h1' : ¬ v < 0 := mt hLt.mpr h1
            have h2' : 0 < v := hGt.mp h2
            dsimp only [r] at h1 h2; dsimp only [v] at h1' h2'
            simp only [h1, h2, h1', h2', ↓reduceIte]
          · have h1' : ¬ v < 0 := mt hLt.mpr h1
            have h2' : ¬ 0 < v := mt hGt.mpr h2
            dsimp only [r] at h1 h2; dsimp only [v] at h1' h2'
            simp only [h1, h2, h1', h2', ↓reduceIte]
      have hBase : vkcbSurfEvalSignQ s px py pz q nd.rightIdx =
          (open Classical in
            let v := vkabSurfEvalReal s (vkcbRatPt3Real px py pz q)
            let sgn0 : Int := if v < 0 then -1 else if 0 < v then 1 else 0
            if nd.rightIdx = 0 then sgn0 else -sgn0) := by
        unfold vkcbSurfEvalSignQ; rw [hSign]
      by_cases hsl : (sol.nodes[k]'hk).hasSlab = 0
      · simp only [hsl, ↓reduceIte]; exact hBase
      · simp only [hsl, ↓reduceIte]
        rw [hBase]
        unfold vkcbSurfLocalQ vkcbRatPt3Real
        let lzI := (px - (q : Int) * s.cx) * s.wx + (py - (q : Int) * s.cy) * s.wy +
            (pz - (q : Int) * s.cz) * s.wz
        let lzR : CReal :=
          (CReal.ofRat (px : Rat) / CReal.ofRat ((q : Int) : Rat) - CReal.ofRat (s.cx : Rat)) *
            CReal.ofRat (s.wx : Rat) +
          (CReal.ofRat (py : Rat) / CReal.ofRat ((q : Int) : Rat) - CReal.ofRat (s.cy : Rat)) *
            CReal.ofRat (s.wy : Rat) +
          (CReal.ofRat (pz : Rat) / CReal.ofRat ((q : Int) : Rat) - CReal.ofRat (s.cz : Rat)) *
            CReal.ofRat (s.wz : Rat)
        have hLzEq : CReal.ofRat (lzI : Rat) = CReal.ofRat ((q : Int) : Rat) * lzR := by
          dsimp [lzI, lzR]; simp only [vkcb_ofI_add, vkcb_ofI_sub, vkcb_ofI_mul]; grind
        have hMulLt : ∀ a b : CReal,
          (CReal.ofRat ((q : Int) : Rat) * a < CReal.ofRat ((q : Int) : Rat) * b) ↔ a < b := by
          intro a b; constructor
          · intro h; exact Classical.byContradiction fun hn => by
              have := CReal.mul_le_mul_of_nonneg_left (by grind : b ≤ a) hqPosR.1; grind
          · intro h; exact vkcb_mul_lt_left h hqPosR
        have hMulEq : ∀ a b : CReal,
          (CReal.ofRat ((q : Int) : Rat) * a = CReal.ofRat ((q : Int) : Rat) * b) ↔ a = b := by
          intro a b; constructor
          · intro h
            have h0 : CReal.ofRat ((q : Int) : Rat) * (a - b) = 0 := by
              rw [CReal.mul_sub, h, CReal.sub_self]
            rcases CReal.mul_eq_zero_iff.mp h0 with hq0 | hab
            · exact absurd hq0 hqNeR
            · exact CReal.sub_eq_zero_iff.mp hab
          · intro h; rw [h]
        have hCmp1 : (lzI < (q : Int) * nd.zLo ∨ (q : Int) * nd.zHi < lzI) ↔
            (lzR < CReal.ofRat (nd.zLo : Rat) ∨ CReal.ofRat (nd.zHi : Rat) < lzR) := by
          have ha : lzI < (q : Int) * nd.zLo ↔ lzR < CReal.ofRat (nd.zLo : Rat) := by
            rw [← vkcb_intCast_lt_iff, ← vkcb_ofRat_lt_iff, hLzEq, vkcb_ofI_mul, hMulLt]
          have hb : (q : Int) * nd.zHi < lzI ↔ CReal.ofRat (nd.zHi : Rat) < lzR := by
            rw [← vkcb_intCast_lt_iff, ← vkcb_ofRat_lt_iff, hLzEq, vkcb_ofI_mul, hMulLt]
          exact ⟨fun h => h.elim (Or.inl ∘ ha.mp) (Or.inr ∘ hb.mp),
                 fun h => h.elim (Or.inl ∘ ha.mpr) (Or.inr ∘ hb.mpr)⟩
        have hCmp2 : (lzI = (q : Int) * nd.zLo ∨ lzI = (q : Int) * nd.zHi) ↔
            (lzR = CReal.ofRat (nd.zLo : Rat) ∨ lzR = CReal.ofRat (nd.zHi : Rat)) := by
          have ha : lzI = (q : Int) * nd.zLo ↔ lzR = CReal.ofRat (nd.zLo : Rat) := by
            constructor
            · intro h; exact (hMulEq _ _).mp (by rw [← hLzEq, ← vkcb_ofI_mul, h])
            · intro h; exact Rat.intCast_inj.mp (CReal.ofRat_inj.mp (by rw [hLzEq, vkcb_ofI_mul,
                h]))
          have hb : lzI = (q : Int) * nd.zHi ↔ lzR = CReal.ofRat (nd.zHi : Rat) := by
            constructor
            · intro h; exact (hMulEq _ _).mp (by rw [← hLzEq, ← vkcb_ofI_mul, h])
            · intro h; exact Rat.intCast_inj.mp (CReal.ofRat_inj.mp (by rw [hLzEq, vkcb_ofI_mul,
                h]))
          exact ⟨fun h => h.elim (Or.inl ∘ ha.mp) (Or.inr ∘ hb.mp),
                 fun h => h.elim (Or.inl ∘ ha.mpr) (Or.inr ∘ hb.mpr)⟩
        dsimp only
        by_cases c1 : lzI < (q : Int) * nd.zLo ∨ (q : Int) * nd.zHi < lzI
        · have c1' := hCmp1.mp c1
          dsimp only [lzI, nd, s] at c1; dsimp only [lzR, nd, s] at c1'
          simp only [c1, c1', ↓reduceIte]; rfl
        · by_cases c2 : lzI = (q : Int) * nd.zLo ∨ lzI = (q : Int) * nd.zHi
          · have c1' := mt hCmp1.mpr c1; have c2' := hCmp2.mp c2
            dsimp only [lzI, nd, s] at c1 c2; dsimp only [lzR, nd, s] at c1' c2'
            simp only [c1, c2, c1', c2', ↓reduceIte]; rfl
          · have c1' := mt hCmp1.mpr c1; have c2' := mt hCmp2.mpr c2
            dsimp only [lzI, nd, s] at c1 c2; dsimp only [lzR, nd, s] at c1' c2'
            simp only [c1, c2, c1', c2', ↓reduceIte]; rfl
    · simp only [hop, ↓reduceIte]
  have hAux : ∀ (n : Nat) (hn : n ≤ sol.nodes.length),
      vkcbEvalCsgAuxQ sol.surfs px py pz q (sol.nodes.take n) [] =
      vkcbEvalCsgRealAux sol.surfs (vkcbRatPt3Real px py pz q) (sol.nodes.take n) [] := by
    have hAppQ : ∀ xs ys acc,
        vkcbEvalCsgAuxQ sol.surfs px py pz q (xs ++ ys) acc =
        vkcbEvalCsgAuxQ sol.surfs px py pz q ys (vkcbEvalCsgAuxQ sol.surfs px py pz q xs acc) := by
      intro xs; induction xs with
      | nil => intro ys acc; rfl
      | cons x rest ih => intro ys acc; simp only [List.cons_append, vkcbEvalCsgAuxQ, ih]
    have hAppR : ∀ xs ys acc,
        vkcbEvalCsgRealAux sol.surfs (vkcbRatPt3Real px py pz q) (xs ++ ys) acc =
        vkcbEvalCsgRealAux sol.surfs (vkcbRatPt3Real px py pz q) ys
          (vkcbEvalCsgRealAux sol.surfs (vkcbRatPt3Real px py pz q) xs acc) := by
      intro xs; induction xs with
      | nil => intro ys acc; rfl
      | cons x rest ih => intro ys acc; simp only [List.cons_append, vkcbEvalCsgRealAux, ih]
    intro n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro hle
      have hk : k < sol.nodes.length := by omega
      rw [List.take_succ_eq_append_getElem hk, hAppQ, hAppR, ih (by omega)]
      simp only [vkcbEvalCsgAuxQ, vkcbEvalCsgRealAux, hStep k hk]
  unfold vkcbClassifyCsgQ vkcbClassifyCsgReal
  have hAll := hAux sol.nodes.length (Nat.le_refl _)
  rw [List.take_length] at hAll
  rw [hAll]

#assert_std3 vkcb_umul64_hi_exact
#assert_std3 vkcb_mul128_hi_exact
#assert_std3 vkcb_cmp_mul128_exact
#assert_std3 vkcb_sub_mul128_exact
#assert_std3 vkcb_abs_i128_le_rhs_iff
#assert_std3 vkcb_surf_local_q_bounds
#assert_std3 vkcb_conic_intermediate_bounds
#assert_std3 vkcb_plane_quadric_conic_poly_eq
#assert_std3 vkcb_plane_quadric_conic_exact
#assert_std3 vkcb_plane_quadric_conic_disc_exact
#assert_std3 vkcb_plane_quadric_conic_kind_sound
#assert_std3 vkcb_surf_eval_raw_q_real_eq
#assert_std3 vkcb_surf_tol_ok_q_real_iff
#assert_std3 vkcb_chart_on_surf_real
#assert_std3 vkcb_lift_uv_hom_eq_chart_real
#assert_std3 vkcb_classify_csg_q_eq_real

end LeanQbe.T.Examples.BRep.Proofs
