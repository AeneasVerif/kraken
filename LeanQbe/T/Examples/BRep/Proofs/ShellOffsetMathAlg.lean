/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Ref.ShellOffset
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
# Isolated `CReal` Field & Integer Algebra Helpers (`BRep/Proofs/ShellOffsetMathAlg.lean`)

Small, fast, context-isolated algebraic identities (`<= std3`, `0 sorry`, `0 maxHeartbeats`,
`100% #assert_std3`) backing the 6 flagship theorems in `Proofs/ShellOffsetMath.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. `Lean.Grind.Field CReal` & Core Coercion Lemmas -/

private noncomputable def shoffPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * shoffPowNC x n

private noncomputable def shoffZPowNC (x : CReal) : Int → CReal
  | .ofNat n => shoffPowNC x n
  | .negSucc n => (shoffPowNC x (n + 1))⁻¹

public theorem shoff_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem shoff_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem shoff_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h1 : a⁻¹ * (a⁻¹)⁻¹ = 1 := CReal.mul_inv_cancel hne
    have h2 : a * (a⁻¹ * (a⁻¹)⁻¹) = a * 1 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem shoff_zpow_neg (a : CReal) (n : Int) :
    shoffZPowNC a (-n) = (shoffZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact shoff_inv_one.symm | succ _ => rfl
  | negSucc j => exact (shoff_inv_inv (shoffPowNC a (j + 1))).symm

private noncomputable local instance : Pow CReal Nat := ⟨shoffPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨shoffZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (shoffPowNC a n)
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
  inv_zero := CReal.inv_zero
  mul_inv_cancel := CReal.mul_inv_cancel
  div_eq_mul_inv := CReal.div_eq_mul_inv
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (shoffPowNC a n)
  zpow_neg := shoff_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

public theorem shoff_ofInt_zero : shoffOfInt 0 = (0 : CReal) := rfl

public theorem shoff_ofInt_add (a b : Int) :
    shoffOfInt (a + b) = shoffOfInt a + shoffOfInt b := by
  unfold shoffOfInt; rw [Rat.intCast_add, CReal.ofRat_add]

public theorem shoff_ofInt_sub (a b : Int) :
    shoffOfInt (a - b) = shoffOfInt a - shoffOfInt b := by
  unfold shoffOfInt; rw [Rat.intCast_sub, CReal.ofRat_sub]

public theorem shoff_ofInt_mul (a b : Int) :
    shoffOfInt (a * b) = shoffOfInt a * shoffOfInt b := by
  unfold shoffOfInt; rw [Rat.intCast_mul, CReal.ofRat_mul]

public theorem shoff_ofInt_neg (a : Int) :
    shoffOfInt (-a) = -shoffOfInt a := by
  unfold shoffOfInt; rw [Rat.intCast_neg, CReal.ofRat_neg]

public theorem shoff_ofNat_eq_ofInt (n : Nat) :
    shoffOfNat n = shoffOfInt (n : Int) := rfl

public theorem shoff_ofInt_ne_zero {a : Int} (ha : a ≠ 0) : shoffOfInt a ≠ 0 := by
  intro h
  have hr : (a : Rat) = (0 : Int) := CReal.ofRat_inj.mp h
  exact ha (Rat.intCast_inj.mp hr)

public theorem shoff_ofNat_ne_zero {n : Nat} (hn : n ≠ 0) : shoffOfNat n ≠ 0 := by
  rw [shoff_ofNat_eq_ofInt]; exact shoff_ofInt_ne_zero (by omega)

public theorem shoff_ofInt_pos {a : Int} (ha : 0 < a) : (0 : CReal) < shoffOfInt a := by
  unfold shoffOfInt
  exact (shoff_ofRat_lt_iff ((0 : Int) : Rat) (a : Rat)).mpr (Rat.intCast_lt_intCast.mpr ha)

public theorem shoff_ofNat_pos {n : Nat} (hn : 0 < n) : (0 : CReal) < shoffOfNat n := by
  rw [shoff_ofNat_eq_ofInt]; exact shoff_ofInt_pos (by omega)

public theorem shoff_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have hle : (0 : CReal) ≤ a * b := by
    have := CReal.mul_le_mul_of_nonneg_left hb.1 ha.1
    rwa [CReal.mul_zero] at this
  refine ⟨hle, fun h0 => ?_⟩
  have ha0 : a ≠ 0 := fun h => ha.2 h.symm
  have hb0 : b ≠ 0 := fun h => hb.2 h.symm
  have h1 : a⁻¹ * (a * b) = 0 := by rw [← h0, CReal.mul_zero]
  rw [← CReal.mul_assoc, CReal.mul_comm a⁻¹ a, CReal.mul_inv_cancel ha0, CReal.one_mul] at h1
  exact hb0 h1

public theorem shoff_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  have ha0 : a ≠ 0 := fun h => ha.2 h.symm
  rcases CReal.le_total (0 : CReal) a⁻¹ with hle | hle
  · refine ⟨hle, fun h0 => ?_⟩
    have h1 := CReal.mul_inv_cancel ha0
    rw [← h0, CReal.mul_zero] at h1
    exact CReal.one_ne_zero h1.symm
  · have hmul : a * a⁻¹ ≤ a * 0 := CReal.mul_le_mul_of_nonneg_left hle ha.1
    rw [CReal.mul_inv_cancel ha0, CReal.mul_zero] at hmul
    have hlt : (0 : CReal) < (1 : CReal) := (shoff_ofRat_lt_iff 0 1).mpr (by decide)
    exact False.elim (hlt.2 (CReal.le_antisymm hlt.1 hmul))

public theorem shoff_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.lt_trichotomy x 0 with hn | rfl | hp
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hn hn)
  · decide
  · exact Int.le_of_lt (Int.mul_pos hp hp)

/-! ## 2. Fast Isolated `CReal` Field Identities -/

public theorem shoff_inv_mul_self {a : CReal} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [CReal.mul_comm]; exact CReal.mul_inv_cancel ha

public theorem shoff_inv2_mul_sq {a : CReal} (ha : a ≠ 0) : (a⁻¹ * a⁻¹) * (a * a) = 1 := by
  have h := shoff_inv_mul_self ha
  calc (a⁻¹ * a⁻¹) * (a * a) = (a⁻¹ * a) * (a⁻¹ * a) := by grind
    _ = 1 * 1 := by rw [h]
    _ = 1 := CReal.mul_one 1

public theorem shoff_eq_of_mul_eq {a b c : CReal} (hb : b ≠ 0) (h : a * b = c) :
    a = c * b⁻¹ := by
  have h1 := congrArg (· * b⁻¹) h
  rw [CReal.mul_assoc, CReal.mul_inv_cancel hb, CReal.mul_one] at h1
  exact h1

public theorem shoff_cancel_left {c a b : CReal} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h1 := congrArg (c⁻¹ * ·) h
  rw [← CReal.mul_assoc, ← CReal.mul_assoc, shoff_inv_mul_self hc, CReal.one_mul,
    CReal.one_mul] at h1
  exact h1

public theorem shoff_cancel_right {c a b : CReal} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 := congrArg (· * c⁻¹) h
  rw [CReal.mul_assoc, CReal.mul_assoc, CReal.mul_inv_cancel hc, CReal.mul_one,
    CReal.mul_one] at h1
  exact h1

public theorem shoff_mul_ne_zero {a b : CReal} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h0
  have h1 := congrArg (a⁻¹ * ·) h0
  rw [← CReal.mul_assoc, shoff_inv_mul_self ha, CReal.one_mul, CReal.mul_zero] at h1
  exact hb h1

public theorem shoff_inv_mul_inv {a b : CReal} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hab : a * b ≠ 0 := shoff_mul_ne_zero ha hb
  apply shoff_cancel_left hab
  rw [CReal.mul_inv_cancel hab]
  symm
  calc a * b * (b⁻¹ * a⁻¹) = a * (b * b⁻¹) * a⁻¹ := by grind
    _ = a * 1 * a⁻¹ := by rw [CReal.mul_inv_cancel hb]
    _ = a * a⁻¹ := by rw [CReal.mul_one]
    _ = 1 := CReal.mul_inv_cancel ha

public theorem shoff_local_shift_eq (px py pz cx cy cz dcx dcy dcz nx ny nz ax ay az t : CReal) :
    (px + t * nx - (cx + dcx)) * ax + (py + t * ny - (cy + dcy)) * ay +
      (pz + t * nz - (cz + dcz)) * az =
    ((px - cx) * ax + (py - cy) * ay + (pz - cz) * az) +
      t * (nx * ax + ny * ay + nz * az) - (dcx * ax + dcy * ay + dcz * az) := by
  grind

public theorem shoff_dot_scale_left (c a1 a2 a3 b1 b2 b3 : CReal) :
    a1 * (c * b1) + a2 * (c * b2) + a3 * (c * b3) = c * (a1 * b1 + a2 * b2 + a3 * b3) := by
  grind

public theorem shoff_dot_scale_both (c a1 a2 a3 b1 b2 b3 : CReal) :
    (c * a1) * (c * b1) + (c * a2) * (c * b2) + (c * a3) * (c * b3) =
      (c * c) * (a1 * b1 + a2 * b2 + a3 * b3) := by
  grind

public theorem shoff_cyl_offset_alg {lx ly sc r1 t : CReal} (hr1 : r1 ≠ 0)
    (hOn : lx * lx + ly * ly - (sc * r1) * (sc * r1) = 0) :
    (lx * (1 + t * r1⁻¹)) * (lx * (1 + t * r1⁻¹)) +
      (ly * (1 + t * r1⁻¹)) * (ly * (1 + t * r1⁻¹)) -
      (sc * (r1 + t)) * (sc * (r1 + t)) = 0 := by
  have hk : r1 * (1 + t * r1⁻¹) = r1 + t := by
    rw [CReal.mul_add, CReal.mul_one, CReal.mul_comm r1 (t * r1⁻¹), CReal.mul_assoc,
      shoff_inv_mul_self hr1, CReal.mul_one]
  have h1 : (lx * (1 + t * r1⁻¹)) * (lx * (1 + t * r1⁻¹)) +
      (ly * (1 + t * r1⁻¹)) * (ly * (1 + t * r1⁻¹)) =
      (lx * lx + ly * ly) * ((1 + t * r1⁻¹) * (1 + t * r1⁻¹)) := by grind
  have h2 : lx * lx + ly * ly = (sc * r1) * (sc * r1) := by grind
  rw [h1, h2]
  have h3 : (sc * r1) * (sc * r1) * ((1 + t * r1⁻¹) * (1 + t * r1⁻¹)) =
      (sc * (r1 * (1 + t * r1⁻¹))) * (sc * (r1 * (1 + t * r1⁻¹))) := by grind
  rw [h3, hk, CReal.sub_eq_add_neg, CReal.add_comm, CReal.neg_add_cancel]

public theorem shoff_sph_offset_alg {lx ly lz sc r1 t : CReal} (hr1 : r1 ≠ 0)
    (hOn : lx * lx + ly * ly + lz * lz - (sc * r1) * (sc * r1) = 0) :
    (lx * (1 + t * r1⁻¹)) * (lx * (1 + t * r1⁻¹)) +
      (ly * (1 + t * r1⁻¹)) * (ly * (1 + t * r1⁻¹)) +
      (lz * (1 + t * r1⁻¹)) * (lz * (1 + t * r1⁻¹)) -
      (sc * (r1 + t)) * (sc * (r1 + t)) = 0 := by
  have hk : r1 * (1 + t * r1⁻¹) = r1 + t := by
    rw [CReal.mul_add, CReal.mul_one, CReal.mul_comm r1 (t * r1⁻¹), CReal.mul_assoc,
      shoff_inv_mul_self hr1, CReal.mul_one]
  have h1 : (lx * (1 + t * r1⁻¹)) * (lx * (1 + t * r1⁻¹)) +
      (ly * (1 + t * r1⁻¹)) * (ly * (1 + t * r1⁻¹)) +
      (lz * (1 + t * r1⁻¹)) * (lz * (1 + t * r1⁻¹)) =
      (lx * lx + ly * ly + lz * lz) * ((1 + t * r1⁻¹) * (1 + t * r1⁻¹)) := by grind
  have h2 : lx * lx + ly * ly + lz * lz = (sc * r1) * (sc * r1) := by grind
  rw [h1, h2]
  have h3 : (sc * r1) * (sc * r1) * ((1 + t * r1⁻¹) * (1 + t * r1⁻¹)) =
      (sc * (r1 * (1 + t * r1⁻¹))) * (sc * (r1 * (1 + t * r1⁻¹))) := by grind
  rw [h3, hk, CReal.sub_eq_add_neg, CReal.add_comm, CReal.neg_add_cancel]

public theorem shoff_torus_offset_alg {lx ly lz sc r1 r2 rho t : CReal}
    (hr2 : r2 ≠ 0) (hrho : rho ≠ 0)
    (hRho2 : lx * lx + ly * ly = sc * sc * (rho * rho))
    (hLz2 : lz * lz = sc * sc * (r2 * r2 - (rho - r1) * (rho - r1))) :
    let kxy := 1 + t * (rho - r1) * (r2 * rho)⁻¹
    let kz := 1 + t * r2⁻¹
    let rho2' := (lx * kxy) * (lx * kxy) + (ly * kxy) * (ly * kxy)
    let lz2' := (lz * kz) * (lz * kz)
    let q := rho2' + lz2' + (sc * r1) * (sc * r1) - (sc * (r2 + t)) * (sc * (r2 + t))
    q * q - ((4 : CReal) * ((sc * r1) * (sc * r1))) * rho2' = 0 := by
  dsimp only
  let kxy := 1 + t * (rho - r1) * (r2 * rho)⁻¹
  let kz := 1 + t * r2⁻¹
  have hRhoK : rho * kxy = r1 + (rho - r1) * kz := by
    have hInv : (r2 * rho)⁻¹ = rho⁻¹ * r2⁻¹ := shoff_inv_mul_inv hr2 hrho
    have h1 : rho * (t * (rho - r1) * (rho⁻¹ * r2⁻¹)) = (rho - r1) * (t * r2⁻¹) := by
      calc rho * (t * (rho - r1) * (rho⁻¹ * r2⁻¹)) =
          (rho * rho⁻¹) * ((rho - r1) * (t * r2⁻¹)) := by grind
        _ = 1 * ((rho - r1) * (t * r2⁻¹)) := by rw [CReal.mul_inv_cancel hrho]
        _ = (rho - r1) * (t * r2⁻¹) := CReal.one_mul _
    dsimp only [kxy, kz]
    rw [hInv, CReal.mul_add, CReal.mul_one, h1]; grind
  have hR2K : r2 * kz = r2 + t := by
    dsimp only [kz]
    rw [CReal.mul_add, CReal.mul_one, CReal.mul_comm r2 (t * r2⁻¹), CReal.mul_assoc,
      shoff_inv_mul_self hr2, CReal.mul_one]
  have hR2' : (lx * kxy) * (lx * kxy) + (ly * kxy) * (ly * kxy) =
      (sc * (rho * kxy)) * (sc * (rho * kxy)) := by
    have h1 : (lx * kxy) * (lx * kxy) + (ly * kxy) * (ly * kxy) =
        (lx * lx + ly * ly) * (kxy * kxy) := by grind
    rw [h1, hRho2]; grind
  have hQ : (sc * (rho * kxy)) * (sc * (rho * kxy)) + (lz * kz) * (lz * kz) +
      (sc * r1) * (sc * r1) - (sc * (r2 + t)) * (sc * (r2 + t)) =
      (2 : CReal) * (sc * r1) * (sc * (rho * kxy)) := by
    have hLz' : (lz * kz) * (lz * kz) = (lz * lz) * (kz * kz) := by grind
    rw [hLz', hLz2, ← hR2K]
    have hDiff : (sc * (rho * kxy)) * (sc * (rho * kxy)) +
        sc * sc * (r2 * r2 - (rho - r1) * (rho - r1)) * (kz * kz) +
        (sc * r1) * (sc * r1) - (sc * (r2 * kz)) * (sc * (r2 * kz)) =
        (sc * sc) * ((rho * kxy) * (rho * kxy) - ((rho - r1) * kz) * ((rho - r1) * kz) +
          r1 * r1) := by grind
    rw [hDiff, hRhoK]; grind
  rw [hR2', hQ]; grind

public theorem shoff_cone_z_scale_alg {lz sc r1 r2 h t : CReal}
    (hr1 : r1 ≠ 0) (hh : h ≠ 0) (hlz : lz ≠ 0)
    (hPyth : h * h = r1 * r1 + r2 * r2) :
    lz + t * (-(sc * r1) * h⁻¹) - (-(t * h * r1⁻¹)) * sc =
      lz * (1 + t * sc * (r2 * r2) * (r1 * h * lz)⁻¹) := by
  have h1 : r1 * h * lz ≠ 0 := shoff_mul_ne_zero (shoff_mul_ne_zero hr1 hh) hlz
  have hInv : (r1 * h * lz)⁻¹ = lz⁻¹ * (h⁻¹ * r1⁻¹) := by
    rw [shoff_inv_mul_inv (shoff_mul_ne_zero hr1 hh) hlz, shoff_inv_mul_inv hr1 hh]
  have hRhs : lz * (1 + t * sc * (r2 * r2) * (r1 * h * lz)⁻¹) =
      lz + t * sc * (r2 * r2) * (h⁻¹ * r1⁻¹) := by
    rw [hInv, CReal.mul_add, CReal.mul_one]
    have h2 : lz * (t * sc * (r2 * r2) * (lz⁻¹ * (h⁻¹ * r1⁻¹))) =
        (lz * lz⁻¹) * (t * sc * (r2 * r2) * (h⁻¹ * r1⁻¹)) := by grind
    rw [h2, CReal.mul_inv_cancel hlz, CReal.one_mul]
  rw [hRhs]
  have hR2 : r2 * r2 = h * h - r1 * r1 := by grind
  rw [hR2]
  have hL : t * (-(sc * r1) * h⁻¹) - -(t * h * r1⁻¹) * sc =
      t * sc * (h * r1⁻¹ - r1 * h⁻¹) := by grind
  have hR : t * sc * (h * h - r1 * r1) * (h⁻¹ * r1⁻¹) =
      t * sc * (h * r1⁻¹ - r1 * h⁻¹) := by
    have hA : (h * h) * (h⁻¹ * r1⁻¹) = h * r1⁻¹ := by
      calc (h * h) * (h⁻¹ * r1⁻¹) = h * (h * h⁻¹) * r1⁻¹ := by grind
        _ = h * 1 * r1⁻¹ := by rw [CReal.mul_inv_cancel hh]
        _ = h * r1⁻¹ := by rw [CReal.mul_one]
    have hB : (r1 * r1) * (h⁻¹ * r1⁻¹) = r1 * h⁻¹ := by
      calc (r1 * r1) * (h⁻¹ * r1⁻¹) = (r1 * r1⁻¹) * (r1 * h⁻¹) := by grind
        _ = 1 * (r1 * h⁻¹) := by rw [CReal.mul_inv_cancel hr1]
        _ = r1 * h⁻¹ := CReal.one_mul _
    calc t * sc * (h * h - r1 * r1) * (h⁻¹ * r1⁻¹) =
        t * sc * ((h * h) * (h⁻¹ * r1⁻¹) - (r1 * r1) * (h⁻¹ * r1⁻¹)) := by grind
      _ = t * sc * (h * r1⁻¹ - r1 * h⁻¹) := by rw [hA, hB]
  have hAssoc : lz + t * (-(sc * r1) * h⁻¹) - -(t * h * r1⁻¹) * sc =
      lz + (t * (-(sc * r1) * h⁻¹) - -(t * h * r1⁻¹) * sc) := by grind
  rw [hAssoc, hL, hR]

public theorem shoff_cramer_dist_alg
    {nx ny vx vy ns tNum tDen d xN yN : CReal}
    (hNs : ns ≠ 0) (hTd : tDen ≠ 0) (hD : d ≠ 0)
    (hCram : nx * xN + ny * yN = (tDen * (nx * vx + ny * vy) + ns * tNum) * d) :
    ((xN * (d * tDen)⁻¹ - vx) * nx + (yN * (d * tDen)⁻¹ - vy) * ny) * ns⁻¹ =
      tNum * tDen⁻¹ := by
  have h1 : (xN * (d * tDen)⁻¹ - vx) * nx + (yN * (d * tDen)⁻¹ - vy) * ny =
      (nx * xN + ny * yN) * (d * tDen)⁻¹ - (nx * vx + ny * vy) := by grind
  rw [h1, hCram, shoff_inv_mul_inv hD hTd]
  have h2 : (tDen * (nx * vx + ny * vy) + ns * tNum) * d * (tDen⁻¹ * d⁻¹) =
      (nx * vx + ny * vy) + ns * (tNum * tDen⁻¹) := by
    have hd : d * (tDen⁻¹ * d⁻¹) = tDen⁻¹ := by
      calc d * (tDen⁻¹ * d⁻¹) = (d * d⁻¹) * tDen⁻¹ := by grind
        _ = 1 * tDen⁻¹ := by rw [CReal.mul_inv_cancel hD]
        _ = tDen⁻¹ := CReal.one_mul _
    rw [CReal.mul_assoc, hd, CReal.add_mul]
    have ht : tDen * (nx * vx + ny * vy) * tDen⁻¹ = nx * vx + ny * vy := by
      calc tDen * (nx * vx + ny * vy) * tDen⁻¹ = (tDen * tDen⁻¹) * (nx * vx + ny * vy) := by grind
        _ = 1 * (nx * vx + ny * vy) := by rw [CReal.mul_inv_cancel hTd]
        _ = nx * vx + ny * vy := CReal.one_mul _
    rw [ht, CReal.mul_assoc]
  rw [h2]
  have h3 : (nx * vx + ny * vy + ns * (tNum * tDen⁻¹) - (nx * vx + ny * vy)) * ns⁻¹ =
      (ns * ns⁻¹) * (tNum * tDen⁻¹) := by grind
  rw [h3, CReal.mul_inv_cancel hNs, CReal.one_mul]

public theorem shoff_draft_frame_int_alg
    (wx wy wz px py pz dn dd sc ps hi : Int)
    (hww : wx * wx + wy * wy + wz * wz = sc * sc)
    (hpp : px * px + py * py + pz * pz = ps * ps)
    (hwp : wx * px + wy * py + wz * pz = 0)
    (hpy : hi * hi = dn * dn + dd * dd) :
    let ux := hi * (py * wz - pz * wy)
    let uy := hi * (pz * wx - px * wz)
    let uz := hi * (px * wy - py * wx)
    let vx := dd * sc * px - dn * ps * wx
    let vy := dd * sc * py - dn * ps * wy
    let vz := dd * sc * pz - dn * ps * wz
    let wx' := dn * sc * px + dd * ps * wx
    let wy' := dn * sc * py + dd * ps * wy
    let wz' := dn * sc * pz + dd * ps * wz
    let S := hi * ps * sc
    ux * ux + uy * uy + uz * uz = S * S ∧
    vx * vx + vy * vy + vz * vz = S * S ∧
    wx' * wx' + wy' * wy' + wz' * wz' = S * S ∧
    ux * vx + uy * vy + uz * vz = 0 ∧
    vx * wx' + vy * wy' + vz * wz' = 0 ∧
    wx' * ux + wy' * uy + wz' * uz = 0 ∧
    (uy * vz - uz * vy) * wx' + (uz * vx - ux * vz) * wy' +
      (ux * vy - uy * vx) * wz' = S * S * S := by
  dsimp only
  have hLag : (py * wz - pz * wy) * (py * wz - pz * wy) +
      (pz * wx - px * wz) * (pz * wx - px * wz) +
      (px * wy - py * wx) * (px * wy - py * wx) =
      (px * px + py * py + pz * pz) * (wx * wx + wy * wy + wz * wz) -
      (wx * px + wy * py + wz * pz) * (wx * px + wy * py + wz * pz) := by grind
  have hPxW_x_p1 : (pz * wx - px * wz) * pz - (px * wy - py * wx) * py =
      (px * px + py * py + pz * pz) * wx - (wx * px + wy * py + wz * pz) * px := by grind
  have hPxW_x_p2 : (px * wy - py * wx) * px - (py * wz - pz * wy) * pz =
      (px * px + py * py + pz * pz) * wy - (wx * px + wy * py + wz * pz) * py := by grind
  have hPxW_x_p3 : (py * wz - pz * wy) * py - (pz * wx - px * wz) * px =
      (px * px + py * py + pz * pz) * wz - (wx * px + wy * py + wz * pz) * pz := by grind
  have hPxW_x_w1 : (pz * wx - px * wz) * wz - (px * wy - py * wx) * wy =
      (wx * px + wy * py + wz * pz) * wx - (wx * wx + wy * wy + wz * wz) * px := by grind
  have hPxW_x_w2 : (px * wy - py * wx) * wx - (py * wz - pz * wy) * wz =
      (wx * px + wy * py + wz * pz) * wy - (wx * wx + wy * wy + wz * wz) * py := by grind
  have hPxW_x_w3 : (py * wz - pz * wy) * wy - (pz * wx - px * wz) * wx =
      (wx * px + wy * py + wz * pz) * wz - (wx * wx + wy * wy + wz * wz) * pz := by grind
  rw [hpp, hwp] at hPxW_x_p1 hPxW_x_p2 hPxW_x_p3
  rw [hww, hwp] at hPxW_x_w1 hPxW_x_w2 hPxW_x_w3
  have hUxV1 : (hi * (pz * wx - px * wz)) * (dd * sc * pz - dn * ps * wz) -
      (hi * (px * wy - py * wx)) * (dd * sc * py - dn * ps * wy) =
      (hi * ps * sc) * (dn * sc * px + dd * ps * wx) := by
    have hE : (hi * (pz * wx - px * wz)) * (dd * sc * pz - dn * ps * wz) -
        (hi * (px * wy - py * wx)) * (dd * sc * py - dn * ps * wy) =
        hi * dd * sc * ((pz * wx - px * wz) * pz - (px * wy - py * wx) * py) -
        hi * dn * ps * ((pz * wx - px * wz) * wz - (px * wy - py * wx) * wy) := by grind
    rw [hE, hPxW_x_p1, hPxW_x_w1]; grind
  have hUxV2 : (hi * (px * wy - py * wx)) * (dd * sc * px - dn * ps * wx) -
      (hi * (py * wz - pz * wy)) * (dd * sc * pz - dn * ps * wz) =
      (hi * ps * sc) * (dn * sc * py + dd * ps * wy) := by
    have hE : (hi * (px * wy - py * wx)) * (dd * sc * px - dn * ps * wx) -
        (hi * (py * wz - pz * wy)) * (dd * sc * pz - dn * ps * wz) =
        hi * dd * sc * ((px * wy - py * wx) * px - (py * wz - pz * wy) * pz) -
        hi * dn * ps * ((px * wy - py * wx) * wx - (py * wz - pz * wy) * wz) := by grind
    rw [hE, hPxW_x_p2, hPxW_x_w2]; grind
  have hUxV3 : (hi * (py * wz - pz * wy)) * (dd * sc * py - dn * ps * wy) -
      (hi * (pz * wx - px * wz)) * (dd * sc * px - dn * ps * wx) =
      (hi * ps * sc) * (dn * sc * pz + dd * ps * wz) := by
    have hE : (hi * (py * wz - pz * wy)) * (dd * sc * py - dn * ps * wy) -
        (hi * (pz * wx - px * wz)) * (dd * sc * px - dn * ps * wx) =
        hi * dd * sc * ((py * wz - pz * wy) * py - (pz * wx - px * wz) * px) -
        hi * dn * ps * ((py * wz - pz * wy) * wy - (pz * wx - px * wz) * wx) := by grind
    rw [hE, hPxW_x_p3, hPxW_x_w3]; grind
  have hWW' : (dn * sc * px + dd * ps * wx) * (dn * sc * px + dd * ps * wx) +
      (dn * sc * py + dd * ps * wy) * (dn * sc * py + dd * ps * wy) +
      (dn * sc * pz + dd * ps * wz) * (dn * sc * pz + dd * ps * wz) =
      (hi * ps * sc) * (hi * ps * sc) := by
    have hExp : (dn * sc * px + dd * ps * wx) * (dn * sc * px + dd * ps * wx) +
        (dn * sc * py + dd * ps * wy) * (dn * sc * py + dd * ps * wy) +
        (dn * sc * pz + dd * ps * wz) * (dn * sc * pz + dd * ps * wz) =
        (dn * sc) * (dn * sc) * (px * px + py * py + pz * pz) +
        (dd * ps) * (dd * ps) * (wx * wx + wy * wy + wz * wz) +
        2 * (dn * sc) * (dd * ps) * (wx * px + wy * py + wz * pz) := by grind
    rw [hExp, hpp, hww, hwp]
    have h2 : (dn * sc) * (dn * sc) * (ps * ps) + (dd * ps) * (dd * ps) * (sc * sc) +
        2 * (dn * sc) * (dd * ps) * 0 = (dn * dn + dd * dd) * (ps * sc * (ps * sc)) := by grind
    rw [h2, ← hpy]; grind
  refine ⟨?_, ?_, hWW', ?_, ?_, ?_, ?_⟩
  · have hU : (hi * (py * wz - pz * wy)) * (hi * (py * wz - pz * wy)) +
        (hi * (pz * wx - px * wz)) * (hi * (pz * wx - px * wz)) +
        (hi * (px * wy - py * wx)) * (hi * (px * wy - py * wx)) =
        (hi * hi) * ((py * wz - pz * wy) * (py * wz - pz * wy) +
          (pz * wx - px * wz) * (pz * wx - px * wz) +
          (px * wy - py * wx) * (px * wy - py * wx)) := by grind
    rw [hU, hLag, hpp, hww, hwp]; grind
  · have hExp : (dd * sc * px - dn * ps * wx) * (dd * sc * px - dn * ps * wx) +
        (dd * sc * py - dn * ps * wy) * (dd * sc * py - dn * ps * wy) +
        (dd * sc * pz - dn * ps * wz) * (dd * sc * pz - dn * ps * wz) =
        (dd * sc) * (dd * sc) * (px * px + py * py + pz * pz) +
        (dn * ps) * (dn * ps) * (wx * wx + wy * wy + wz * wz) -
        2 * (dd * sc) * (dn * ps) * (wx * px + wy * py + wz * pz) := by grind
    rw [hExp, hpp, hww, hwp]
    have h2 : (dd * sc) * (dd * sc) * (ps * ps) + (dn * ps) * (dn * ps) * (sc * sc) -
        2 * (dd * sc) * (dn * ps) * 0 = (dn * dn + dd * dd) * (ps * sc * (ps * sc)) := by grind
    rw [h2, ← hpy]; grind
  · grind
  · have hExp : (dd * sc * px - dn * ps * wx) * (dn * sc * px + dd * ps * wx) +
        (dd * sc * py - dn * ps * wy) * (dn * sc * py + dd * ps * wy) +
        (dd * sc * pz - dn * ps * wz) * (dn * sc * pz + dd * ps * wz) =
        (dd * dn * sc * sc) * (px * px + py * py + pz * pz) -
        (dn * dd * ps * ps) * (wx * wx + wy * wy + wz * wz) +
        (dd * dd - dn * dn) * sc * ps * (wx * px + wy * py + wz * pz) := by grind
    rw [hExp, hpp, hww, hwp]; grind
  · grind
  · rw [hUxV1, hUxV2, hUxV3]
    have hFac : (hi * ps * sc) * (dn * sc * px + dd * ps * wx) * (dn * sc * px + dd * ps * wx) +
        (hi * ps * sc) * (dn * sc * py + dd * ps * wy) * (dn * sc * py + dd * ps * wy) +
        (hi * ps * sc) * (dn * sc * pz + dd * ps * wz) * (dn * sc * pz + dd * ps * wz) =
        (hi * ps * sc) * ((dn * sc * px + dd * ps * wx) * (dn * sc * px + dd * ps * wx) +
          (dn * sc * py + dd * ps * wy) * (dn * sc * py + dd * ps * wy) +
          (dn * sc * pz + dd * ps * wz) * (dn * sc * pz + dd * ps * wz)) := by grind
    rw [hFac, hWW']; grind

public theorem shoff_cone_eval_alg {sc dd dn r1 x y h : CReal}
    (hdd : dd ≠ 0) (hdn : dn ≠ 0) :
    (dd * dd) * ((sc * x) * (sc * x) + (sc * y) * (sc * y)) -
      (dn * dn) * ((sc * (h - r1 * dd * dn⁻¹)) * (sc * (h - r1 * dd * dn⁻¹))) =
    (sc * sc) * (dd * dd) *
      (x * x + y * y - (r1 - h * (dn * dd⁻¹)) * (r1 - h * (dn * dd⁻¹))) := by
  have h1 : dn * (h - r1 * dd * dn⁻¹) = dn * h - r1 * dd := by
    rw [CReal.mul_sub]
    have h2 : dn * (r1 * dd * dn⁻¹) = (dn * dn⁻¹) * (r1 * dd) := by grind
    rw [h2, CReal.mul_inv_cancel hdn, CReal.one_mul]
  have h2 : dd * (r1 - h * (dn * dd⁻¹)) = r1 * dd - dn * h := by
    rw [CReal.mul_sub]
    have h3 : dd * (h * (dn * dd⁻¹)) = (dd * dd⁻¹) * (dn * h) := by grind
    rw [h3, CReal.mul_inv_cancel hdd, CReal.one_mul, CReal.mul_comm dd r1]
  have hL : (dn * dn) * ((sc * (h - r1 * dd * dn⁻¹)) * (sc * (h - r1 * dd * dn⁻¹))) =
      (sc * sc) * ((dn * (h - r1 * dd * dn⁻¹)) * (dn * (h - r1 * dd * dn⁻¹))) := by grind
  have hR : (sc * sc) * (dd * dd) *
      (x * x + y * y - (r1 - h * (dn * dd⁻¹)) * (r1 - h * (dn * dd⁻¹))) =
      (dd * dd) * ((sc * x) * (sc * x) + (sc * y) * (sc * y)) -
      (sc * sc) * ((dd * (r1 - h * (dn * dd⁻¹))) * (dd * (r1 - h * (dn * dd⁻¹)))) := by grind
  rw [hL, hR, h1, h2]; grind

#assert_std3 shoff_ofRat_lt_iff
#assert_std3 shoff_ofInt_zero
#assert_std3 shoff_ofInt_add
#assert_std3 shoff_ofInt_sub
#assert_std3 shoff_ofInt_mul
#assert_std3 shoff_ofInt_neg
#assert_std3 shoff_ofNat_eq_ofInt
#assert_std3 shoff_ofInt_ne_zero
#assert_std3 shoff_ofNat_ne_zero
#assert_std3 shoff_ofInt_pos
#assert_std3 shoff_ofNat_pos
#assert_std3 shoff_mul_pos
#assert_std3 shoff_inv_pos
#assert_std3 shoff_sq_nonneg
#assert_std3 shoff_inv_mul_self
#assert_std3 shoff_inv2_mul_sq
#assert_std3 shoff_eq_of_mul_eq
#assert_std3 shoff_cancel_left
#assert_std3 shoff_cancel_right
#assert_std3 shoff_mul_ne_zero
#assert_std3 shoff_inv_mul_inv
#assert_std3 shoff_local_shift_eq
#assert_std3 shoff_dot_scale_left
#assert_std3 shoff_dot_scale_both
#assert_std3 shoff_cyl_offset_alg
#assert_std3 shoff_sph_offset_alg
#assert_std3 shoff_torus_offset_alg
#assert_std3 shoff_cone_z_scale_alg
#assert_std3 shoff_cramer_dist_alg
#assert_std3 shoff_draft_frame_int_alg
#assert_std3 shoff_cone_eval_alg

end LeanQbe.T.Examples.BRep.Proofs
