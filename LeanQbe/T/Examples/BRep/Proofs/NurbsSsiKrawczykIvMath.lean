/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.NurbsSsi
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiMath
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiPatchMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Ray–NURBS AABB Exclusion, Interval Enclosures, & Simpson MVT (`NurbsSsiKrawczykIvMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` `maxHeartbeats`) foundation for Export 7
(`brep_nurbs_ray_patch_krawczyk_cert`):
* `nurbs_ray_aabb_no_hit_sound` — exact 3-axis slab test exclusion in `CReal³`.
* `nurbsSsi_rayFIv_sound` — exact interval enclosure of residual `F(m)` and Jacobian `J(B)`.
* `nurbsSsi_rayRes_mvt` — exact Simpson-rule algebraic Mean Value Theorem (`deg ≤ 3`) yielding
  `F(x₂) - F(x₁) = M · (x₂ - x₁)` with `M ∈ J(B)` in `CReal³`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Public Jacobian Definitions & Ordered-Field Micro-Kit -/

/-- Exact algebraic `(axis, col)` entry of the 3×3 Jacobian `J(u, v, t) = ∂F / ∂(u, v, t)`. -/
@[expose] public noncomputable def nurbsSsiRayJacCReal (ray : NurbsSsiRayModel)
    (p : NurbsSsiPatchModel) (u v t : CReal) (axis col : Nat) : CReal :=
  let sr := nurbsSsiCRealOfInt ray.scaleDen
  let oa := nurbsSsiCRealOfInt (nurbsSsiRayO ray axis)
  let da := nurbsSsiCRealOfInt (nurbsSsiRayD ray axis)
  if col = 0 then
    sr * nurbsSsiPatchDuHomog p axis u v - nurbsSsiPatchDuHomog p 3 u v * (oa + t * da)
  else if col = 1 then
    sr * nurbsSsiPatchDvHomog p axis u v - nurbsSsiPatchDvHomog p 3 u v * (oa + t * da)
  else
    -(nurbsSsiPatchHomog p 3 u v * da)

/-- Exact 3×3 determinant `det(J(u, v, t))` in `CReal`. -/
@[expose] public noncomputable def nurbsSsiRayJacDetCReal (ray : NurbsSsiRayModel)
    (p : NurbsSsiPatchModel) (u v t : CReal) : CReal :=
  let j := nurbsSsiRayJacCReal ray p u v t
  j 0 0 * (j 1 1 * j 2 2 - j 1 2 * j 2 1) -
  j 0 1 * (j 1 0 * j 2 2 - j 1 2 * j 2 0) +
  j 0 2 * (j 1 0 * j 2 1 - j 1 1 * j 2 0)

private noncomputable def nkiPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * nkiPowNC x n

private noncomputable def nkiZPowNC (x : CReal) : Int → CReal
  | .ofNat n => nkiPowNC x n
  | .negSucc n => (nkiPowNC x (n + 1))⁻¹

private theorem nki_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem nki_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h1 : a⁻¹ * (a⁻¹)⁻¹ = 1 := CReal.mul_inv_cancel hne
    have h2 : a * (a⁻¹ * (a⁻¹)⁻¹) = a * 1 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem nki_zpow_neg (a : CReal) (n : Int) :
    nkiZPowNC a (-n) = (nkiZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact nki_inv_one.symm | succ _ => rfl
  | negSucc j => exact (nki_inv_inv (nkiPowNC a (j + 1))).symm

private noncomputable local instance : Pow CReal Nat := ⟨nkiPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨nkiZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (nkiPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (nkiPowNC a n)
  zpow_neg := nki_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private theorem nki_ofI_add (a b : Int) :
    nurbsSsiCRealOfInt (a + b) = nurbsSsiCRealOfInt a + nurbsSsiCRealOfInt b := by
  unfold nurbsSsiCRealOfInt; rw [← CReal.ofRat_add, Rat.intCast_add]
private theorem nki_ofI_sub (a b : Int) :
    nurbsSsiCRealOfInt (a - b) = nurbsSsiCRealOfInt a - nurbsSsiCRealOfInt b := by
  unfold nurbsSsiCRealOfInt; rw [← CReal.ofRat_sub, Rat.intCast_sub]
private theorem nki_ofI_mul (a b : Int) :
    nurbsSsiCRealOfInt (a * b) = nurbsSsiCRealOfInt a * nurbsSsiCRealOfInt b := by
  unfold nurbsSsiCRealOfInt; rw [← CReal.ofRat_mul, Rat.intCast_mul]
private theorem nki_ofI_neg (a : Int) :
    nurbsSsiCRealOfInt (-a) = -nurbsSsiCRealOfInt a := by
  unfold nurbsSsiCRealOfInt; rw [← CReal.ofRat_neg, Rat.intCast_neg]
private theorem nki_ofI_le {a b : Int} (h : a ≤ b) :
    nurbsSsiCRealOfInt a ≤ nurbsSsiCRealOfInt b :=
  (CReal.ofRat_le_iff _ _).mpr (Rat.intCast_le_intCast.mpr h)
private theorem nki_ofI_lt {a b : Int} (h : a < b) :
    nurbsSsiCRealOfInt a < nurbsSsiCRealOfInt b :=
  ⟨nki_ofI_le (Int.le_of_lt h), fun heq => by
    have hq := CReal.ofRat_inj.mp heq
    have hi : a = b := by have := congrArg Rat.num hq; simpa using this
    omega⟩
private theorem nki_ofI_pos {a : Int} (h : 0 < a) : (0 : CReal) < nurbsSsiCRealOfInt a :=
  nki_ofI_lt h
private theorem nki_ofI_le_iff {a b : Int} :
    nurbsSsiCRealOfInt a ≤ nurbsSsiCRealOfInt b ↔ a ≤ b := by
  unfold nurbsSsiCRealOfInt; rw [CReal.ofRat_le_iff, Rat.intCast_le_intCast]
private theorem nki_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)
private theorem nki_sub_le_sub {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; exact nki_add_le h1 (CReal.neg_le_neg h2)
private theorem nki_lt_of_lt_of_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun heq => h1.2 (CReal.le_antisymm h1.1 (heq ▸ h2))⟩
private theorem nki_mul_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b) :
    (0 : CReal) ≤ a * b := by
  have := CReal.mul_le_mul_of_nonneg_left hb ha; rwa [CReal.mul_zero] at this
private theorem nki_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b :=
  ⟨nki_mul_nonneg ha.1 hb.1, fun hz => by
    rcases CReal.mul_eq_zero_iff.mp hz.symm with h0 | h0
    · exact ha.2 h0.symm
    · exact hb.2 h0.symm⟩
private theorem nki_inv_pos {b : CReal} (hb : (0 : CReal) < b) : (0 : CReal) < b⁻¹ := by
  have h1 : b * b⁻¹ = 1 := CReal.mul_inv_cancel hb.2.symm
  rcases CReal.le_total 0 b⁻¹ with hnn | hnp
  · exact ⟨hnn, fun h0 => by rw [← h0, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm⟩
  · have hle := CReal.mul_le_mul_of_nonneg_left hnp hb.1
    rw [h1, CReal.mul_zero] at hle
    have h01 : (0 : CReal) < 1 := nki_ofI_pos (by decide)
    exact absurd (CReal.le_antisymm h01.1 hle) h01.2
private theorem nki_div_le_of_le_mul {a b c : CReal} (hb : (0 : CReal) < b) (h : a ≤ c * b) :
    a / b ≤ c := by
  have hi := nki_inv_pos hb
  have hm := CReal.mul_le_mul_of_nonneg_right h hi.1
  rw [← CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_inv_cancel hb.2.symm, CReal.mul_one] at hm
  exact hm
private theorem nki_le_div_of_mul_le {a b c : CReal} (hb : (0 : CReal) < b) (h : c * b ≤ a) :
    c ≤ a / b := by
  have hi := nki_inv_pos hb
  have hm := CReal.mul_le_mul_of_nonneg_right h hi.1
  rw [CReal.mul_assoc, CReal.mul_inv_cancel hb.2.symm, CReal.mul_one, ← CReal.div_eq_mul_inv] at hm
  exact hm
private theorem nki_mul_le_of_div_le {a b c : CReal} (hb : (0 : CReal) < b) (h : a / b ≤ c) :
    a ≤ c * b := by
  have hm := CReal.mul_le_mul_of_nonneg_right h hb.1
  rwa [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hb.2.symm, CReal.mul_one] at hm
private theorem nki_le_mul_of_le_div {a b c : CReal} (hb : (0 : CReal) < b) (h : c ≤ a / b) :
    c * b ≤ a := by
  have hm := CReal.mul_le_mul_of_nonneg_right h hb.1
  rwa [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hb.2.symm, CReal.mul_one] at hm
private theorem nki_div_le_div {a b c : CReal} (hc : (0 : CReal) < c) (h : a ≤ b) :
    a / c ≤ b / c := by
  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
  exact CReal.mul_le_mul_of_nonneg_right h (nki_inv_pos hc).1
private theorem nki_mul_le_mul {a b c d : CReal} (ha : (0 : CReal) ≤ a) (hc : (0 : CReal) ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hcd ha)
    (CReal.mul_le_mul_of_nonneg_right hab (CReal.le_trans hc hcd))

/-! ## 1. Export 7 Part A: Ray–AABB Slab Exclusion Soundness (`CReal³`) -/

private theorem nki_slab_step_inv {ray : NurbsSsiRayModel} {p : NurbsSsiPatchModel}
    {cb wb : Int} (hp : NurbsSsiPatchValid p cb wb) (hsr : 0 < ray.scaleDen)
    {u v t : CReal} (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1)
    (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) (ht0 : (0 : CReal) < t)
    (hhit : nurbsSsiPatchEvalCReal p u v = nurbsSsiRayEvalCReal ray t)
    (ax : Nat) (hax : ax < 3)
    {st : Bool × Int × Int × Bool × Int × Int}
    (hinv : st.1 = false ∧ 0 < st.2.2.1 ∧
      nurbsSsiCRealOfInt st.2.1 / nurbsSsiCRealOfInt st.2.2.1 ≤ t ∧
      (st.2.2.2.1 = true → 0 < st.2.2.2.2.2 ∧
        t ≤ nurbsSsiCRealOfInt st.2.2.2.2.1 / nurbsSsiCRealOfInt st.2.2.2.2.2)) :
    let st' := nurbsSsiRaySlabStep ray p ax st
    st'.1 = false ∧ 0 < st'.2.2.1 ∧
    nurbsSsiCRealOfInt st'.2.1 / nurbsSsiCRealOfInt st'.2.2.1 ≤ t ∧
    (st'.2.2.2.1 = true → 0 < st'.2.2.2.2.2 ∧
      t ≤ nurbsSsiCRealOfInt st'.2.2.2.2.1 / nurbsSsiCRealOfInt st'.2.2.2.2.2) := by
  rcases st with ⟨missed, minN, minD, hasMax, maxN, maxD⟩
  rcases hinv with ⟨hmiss, hminD, hminLe, hmaxInv⟩
  have h1024 : (0 : CReal) < nurbsSsiCRealOfInt nurbsSsiAabbScale := nki_ofI_pos (by decide)
  have hsrC : (0 : CReal) < nurbsSsiCRealOfInt ray.scaleDen := nki_ofI_pos hsr
  have h1024Ne : nurbsSsiCRealOfInt nurbsSsiAabbScale ≠ 0 := h1024.2.symm
  have hsrNe : nurbsSsiCRealOfInt ray.scaleDen ≠ 0 := hsrC.2.symm
  have hAxisBnd :
      nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p ax false * ray.scaleDen -
        nurbsSsiAabbScale * nurbsSsiRayO ray ax) ≤
      nurbsSsiCRealOfInt (nurbsSsiAabbScale * nurbsSsiRayD ray ax) * t ∧
      nurbsSsiCRealOfInt (nurbsSsiAabbScale * nurbsSsiRayD ray ax) * t ≤
      nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p ax true * ray.scaleDen -
        nurbsSsiAabbScale * nurbsSsiRayO ray ax) := by
    have haxBnd := nurbsSsi_patchAxisBound_sound hp ax hu0 hu1 hv0 hv1
    have hptEq : nurbsSsiPatchHomog p ax u v / nurbsSsiPatchHomog p 3 u v =
        (nurbsSsiCRealOfInt (nurbsSsiRayO ray ax) +
          t * nurbsSsiCRealOfInt (nurbsSsiRayD ray ax)) /
        nurbsSsiCRealOfInt ray.scaleDen := by
      unfold nurbsSsiPatchEvalCReal nurbsSsiRayEvalCReal at hhit
      have haxC : ax = 0 ∨ ax = 1 ∨ ax = 2 := by omega
      rcases haxC with rfl | rfl | rfl
      · simpa [nurbsSsiRayO, nurbsSsiRayD] using congrArg Prod.fst hhit
      · simpa [nurbsSsiRayO, nurbsSsiRayD] using congrArg (fun x => x.2.1) hhit
      · simpa [nurbsSsiRayO, nurbsSsiRayD] using congrArg (fun x => x.2.2) hhit
    rw [hptEq] at haxBnd
    have hprodPos := nki_mul_pos h1024 hsrC
    have h1 := CReal.mul_le_mul_of_nonneg_right haxBnd.1 hprodPos.1
    have h2 := CReal.mul_le_mul_of_nonneg_right haxBnd.2 hprodPos.1
    simp only [nki_ofI_sub, nki_ofI_mul]
    have hL1 : nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p ax false) /
        nurbsSsiCRealOfInt nurbsSsiAabbScale *
        (nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt ray.scaleDen) =
        nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p ax false) *
        nurbsSsiCRealOfInt ray.scaleDen := by grind
    have hR1 : (nurbsSsiCRealOfInt (nurbsSsiRayO ray ax) +
        t * nurbsSsiCRealOfInt (nurbsSsiRayD ray ax)) / nurbsSsiCRealOfInt ray.scaleDen *
        (nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt ray.scaleDen) =
        nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayO ray ax) +
        nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayD ray ax) * t := by
      grind
    have hR2 : nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p ax true) /
        nurbsSsiCRealOfInt nurbsSsiAabbScale *
        (nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt ray.scaleDen) =
        nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p ax true) *
        nurbsSsiCRealOfInt ray.scaleDen := by grind
    rw [hL1, hR1] at h1; rw [hR1, hR2] at h2
    constructor
    · have hsub := CReal.add_le_add_right
        (-(nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayO ray ax))) h1
      have hA : nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p ax false) *
          nurbsSsiCRealOfInt ray.scaleDen +
          -(nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayO ray ax)) =
          nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p ax false) *
          nurbsSsiCRealOfInt ray.scaleDen -
          nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayO ray ax) := by
        grind
      have hB : nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayO ray ax) +
          nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayD ray ax) * t +
          -(nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayO ray ax)) =
          nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayD ray ax) * t := by
        grind
      rwa [hA, hB] at hsub
    · have hsub := CReal.add_le_add_right
        (-(nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayO ray ax))) h2
      have hA : nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayO ray ax) +
          nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayD ray ax) * t +
          -(nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayO ray ax)) =
          nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayD ray ax) * t := by
        grind
      have hB : nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p ax true) *
          nurbsSsiCRealOfInt ray.scaleDen +
          -(nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayO ray ax)) =
          nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p ax true) *
          nurbsSsiCRealOfInt ray.scaleDen -
          nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt (nurbsSsiRayO ray ax) := by
        grind
      rwa [hA, hB] at hsub
  subst hmiss
  unfold nurbsSsiRaySlabStep
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hda : nurbsSsiRayD ray ax = 0
  · simp only [hda, ↓reduceIte]
    have h0le : nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p ax false * ray.scaleDen -
        nurbsSsiAabbScale * nurbsSsiRayO ray ax) ≤ nurbsSsiCRealOfInt 0 := by
      have h := hAxisBnd.1; rw [hda, Int.mul_zero] at h
      have hz : nurbsSsiCRealOfInt 0 * t = nurbsSsiCRealOfInt 0 := CReal.zero_mul t
      rwa [hz] at h
    have h0ge : nurbsSsiCRealOfInt 0 ≤ nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p ax true *
        ray.scaleDen - nurbsSsiAabbScale * nurbsSsiRayO ray ax) := by
      have h := hAxisBnd.2; rw [hda, Int.mul_zero] at h
      have hz : nurbsSsiCRealOfInt 0 * t = nurbsSsiCRealOfInt 0 := CReal.zero_mul t
      rwa [hz] at h
    have hno : ¬(0 < nurbsSsiPatchAxisBound p ax false * ray.scaleDen -
        nurbsSsiAabbScale * nurbsSsiRayO ray ax ∨
        nurbsSsiPatchAxisBound p ax true * ray.scaleDen -
        nurbsSsiAabbScale * nurbsSsiRayO ray ax < 0) := by
      have h1 := nki_ofI_le_iff.mp h0le
      have h2 := nki_ofI_le_iff.mp h0ge
      omega
    simp only [hno, ↓reduceIte]
    exact ⟨trivial, hminD, hminLe, hmaxInv⟩
  · simp only [hda, ↓reduceIte]
    have hcPos : 0 < if 0 < nurbsSsiRayD ray ax then nurbsSsiAabbScale * nurbsSsiRayD ray ax
        else -(nurbsSsiAabbScale * nurbsSsiRayD ray ax) := by
      by_cases hp' : 0 < nurbsSsiRayD ray ax
      · simp only [hp', ↓reduceIte]; unfold nurbsSsiAabbScale; omega
      · simp only [hp', ↓reduceIte]; unfold nurbsSsiAabbScale; omega
    have hcBnd :
        nurbsSsiCRealOfInt (if 0 < nurbsSsiRayD ray ax then
          nurbsSsiPatchAxisBound p ax false * ray.scaleDen - nurbsSsiAabbScale * nurbsSsiRayO ray ax
          else -(nurbsSsiPatchAxisBound p ax true * ray.scaleDen -
            nurbsSsiAabbScale * nurbsSsiRayO ray ax)) ≤
        nurbsSsiCRealOfInt (if 0 < nurbsSsiRayD ray ax then nurbsSsiAabbScale * nurbsSsiRayD ray ax
          else -(nurbsSsiAabbScale * nurbsSsiRayD ray ax)) * t ∧
        nurbsSsiCRealOfInt (if 0 < nurbsSsiRayD ray ax then nurbsSsiAabbScale * nurbsSsiRayD ray ax
          else -(nurbsSsiAabbScale * nurbsSsiRayD ray ax)) * t ≤
        nurbsSsiCRealOfInt (if 0 < nurbsSsiRayD ray ax then
          nurbsSsiPatchAxisBound p ax true * ray.scaleDen - nurbsSsiAabbScale * nurbsSsiRayO ray ax
          else -(nurbsSsiPatchAxisBound p ax false * ray.scaleDen -
            nurbsSsiAabbScale * nurbsSsiRayO ray ax)) := by
      by_cases hp' : 0 < nurbsSsiRayD ray ax
      · simp only [hp', ↓reduceIte]; exact hAxisBnd
      · simp only [hp', ↓reduceIte, nki_ofI_neg, CReal.neg_mul]
        exact ⟨CReal.neg_le_neg hAxisBnd.2, CReal.neg_le_neg hAxisBnd.1⟩
    have hcHiPos : 0 < (if 0 < nurbsSsiRayD ray ax then
        nurbsSsiPatchAxisBound p ax true * ray.scaleDen - nurbsSsiAabbScale * nurbsSsiRayO ray ax
        else -(nurbsSsiPatchAxisBound p ax false * ray.scaleDen -
          nurbsSsiAabbScale * nurbsSsiRayO ray ax)) := by
      have hposC := nki_lt_of_lt_of_le (nki_mul_pos (nki_ofI_pos hcPos) ht0) hcBnd.2
      exact Classical.byContradiction fun hle => by
        have hleC : nurbsSsiCRealOfInt (if 0 < nurbsSsiRayD ray ax then
            nurbsSsiPatchAxisBound p ax true * ray.scaleDen -
              nurbsSsiAabbScale * nurbsSsiRayO ray ax
            else -(nurbsSsiPatchAxisBound p ax false * ray.scaleDen -
              nurbsSsiAabbScale * nurbsSsiRayO ray ax)) ≤ 0 :=
          nki_ofI_le (b := 0) (by omega)
        exact hposC.2 (CReal.le_antisymm hposC.1 hleC)
    have hnotLe : ¬((if 0 < nurbsSsiRayD ray ax then
        nurbsSsiPatchAxisBound p ax true * ray.scaleDen - nurbsSsiAabbScale * nurbsSsiRayO ray ax
        else -(nurbsSsiPatchAxisBound p ax false * ray.scaleDen -
          nurbsSsiAabbScale * nurbsSsiRayO ray ax)) ≤ 0) := by
      omega
    simp only [hnotLe, ↓reduceIte]
    refine ⟨trivial, ?_, ?_, ?_⟩
    · by_cases hcmp :
          minN * (if 0 < nurbsSsiRayD ray ax then nurbsSsiAabbScale * nurbsSsiRayD ray ax
            else -(nurbsSsiAabbScale * nurbsSsiRayD ray ax)) <
          (if 0 < nurbsSsiRayD ray ax then
            nurbsSsiPatchAxisBound p ax false * ray.scaleDen -
              nurbsSsiAabbScale * nurbsSsiRayO ray ax
            else -(nurbsSsiPatchAxisBound p ax true * ray.scaleDen -
              nurbsSsiAabbScale * nurbsSsiRayO ray ax)) * minD
      · simp only [hcmp, ↓reduceIte]; exact hcPos
      · simp only [hcmp, ↓reduceIte]; exact hminD
    · by_cases hcmp :
          minN * (if 0 < nurbsSsiRayD ray ax then nurbsSsiAabbScale * nurbsSsiRayD ray ax
            else -(nurbsSsiAabbScale * nurbsSsiRayD ray ax)) <
          (if 0 < nurbsSsiRayD ray ax then
            nurbsSsiPatchAxisBound p ax false * ray.scaleDen -
              nurbsSsiAabbScale * nurbsSsiRayO ray ax
            else -(nurbsSsiPatchAxisBound p ax true * ray.scaleDen -
              nurbsSsiAabbScale * nurbsSsiRayO ray ax)) * minD
      · simp only [hcmp, ↓reduceIte]
        exact nki_div_le_of_le_mul (nki_ofI_pos hcPos) (by rw [CReal.mul_comm]; exact hcBnd.1)
      · simp only [hcmp, ↓reduceIte]; exact hminLe
    · intro htrue
      cases hasMax with
      | false =>
        simp only [Bool.not_false, true_or, ↓reduceIte]
        exact ⟨hcPos,
          nki_le_div_of_mul_le (nki_ofI_pos hcPos) (by rw [CReal.mul_comm]; exact hcBnd.2)⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, false_or]
        by_cases hcmp :
            (if 0 < nurbsSsiRayD ray ax then
              nurbsSsiPatchAxisBound p ax true * ray.scaleDen -
                nurbsSsiAabbScale * nurbsSsiRayO ray ax
              else -(nurbsSsiPatchAxisBound p ax false * ray.scaleDen -
                nurbsSsiAabbScale * nurbsSsiRayO ray ax)) * maxD <
            maxN * (if 0 < nurbsSsiRayD ray ax then nurbsSsiAabbScale * nurbsSsiRayD ray ax
              else -(nurbsSsiAabbScale * nurbsSsiRayD ray ax))
        · simp only [hcmp, ↓reduceIte]
          exact ⟨hcPos,
            nki_le_div_of_mul_le (nki_ofI_pos hcPos) (by rw [CReal.mul_comm]; exact hcBnd.2)⟩
        · simp only [hcmp, ↓reduceIte]; exact hmaxInv rfl

/-- **[EXPORT 7 FLAGSHIP — AABB RAY EXCLUSION]** When `nurbsSsiRayMissesAabb ray p = true`,
the ray `R(t)` (`t > 0`) provably never intersects `S(u, v)` (`u, v ∈ [0, 1]`) in `CReal³`! -/
public theorem nurbs_ray_aabb_no_hit_sound {ray : NurbsSsiRayModel} {p : NurbsSsiPatchModel}
    {cb wb : Int} (hp : NurbsSsiPatchValid p cb wb) (hsr : 0 < ray.scaleDen)
    (hmiss : nurbsSsiRayMissesAabb ray p = true)
    {u v t : CReal} (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1)
    (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) (ht0 : (0 : CReal) < t) :
    nurbsSsiPatchEvalCReal p u v ≠ nurbsSsiRayEvalCReal ray t := by
  intro hhit
  have h0 : (false, (0 : Int), (1 : Int), false, (0 : Int), (1 : Int)).1 = false ∧
      0 < (1 : Int) ∧ nurbsSsiCRealOfInt 0 / nurbsSsiCRealOfInt 1 ≤ t ∧
      (false = true → 0 < (1 : Int) ∧ t ≤ nurbsSsiCRealOfInt 0 / nurbsSsiCRealOfInt 1) := by
    refine ⟨rfl, by decide, ?_, fun h => Bool.noConfusion h⟩
    have h0eq : nurbsSsiCRealOfInt 0 / nurbsSsiCRealOfInt 1 = 0 := by
      change (0 : CReal) / 1 = 0; grind
    rw [h0eq]; exact ht0.1
  have h1 := nki_slab_step_inv hp hsr hu0 hu1 hv0 hv1 ht0 hhit 0 (by decide) h0
  have h2 := nki_slab_step_inv hp hsr hu0 hu1 hv0 hv1 ht0 hhit 1 (by decide) h1
  have h3 := nki_slab_step_inv hp hsr hu0 hu1 hv0 hv1 ht0 hhit 2 (by decide) h2
  unfold nurbsSsiRayMissesAabb at hmiss
  dsimp only at hmiss
  generalize hs : nurbsSsiRaySlabStep ray p 2
    (nurbsSsiRaySlabStep ray p 1
      (nurbsSsiRaySlabStep ray p 0 (false, 0, 1, false, 0, 1))) = s3 at h3 hmiss
  rcases s3 with ⟨missed, minN, minD, hasMax, maxN, maxD⟩
  rcases h3 with ⟨hm, hminD, hminLe, hmaxInv⟩
  dsimp only at hm hminD hminLe hmaxInv hmiss
  rw [hm] at hmiss
  simp only [decide_eq_true_eq] at hmiss
  rcases hmiss with h | ⟨hhas, hlt⟩
  · exact Bool.noConfusion h
  have ⟨hmaxD, hmaxLe⟩ := hmaxInv hhas
  have hle := CReal.le_trans hminLe hmaxLe
  have hcross : nurbsSsiCRealOfInt minN * nurbsSsiCRealOfInt maxD ≤
      nurbsSsiCRealOfInt maxN * nurbsSsiCRealOfInt minD := by
    have h1' := nki_mul_le_of_div_le (nki_ofI_pos hminD) hle
    have h2' := CReal.mul_le_mul_of_nonneg_right h1' (nki_ofI_pos hmaxD).1
    have hmaxNe : nurbsSsiCRealOfInt maxD ≠ 0 := (nki_ofI_pos hmaxD).2.symm
    have hR : nurbsSsiCRealOfInt maxN / nurbsSsiCRealOfInt maxD *
        nurbsSsiCRealOfInt minD * nurbsSsiCRealOfInt maxD =
        nurbsSsiCRealOfInt maxN * nurbsSsiCRealOfInt minD := by grind
    rwa [hR] at h2'
  rw [← nki_ofI_mul, ← nki_ofI_mul, nki_ofI_le_iff] at hcross
  omega

/-! ## 2. Bernstein, PatchValIv, & RayFIv Interval Soundness -/

private theorem nki_nat_div_le (a : Nat) :
    nurbsSsiCRealOfInt ((a / 16384 : Nat) : Int) ≤
    nurbsSsiCRealOfInt (a : Int) / nurbsSsiCRealOfInt 16384 := by
  apply nki_le_div_of_mul_le (nki_ofI_pos (by decide))
  rw [← nki_ofI_mul]; exact nki_ofI_le (by omega)

private theorem nki_le_nat_ceil_div (a : Nat) :
    nurbsSsiCRealOfInt (a : Int) / nurbsSsiCRealOfInt 16384 ≤
    nurbsSsiCRealOfInt (((a + 16383) / 16384 : Nat) : Int) := by
  apply nki_div_le_of_le_mul (nki_ofI_pos (by decide))
  rw [← nki_ofI_mul]; exact nki_ofI_le (by omega)

private theorem nki_prod_lo {a b : Nat} {x y : CReal}
    (hx : nurbsSsiCRealOfInt (a : Int) / nurbsSsiCRealOfInt 16384 ≤ x)
    (hy : nurbsSsiCRealOfInt (b : Int) / nurbsSsiCRealOfInt 16384 ≤ y) :
    nurbsSsiCRealOfInt (((a * b) / 16384 : Nat) : Int) / nurbsSsiCRealOfInt 16384 ≤ x * y := by
  have hS : (0 : CReal) < nurbsSsiCRealOfInt 16384 := nki_ofI_pos (by decide)
  have hSNe : nurbsSsiCRealOfInt 16384 ≠ 0 := hS.2.symm
  have h1 := nki_div_le_div hS (nki_nat_div_le (a * b))
  have hEq : nurbsSsiCRealOfInt ((a * b : Nat) : Int) / nurbsSsiCRealOfInt 16384 /
      nurbsSsiCRealOfInt 16384 =
      (nurbsSsiCRealOfInt (a : Int) / nurbsSsiCRealOfInt 16384) *
      (nurbsSsiCRealOfInt (b : Int) / nurbsSsiCRealOfInt 16384) := by
    rw [Int.natCast_mul, nki_ofI_mul]; grind
  rw [hEq] at h1
  have ha0 : (0 : CReal) ≤ nurbsSsiCRealOfInt (a : Int) / nurbsSsiCRealOfInt 16384 :=
    nki_le_div_of_mul_le hS (by rw [CReal.zero_mul]; exact nki_ofI_le (Int.natCast_nonneg a))
  have hb0 : (0 : CReal) ≤ nurbsSsiCRealOfInt (b : Int) / nurbsSsiCRealOfInt 16384 :=
    nki_le_div_of_mul_le hS (by rw [CReal.zero_mul]; exact nki_ofI_le (Int.natCast_nonneg b))
  exact CReal.le_trans h1 (nki_mul_le_mul ha0 hb0 hx hy)

private theorem nki_prod_hi {a b : Nat} {x y : CReal}
    (hx0 : (0 : CReal) ≤ x) (hy0 : (0 : CReal) ≤ y)
    (hx : x ≤ nurbsSsiCRealOfInt (a : Int) / nurbsSsiCRealOfInt 16384)
    (hy : y ≤ nurbsSsiCRealOfInt (b : Int) / nurbsSsiCRealOfInt 16384) :
    x * y ≤
      nurbsSsiCRealOfInt (((a * b + 16383) / 16384 : Nat) : Int) / nurbsSsiCRealOfInt 16384 := by
  have hS : (0 : CReal) < nurbsSsiCRealOfInt 16384 := nki_ofI_pos (by decide)
  have hSNe : nurbsSsiCRealOfInt 16384 ≠ 0 := hS.2.symm
  have h1 := nki_div_le_div hS (nki_le_nat_ceil_div (a * b))
  have hEq : nurbsSsiCRealOfInt ((a * b : Nat) : Int) / nurbsSsiCRealOfInt 16384 /
      nurbsSsiCRealOfInt 16384 =
      (nurbsSsiCRealOfInt (a : Int) / nurbsSsiCRealOfInt 16384) *
      (nurbsSsiCRealOfInt (b : Int) / nurbsSsiCRealOfInt 16384) := by
    rw [Int.natCast_mul, nki_ofI_mul]; grind
  rw [hEq] at h1
  exact CReal.le_trans (nki_mul_le_mul hx0 hy0 hx hy) h1

private theorem nki_bernBound_sound {d i : Nat} (hd : d ≤ 3) (hi : i ≤ d)
    {loS hiS : Int} (hlo0 : 0 ≤ loS) (hlohi : loS ≤ hiS) (hhiS : hiS ≤ nurbsSsiBernScale)
    {u : CReal} (huLo : nurbsSsiCRealOfInt loS / nurbsSsiCRealOfInt 16384 ≤ u)
    (huHi : u ≤ nurbsSsiCRealOfInt hiS / nurbsSsiCRealOfInt 16384) :
    0 ≤ nurbsSsiBernBound d i loS hiS false ∧
    nurbsSsiCRealOfInt (nurbsSsiBernBound d i loS hiS false) / nurbsSsiCRealOfInt 16384 ≤
      nurbsSsiBernstein d i u ∧
    nurbsSsiBernstein d i u ≤
      nurbsSsiCRealOfInt (nurbsSsiBernBound d i loS hiS true) / nurbsSsiCRealOfInt 16384 := by
  have hS : (0 : CReal) < nurbsSsiCRealOfInt 16384 := nki_ofI_pos (by decide)
  have hSNe : nurbsSsiCRealOfInt 16384 ≠ 0 := hS.2.symm
  have huloEq : ((loS.toNat : Int)) = loS := Int.toNat_of_nonneg hlo0
  have huhiEq : ((hiS.toNat : Int)) = hiS := Int.toNat_of_nonneg (by omega)
  have hS16 : nurbsSsiBernScale = 16384 := rfl
  have hslEq : (((16384 - hiS).toNat : Int)) = 16384 - hiS :=
    Int.toNat_of_nonneg (by rw [hS16] at hhiS; omega)
  have hshEq : (((16384 - loS).toNat : Int)) = 16384 - loS :=
    Int.toNat_of_nonneg (by rw [hS16] at hhiS; omega)
  have huLoNn : (0 : CReal) ≤ nurbsSsiCRealOfInt loS / nurbsSsiCRealOfInt 16384 :=
    nki_le_div_of_mul_le hS (by rw [CReal.zero_mul]; exact nki_ofI_le hlo0)
  have hsLoNn : (0 : CReal) ≤ nurbsSsiCRealOfInt (16384 - hiS) / nurbsSsiCRealOfInt 16384 :=
    nki_le_div_of_mul_le hS
      (by rw [CReal.zero_mul]; exact nki_ofI_le (a := 0) (by rw [hS16] at hhiS; omega))
  have hsLo : nurbsSsiCRealOfInt (16384 - hiS) / nurbsSsiCRealOfInt 16384 ≤ 1 - u := by
    have h1 : nurbsSsiCRealOfInt (16384 - hiS) / nurbsSsiCRealOfInt 16384 =
        1 - nurbsSsiCRealOfInt hiS / nurbsSsiCRealOfInt 16384 := by rw [nki_ofI_sub]; grind
    rw [h1]; exact nki_sub_le_sub (CReal.le_refl 1) huHi
  have hsHi : 1 - u ≤ nurbsSsiCRealOfInt (16384 - loS) / nurbsSsiCRealOfInt 16384 := by
    have h1 : nurbsSsiCRealOfInt (16384 - loS) / nurbsSsiCRealOfInt 16384 =
        1 - nurbsSsiCRealOfInt loS / nurbsSsiCRealOfInt 16384 := by rw [nki_ofI_sub]; grind
    rw [h1]; exact nki_sub_le_sub (CReal.le_refl 1) huLo
  have hu0 : (0 : CReal) ≤ u := CReal.le_trans huLoNn huLo
  have hs0 : (0 : CReal) ≤ 1 - u := CReal.le_trans hsLoNn hsLo
  have hmulK (k n : Nat) (x : CReal)
      (h : nurbsSsiCRealOfInt (n : Int) / nurbsSsiCRealOfInt 16384 ≤ x) :
      nurbsSsiCRealOfInt ((k * n : Nat) : Int) / nurbsSsiCRealOfInt 16384 ≤
      nurbsSsiCRealOfInt (k : Int) * x := by
    have hm := CReal.mul_le_mul_of_nonneg_left h (nki_ofI_le (Int.natCast_nonneg k))
    have hL : nurbsSsiCRealOfInt ((k * n : Nat) : Int) / nurbsSsiCRealOfInt 16384 =
        nurbsSsiCRealOfInt (k : Int) *
          (nurbsSsiCRealOfInt (n : Int) / nurbsSsiCRealOfInt 16384) := by
      rw [Int.natCast_mul, nki_ofI_mul]; grind
    rwa [hL]
  have hmulKHi (k n : Nat) (x : CReal)
      (h : x ≤ nurbsSsiCRealOfInt (n : Int) / nurbsSsiCRealOfInt 16384) :
      nurbsSsiCRealOfInt (k : Int) * x ≤
      nurbsSsiCRealOfInt ((k * n : Nat) : Int) / nurbsSsiCRealOfInt 16384 := by
    have hm := CReal.mul_le_mul_of_nonneg_left h (nki_ofI_le (Int.natCast_nonneg k))
    have hR : nurbsSsiCRealOfInt ((k * n : Nat) : Int) / nurbsSsiCRealOfInt 16384 =
        nurbsSsiCRealOfInt (k : Int) *
          (nurbsSsiCRealOfInt (n : Int) / nurbsSsiCRealOfInt 16384) := by
      rw [Int.natCast_mul, nki_ofI_mul]; grind
    rwa [hR]
  have hdC : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hdC with rfl | rfl | rfl | rfl
  · have hi0 : i = 0 := by omega
    subst hi0
    have hB : nurbsSsiBernstein 0 0 u = 1 := by
      unfold nurbsSsiBernstein binomNat nurbsSsiCPow; change (1 : CReal) * 1 * 1 = 1; grind
    rw [hB]; unfold nurbsSsiBernBound nurbsSsiBernScale; simp only [↓reduceIte]
    have h1 : nurbsSsiCRealOfInt 16384 / nurbsSsiCRealOfInt 16384 = 1 := by grind
    rw [h1]; exact ⟨by decide, CReal.le_refl 1, CReal.le_refl 1⟩
  · have hiC : i = 0 ∨ i = 1 := by omega
    rcases hiC with rfl | rfl
    · have hB : nurbsSsiBernstein 1 0 u = 1 - u := by
        unfold nurbsSsiBernstein binomNat nurbsSsiCPow
        change (1 : CReal) * 1 * ((1 - u) * 1) = 1 - u; grind
      rw [hB]; unfold nurbsSsiBernBound nurbsSsiBernScale
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true, hslEq, hshEq]
      exact ⟨by rw [hS16] at hhiS; omega, hsLo, hsHi⟩
    · have hB : nurbsSsiBernstein 1 1 u = u := by
        unfold nurbsSsiBernstein binomNat nurbsSsiCPow; change (1 : CReal) * (u * 1) * 1 = u; grind
      rw [hB]; unfold nurbsSsiBernBound nurbsSsiBernScale
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true, huloEq, huhiEq,
        show (1 : Nat) ≠ 0 by decide]
      exact ⟨hlo0, huLo, huHi⟩
  · have hiC : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hiC with rfl | rfl | rfl
    · have hB : nurbsSsiBernstein 2 0 u = (1 - u) * (1 - u) := by
        unfold nurbsSsiBernstein binomNat nurbsSsiCPow
        change (1 : CReal) * 1 * ((1 - u) * ((1 - u) * 1)) = _; grind
      rw [hB]; unfold nurbsSsiBernBound nurbsSsiBernScale
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true]
      exact ⟨Int.natCast_nonneg _,
        nki_prod_lo (by rw [hslEq]; exact hsLo) (by rw [hslEq]; exact hsLo),
        nki_prod_hi hs0 hs0 (by rw [hshEq]; exact hsHi) (by rw [hshEq]; exact hsHi)⟩
    · have hB : nurbsSsiBernstein 2 1 u = nurbsSsiCRealOfInt 2 * (u * (1 - u)) := by
        unfold nurbsSsiBernstein binomNat nurbsSsiCPow
        change (2 : CReal) * (u * 1) * ((1 - u) * 1) = (2 : CReal) * (u * (1 - u)); grind
      rw [hB]; unfold nurbsSsiBernBound nurbsSsiBernScale
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        show (1 : Nat) ≠ 0 by decide]
      exact ⟨Int.natCast_nonneg _,
        hmulK 2 _ _ (nki_prod_lo (by rw [huloEq]; exact huLo) (by rw [hslEq]; exact hsLo)),
        hmulKHi 2 _ _
          (nki_prod_hi hu0 hs0 (by rw [huhiEq]; exact huHi) (by rw [hshEq]; exact hsHi))⟩
    · have hB : nurbsSsiBernstein 2 2 u = u * u := by
        unfold nurbsSsiBernstein binomNat nurbsSsiCPow
        change (1 : CReal) * (u * (u * 1)) * 1 = u * u; grind
      rw [hB]; unfold nurbsSsiBernBound nurbsSsiBernScale
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]
      exact ⟨Int.natCast_nonneg _,
        nki_prod_lo (by rw [huloEq]; exact huLo) (by rw [huloEq]; exact huLo),
        nki_prod_hi hu0 hu0 (by rw [huhiEq]; exact huHi) (by rw [huhiEq]; exact huHi)⟩
  · have hiC : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hiC with rfl | rfl | rfl | rfl
    · have hB : nurbsSsiBernstein 3 0 u = (1 - u) * (1 - u) * (1 - u) := by
        unfold nurbsSsiBernstein binomNat nurbsSsiCPow
        change (1 : CReal) * 1 * ((1 - u) * ((1 - u) * ((1 - u) * 1))) = _; grind
      rw [hB]; unfold nurbsSsiBernBound nurbsSsiBernScale
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true, Nat.add_zero]
      exact ⟨Int.natCast_nonneg _,
        nki_prod_lo (nki_prod_lo (by rw [hslEq]; exact hsLo) (by rw [hslEq]; exact hsLo))
          (by rw [hslEq]; exact hsLo),
        nki_prod_hi (nki_mul_nonneg hs0 hs0) hs0
          (nki_prod_hi hs0 hs0 (by rw [hshEq]; exact hsHi) (by rw [hshEq]; exact hsHi))
          (by rw [hshEq]; exact hsHi)⟩
    · have hB : nurbsSsiBernstein 3 1 u = nurbsSsiCRealOfInt 3 * (u * ((1 - u) * (1 - u))) := by
        unfold nurbsSsiBernstein binomNat nurbsSsiCPow
        change (3 : CReal) * (u * 1) * ((1 - u) * ((1 - u) * 1)) = (3 : CReal) * _; grind
      rw [hB]; unfold nurbsSsiBernBound nurbsSsiBernScale
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true, Nat.add_zero,
        show (1 : Nat) ≠ 0 by decide]
      exact ⟨Int.natCast_nonneg _,
        hmulK 3 _ _ (nki_prod_lo (by rw [huloEq]; exact huLo)
          (nki_prod_lo (by rw [hslEq]; exact hsLo) (by rw [hslEq]; exact hsLo))),
        hmulKHi 3 _ _ (nki_prod_hi hu0 (nki_mul_nonneg hs0 hs0) (by rw [huhiEq]; exact huHi)
          (nki_prod_hi hs0 hs0 (by rw [hshEq]; exact hsHi) (by rw [hshEq]; exact hsHi)))⟩
    · have hB : nurbsSsiBernstein 3 2 u = nurbsSsiCRealOfInt 3 * (u * u * (1 - u)) := by
        unfold nurbsSsiBernstein binomNat nurbsSsiCPow
        change (3 : CReal) * (u * (u * 1)) * ((1 - u) * 1) = (3 : CReal) * _; grind
      rw [hB]; unfold nurbsSsiBernBound nurbsSsiBernScale
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true, Nat.add_zero,
        show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]
      exact ⟨Int.natCast_nonneg _,
        hmulK 3 _ _
          (nki_prod_lo (nki_prod_lo (by rw [huloEq]; exact huLo) (by rw [huloEq]; exact huLo))
            (by rw [hslEq]; exact hsLo)),
        hmulKHi 3 _ _ (nki_prod_hi (nki_mul_nonneg hu0 hu0) hs0
          (nki_prod_hi hu0 hu0 (by rw [huhiEq]; exact huHi) (by rw [huhiEq]; exact huHi))
          (by rw [hshEq]; exact hsHi))⟩
    · have hB : nurbsSsiBernstein 3 3 u = u * u * u := by
        unfold nurbsSsiBernstein binomNat nurbsSsiCPow
        change (1 : CReal) * (u * (u * (u * 1))) * 1 = _; grind
      rw [hB]; unfold nurbsSsiBernBound nurbsSsiBernScale
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true, Nat.add_zero,
        show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide]
      exact ⟨Int.natCast_nonneg _,
        nki_prod_lo (nki_prod_lo (by rw [huloEq]; exact huLo) (by rw [huloEq]; exact huLo))
          (by rw [huloEq]; exact huLo),
        nki_prod_hi (nki_mul_nonneg hu0 hu0) hu0
          (nki_prod_hi hu0 hu0 (by rw [huhiEq]; exact huHi) (by rw [huhiEq]; exact huHi))
          (by rw [huhiEq]; exact huHi)⟩

private theorem nki_foldl_add_shift {α : Type} (xs : List α) (f : α → Int) (init : Int) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f a), ih (f a), Int.add_assoc]

private theorem nki_foldl_range_eq_sumUpTo (n : Nat) (f : Nat → Int) :
    nurbsSsiCRealOfInt ((List.range (n + 1)).foldl (fun acc k => acc + f k) 0) =
    sumUpTo (fun k => nurbsSsiCRealOfInt (f k)) n := by
  induction n with
  | zero => simp [List.range_succ, sumUpTo]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      nki_ofI_add, ih, sumUpTo]

private theorem nki_foldl_patchIndices_eq_sumUpTo (du dv : Nat) (f : Nat → Nat → Int) :
    nurbsSsiCRealOfInt ((nurbsSsiPatchIndices du dv).foldl (fun acc (i, j) => acc + f i j) 0) =
    sumUpTo (fun i => sumUpTo (fun j => nurbsSsiCRealOfInt (f i j)) dv) du := by
  have hflat (l : List Nat) :
      (l.flatMap fun i => (List.range (dv + 1)).map fun j => (i, j)).foldl
        (fun acc (i, j) => acc + f i j) 0 =
      l.foldl (fun acc i => acc + (List.range (dv + 1)).foldl (fun a j => a + f i j) 0) 0 := by
    induction l with
    | nil => rfl
    | cons i tl ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_map, List.foldl_cons,
        Int.zero_add]
      have h1 := nki_foldl_add_shift
        (tl.flatMap fun i => (List.range (dv + 1)).map fun j => (i, j))
        (fun (x : Nat × Nat) => f x.1 x.2)
        ((List.range (dv + 1)).foldl (fun a j => a + f i j) 0)
      have h2 := nki_foldl_add_shift tl
        (fun i => (List.range (dv + 1)).foldl (fun a j => a + f i j) 0)
        ((List.range (dv + 1)).foldl (fun a j => a + f i j) 0)
      rw [h1, h2]; exact congrArg (_ + ·) ih
  unfold nurbsSsiPatchIndices
  rw [hflat, nki_foldl_range_eq_sumUpTo]
  clear hflat
  induction du with
  | zero => simp only [sumUpTo]; exact nki_foldl_range_eq_sumUpTo dv (f 0)
  | succ k ih =>
    simp only [sumUpTo]; rw [ih, nki_foldl_range_eq_sumUpTo dv (f (k + 1))]

private theorem nki_sumUpTo_congr (n : Nat) {f g : Nat → CReal}
    (h : ∀ k, k ≤ n → f k = g k) : sumUpTo f n = sumUpTo g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumUpTo]
    rw [ih fun j hj => h j (Nat.le_succ_of_le hj), h (k + 1) (Nat.le_refl _)]

private theorem nki_sumUpTo_le (n : Nat) {f g : Nat → CReal}
    (h : ∀ k, k ≤ n → f k ≤ g k) : sumUpTo f n ≤ sumUpTo g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumUpTo]
    exact nki_add_le (ih fun j hj => h j (Nat.le_succ_of_le hj)) (h (k + 1) (Nat.le_refl _))

private theorem nki_sumUpTo_div (n : Nat) (f : Nat → CReal) (c : CReal) :
    sumUpTo f n / c = sumUpTo (fun k => f k / c) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumUpTo]; rw [← ih]; grind

private theorem nki_sumUpTo_mul_left (n : Nat) (c : CReal) (f : Nat → CReal) :
    c * sumUpTo f n = sumUpTo (fun k => c * f k) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumUpTo, CReal.mul_add, ih]

private theorem nki_patchValIv_sound {p : NurbsSsiPatchModel} {cb wb : Int}
    (hp : NurbsSsiPatchValid p cb wb) {uLoS uHiS vLoS vHiS : Int}
    (hu0 : 0 ≤ uLoS) (hu12 : uLoS ≤ uHiS) (hu2 : uHiS ≤ nurbsSsiBernScale)
    (hv0 : 0 ≤ vLoS) (hv12 : vLoS ≤ vHiS) (hv2 : vHiS ≤ nurbsSsiBernScale)
    {u v : CReal}
    (huLo : nurbsSsiCRealOfInt uLoS / nurbsSsiCRealOfInt 16384 ≤ u)
    (huHi : u ≤ nurbsSsiCRealOfInt uHiS / nurbsSsiCRealOfInt 16384)
    (hvLo : nurbsSsiCRealOfInt vLoS / nurbsSsiCRealOfInt 16384 ≤ v)
    (hvHi : v ≤ nurbsSsiCRealOfInt vHiS / nurbsSsiCRealOfInt 16384)
    (mode comp : Nat) (hm : mode ≤ 2) :
    let val :=
      if mode = 0 then nurbsSsiPatchHomog p comp u v
      else if mode = 1 then nurbsSsiPatchDuHomog p comp u v
      else nurbsSsiPatchDvHomog p comp u v
    nurbsSsiCRealOfInt (nurbsSsiPatchValIv p uLoS uHiS vLoS vHiS mode comp false) /
      nurbsSsiCRealOfInt 16384 ≤ val ∧
    val ≤ nurbsSsiCRealOfInt (nurbsSsiPatchValIv p uLoS uHiS vLoS vHiS mode comp true) /
      nurbsSsiCRealOfInt 16384 := by
  have hS : (0 : CReal) < nurbsSsiCRealOfInt 16384 := nki_ofI_pos (by decide)
  have hSNe : nurbsSsiCRealOfInt 16384 ≠ 0 := hS.2.symm
  let buDeg := if mode = 1 then p.degU - 1 else p.degU
  let bvDeg := if mode = 2 then p.degV - 1 else p.degV
  let mult : Int := if mode = 1 then (p.degU : Int) else if mode = 2 then (p.degV : Int) else 1
  have hbu3 : buDeg ≤ 3 := by dsimp [buDeg]; have := hp.2.2.1; split <;> omega
  have hbv3 : bvDeg ≤ 3 := by dsimp [bvDeg]; have := hp.2.2.2.2.1; split <;> omega
  have hTerm (i j : Nat) (hi : i ≤ buDeg) (hj : j ≤ bvDeg) :
      let buLo := (nurbsSsiBernBound buDeg i uLoS uHiS false).toNat
      let buHi := (nurbsSsiBernBound buDeg i uLoS uHiS true).toNat
      let bvLo := (nurbsSsiBernBound bvDeg j vLoS vHiS false).toNat
      let bvHi := (nurbsSsiBernBound bvDeg j vLoS vHiS true).toNat
      let bLo : Int := ((buLo * bvLo) / 16384 : Nat)
      let bHi : Int := ((buHi * bvHi + 16383) / 16384 : Nat)
      let idx0 := i * 4 + j
      let v0 := nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl idx0) comp
      let coeff :=
        if mode = 0 then v0
        else
          let idx1 := if mode = 1 then idx0 + 4 else idx0 + 1
          mult * (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl idx1) comp - v0)
      nurbsSsiCRealOfInt (if 0 ≤ coeff then coeff * bLo else coeff * bHi) /
        nurbsSsiCRealOfInt 16384 ≤
      nurbsSsiBernstein buDeg i u * nurbsSsiBernstein bvDeg j v * nurbsSsiCRealOfInt coeff ∧
      nurbsSsiBernstein buDeg i u * nurbsSsiBernstein bvDeg j v * nurbsSsiCRealOfInt coeff ≤
      nurbsSsiCRealOfInt (if 0 ≤ coeff then coeff * bHi else coeff * bLo) /
        nurbsSsiCRealOfInt 16384 := by
    dsimp only
    have hbu := nki_bernBound_sound hbu3 hi hu0 hu12 hu2 huLo huHi
    have hbv := nki_bernBound_sound hbv3 hj hv0 hv12 hv2 hvLo hvHi
    have hbuLoEq : ((nurbsSsiBernBound buDeg i uLoS uHiS false).toNat : Int) =
        nurbsSsiBernBound buDeg i uLoS uHiS false := Int.toNat_of_nonneg hbu.1
    have hbvLoEq : ((nurbsSsiBernBound bvDeg j vLoS vHiS false).toNat : Int) =
        nurbsSsiBernBound bvDeg j vLoS vHiS false := Int.toNat_of_nonneg hbv.1
    have hnnOfDiv {a b : Int} (h0 : 0 ≤ a)
        (hle : nurbsSsiCRealOfInt a / nurbsSsiCRealOfInt 16384 ≤
               nurbsSsiCRealOfInt b / nurbsSsiCRealOfInt 16384) : 0 ≤ b := by
      have hm := CReal.mul_le_mul_of_nonneg_right hle hS.1
      have hL : nurbsSsiCRealOfInt a / nurbsSsiCRealOfInt 16384 * nurbsSsiCRealOfInt 16384 =
          nurbsSsiCRealOfInt a := by grind
      have hR : nurbsSsiCRealOfInt b / nurbsSsiCRealOfInt 16384 * nurbsSsiCRealOfInt 16384 =
          nurbsSsiCRealOfInt b := by grind
      rw [hL, hR, nki_ofI_le_iff] at hm; omega
    have hbuHiEq : ((nurbsSsiBernBound buDeg i uLoS uHiS true).toNat : Int) =
        nurbsSsiBernBound buDeg i uLoS uHiS true :=
      Int.toNat_of_nonneg (hnnOfDiv hbu.1 (CReal.le_trans hbu.2.1 hbu.2.2))
    have hbvHiEq : ((nurbsSsiBernBound bvDeg j vLoS vHiS true).toNat : Int) =
        nurbsSsiBernBound bvDeg j vLoS vHiS true :=
      Int.toNat_of_nonneg (hnnOfDiv hbv.1 (CReal.le_trans hbv.2.1 hbv.2.2))
    have hbu0 : (0 : CReal) ≤ nurbsSsiBernstein buDeg i u :=
      CReal.le_trans
        (nki_le_div_of_mul_le hS (by rw [CReal.zero_mul]; exact nki_ofI_le hbu.1)) hbu.2.1
    have hbv0 : (0 : CReal) ≤ nurbsSsiBernstein bvDeg j v :=
      CReal.le_trans
        (nki_le_div_of_mul_le hS (by rw [CReal.zero_mul]; exact nki_ofI_le hbv.1)) hbv.2.1
    have hbLoLe := nki_prod_lo (hbuLoEq ▸ hbu.2.1) (hbvLoEq ▸ hbv.2.1)
    have hbHiGe := nki_prod_hi hbu0 hbv0 (hbuHiEq ▸ hbu.2.2) (hbvHiEq ▸ hbv.2.2)
    let coeff : Int :=
      if mode = 0 then nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp
      else mult * (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl
        (if mode = 1 then i * 4 + j + 4 else i * 4 + j + 1)) comp -
        nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)
    change nurbsSsiCRealOfInt (if 0 ≤ coeff then coeff * _ else coeff * _) / _ ≤
        nurbsSsiBernstein buDeg i u * nurbsSsiBernstein bvDeg j v * nurbsSsiCRealOfInt coeff ∧
        nurbsSsiBernstein buDeg i u * nurbsSsiBernstein bvDeg j v * nurbsSsiCRealOfInt coeff ≤
        nurbsSsiCRealOfInt (if 0 ≤ coeff then coeff * _ else coeff * _) / _
    by_cases hc : 0 ≤ coeff
    · simp only [hc, ↓reduceIte, nki_ofI_mul]
      have hcn : (0 : CReal) ≤ nurbsSsiCRealOfInt coeff := nki_ofI_le hc
      have h1 := CReal.mul_le_mul_of_nonneg_right hbLoLe hcn
      have h2 := CReal.mul_le_mul_of_nonneg_right hbHiGe hcn
      have hEq (z : CReal) : z / nurbsSsiCRealOfInt 16384 * nurbsSsiCRealOfInt coeff =
          nurbsSsiCRealOfInt coeff * z / nurbsSsiCRealOfInt 16384 := by grind
      rw [hEq] at h1; rw [hEq] at h2
      exact ⟨h1, h2⟩
    · simp only [hc, ↓reduceIte, nki_ofI_mul]
      have hcn : (0 : CReal) ≤ -nurbsSsiCRealOfInt coeff := by
        rw [← nki_ofI_neg]; exact nki_ofI_le (a := 0) (by omega)
      have h1 := CReal.neg_le_neg (CReal.mul_le_mul_of_nonneg_right hbHiGe hcn)
      have h2 := CReal.neg_le_neg (CReal.mul_le_mul_of_nonneg_right hbLoLe hcn)
      have hEqL (z : CReal) : -(z / nurbsSsiCRealOfInt 16384 * -nurbsSsiCRealOfInt coeff) =
          nurbsSsiCRealOfInt coeff * z / nurbsSsiCRealOfInt 16384 := by grind
      have hEqR :
          -(nurbsSsiBernstein buDeg i u * nurbsSsiBernstein bvDeg j v * -nurbsSsiCRealOfInt coeff) =
          nurbsSsiBernstein buDeg i u * nurbsSsiBernstein bvDeg j v *
            nurbsSsiCRealOfInt coeff := by
        grind
      rw [hEqL, hEqR] at h1; rw [hEqL, hEqR] at h2
      exact ⟨h1, h2⟩
  have hValEq :
      (if mode = 0 then nurbsSsiPatchHomog p comp u v
       else if mode = 1 then nurbsSsiPatchDuHomog p comp u v
       else nurbsSsiPatchDvHomog p comp u v) =
      sumUpTo (fun i => sumUpTo (fun j =>
        nurbsSsiBernstein buDeg i u * nurbsSsiBernstein bvDeg j v * nurbsSsiCRealOfInt (
          if mode = 0 then nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp
          else mult * (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl
            (if mode = 1 then i * 4 + j + 4 else i * 4 + j + 1)) comp -
            nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp))) bvDeg) buDeg := by
    have hmC : mode = 0 ∨ mode = 1 ∨ mode = 2 := by omega
    rcases hmC with rfl | rfl | rfl
    · unfold nurbsSsiPatchHomog; simp [buDeg, bvDeg]
    · unfold nurbsSsiPatchDuHomog
      simp only [buDeg, bvDeg, mult, ↓reduceIte, show (1 : Nat) ≠ 0 by decide,
        show (1 : Nat) ≠ 2 by decide]
      rw [nki_sumUpTo_mul_left]
      refine nki_sumUpTo_congr (p.degU - 1) fun i _ => ?_
      rw [nki_sumUpTo_mul_left]
      refine nki_sumUpTo_congr p.degV fun j _ => ?_
      rw [nki_ofI_mul, show i * 4 + j + 4 = (i + 1) * 4 + j by omega]; grind
    · unfold nurbsSsiPatchDvHomog
      simp only [buDeg, bvDeg, mult, ↓reduceIte, show (2 : Nat) ≠ 0 by decide,
        show (2 : Nat) ≠ 1 by decide]
      rw [nki_sumUpTo_mul_left]
      refine nki_sumUpTo_congr p.degU fun i _ => ?_
      rw [nki_sumUpTo_mul_left]
      refine nki_sumUpTo_congr (p.degV - 1) fun j _ => ?_
      rw [nki_ofI_mul]; grind
  dsimp only; rw [hValEq]
  unfold nurbsSsiPatchValIv
  dsimp only
  simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hFoldLo := nki_foldl_patchIndices_eq_sumUpTo buDeg bvDeg (fun i j =>
    let buLo := (nurbsSsiBernBound buDeg i uLoS uHiS false).toNat
    let buHi := (nurbsSsiBernBound buDeg i uLoS uHiS true).toNat
    let bvLo := (nurbsSsiBernBound bvDeg j vLoS vHiS false).toNat
    let bvHi := (nurbsSsiBernBound bvDeg j vLoS vHiS true).toNat
    let bLo : Int := ((buLo * bvLo) / 16384 : Nat)
    let bHi : Int := ((buHi * bvHi + 16383) / 16384 : Nat)
    let idx0 := i * 4 + j
    let v0 := nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl idx0) comp
    let coeff :=
      if mode = 0 then v0
      else
        let idx1 := if mode = 1 then idx0 + 4 else idx0 + 1
        mult * (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl idx1) comp - v0)
    if 0 ≤ coeff then coeff * bLo else coeff * bHi)
  have hFoldHi := nki_foldl_patchIndices_eq_sumUpTo buDeg bvDeg (fun i j =>
    let buLo := (nurbsSsiBernBound buDeg i uLoS uHiS false).toNat
    let buHi := (nurbsSsiBernBound buDeg i uLoS uHiS true).toNat
    let bvLo := (nurbsSsiBernBound bvDeg j vLoS vHiS false).toNat
    let bvHi := (nurbsSsiBernBound bvDeg j vLoS vHiS true).toNat
    let bLo : Int := ((buLo * bvLo) / 16384 : Nat)
    let bHi : Int := ((buHi * bvHi + 16383) / 16384 : Nat)
    let idx0 := i * 4 + j
    let v0 := nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl idx0) comp
    let coeff :=
      if mode = 0 then v0
      else
        let idx1 := if mode = 1 then idx0 + 4 else idx0 + 1
        mult * (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl idx1) comp - v0)
    if 0 ≤ coeff then coeff * bHi else coeff * bLo)
  change nurbsSsiCRealOfInt ((nurbsSsiPatchIndices buDeg bvDeg).foldl _ 0) / _ ≤ _ ∧
    _ ≤ nurbsSsiCRealOfInt ((nurbsSsiPatchIndices buDeg bvDeg).foldl _ 0) / _
  rw [hFoldLo, hFoldHi, nki_sumUpTo_div, nki_sumUpTo_div]
  constructor
  · refine nki_sumUpTo_le buDeg fun i hi => ?_
    rw [nki_sumUpTo_div]; exact nki_sumUpTo_le bvDeg fun j hj => (hTerm i j hi hj).1
  · refine nki_sumUpTo_le buDeg fun i hi => ?_
    rw [nki_sumUpTo_div]; exact nki_sumUpTo_le bvDeg fun j hj => (hTerm i j hi hj).2

private theorem nki_scale_range {boxDen a b : Int} (hbdPos : 0 < boxDen)
    (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ boxDen) {x : CReal}
    (hx1 : nurbsSsiCRealOfInt a / nurbsSsiCRealOfInt boxDen ≤ x)
    (hx2 : x ≤ nurbsSsiCRealOfInt b / nurbsSsiCRealOfInt boxDen) :
    0 ≤ nurbsSsiFloorDiv (a * nurbsSsiBernScale) boxDen.toNat ∧
    nurbsSsiFloorDiv (a * nurbsSsiBernScale) boxDen.toNat ≤
      nurbsSsiCeilDiv (b * nurbsSsiBernScale) boxDen.toNat ∧
    nurbsSsiCeilDiv (b * nurbsSsiBernScale) boxDen.toNat ≤ nurbsSsiBernScale ∧
    nurbsSsiCRealOfInt (nurbsSsiFloorDiv (a * nurbsSsiBernScale) boxDen.toNat) /
      nurbsSsiCRealOfInt 16384 ≤ x ∧
    x ≤ nurbsSsiCRealOfInt (nurbsSsiCeilDiv (b * nurbsSsiBernScale) boxDen.toNat) /
      nurbsSsiCRealOfInt 16384 := by
  unfold nurbsSsiBernScale at *
  have hS : (0 : CReal) < nurbsSsiCRealOfInt 16384 := nki_ofI_pos (by decide)
  have hbdC : (0 : CReal) < nurbsSsiCRealOfInt boxDen := nki_ofI_pos hbdPos
  have hSNe : nurbsSsiCRealOfInt 16384 ≠ 0 := hS.2.symm
  have hbdNe : nurbsSsiCRealOfInt boxDen ≠ 0 := hbdC.2.symm
  have hbdEq : (boxDen.toNat : Int) = boxDen := Int.toNat_of_nonneg (by omega)
  have hf := nurbsSsi_floorDiv_spec (v := a * 16384) (d := boxDen.toNat) (by omega)
  have hc := nurbsSsi_ceilDiv_spec (v := b * 16384) (d := boxDen.toNat) (by omega)
  rw [hbdEq] at hf hc
  have hfl0 : 0 ≤ nurbsSsiFloorDiv (a * 16384) boxDen.toNat := by
    refine Classical.byContradiction fun hlt => ?_
    have hle1 : nurbsSsiFloorDiv (a * 16384) boxDen.toNat + 1 ≤ 0 := by omega
    have hm := Int.mul_le_mul_of_nonneg_right hle1 (Int.le_of_lt hbdPos)
    rw [Int.zero_mul] at hm; omega
  have hflLe : nurbsSsiFloorDiv (a * 16384) boxDen.toNat ≤
      nurbsSsiCeilDiv (b * 16384) boxDen.toNat := by
    refine Classical.byContradiction fun hgt => ?_
    have hlt : nurbsSsiCeilDiv (b * 16384) boxDen.toNat <
        nurbsSsiFloorDiv (a * 16384) boxDen.toNat := by omega
    have hm := Int.mul_lt_mul_of_pos_right hlt hbdPos; omega
  have hchS : nurbsSsiCeilDiv (b * 16384) boxDen.toNat ≤ 16384 := by
    refine Classical.byContradiction fun hgt => ?_
    have h2 : (16384 : Int) ≤ nurbsSsiCeilDiv (b * 16384) boxDen.toNat - 1 := by omega
    have h3 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hbdPos)
    have h4 := Int.mul_le_mul_of_nonneg_right hb (by decide : (0 : Int) ≤ 16384)
    rw [Int.mul_comm] at h4; omega
  have hloC : nurbsSsiCRealOfInt (nurbsSsiFloorDiv (a * 16384) boxDen.toNat) /
      nurbsSsiCRealOfInt 16384 ≤ nurbsSsiCRealOfInt a / nurbsSsiCRealOfInt boxDen := by
    apply nki_div_le_of_le_mul hS
    have hleC := nki_ofI_le hf.1; simp only [nki_ofI_mul] at hleC
    have h1 := nki_div_le_div hbdC hleC
    have hEqL : nurbsSsiCRealOfInt (nurbsSsiFloorDiv (a * 16384) boxDen.toNat) *
        nurbsSsiCRealOfInt boxDen / nurbsSsiCRealOfInt boxDen =
        nurbsSsiCRealOfInt (nurbsSsiFloorDiv (a * 16384) boxDen.toNat) := by grind
    have hEqR : nurbsSsiCRealOfInt a * nurbsSsiCRealOfInt 16384 / nurbsSsiCRealOfInt boxDen =
        nurbsSsiCRealOfInt a / nurbsSsiCRealOfInt boxDen * nurbsSsiCRealOfInt 16384 := by grind
    rwa [hEqL, hEqR] at h1
  have hhiC : nurbsSsiCRealOfInt b / nurbsSsiCRealOfInt boxDen ≤
      nurbsSsiCRealOfInt (nurbsSsiCeilDiv (b * 16384) boxDen.toNat) /
      nurbsSsiCRealOfInt 16384 := by
    apply nki_le_div_of_mul_le hS
    have hleC := nki_ofI_le hc.2; simp only [nki_ofI_mul] at hleC
    have h1 := nki_div_le_div hbdC hleC
    have hEqL : nurbsSsiCRealOfInt b * nurbsSsiCRealOfInt 16384 / nurbsSsiCRealOfInt boxDen =
        nurbsSsiCRealOfInt b / nurbsSsiCRealOfInt boxDen * nurbsSsiCRealOfInt 16384 := by grind
    have hEqR : nurbsSsiCRealOfInt (nurbsSsiCeilDiv (b * 16384) boxDen.toNat) *
        nurbsSsiCRealOfInt boxDen / nurbsSsiCRealOfInt boxDen =
        nurbsSsiCRealOfInt (nurbsSsiCeilDiv (b * 16384) boxDen.toNat) := by grind
    rwa [hEqL, hEqR] at h1
  exact ⟨hfl0, hflLe, hchS, CReal.le_trans hloC hx1, CReal.le_trans hx2 hhiC⟩

/-- Exact residual `F(m)` and Jacobian `J(B)` interval enclosure soundness in `CReal`. -/
public theorem nurbsSsi_rayFIv_sound {ray : NurbsSsiRayModel} {p : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {cb wb : Int}
    (hp : NurbsSsiPatchValid p cb wb) (hin : NurbsSsiRayInputsValid ray box hint)
    (mode axis : Nat) (hm : mode ≤ 3) (hax : axis < 3)
    {u v t : CReal}
    (hu : if mode = 0 then u = nurbsSsiCRealOfInt (nurbsSsiFloorDiv (box.uLo + box.uHi) 2) /
              nurbsSsiCRealOfInt box.boxDen
          else nurbsSsiCRealOfInt box.uLo / nurbsSsiCRealOfInt box.boxDen ≤ u ∧
               u ≤ nurbsSsiCRealOfInt box.uHi / nurbsSsiCRealOfInt box.boxDen)
    (hv : if mode = 0 then v = nurbsSsiCRealOfInt (nurbsSsiFloorDiv (box.vLo + box.vHi) 2) /
              nurbsSsiCRealOfInt box.boxDen
          else nurbsSsiCRealOfInt box.vLo / nurbsSsiCRealOfInt box.boxDen ≤ v ∧
               v ≤ nurbsSsiCRealOfInt box.vHi / nurbsSsiCRealOfInt box.boxDen)
    (ht : if mode = 0 then t = nurbsSsiCRealOfInt (nurbsSsiFloorDiv (box.tLo + box.tHi) 2) /
              nurbsSsiCRealOfInt box.boxDen
          else nurbsSsiCRealOfInt box.tLo / nurbsSsiCRealOfInt box.boxDen ≤ t ∧
               t ≤ nurbsSsiCRealOfInt box.tHi / nurbsSsiCRealOfInt box.boxDen) :
    let val :=
      if mode = 0 then
        let res := nurbsSsiRayResCReal ray p u v t
        if axis = 0 then res.1 else if axis = 1 then res.2.1 else res.2.2
      else
        nurbsSsiRayJacCReal ray p u v t axis (mode - 1)
    nurbsSsiCRealOfInt (nurbsSsiRayFIv ray p box mode axis false) /
      nurbsSsiCRealOfInt 16384 ≤ val ∧
    val ≤ nurbsSsiCRealOfInt (nurbsSsiRayFIv ray p box mode axis true) /
      nurbsSsiCRealOfInt 16384 := by
  rcases hin with ⟨hsr1, _, _, _, _, _, _, _, _, hbd1, _, hu0B, hulhB, huhB, hv0B, hvlhB, hvhB, _⟩
  have hS : (0 : CReal) < nurbsSsiCRealOfInt 16384 := nki_ofI_pos (by decide)
  have hSNe : nurbsSsiCRealOfInt 16384 ≠ 0 := hS.2.symm
  have hbdPos : 0 < box.boxDen := by omega
  have hbdEq : (box.boxDen.toNat : Int) = box.boxDen := Int.toNat_of_nonneg (by omega)
  have hbdC : (0 : CReal) < nurbsSsiCRealOfInt box.boxDen := nki_ofI_pos hbdPos
  have hbdNe : nurbsSsiCRealOfInt box.boxDen ≠ 0 := hbdC.2.symm
  have hsrPos : (0 : CReal) ≤ nurbsSsiCRealOfInt ray.scaleDen := nki_ofI_le (a := 0) (by omega)
  have hmidRange (lo hi : Int) (h0 : 0 ≤ lo) (h1 : lo < hi) (h2 : hi ≤ box.boxDen) :
      0 ≤ nurbsSsiFloorDiv (lo + hi) 2 ∧ nurbsSsiFloorDiv (lo + hi) 2 ≤ box.boxDen := by
    have hf := nurbsSsi_floorDiv_spec (v := lo + hi) (d := 2) (by decide); omega
  let u0 := if mode = 0 then nurbsSsiFloorDiv (box.uLo + box.uHi) 2 else box.uLo
  let u1 := if mode = 0 then u0 else box.uHi
  let v0 := if mode = 0 then nurbsSsiFloorDiv (box.vLo + box.vHi) 2 else box.vLo
  let v1 := if mode = 0 then v0 else box.vHi
  let t0 := if mode = 0 then nurbsSsiFloorDiv (box.tLo + box.tHi) 2 else box.tLo
  let t1 := if mode = 0 then t0 else box.tHi
  have huIn : 0 ≤ u0 ∧ u0 ≤ u1 ∧ u1 ≤ box.boxDen ∧
      nurbsSsiCRealOfInt u0 / nurbsSsiCRealOfInt box.boxDen ≤ u ∧
      u ≤ nurbsSsiCRealOfInt u1 / nurbsSsiCRealOfInt box.boxDen := by
    by_cases h0 : mode = 0
    · simp only [u0, u1, h0, ↓reduceIte] at hu ⊢
      have hm' := hmidRange box.uLo box.uHi hu0B hulhB huhB
      exact ⟨hm'.1, Int.le_refl _, hm'.2, hu ▸ CReal.le_refl _, hu ▸ CReal.le_refl _⟩
    · simp only [u0, u1, h0, ↓reduceIte] at hu ⊢
      exact ⟨hu0B, Int.le_of_lt hulhB, huhB, hu.1, hu.2⟩
  have hvIn : 0 ≤ v0 ∧ v0 ≤ v1 ∧ v1 ≤ box.boxDen ∧
      nurbsSsiCRealOfInt v0 / nurbsSsiCRealOfInt box.boxDen ≤ v ∧
      v ≤ nurbsSsiCRealOfInt v1 / nurbsSsiCRealOfInt box.boxDen := by
    by_cases h0 : mode = 0
    · simp only [v0, v1, h0, ↓reduceIte] at hv ⊢
      have hm' := hmidRange box.vLo box.vHi hv0B hvlhB hvhB
      exact ⟨hm'.1, Int.le_refl _, hm'.2, hv ▸ CReal.le_refl _, hv ▸ CReal.le_refl _⟩
    · simp only [v0, v1, h0, ↓reduceIte] at hv ⊢
      exact ⟨hv0B, Int.le_of_lt hvlhB, hvhB, hv.1, hv.2⟩
  have huSc := nki_scale_range hbdPos huIn.1 huIn.2.1 huIn.2.2.1 huIn.2.2.2.1 huIn.2.2.2.2
  have hvSc := nki_scale_range hbdPos hvIn.1 hvIn.2.1 hvIn.2.2.1 hvIn.2.2.2.1 hvIn.2.2.2.2
  unfold nurbsSsiRayFIv; dsimp only
  by_cases hm3 : mode = 3
  · subst hm3; simp only [↓reduceIte, show (3 : Nat) ≠ 0 by decide]
    have hW := nki_patchValIv_sound hp huSc.1 huSc.2.1 huSc.2.2.1 hvSc.1 hvSc.2.1 hvSc.2.2.1
      huSc.2.2.2.1 huSc.2.2.2.2 hvSc.2.2.2.1 hvSc.2.2.2.2 0 3 (by decide)
    simp only [↓reduceIte] at hW
    have hIv := nurbsSsi_ivMul_sound
      (nki_mul_le_of_div_le hS hW.1) (nki_le_mul_of_le_div hS hW.2)
      (CReal.le_refl (nurbsSsiCRealOfInt (-nurbsSsiRayD ray axis))) (CReal.le_refl _)
    unfold nurbsSsiRayJacCReal
    simp only [show (3 : Nat) - 1 ≠ 0 by decide, show (3 : Nat) - 1 ≠ 1 by decide, ↓reduceIte,
      nki_ofI_neg] at hIv ⊢
    have hEq : nurbsSsiPatchHomog p 3 u v * nurbsSsiCRealOfInt 16384 *
        -nurbsSsiCRealOfInt (nurbsSsiRayD ray axis) / nurbsSsiCRealOfInt 16384 =
        -(nurbsSsiPatchHomog p 3 u v * nurbsSsiCRealOfInt (nurbsSsiRayD ray axis)) := by grind
    exact ⟨by have := nki_div_le_div hS hIv.1; rwa [hEq] at this,
           by have := nki_div_le_div hS hIv.2; rwa [hEq] at this⟩
  · have hm2 : mode ≤ 2 := by omega
    simp only [hm3, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true]
    have hH := nki_patchValIv_sound hp huSc.1 huSc.2.1 huSc.2.2.1 hvSc.1 hvSc.2.1 hvSc.2.2.1
      huSc.2.2.2.1 huSc.2.2.2.2 hvSc.2.2.2.1 hvSc.2.2.2.2 mode axis hm2
    have hW := nki_patchValIv_sound hp huSc.1 huSc.2.1 huSc.2.2.1 hvSc.1 hvSc.2.1 hvSc.2.2.1
      huSc.2.2.2.1 huSc.2.2.2.2 hvSc.2.2.2.1 hvSc.2.2.2.2 mode 3 hm2
    have htIn : nurbsSsiCRealOfInt t0 / nurbsSsiCRealOfInt box.boxDen ≤ t ∧
        t ≤ nurbsSsiCRealOfInt t1 / nurbsSsiCRealOfInt box.boxDen := by
      by_cases h0 : mode = 0
      · simp only [t0, t1, h0, ↓reduceIte] at ht ⊢
        exact ⟨ht ▸ CReal.le_refl _, ht ▸ CReal.le_refl _⟩
      · simp only [t0, t1, h0, ↓reduceIte] at ht ⊢; exact ht
    have hts : nurbsSsiCRealOfInt (nurbsSsiFloorDiv (t0 * nurbsSsiBernScale) box.boxDen.toNat) ≤
        t * nurbsSsiCRealOfInt 16384 ∧
        t * nurbsSsiCRealOfInt 16384 ≤
        nurbsSsiCRealOfInt (nurbsSsiCeilDiv (t1 * nurbsSsiBernScale) box.boxDen.toNat) := by
      have hf := nurbsSsi_floorDiv_spec (v := t0 * nurbsSsiBernScale)
        (d := box.boxDen.toNat) (by omega)
      have hc := nurbsSsi_ceilDiv_spec (v := t1 * nurbsSsiBernScale)
        (d := box.boxDen.toNat) (by omega)
      rw [hbdEq] at hf hc
      have hS16 : nurbsSsiBernScale = 16384 := rfl
      constructor
      · have h1 := CReal.mul_le_mul_of_nonneg_right (nki_mul_le_of_div_le hbdC htIn.1) hS.1
        have h3 := nki_ofI_le hf.1; simp only [nki_ofI_mul, hS16] at h3
        have h4 := CReal.le_trans h3 h1
        have hEq1 : t * nurbsSsiCRealOfInt box.boxDen * nurbsSsiCRealOfInt 16384 =
            (t * nurbsSsiCRealOfInt 16384) * nurbsSsiCRealOfInt box.boxDen := by grind
        rw [hEq1] at h4
        have h5 := nki_div_le_of_le_mul hbdC h4
        have hEq2 : nurbsSsiCRealOfInt (nurbsSsiFloorDiv (t0 * 16384) box.boxDen.toNat) *
            nurbsSsiCRealOfInt box.boxDen / nurbsSsiCRealOfInt box.boxDen =
            nurbsSsiCRealOfInt (nurbsSsiFloorDiv (t0 * 16384) box.boxDen.toNat) := by grind
        rwa [hEq2] at h5
      · have h1 := CReal.mul_le_mul_of_nonneg_right (nki_le_mul_of_le_div hbdC htIn.2) hS.1
        have h3 := nki_ofI_le hc.2; simp only [nki_ofI_mul, hS16] at h3
        have h4 := CReal.le_trans h1 h3
        have hEq1 : t * nurbsSsiCRealOfInt box.boxDen * nurbsSsiCRealOfInt 16384 =
            (t * nurbsSsiCRealOfInt 16384) * nurbsSsiCRealOfInt box.boxDen := by grind
        rw [hEq1] at h4
        have h6 := nki_div_le_div hbdC h4
        have hEqL : (t * nurbsSsiCRealOfInt 16384) * nurbsSsiCRealOfInt box.boxDen /
            nurbsSsiCRealOfInt box.boxDen = t * nurbsSsiCRealOfInt 16384 := by grind
        have hEq2 : nurbsSsiCRealOfInt (nurbsSsiCeilDiv (t1 * 16384) box.boxDen.toNat) *
            nurbsSsiCRealOfInt box.boxDen / nurbsSsiCRealOfInt box.boxDen =
            nurbsSsiCRealOfInt (nurbsSsiCeilDiv (t1 * 16384) box.boxDen.toNat) := by grind
        rwa [hEqL, hEq2] at h6
    have htd := nurbsSsi_ivMul_sound hts.1 hts.2
      (CReal.le_refl (nurbsSsiCRealOfInt (nurbsSsiRayD ray axis))) (CReal.le_refl _)
    have hrBnd :
        nurbsSsiCRealOfInt (nurbsSsiRayO ray axis * nurbsSsiBernScale +
          nurbsSsiIvMul (nurbsSsiFloorDiv (t0 * nurbsSsiBernScale) box.boxDen.toNat)
            (nurbsSsiCeilDiv (t1 * nurbsSsiBernScale) box.boxDen.toNat)
            (nurbsSsiRayD ray axis) (nurbsSsiRayD ray axis) false) ≤
        (nurbsSsiCRealOfInt (nurbsSsiRayO ray axis) +
          t * nurbsSsiCRealOfInt (nurbsSsiRayD ray axis)) *
          nurbsSsiCRealOfInt 16384 ∧
        (nurbsSsiCRealOfInt (nurbsSsiRayO ray axis) +
          t * nurbsSsiCRealOfInt (nurbsSsiRayD ray axis)) *
          nurbsSsiCRealOfInt 16384 ≤
        nurbsSsiCRealOfInt (nurbsSsiRayO ray axis * nurbsSsiBernScale +
          nurbsSsiIvMul (nurbsSsiFloorDiv (t0 * nurbsSsiBernScale) box.boxDen.toNat)
            (nurbsSsiCeilDiv (t1 * nurbsSsiBernScale) box.boxDen.toNat)
            (nurbsSsiRayD ray axis) (nurbsSsiRayD ray axis) true) := by
      simp only [nki_ofI_add, nki_ofI_mul]; unfold nurbsSsiBernScale
      have hEq : nurbsSsiCRealOfInt (nurbsSsiRayO ray axis) * nurbsSsiCRealOfInt 16384 +
          t * nurbsSsiCRealOfInt 16384 * nurbsSsiCRealOfInt (nurbsSsiRayD ray axis) =
          (nurbsSsiCRealOfInt (nurbsSsiRayO ray axis) +
            t * nurbsSsiCRealOfInt (nurbsSsiRayD ray axis)) *
          nurbsSsiCRealOfInt 16384 := by grind
      exact ⟨hEq ▸ CReal.add_le_add_left _ htd.1, hEq ▸ CReal.add_le_add_left _ htd.2⟩
    have hwr := nurbsSsi_ivMul_sound (nki_mul_le_of_div_le hS hW.1) (nki_le_mul_of_le_div hS hW.2)
      hrBnd.1 hrBnd.2
    have hS2 : (0 : CReal) < nurbsSsiCRealOfInt 16384 * nurbsSsiCRealOfInt 16384 :=
      nki_mul_pos hS hS
    have hdivS2 (z : Int) : nurbsSsiCRealOfInt z * nurbsSsiCRealOfInt 16384 /
        (nurbsSsiCRealOfInt 16384 * nurbsSsiCRealOfInt 16384) =
        nurbsSsiCRealOfInt z / nurbsSsiCRealOfInt 16384 := by grind
    have hmulS2 (a b : CReal) : a * nurbsSsiCRealOfInt 16384 * (b * nurbsSsiCRealOfInt 16384) /
        (nurbsSsiCRealOfInt 16384 * nurbsSsiCRealOfInt 16384) = a * b := by grind
    have hwrLoFn {v : Int} {a b : CReal}
        (h : nurbsSsiCRealOfInt v ≤ a * nurbsSsiCRealOfInt 16384 * (b * nurbsSsiCRealOfInt 16384)) :
        nurbsSsiCRealOfInt (nurbsSsiFloorDiv v 16384) / nurbsSsiCRealOfInt 16384 ≤ a * b := by
      have hf := nurbsSsi_floorDiv_spec (v := v) (d := 16384) (by decide)
      have h16 : ((16384 : Nat) : Int) = 16384 := rfl; rw [h16] at hf
      have h1 := CReal.le_trans (nki_ofI_le hf.1) h
      rw [nki_ofI_mul] at h1
      have h2 := nki_div_le_div hS2 h1
      rwa [hdivS2, hmulS2] at h2
    have hwrHiFn {v : Int} {a b : CReal}
        (h : a * nurbsSsiCRealOfInt 16384 * (b * nurbsSsiCRealOfInt 16384) ≤ nurbsSsiCRealOfInt v) :
        a * b ≤ nurbsSsiCRealOfInt (nurbsSsiCeilDiv v 16384) / nurbsSsiCRealOfInt 16384 := by
      have hc := nurbsSsi_ceilDiv_spec (v := v) (d := 16384) (by decide)
      have h16 : ((16384 : Nat) : Int) = 16384 := rfl; rw [h16] at hc
      have h1 := CReal.le_trans h (nki_ofI_le hc.2)
      rw [nki_ofI_mul] at h1
      have h2 := nki_div_le_div hS2 h1
      rwa [hdivS2, hmulS2] at h2
    have hwrLo := hwrLoFn hwr.1
    have hwrHi := hwrHiFn hwr.2
    have hValEq :
        (if mode = 0 then
           let res := nurbsSsiRayResCReal ray p u v t
           if axis = 0 then res.1 else if axis = 1 then res.2.1 else res.2.2
         else nurbsSsiRayJacCReal ray p u v t axis (mode - 1)) =
        nurbsSsiCRealOfInt ray.scaleDen *
          (if mode = 0 then nurbsSsiPatchHomog p axis u v
           else if mode = 1 then nurbsSsiPatchDuHomog p axis u v
           else nurbsSsiPatchDvHomog p axis u v) -
        (if mode = 0 then nurbsSsiPatchHomog p 3 u v
         else if mode = 1 then nurbsSsiPatchDuHomog p 3 u v
         else nurbsSsiPatchDvHomog p 3 u v) *
          (nurbsSsiCRealOfInt (nurbsSsiRayO ray axis) +
           t * nurbsSsiCRealOfInt (nurbsSsiRayD ray axis)) := by
      have hmC : mode = 0 ∨ mode = 1 ∨ mode = 2 := by omega
      rcases hmC with rfl | rfl | rfl
      · have haxC : axis = 0 ∨ axis = 1 ∨ axis = 2 := by omega
        rcases haxC with rfl | rfl | rfl <;>
          simp [nurbsSsiRayResCReal, nurbsSsiRayO, nurbsSsiRayD]
      · simp [nurbsSsiRayJacCReal]
      · simp [nurbsSsiRayJacCReal]
    rw [hValEq]
    have h1 := nki_sub_le_sub (CReal.mul_le_mul_of_nonneg_left hH.1 hsrPos) hwrHi
    have h2 := nki_sub_le_sub (CReal.mul_le_mul_of_nonneg_left hH.2 hsrPos) hwrLo
    rw [nki_ofI_sub, nki_ofI_sub, nki_ofI_mul, nki_ofI_mul]
    have hDivSub (a b c : CReal) : (a * b - c) / nurbsSsiCRealOfInt 16384 =
        a * (b / nurbsSsiCRealOfInt 16384) - c / nurbsSsiCRealOfInt 16384 := by grind
    rw [hDivSub, hDivSub]; exact ⟨h1, h2⟩

/-! ## 3. Exact Simpson-Rule Algebraic Mean Value Theorem (`deg ≤ 3`) -/

private theorem nki_simpson_bern1d {d : Nat} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (c : Nat → CReal) (a b : CReal) :
    let p (s : CReal) := sumUpTo (fun i => nurbsSsiBernstein d i s * c i) d
    let dp (s : CReal) :=
      nurbsSsiCRealOfInt (d : Int) *
        sumUpTo (fun i => nurbsSsiBernstein (d - 1) i s * (c (i + 1) - c i)) (d - 1)
    p b - p a = (b - a) * (dp a + 4 * dp ((a + b) / 2) + dp b) / 6 := by
  have hdC : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hdC with rfl | rfl | rfl
  · dsimp only [sumUpTo, nurbsSsiBernstein, binomNat, nurbsSsiCPow]
    change (1 : CReal) * 1 * ((1 - b) * 1) * c 0 + (1 : CReal) * (b * 1) * 1 * c 1 -
      ((1 : CReal) * 1 * ((1 - a) * 1) * c 0 + (1 : CReal) * (a * 1) * 1 * c 1) =
      (b - a) * ((1 : CReal) * ((1 : CReal) * 1 * 1 * (c 1 - c 0)) +
        4 * ((1 : CReal) * ((1 : CReal) * 1 * 1 * (c 1 - c 0))) +
        (1 : CReal) * ((1 : CReal) * 1 * 1 * (c 1 - c 0))) / 6
    grind
  · dsimp only [sumUpTo, nurbsSsiBernstein, binomNat, nurbsSsiCPow]
    change (1 : CReal) * 1 * ((1 - b) * ((1 - b) * 1)) * c 0 +
      (2 : CReal) * (b * 1) * ((1 - b) * 1) * c 1 + (1 : CReal) * (b * (b * 1)) * 1 * c 2 -
      ((1 : CReal) * 1 * ((1 - a) * ((1 - a) * 1)) * c 0 +
       (2 : CReal) * (a * 1) * ((1 - a) * 1) * c 1 + (1 : CReal) * (a * (a * 1)) * 1 * c 2) =
      (b - a) * ((2 : CReal) *
          ((1 : CReal) * 1 * ((1 - a) * 1) * (c 1 - c 0) +
            (1 : CReal) * (a * 1) * 1 * (c 2 - c 1)) +
        4 * ((2 : CReal) *
          ((1 : CReal) * 1 * ((1 - (a + b) / 2) * 1) * (c 1 - c 0) +
            (1 : CReal) * ((a + b) / 2 * 1) * 1 * (c 2 - c 1))) +
        (2 : CReal) *
          ((1 : CReal) * 1 * ((1 - b) * 1) * (c 1 - c 0) +
            (1 : CReal) * (b * 1) * 1 * (c 2 - c 1))) / 6
    grind
  · dsimp only [sumUpTo, nurbsSsiBernstein, binomNat, nurbsSsiCPow]
    change (1 : CReal) * 1 * ((1 - b) * ((1 - b) * ((1 - b) * 1))) * c 0 +
      (3 : CReal) * (b * 1) * ((1 - b) * ((1 - b) * 1)) * c 1 +
      (3 : CReal) * (b * (b * 1)) * ((1 - b) * 1) * c 2 +
      (1 : CReal) * (b * (b * (b * 1))) * 1 * c 3 -
      ((1 : CReal) * 1 * ((1 - a) * ((1 - a) * ((1 - a) * 1))) * c 0 +
       (3 : CReal) * (a * 1) * ((1 - a) * ((1 - a) * 1)) * c 1 +
       (3 : CReal) * (a * (a * 1)) * ((1 - a) * 1) * c 2 +
       (1 : CReal) * (a * (a * (a * 1))) * 1 * c 3) =
      (b - a) * ((3 : CReal) * ((1 : CReal) * 1 * ((1 - a) * ((1 - a) * 1)) * (c 1 - c 0) +
          (2 : CReal) * (a * 1) * ((1 - a) * 1) * (c 2 - c 1) +
          (1 : CReal) * (a * (a * 1)) * 1 * (c 3 - c 2)) +
        4 * ((3 : CReal) *
          ((1 : CReal) * 1 * ((1 - (a + b) / 2) * ((1 - (a + b) / 2) * 1)) * (c 1 - c 0) +
           (2 : CReal) * ((a + b) / 2 * 1) * ((1 - (a + b) / 2) * 1) * (c 2 - c 1) +
           (1 : CReal) * ((a + b) / 2 * ((a + b) / 2 * 1)) * 1 * (c 3 - c 2))) +
        (3 : CReal) * ((1 : CReal) * 1 * ((1 - b) * ((1 - b) * 1)) * (c 1 - c 0) +
          (2 : CReal) * (b * 1) * ((1 - b) * 1) * (c 2 - c 1) +
          (1 : CReal) * (b * (b * 1)) * 1 * (c 3 - c 2))) / 6
    grind

private theorem nki_mvt_homog_u {p : NurbsSsiPatchModel} {cb wb : Int}
    (hp : NurbsSsiPatchValid p cb wb) (comp : Nat) (u1 u2 v : CReal) :
    nurbsSsiPatchHomog p comp u2 v - nurbsSsiPatchHomog p comp u1 v =
    (u2 - u1) * (nurbsSsiPatchDuHomog p comp u1 v +
      4 * nurbsSsiPatchDuHomog p comp ((u1 + u2) / 2) v +
      nurbsSsiPatchDuHomog p comp u2 v) / 6 := by
  let c (i : Nat) : CReal := sumUpTo (fun j =>
    nurbsSsiBernstein p.degV j v *
      nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)) p.degV
  have hP (u : CReal) : nurbsSsiPatchHomog p comp u v =
      sumUpTo (fun i => nurbsSsiBernstein p.degU i u * c i) p.degU := by
    unfold nurbsSsiPatchHomog
    refine nki_sumUpTo_congr p.degU fun i _ => ?_
    dsimp only [c]; rw [nki_sumUpTo_mul_left]
    exact nki_sumUpTo_congr p.degV fun j _ => by grind
  have hDP (u : CReal) : nurbsSsiPatchDuHomog p comp u v =
      nurbsSsiCRealOfInt (p.degU : Int) *
        sumUpTo (fun i => nurbsSsiBernstein (p.degU - 1) i u * (c (i + 1) - c i)) (p.degU - 1) := by
    unfold nurbsSsiPatchDuHomog; congr 1
    refine nki_sumUpTo_congr (p.degU - 1) fun i _ => ?_
    dsimp only [c]
    have hsub (n : Nat) (f g : Nat → CReal) :
        sumUpTo f n - sumUpTo g n = sumUpTo (fun k => f k - g k) n := by
      induction n with
      | zero => rfl
      | succ k ih => simp only [sumUpTo]; rw [← ih]; grind
    rw [hsub, nki_sumUpTo_mul_left]
    exact nki_sumUpTo_congr p.degV fun j _ => by rw [nki_ofI_sub]; grind
  rw [hP u2, hP u1, hDP u1, hDP ((u1 + u2) / 2), hDP u2]
  exact nki_simpson_bern1d hp.2.1 hp.2.2.1 c u1 u2

private theorem nki_mvt_homog_v {p : NurbsSsiPatchModel} {cb wb : Int}
    (hp : NurbsSsiPatchValid p cb wb) (comp : Nat) (u v1 v2 : CReal) :
    nurbsSsiPatchHomog p comp u v2 - nurbsSsiPatchHomog p comp u v1 =
    (v2 - v1) * (nurbsSsiPatchDvHomog p comp u v1 +
      4 * nurbsSsiPatchDvHomog p comp u ((v1 + v2) / 2) +
      nurbsSsiPatchDvHomog p comp u v2) / 6 := by
  have hRow (i : Nat) :
      sumUpTo (fun j => nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v2 *
        nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)) p.degV -
      sumUpTo (fun j => nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v1 *
        nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)) p.degV =
      (v2 - v1) * (nurbsSsiCRealOfInt (p.degV : Int) *
        sumUpTo (fun j => nurbsSsiBernstein p.degU i u * nurbsSsiBernstein (p.degV - 1) j v1 *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 1)) comp -
            nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)) (p.degV - 1) +
        4 * (nurbsSsiCRealOfInt (p.degV : Int) *
        sumUpTo (fun j =>
          nurbsSsiBernstein p.degU i u * nurbsSsiBernstein (p.degV - 1) j ((v1 + v2) / 2) *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 1)) comp -
            nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)) (p.degV - 1)) +
        nurbsSsiCRealOfInt (p.degV : Int) *
        sumUpTo (fun j => nurbsSsiBernstein p.degU i u * nurbsSsiBernstein (p.degV - 1) j v2 *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 1)) comp -
            nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)) (p.degV - 1)) / 6 := by
    let c (j : Nat) : CReal := nurbsSsiBernstein p.degU i u *
      nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)
    have hS1 (v : CReal) :
        sumUpTo (fun j => nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)) p.degV =
        sumUpTo (fun j => nurbsSsiBernstein p.degV j v * c j) p.degV :=
      nki_sumUpTo_congr p.degV fun j _ => by dsimp only [c]; grind
    have hD1 (v : CReal) :
        sumUpTo (fun j => nurbsSsiBernstein p.degU i u * nurbsSsiBernstein (p.degV - 1) j v *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 1)) comp -
            nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)) (p.degV - 1) =
        sumUpTo (fun j => nurbsSsiBernstein (p.degV - 1) j v * (c (j + 1) - c j)) (p.degV - 1) :=
      nki_sumUpTo_congr (p.degV - 1) fun j _ => by dsimp only [c]; rw [nki_ofI_sub]; grind
    rw [hS1 v2, hS1 v1, hD1 v1, hD1 ((v1 + v2) / 2), hD1 v2]
    exact nki_simpson_bern1d hp.2.2.2.1 hp.2.2.2.2.1 c v1 v2
  have hLin (a1 a2 b1 b2 d d1 d2 d3 e1 e2 e3 k : CReal)
      (h1 : a2 - a1 = d * (k * d1 + 4 * (k * d2) + k * d3) / 6)
      (h2 : b2 - b1 = d * (k * e1 + 4 * (k * e2) + k * e3) / 6) :
      (a2 + b2) - (a1 + b1) = d * (k * (d1 + e1) + 4 * (k * (d2 + e2)) + k * (d3 + e3)) / 6 := by
    grind
  have hGen (N : Nat) :
      sumUpTo (fun i => sumUpTo (fun j =>
        nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v2 *
        nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)) p.degV) N -
      sumUpTo (fun i => sumUpTo (fun j =>
        nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v1 *
        nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)) p.degV) N =
      (v2 - v1) * (nurbsSsiCRealOfInt (p.degV : Int) *
        sumUpTo (fun i => sumUpTo (fun j =>
          nurbsSsiBernstein p.degU i u * nurbsSsiBernstein (p.degV - 1) j v1 *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 1)) comp -
            nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)) (p.degV - 1)) N +
        4 * (nurbsSsiCRealOfInt (p.degV : Int) *
        sumUpTo (fun i => sumUpTo (fun j =>
          nurbsSsiBernstein p.degU i u * nurbsSsiBernstein (p.degV - 1) j ((v1 + v2) / 2) *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 1)) comp -
            nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)) (p.degV - 1)) N) +
        nurbsSsiCRealOfInt (p.degV : Int) *
        sumUpTo (fun i => sumUpTo (fun j =>
          nurbsSsiBernstein p.degU i u * nurbsSsiBernstein (p.degV - 1) j v2 *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 1)) comp -
            nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)) (p.degV - 1)) N) / 6 := by
    induction N with
    | zero => exact hRow 0
    | succ i ih =>
      simp only [sumUpTo]
      exact hLin _ _ _ _ (v2 - v1) _ _ _ _ _ _ (nurbsSsiCRealOfInt (p.degV : Int)) ih (hRow (i + 1))
  exact hGen p.degU

/-- Exact 3D Mean Value factorization of `F(u2, v2, t2) - F(u1, v1, t1)` with `M ∈ J(B)`. -/
public theorem nurbsSsi_rayRes_mvt {ray : NurbsSsiRayModel} {p : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {cb wb : Int}
    (hp : NurbsSsiPatchValid p cb wb) (hin : NurbsSsiRayInputsValid ray box hint)
    {u1 v1 t1 u2 v2 t2 : CReal}
    (hb1 : NurbsSsiInRayBoxCReal box u1 v1 t1) (hb2 : NurbsSsiInRayBoxCReal box u2 v2 t2) :
    ∃ M : Nat → Nat → CReal,
      (∀ axis col, axis < 3 → col < 3 →
        nurbsSsiCRealOfInt (nurbsSsiRayFIv ray p box (col + 1) axis false) /
          nurbsSsiCRealOfInt 16384 ≤ M axis col ∧
        M axis col ≤ nurbsSsiCRealOfInt (nurbsSsiRayFIv ray p box (col + 1) axis true) /
          nurbsSsiCRealOfInt 16384) ∧
      (∀ axis, axis < 3 →
        let r1 := nurbsSsiRayResCReal ray p u1 v1 t1
        let r2 := nurbsSsiRayResCReal ray p u2 v2 t2
        let f1 := if axis = 0 then r1.1 else if axis = 1 then r1.2.1 else r1.2.2
        let f2 := if axis = 0 then r2.1 else if axis = 1 then r2.2.1 else r2.2.2
        f2 - f1 = M axis 0 * (u2 - u1) + M axis 1 * (v2 - v1) + M axis 2 * (t2 - t1)) := by
  let um := (u1 + u2) / 2
  let vm := (v1 + v2) / 2
  have hmidIn {lo hi a b : CReal} (ha1 : lo ≤ a) (ha2 : a ≤ hi) (hb1' : lo ≤ b) (hb2' : b ≤ hi) :
      lo ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ hi := by
    have h2 : (0 : CReal) < 2 := nki_ofI_pos (by decide)
    have h1 := nki_add_le ha1 hb1'; have h2' := nki_add_le ha2 hb2'
    have hL : lo * 2 = lo + lo := by grind
    have hR : hi * 2 = hi + hi := by grind
    exact ⟨nki_le_div_of_mul_le h2 (hL ▸ h1), nki_div_le_of_le_mul h2 (hR ▸ h2')⟩
  have hum := hmidIn hb1.1 hb1.2.1 hb2.1 hb2.2.1
  have hvm := hmidIn hb1.2.2.1 hb1.2.2.2.1 hb2.2.2.1 hb2.2.2.2.1
  let M (axis col : Nat) : CReal :=
    if col = 0 then
      (nurbsSsiRayJacCReal ray p u1 v1 t1 axis 0 +
       4 * nurbsSsiRayJacCReal ray p um v1 t1 axis 0 +
       nurbsSsiRayJacCReal ray p u2 v1 t1 axis 0) / 6
    else if col = 1 then
      (nurbsSsiRayJacCReal ray p u2 v1 t1 axis 1 +
       4 * nurbsSsiRayJacCReal ray p u2 vm t1 axis 1 +
       nurbsSsiRayJacCReal ray p u2 v2 t1 axis 1) / 6
    else
      nurbsSsiRayJacCReal ray p u2 v2 t1 axis 2
  have hconv6 {lo hi x y z : CReal}
      (hx1 : lo ≤ x) (hx2 : x ≤ hi) (hy1 : lo ≤ y) (hy2 : y ≤ hi) (hz1 : lo ≤ z) (hz2 : z ≤ hi) :
      lo ≤ (x + 4 * y + z) / 6 ∧ (x + 4 * y + z) / 6 ≤ hi := by
    have h6 : (0 : CReal) < 6 := nki_ofI_pos (by decide)
    have h4 : (0 : CReal) ≤ 4 := nki_ofI_le (a := 0) (b := 4) (by decide)
    have h1 := nki_add_le (nki_add_le hx1 (CReal.mul_le_mul_of_nonneg_left hy1 h4)) hz1
    have h2 := nki_add_le (nki_add_le hx2 (CReal.mul_le_mul_of_nonneg_left hy2 h4)) hz2
    have hL : lo * 6 = lo + 4 * lo + lo := by grind
    have hR : hi * 6 = hi + 4 * hi + hi := by grind
    exact ⟨nki_le_div_of_mul_le h6 (hL ▸ h1), nki_div_le_of_le_mul h6 (hR ▸ h2)⟩
  refine ⟨M, ?_, ?_⟩
  · intro axis col hax hcol
    have hcC : col = 0 ∨ col = 1 ∨ col = 2 := by omega
    rcases hcC with rfl | rfl | rfl
    · have hj1 := nurbsSsi_rayFIv_sound hp hin 1 axis (by decide) hax
        ⟨hb1.1, hb1.2.1⟩ ⟨hb1.2.2.1, hb1.2.2.2.1⟩ ⟨hb1.2.2.2.2.1, hb1.2.2.2.2.2⟩
      have hj2 := nurbsSsi_rayFIv_sound hp hin 1 axis (by decide) hax
        hum ⟨hb1.2.2.1, hb1.2.2.2.1⟩ ⟨hb1.2.2.2.2.1, hb1.2.2.2.2.2⟩
      have hj3 := nurbsSsi_rayFIv_sound hp hin 1 axis (by decide) hax
        ⟨hb2.1, hb2.2.1⟩ ⟨hb1.2.2.1, hb1.2.2.2.1⟩ ⟨hb1.2.2.2.2.1, hb1.2.2.2.2.2⟩
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hj1 hj2 hj3
      exact hconv6 hj1.1 hj1.2 hj2.1 hj2.2 hj3.1 hj3.2
    · have hj1 := nurbsSsi_rayFIv_sound hp hin 2 axis (by decide) hax
        ⟨hb2.1, hb2.2.1⟩ ⟨hb1.2.2.1, hb1.2.2.2.1⟩ ⟨hb1.2.2.2.2.1, hb1.2.2.2.2.2⟩
      have hj2 := nurbsSsi_rayFIv_sound hp hin 2 axis (by decide) hax
        ⟨hb2.1, hb2.2.1⟩ hvm ⟨hb1.2.2.2.2.1, hb1.2.2.2.2.2⟩
      have hj3 := nurbsSsi_rayFIv_sound hp hin 2 axis (by decide) hax
        ⟨hb2.1, hb2.2.1⟩ ⟨hb2.2.2.1, hb2.2.2.2.1⟩ ⟨hb1.2.2.2.2.1, hb1.2.2.2.2.2⟩
      simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte] at hj1 hj2 hj3
      exact hconv6 hj1.1 hj1.2 hj2.1 hj2.2 hj3.1 hj3.2
    · have hj := nurbsSsi_rayFIv_sound hp hin 3 axis (by decide) hax
        ⟨hb2.1, hb2.2.1⟩ ⟨hb2.2.2.1, hb2.2.2.2.1⟩ ⟨hb1.2.2.2.2.1, hb1.2.2.2.2.2⟩
      simp only [show (3 : Nat) ≠ 0 by decide, ↓reduceIte] at hj
      exact hj
  · intro axis hax
    have hF (u v t : CReal) :
        (let r := nurbsSsiRayResCReal ray p u v t
         if axis = 0 then r.1 else if axis = 1 then r.2.1 else r.2.2) =
        nurbsSsiCRealOfInt ray.scaleDen * nurbsSsiPatchHomog p axis u v -
        nurbsSsiPatchHomog p 3 u v *
          (nurbsSsiCRealOfInt (nurbsSsiRayO ray axis) +
            t * nurbsSsiCRealOfInt (nurbsSsiRayD ray axis)) := by
      have haxC : axis = 0 ∨ axis = 1 ∨ axis = 2 := by omega
      rcases haxC with rfl | rfl | rfl <;> simp [nurbsSsiRayResCReal, nurbsSsiRayO, nurbsSsiRayD]
    dsimp only; rw [hF u2 v2 t2, hF u1 v1 t1]
    have hHu := nki_mvt_homog_u hp axis u1 u2 v1
    have hWu := nki_mvt_homog_u hp 3 u1 u2 v1
    have hHv := nki_mvt_homog_v hp axis u2 v1 v2
    have hWv := nki_mvt_homog_v hp 3 u2 v1 v2
    simp only [M, nurbsSsiRayJacCReal, ↓reduceIte, show (1 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]
    grind

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbs_ray_aabb_no_hit_sound
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_rayFIv_sound
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_rayRes_mvt

end LeanQbe.T.Examples.BRep.Proofs
