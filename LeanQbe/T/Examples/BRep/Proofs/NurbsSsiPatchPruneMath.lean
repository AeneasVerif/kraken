/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Ref.NurbsSsi
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiMath
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiPatchMath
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
# Flagship `CReal³` Mathematical Soundness Proofs for `NativeBRepNurbsSsi` (Exports 5–6)
  (`BRep/Proofs/NurbsSsiPatchPruneMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`):
1. **`nurbs_analytic_hull_prune_sound`** & **`nurbs_plane_hull_prune_sound`** (Export 5)
2. **`nurbs_patch_pair_disjoint_sound`** & **`nurbs_patch_pair_transverse_sound`** (Export 6)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Local `Lean.Grind.Field CReal` & Prune/Cone Helpers -/

private noncomputable def nsppPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * nsppPowNC x n

private noncomputable def nsppZPowNC (x : CReal) : Int → CReal
  | .ofNat n => nsppPowNC x n
  | .negSucc n => (nsppPowNC x (n + 1))⁻¹

private theorem nspp_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem nspp_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h1 : a⁻¹ * (a⁻¹)⁻¹ = 1 := CReal.mul_inv_cancel hne
    have h2 : a * (a⁻¹ * (a⁻¹)⁻¹) = a * 1 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem nspp_zpow_neg (a : CReal) (n : Int) :
    nsppZPowNC a (-n) = (nsppZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact nspp_inv_one.symm | succ _ => rfl
  | negSucc j => exact (nspp_inv_inv (nsppPowNC a (j + 1))).symm

private noncomputable local instance : Pow CReal Nat := ⟨nsppPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨nsppZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (nsppPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (nsppPowNC a n)
  zpow_neg := nspp_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private theorem nsp_ofI_sub (a b : Int) :
    nurbsSsiCRealOfInt (a - b) = nurbsSsiCRealOfInt a - nurbsSsiCRealOfInt b := by
  unfold nurbsSsiCRealOfInt; rw [Rat.intCast_sub, CReal.ofRat_sub]

private theorem nsp_lt_of_le_of_lt {a b c : CReal} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨CReal.le_trans h1 h2.1, fun h => h2.2 (CReal.le_antisymm h2.1 (h ▸ h1))⟩

private theorem nsp_sub_le_sub {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) :
    a - d ≤ b - c := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
  exact nsp_add_le h1 (CReal.neg_le_neg h2)

private theorem nsp_cancel_factor {c : CReal} (hc : c ≠ 0) (a b x y : CReal) :
    (a * (c * b) - x * (c * y)) / c = a * b - x * y := by grind

private theorem nsp_cross_div {du dv : CReal} (hdu : du ≠ 0) (hdv : dv ≠ 0) (a b c d : CReal) :
    (a * d - b * c) / (du * dv) = (a / du) * (d / dv) - (b / du) * (c / dv) := by grind

private theorem nsp_listMin_le {xs : List Int} {x : Int} (hx : x ∈ xs) :
    nurbsSsiListMin xs ≤ x := by
  cases xs with
  | nil => cases hx
  | cons a t =>
    unfold nurbsSsiListMin
    rcases List.mem_cons.mp hx with rfl | ht
    · exact (nsp_foldl_min_le t x).1
    · exact (nsp_foldl_min_le t a).2 x ht

private theorem nsp_le_listMax {xs : List Int} {x : Int} (hx : x ∈ xs) :
    x ≤ nurbsSsiListMax xs := by
  cases xs with
  | nil => cases hx
  | cons a t =>
    unfold nurbsSsiListMax
    rcases List.mem_cons.mp hx with rfl | ht
    · exact (nsp_le_foldl_max t x).1
    · exact (nsp_le_foldl_max t a).2 x ht

/-! ## 1. Export 5: Analytic (`Plane`/`Cylinder`/`Cone`/`Sphere`) ∩ NURBS Hull Pruning -/

/-- Exact local coordinate `lx/ly/lz` of `S(u, v)` expressed as a weighted Bernstein average. -/
private theorem nsp_local_coord_bernstein (s : VkabSurfModel) {p : NurbsSsiPatchModel}
    {cb wb : Int} (hv : NurbsSsiPatchValid p cb wb) {u v : CReal}
    (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    let (lx, ly, lz) := nurbsSsiSurfLocalCReal s (nurbsSsiPatchEvalCReal p u v)
    let W := nurbsSsiPatchHomog p 3 u v
    lx = sumUpTo (fun i => sumUpTo (fun j =>
      nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
        nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0))
      p.degV) p.degU / W ∧
    ly = sumUpTo (fun i => sumUpTo (fun j =>
      nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
        nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1))
      p.degV) p.degU / W ∧
    lz = sumUpTo (fun i => sumUpTo (fun j =>
      nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
        nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2))
      p.degV) p.degU / W := by
  have hWNe : nurbsSsiPatchHomog p 3 u v ≠ 0 :=
    fun z => (nurbsSsi_patch_den_pos hv hu0 hu1 hv0 hv1).2 z.symm
  have haxis (ax : Nat) (ex ey ez : Int)
      (hhl : ∀ pt, nurbsSsiLocalHl s pt ax =
        (pt.wx - pt.w * s.cx) * ex + (pt.wy - pt.w * s.cy) * ey +
        (pt.wz - pt.w * s.cz) * ez) :
      (nurbsSsiPatchHomog p 0 u v / nurbsSsiPatchHomog p 3 u v - nurbsSsiCRealOfInt s.cx) *
        nurbsSsiCRealOfInt ex +
      (nurbsSsiPatchHomog p 1 u v / nurbsSsiPatchHomog p 3 u v - nurbsSsiCRealOfInt s.cy) *
        nurbsSsiCRealOfInt ey +
      (nurbsSsiPatchHomog p 2 u v / nurbsSsiPatchHomog p 3 u v - nurbsSsiCRealOfInt s.cz) *
        nurbsSsiCRealOfInt ez =
      sumUpTo (fun i => sumUpTo (fun j =>
        nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) ax))
        p.degV) p.degU / nurbsSsiPatchHomog p 3 u v := by
    have hnum :
        (nurbsSsiPatchHomog p 0 u v - nurbsSsiPatchHomog p 3 u v * nurbsSsiCRealOfInt s.cx) *
          nurbsSsiCRealOfInt ex +
        (nurbsSsiPatchHomog p 1 u v - nurbsSsiPatchHomog p 3 u v * nurbsSsiCRealOfInt s.cy) *
          nurbsSsiCRealOfInt ey +
        (nurbsSsiPatchHomog p 2 u v - nurbsSsiPatchHomog p 3 u v * nurbsSsiCRealOfInt s.cz) *
          nurbsSsiCRealOfInt ez =
        sumUpTo (fun i => sumUpTo (fun j =>
          nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
            nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) ax))
          p.degV) p.degU := by
      have hcomb (c0 c1 c2 c3 : CReal) :
          c0 * nurbsSsiPatchHomog p 0 u v + c1 * nurbsSsiPatchHomog p 1 u v +
          c2 * nurbsSsiPatchHomog p 2 u v + c3 * nurbsSsiPatchHomog p 3 u v =
          sumUpTo (fun i => sumUpTo (fun j =>
            nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
              (c0 * nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).wx +
               c1 * nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).wy +
               c2 * nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).wz +
               c3 * nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)) p.degV) p.degU := by
        unfold nurbsSsiPatchHomog
        simp only [nurbsSsiCtrlComp, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
          show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
          show (3 : Nat) ≠ 2 by decide, ↓reduceIte, ← nsp_sumUpTo_mul_left, ← nsp_sumUpTo_add]
        refine nsp_sumUpTo_congr p.degU fun i _ => ?_
        refine nsp_sumUpTo_congr p.degV fun j _ => by grind
      have hc := hcomb (nurbsSsiCRealOfInt ex) (nurbsSsiCRealOfInt ey) (nurbsSsiCRealOfInt ez)
        (-(nurbsSsiCRealOfInt s.cx * nurbsSsiCRealOfInt ex +
           nurbsSsiCRealOfInt s.cy * nurbsSsiCRealOfInt ey +
           nurbsSsiCRealOfInt s.cz * nurbsSsiCRealOfInt ez))
      have hrew : sumUpTo (fun i => sumUpTo (fun j =>
            nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
              (nurbsSsiCRealOfInt ex * nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).wx +
               nurbsSsiCRealOfInt ey * nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).wy +
               nurbsSsiCRealOfInt ez * nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).wz +
               -(nurbsSsiCRealOfInt s.cx * nurbsSsiCRealOfInt ex +
                 nurbsSsiCRealOfInt s.cy * nurbsSsiCRealOfInt ey +
                 nurbsSsiCRealOfInt s.cz * nurbsSsiCRealOfInt ez) *
                 nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)) p.degV) p.degU =
          sumUpTo (fun i => sumUpTo (fun j =>
            nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
              nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) ax))
            p.degV) p.degU := by
        refine nsp_sumUpTo_congr p.degU fun i _ => nsp_sumUpTo_congr p.degV fun j _ => ?_
        rw [hhl]; simp only [nsp_ofI_add, nsp_ofI_sub, nsp_ofI_mul]; grind
      rw [← hrew, ← hc]; grind
    rw [← hnum]; grind
  unfold nurbsSsiSurfLocalCReal nurbsSsiPatchEvalCReal
  exact ⟨haxis 0 s.ux s.uy s.uz (fun _ => rfl),
         haxis 1 s.vx s.vy s.vz (fun _ => rfl),
         haxis 2 s.wx s.wy s.wz (fun _ => rfl)⟩

/-- Finite Cauchy-Schwarz / Jensen inequality for non-negative weights:
`(∑ α_i x_i)² ≤ (∑ α_i) · (∑ α_i x_i²)`. -/
private theorem nsp_cauchy_schwarz_weighted (n : Nat) (α x : Nat → CReal)
    (hα : ∀ i, i ≤ n → (0 : CReal) ≤ α i) :
    sumUpTo (fun i => α i * x i) n * sumUpTo (fun i => α i * x i) n ≤
    sumUpTo α n * sumUpTo (fun i => α i * (x i * x i)) n := by
  induction n with
  | zero =>
    simp only [sumUpTo]
    have hEq : α 0 * x 0 * (α 0 * x 0) = α 0 * (α 0 * (x 0 * x 0)) := by grind
    rw [hEq]; exact CReal.le_refl _
  | succ n ih =>
    simp only [sumUpTo]
    have hprev := ih (fun i hi => hα i (Nat.le_succ_of_le hi))
    have hαn := hα (n + 1) (Nat.le_refl _)
    have hcross : (0 : CReal) ≤ sumUpTo (fun i =>
        α i * α (n + 1) * ((x i - x (n + 1)) * (x i - x (n + 1)))) n :=
      nsp_sumUpTo_nonneg n fun i hi =>
        nsp_mul_nonneg (nsp_mul_nonneg (hα i (Nat.le_succ_of_le hi)) hαn) (CReal.sq_nonneg _)
    have hid : sumUpTo (fun i => α i * α (n + 1) * ((x i - x (n + 1)) * (x i - x (n + 1)))) n =
        α (n + 1) * sumUpTo (fun i => α i * (x i * x i)) n +
        sumUpTo α n * (α (n + 1) * (x (n + 1) * x (n + 1))) -
        2 * (sumUpTo (fun i => α i * x i) n * (α (n + 1) * x (n + 1))) := by
      have hexp :
          sumUpTo (fun i => α i * α (n + 1) * ((x i - x (n + 1)) * (x i - x (n + 1)))) n =
          sumUpTo (fun i => α (n + 1) * (α i * (x i * x i)) +
            ((α (n + 1) * (x (n + 1) * x (n + 1))) * α i +
             (-(2 * (α (n + 1) * x (n + 1)))) * (α i * x i))) n :=
        nsp_sumUpTo_congr n fun i _ => by grind
      rw [hexp, nsp_sumUpTo_add, nsp_sumUpTo_add, nsp_sumUpTo_mul_left, nsp_sumUpTo_mul_left,
        nsp_sumUpTo_mul_left]; grind
    have hdiff : (0 : CReal) ≤
        (sumUpTo α n + α (n + 1)) *
          (sumUpTo (fun i => α i * (x i * x i)) n + α (n + 1) * (x (n + 1) * x (n + 1))) -
        (sumUpTo (fun i => α i * x i) n + α (n + 1) * x (n + 1)) *
          (sumUpTo (fun i => α i * x i) n + α (n + 1) * x (n + 1)) := by
      have h1 : (0 : CReal) ≤ sumUpTo α n * sumUpTo (fun i => α i * (x i * x i)) n -
          sumUpTo (fun i => α i * x i) n * sumUpTo (fun i => α i * x i) n :=
        CReal.sub_nonneg_iff.mpr hprev
      have h2 := CReal.add_nonneg h1 hcross
      rw [hid] at h2
      have hEq :
          (sumUpTo α n * sumUpTo (fun i => α i * (x i * x i)) n -
            sumUpTo (fun i => α i * x i) n * sumUpTo (fun i => α i * x i) n) +
          (α (n + 1) * sumUpTo (fun i => α i * (x i * x i)) n +
            sumUpTo α n * (α (n + 1) * (x (n + 1) * x (n + 1))) -
            2 * (sumUpTo (fun i => α i * x i) n * (α (n + 1) * x (n + 1)))) =
          (sumUpTo α n + α (n + 1)) *
            (sumUpTo (fun i => α i * (x i * x i)) n + α (n + 1) * (x (n + 1) * x (n + 1))) -
          (sumUpTo (fun i => α i * x i) n + α (n + 1) * x (n + 1)) *
            (sumUpTo (fun i => α i * x i) n + α (n + 1) * x (n + 1)) := by grind
      rwa [hEq] at h2
    exact CReal.sub_nonneg_iff.mp hdiff

/-- 2D weighted Jensen inequality for squares. -/
private theorem nsp_jensen2_sq (du dv : Nat) (α x : Nat → Nat → CReal)
    (hα : ∀ i j, i ≤ du → j ≤ dv → (0 : CReal) ≤ α i j) :
    sumUpTo (fun i => sumUpTo (fun j => α i j * x i j) dv) du *
    sumUpTo (fun i => sumUpTo (fun j => α i j * x i j) dv) du ≤
    sumUpTo (fun i => sumUpTo (fun j => α i j) dv) du *
    sumUpTo (fun i => sumUpTo (fun j => α i j * (x i j * x i j)) dv) du := by
  let A (i : Nat) := sumUpTo (fun j => α i j) dv
  let X (i : Nat) := letI := Classical.propDecidable (A i = 0)
    if A i = 0 then (0 : CReal) else sumUpTo (fun j => α i j * x i j) dv / A i
  have hAnn (i : Nat) (hi : i ≤ du) : (0 : CReal) ≤ A i :=
    nsp_sumUpTo_nonneg dv fun j hj => hα i j hi hj
  have hRowEq (i : Nat) (hi : i ≤ du) :
      sumUpTo (fun j => α i j * x i j) dv = A i * X i := by
    by_cases h0 : A i = 0
    · dsimp only [X]; rw [ite_eq_left h0, CReal.mul_zero]
      have hall0 (j : Nat) (hj : j ≤ dv) : α i j = 0 := by
        have hle : α i j ≤ A i := by
          have haux : ∀ m, j ≤ m → m ≤ dv → α i j ≤ sumUpTo (fun k => α i k) m := by
            intro m hjm hmd
            induction m with
            | zero => rw [show j = 0 by omega]; exact CReal.le_refl _
            | succ m ihm =>
              simp only [sumUpTo]
              by_cases hj' : j = m + 1
              · subst hj'
                have hnn := nsp_sumUpTo_nonneg m fun k hk => hα i k hi (by omega)
                have := CReal.add_le_add_right (α i (m + 1)) hnn
                rwa [CReal.zero_add] at this
              · have hstep : sumUpTo (fun k => α i k) m ≤
                    sumUpTo (fun k => α i k) m + α i (m + 1) := by
                  have h0 :=
                    CReal.add_le_add_left (sumUpTo (fun k => α i k) m) (hα i (m + 1) hi hmd)
                  rwa [CReal.add_zero] at h0
                exact CReal.le_trans (ihm (by omega) (by omega)) hstep
          exact haux dv hj (Nat.le_refl dv)
        rw [h0] at hle; exact CReal.le_antisymm hle (hα i j hi hj)
      have hz : sumUpTo (fun j => α i j * x i j) dv = sumUpTo (fun _ => (0 : CReal)) dv :=
        nsp_sumUpTo_congr dv fun j hj => by rw [hall0 j hj, CReal.zero_mul]
      have hz0 : ∀ m, sumUpTo (fun _ => (0 : CReal)) m = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => simp only [sumUpTo, ih, CReal.add_zero]
      rw [hz, hz0]
    · dsimp only [X]; rw [ite_eq_right h0]; grind
  have hRowSq (i : Nat) (hi : i ≤ du) :
      A i * (X i * X i) ≤ sumUpTo (fun j => α i j * (x i j * x i j)) dv := by
    by_cases h0 : A i = 0
    · dsimp only [X]; rw [ite_eq_left h0, CReal.mul_zero, CReal.mul_zero]
      exact nsp_sumUpTo_nonneg dv fun j hj => nsp_mul_nonneg (hα i j hi hj) (CReal.sq_nonneg _)
    · have hcs := nsp_cauchy_schwarz_weighted dv (fun j => α i j) (fun j => x i j)
        (fun j hj => hα i j hi hj)
      have hAPos : (0 : CReal) < A i := ⟨hAnn i hi, fun z => h0 z.symm⟩
      have hXeq : A i * (X i * X i) =
          (sumUpTo (fun j => α i j * x i j) dv * sumUpTo (fun j => α i j * x i j) dv) / A i := by
        dsimp only [X]; rw [ite_eq_right h0]; grind
      rw [hXeq]
      exact nsp_div_le_of_le_mul hAPos (by
        have hcs' : sumUpTo (fun j => α i j * x i j) dv * sumUpTo (fun j => α i j * x i j) dv ≤
            sumUpTo (fun j => α i j * (x i j * x i j)) dv * A i := by
          rw [CReal.mul_comm (sumUpTo (fun j => α i j) dv)] at hcs; exact hcs
        exact hcs')
  have hOuter := nsp_cauchy_schwarz_weighted du A X hAnn
  have hL : sumUpTo (fun i => sumUpTo (fun j => α i j * x i j) dv) du =
      sumUpTo (fun i => A i * X i) du := nsp_sumUpTo_congr du hRowEq
  rw [hL]
  exact CReal.le_trans hOuter (CReal.mul_le_mul_of_nonneg_left
    (nsp_sumUpTo_le du hRowSq) (nsp_sumUpTo_nonneg du hAnn))

/-- Local-coordinate convex-hull enclosure for any axis `ax ∈ {0, 1, 2}`. -/
private theorem nsp_local_coord_bound (s : VkabSurfModel) {p : NurbsSsiPatchModel}
    (hp : NurbsSsiPatchValid p 4096 64) {u v : CReal}
    (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1)
    (ax : Nat) :
    let idxs := nurbsSsiPatchIndices p.degU p.degV
    let locB (isMax : Bool) : Int :=
      match (idxs.map fun (i, j) =>
        let pt := nurbsSsiCtrlAt p.ctrl (i * 4 + j)
        (nurbsSsiLocalHl s pt ax, pt.w)).map (fun (hl, w) =>
          if !isMax then nurbsSsiFloorDiv hl w.toNat else nurbsSsiCeilDiv hl w.toNat) with
      | [] => 0
      | v0 :: vs => vs.foldl (fun acc v =>
          if !isMax then (if v < acc then v else acc)
          else (if acc < v then v else acc)) v0
    let loc := nurbsSsiSurfLocalCReal s (nurbsSsiPatchEvalCReal p u v)
    let lv := if ax = 0 then loc.1 else if ax = 1 then loc.2.1 else loc.2.2
    nurbsSsiCRealOfInt (locB false) ≤ lv ∧ lv ≤ nurbsSsiCRealOfInt (locB true) := by
  have hWPos := nurbsSsi_patch_den_pos hp hu0 hu1 hv0 hv1
  have hLoc := nsp_local_coord_bernstein s hp hu0 hu1 hv0 hv1
  dsimp only at hLoc ⊢
  let lo := match ((nurbsSsiPatchIndices p.degU p.degV).map fun x =>
        let pt := nurbsSsiCtrlAt p.ctrl (x.1 * 4 + x.2)
        (nurbsSsiLocalHl s pt ax, pt.w)).map (fun x => nurbsSsiFloorDiv x.1 x.2.toNat) with
      | [] => 0
      | v0 :: vs => vs.foldl (fun acc v => if v < acc then v else acc) v0
  let hi := match ((nurbsSsiPatchIndices p.degU p.degV).map fun x =>
        let pt := nurbsSsiCtrlAt p.ctrl (x.1 * 4 + x.2)
        (nurbsSsiLocalHl s pt ax, pt.w)).map (fun x => nurbsSsiCeilDiv x.1 x.2.toNat) with
      | [] => 0
      | v0 :: vs => vs.foldl (fun acc v => if acc < v then v else acc) v0
  have hPt (i j : Nat) (hi' : i ≤ p.degU) (hj' : j ≤ p.degV) :
      let pt := nurbsSsiCtrlAt p.ctrl (i * 4 + j)
      lo * pt.w ≤ nurbsSsiLocalHl s pt ax ∧ nurbsSsiLocalHl s pt ax ≤ hi * pt.w := by
    let pt := nurbsSsiCtrlAt p.ctrl (i * 4 + j)
    have hwPos : 1 ≤ pt.w := (hp.2.2.2.2.2 i j hi' hj').2.2.2.1
    have hmem := nsp_mem_patchIndices hi' hj'
    have hfl := nurbsSsi_floorDiv_spec
      (v := nurbsSsiLocalHl s pt ax) (d := pt.w.toNat) (by omega)
    have hcl := nurbsSsi_ceilDiv_spec
      (v := nurbsSsiLocalHl s pt ax) (d := pt.w.toNat) (by omega)
    have hwEq : ((pt.w.toNat : Nat) : Int) = pt.w := by omega
    rw [hwEq] at hfl hcl
    have hloLe : lo ≤ nurbsSsiFloorDiv (nurbsSsiLocalHl s pt ax) pt.w.toNat := by
      dsimp only [lo]
      cases hl : (((nurbsSsiPatchIndices p.degU p.degV).map fun x =>
          let pt' := nurbsSsiCtrlAt p.ctrl (x.1 * 4 + x.2)
          (nurbsSsiLocalHl s pt' ax, pt'.w)).map (fun x => nurbsSsiFloorDiv x.1 x.2.toNat)) with
      | nil =>
        have : nurbsSsiFloorDiv (nurbsSsiLocalHl s pt ax) pt.w.toNat ∈ ([] : List Int) :=
          hl ▸ List.mem_map.mpr ⟨(nurbsSsiLocalHl s pt ax, pt.w),
            List.mem_map.mpr ⟨(i, j), hmem, rfl⟩, rfl⟩
        cases this
      | cons v0 vs =>
        have hin : nurbsSsiFloorDiv (nurbsSsiLocalHl s pt ax) pt.w.toNat ∈ v0 :: vs :=
          hl ▸ List.mem_map.mpr ⟨(nurbsSsiLocalHl s pt ax, pt.w),
            List.mem_map.mpr ⟨(i, j), hmem, rfl⟩, rfl⟩
        rcases List.mem_cons.mp hin with rfl | ht
        · exact (nsp_foldl_min_le vs _).1
        · exact (nsp_foldl_min_le vs _).2 _ ht
    have hhiGe : nurbsSsiCeilDiv (nurbsSsiLocalHl s pt ax) pt.w.toNat ≤ hi := by
      dsimp only [hi]
      cases hl : (((nurbsSsiPatchIndices p.degU p.degV).map fun x =>
          let pt' := nurbsSsiCtrlAt p.ctrl (x.1 * 4 + x.2)
          (nurbsSsiLocalHl s pt' ax, pt'.w)).map (fun x => nurbsSsiCeilDiv x.1 x.2.toNat)) with
      | nil =>
        have : nurbsSsiCeilDiv (nurbsSsiLocalHl s pt ax) pt.w.toNat ∈ ([] : List Int) :=
          hl ▸ List.mem_map.mpr ⟨(nurbsSsiLocalHl s pt ax, pt.w),
            List.mem_map.mpr ⟨(i, j), hmem, rfl⟩, rfl⟩
        cases this
      | cons v0 vs =>
        have hin : nurbsSsiCeilDiv (nurbsSsiLocalHl s pt ax) pt.w.toNat ∈ v0 :: vs :=
          hl ▸ List.mem_map.mpr ⟨(nurbsSsiLocalHl s pt ax, pt.w),
            List.mem_map.mpr ⟨(i, j), hmem, rfl⟩, rfl⟩
        rcases List.mem_cons.mp hin with rfl | ht
        · exact (nsp_le_foldl_max vs _).1
        · exact (nsp_le_foldl_max vs _).2 _ ht
    exact ⟨Int.le_trans
             (Int.mul_le_mul_of_nonneg_right hloLe (Int.le_trans (by decide) hwPos)) hfl.1,
           Int.le_trans hcl.2
             (Int.mul_le_mul_of_nonneg_right hhiGe (Int.le_trans (by decide) hwPos))⟩
  have hAxEq :
      (if ax = 0 then (nurbsSsiSurfLocalCReal s (nurbsSsiPatchEvalCReal p u v)).1
       else if ax = 1 then (nurbsSsiSurfLocalCReal s (nurbsSsiPatchEvalCReal p u v)).2.1
       else (nurbsSsiSurfLocalCReal s (nurbsSsiPatchEvalCReal p u v)).2.2) =
      sumUpTo (fun i => sumUpTo (fun j =>
        nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) ax))
        p.degV) p.degU / nurbsSsiPatchHomog p 3 u v := by
    by_cases h0 : ax = 0
    · subst h0; simp only [↓reduceIte]; exact hLoc.1
    · by_cases h1 : ax = 1
      · subst h1; simp only [h0, ↓reduceIte]; exact hLoc.2.1
      · have h2 : ax = 2 ∨ ax > 2 := by omega
        simp only [h0, h1, ↓reduceIte]
        have hcongr : ∀ pt, nurbsSsiLocalHl s pt ax = nurbsSsiLocalHl s pt 2 := fun pt => by
          unfold nurbsSsiLocalHl; simp [h0, h1]
        rw [hLoc.2.2]
        congr 1
        exact nsp_sumUpTo_congr p.degU fun i _ => nsp_sumUpTo_congr p.degV fun j _ => by
          rw [hcongr]
  rw [hAxEq]
  constructor
  · apply nsp_le_div_of_mul_le hWPos
    unfold nurbsSsiPatchHomog
    rw [← nsp_sumUpTo_mul_left]
    refine nsp_sumUpTo_le p.degU fun i hi' => ?_
    rw [← nsp_sumUpTo_mul_left]
    refine nsp_sumUpTo_le p.degV fun j hj' => ?_
    have hbn := nsp_mul_nonneg (nurbsSsi_bernstein_nonneg p.degU i hu0 hu1)
      (nurbsSsi_bernstein_nonneg p.degV j hv0 hv1)
    have hbC : nurbsSsiCRealOfInt lo * nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w ≤
        nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) ax) := by
      rw [← nsp_ofI_mul]; exact nsp_ofI_le (hPt i j hi' hj').1
    have hm := CReal.mul_le_mul_of_nonneg_left hbC hbn
    simp only [nurbsSsiCtrlComp]; grind
  · apply nsp_div_le_of_le_mul hWPos
    unfold nurbsSsiPatchHomog
    rw [← nsp_sumUpTo_mul_left]
    refine nsp_sumUpTo_le p.degU fun i hi' => ?_
    rw [← nsp_sumUpTo_mul_left]
    refine nsp_sumUpTo_le p.degV fun j hj' => ?_
    have hbn := nsp_mul_nonneg (nurbsSsi_bernstein_nonneg p.degU i hu0 hu1)
      (nurbsSsi_bernstein_nonneg p.degV j hv0 hv1)
    have hbC : nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) ax) ≤
        nurbsSsiCRealOfInt hi * nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w := by
      rw [← nsp_ofI_mul]; exact nsp_ofI_le (hPt i j hi' hj').2
    have hm := CReal.mul_le_mul_of_nonneg_left hbC hbn
    simp only [nurbsSsiCtrlComp]; grind

/-- Per-axis weighted Jensen upper bound for local coordinates on Cylinder/Sphere. -/
private theorem nsp_jensen_local_axis (s : VkabSurfModel) {p : NurbsSsiPatchModel}
    (hp : NurbsSsiPatchValid p 4096 64) {u v : CReal}
    (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1)
    (ax : Nat) (lv : CReal)
    (hlv : lv = sumUpTo (fun i => sumUpTo (fun j =>
      nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
        nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) ax))
      p.degV) p.degU / nurbsSsiPatchHomog p 3 u v) :
    lv * lv * nurbsSsiPatchHomog p 3 u v ≤
    sumUpTo (fun i => sumUpTo (fun j =>
      nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
        (nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) ax) *
         nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) ax) /
         nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)) p.degV) p.degU := by
  have hWPos := nurbsSsi_patch_den_pos hp hu0 hu1 hv0 hv1
  let α (i j : Nat) : CReal := nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
    nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w
  have hαNn (i j : Nat) (hi' : i ≤ p.degU) (hj' : j ≤ p.degV) : (0 : CReal) ≤ α i j := by
    have hw0 : (0 : CReal) ≤ nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w :=
      nsp_ofI_le (a := 0) (by have := (hp.2.2.2.2.2 i j hi' hj').2.2.2.1; omega)
    exact nsp_mul_nonneg (nsp_mul_nonneg (nurbsSsi_bernstein_nonneg p.degU i hu0 hu1)
      (nurbsSsi_bernstein_nonneg p.degV j hv0 hv1)) hw0
  have hSumα : sumUpTo (fun i => sumUpTo (fun j => α i j) p.degV) p.degU =
      nurbsSsiPatchHomog p 3 u v := by
    unfold nurbsSsiPatchHomog
    refine nsp_sumUpTo_congr p.degU fun i _ => nsp_sumUpTo_congr p.degV fun j _ => ?_
    change _ = nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
      nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w
    rfl
  let x (i j : Nat) : CReal :=
    nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) ax) /
    nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w
  have hJ := nsp_jensen2_sq p.degU p.degV α x hαNn
  have hNum : sumUpTo (fun i => sumUpTo (fun j => α i j * x i j) p.degV) p.degU =
      lv * nurbsSsiPatchHomog p 3 u v := by
    have hWNe : nurbsSsiPatchHomog p 3 u v ≠ 0 := fun z => hWPos.2 z.symm
    rw [hlv]
    have h1 : sumUpTo (fun i => sumUpTo (fun j => α i j * x i j) p.degV) p.degU =
        sumUpTo (fun i => sumUpTo (fun j =>
          nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) ax))
          p.degV) p.degU := by
      refine nsp_sumUpTo_congr p.degU fun i hi' => nsp_sumUpTo_congr p.degV fun j hj' => ?_
      have hwNe : nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w ≠ 0 :=
        nsp_ofI_ne_zero (by have := (hp.2.2.2.2.2 i j hi' hj').2.2.2.1; omega)
      simp only [α, x]; grind
    rw [h1]; grind
  have hSq : sumUpTo (fun i => sumUpTo (fun j => α i j * (x i j * x i j)) p.degV) p.degU =
      sumUpTo (fun i => sumUpTo (fun j =>
        nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
        (nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) ax) *
         nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) ax) /
         nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)) p.degV) p.degU := by
    refine nsp_sumUpTo_congr p.degU fun i hi' => nsp_sumUpTo_congr p.degV fun j hj' => ?_
    have hwNe : nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w ≠ 0 :=
      nsp_ofI_ne_zero (by have := (hp.2.2.2.2.2 i j hi' hj').2.2.2.1; omega)
    simp only [α, x]; grind
  rw [hNum, hSumα, hSq] at hJ
  have hdiv := nsp_div_le_of_le_mul hWPos (by
    rw [CReal.mul_comm (nurbsSsiPatchHomog p 3 u v)] at hJ; exact hJ)
  have hWNe : nurbsSsiPatchHomog p 3 u v ≠ 0 := fun z => hWPos.2 z.symm
  have hEq : (lv * nurbsSsiPatchHomog p 3 u v * (lv * nurbsSsiPatchHomog p 3 u v)) /
      nurbsSsiPatchHomog p 3 u v = lv * lv * nurbsSsiPatchHomog p 3 u v := by grind
  rwa [hEq] at hdiv

/-- Export 5 Plane branch: exact zero-margin Bernstein convex-hull pruning soundness. -/
private theorem nsp_analytic_prune_plane (s : VkabSurfModel) {p : NurbsSsiPatchModel}
    (hp : NurbsSsiPatchValid p 4096 64) (hPl : s.kind = vkabSurfPlane)
    {u v : CReal} (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    (nurbsSsiAnalyticPrune s p = nurbsSsiPrunePos →
      (0 : CReal) < nurbsSsiSurfEvalCReal s (nurbsSsiPatchEvalCReal p u v)) ∧
    (nurbsSsiAnalyticPrune s p = nurbsSsiPruneNeg →
      nurbsSsiSurfEvalCReal s (nurbsSsiPatchEvalCReal p u v) < (0 : CReal)) := by
  have hWPos := nurbsSsi_patch_den_pos hp hu0 hu1 hv0 hv1
  have hLoc := nsp_local_coord_bernstein s hp hu0 hu1 hv0 hv1
  dsimp only at hLoc
  unfold nurbsSsiAnalyticPrune nurbsSsiSurfEvalCReal
  simp only [hPl, ↓reduceIte]
  have hLocZ : (nurbsSsiSurfLocalCReal s (nurbsSsiPatchEvalCReal p u v)).2.2 =
      sumUpTo (fun i => sumUpTo (fun j =>
        nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2))
        p.degV) p.degU / nurbsSsiPatchHomog p 3 u v := hLoc.2.2
  rw [hLocZ]
  constructor
  · intro hPos
    have hall : (nurbsSsiPatchIndices p.degU p.degV).all
        (fun x => decide (0 < nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (x.1 * 4 + x.2)) 2)) =
        true :=
      Classical.byContradiction fun hf => by
        simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte] at hPos
        split at hPos <;> (simp [nurbsSsiPrunePos, nurbsSsiPruneNeg, nurbsSsiMayIntersect] at hPos)
    have h1 : (1 : CReal) ≤ sumUpTo (fun i => sumUpTo (fun j =>
        nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2))
        p.degV) p.degU := by
      have hsum1 : sumUpTo (fun i => sumUpTo (fun j =>
          nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v) p.degV) p.degU = 1 := by
        have hin (i : Nat) : sumUpTo (fun j =>
            nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v) p.degV =
            nurbsSsiBernstein p.degU i u := by
          rw [nsp_sumUpTo_mul_left,
            nurbsSsi_bernstein_sum_one p.degV hp.2.2.2.1 hp.2.2.2.2.1 v, CReal.mul_one]
        rw [nsp_sumUpTo_congr p.degU (fun i _ => hin i),
          nurbsSsi_bernstein_sum_one p.degU hp.2.1 hp.2.2.1 u]
      rw [← hsum1]
      refine nsp_sumUpTo_le p.degU fun i hi' => nsp_sumUpTo_le p.degV fun j hj' => ?_
      have hposI : 0 < nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2 :=
        of_decide_eq_true (List.all_eq_true.mp hall (i, j) (nsp_mem_patchIndices hi' hj'))
      have hge1 : (1 : CReal) ≤
          nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2) :=
        nsp_ofI_le (a := 1) (by omega)
      simpa [CReal.mul_one] using CReal.mul_le_mul_of_nonneg_left hge1
        (nsp_mul_nonneg (nurbsSsi_bernstein_nonneg p.degU i hu0 hu1)
          (nurbsSsi_bernstein_nonneg p.degV j hv0 hv1))
    exact nsp_lt_div_of_mul_lt hWPos (by
      rw [CReal.zero_mul]; exact nsp_lt_of_lt_of_le ((nsp_ofRat_lt_iff 0 1).mpr (by decide)) h1)
  · intro hNeg
    have hall : (nurbsSsiPatchIndices p.degU p.degV).all
        (fun x => decide (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (x.1 * 4 + x.2)) 2 < 0)) =
        true :=
      Classical.byContradiction fun hf => by
        by_cases hP : (nurbsSsiPatchIndices p.degU p.degV).all
            (fun x => decide (0 < nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (x.1 * 4 + x.2)) 2)) =
            true
        · simp [hP, nurbsSsiPrunePos, nurbsSsiPruneNeg] at hNeg
        · simp [hP, Bool.eq_false_iff.mpr hf, nurbsSsiMayIntersect, nurbsSsiPruneNeg] at hNeg
    have h1 : sumUpTo (fun i => sumUpTo (fun j =>
        nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2))
        p.degV) p.degU ≤ -1 := by
      have hsum1 : sumUpTo (fun i => sumUpTo (fun j =>
          nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v * (-1))
          p.degV) p.degU = -1 := by
        have hin (i : Nat) : sumUpTo (fun j =>
            nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v * (-1)) p.degV =
            nurbsSsiBernstein p.degU i u * (-1) := by
          rw [nsp_sumUpTo_mul_right, nsp_sumUpTo_mul_left,
            nurbsSsi_bernstein_sum_one p.degV hp.2.2.2.1 hp.2.2.2.2.1 v, CReal.mul_one]
        rw [nsp_sumUpTo_congr p.degU (fun i _ => hin i), nsp_sumUpTo_mul_right,
          nurbsSsi_bernstein_sum_one p.degU hp.2.1 hp.2.2.1 u, CReal.one_mul]
      rw [← hsum1]
      refine nsp_sumUpTo_le p.degU fun i hi' => nsp_sumUpTo_le p.degV fun j hj' => ?_
      have hnegI : nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2 < 0 :=
        of_decide_eq_true (List.all_eq_true.mp hall (i, j) (nsp_mem_patchIndices hi' hj'))
      have hM1 : nurbsSsiCRealOfInt (-1) = (-1 : CReal) := nsp_ofI_neg 1
      have hleM1 :
          nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2) ≤
          (-1 : CReal) := by
        rw [← hM1]; exact nsp_ofI_le (by omega)
      exact CReal.mul_le_mul_of_nonneg_left hleM1
        (nsp_mul_nonneg (nurbsSsi_bernstein_nonneg p.degU i hu0 hu1)
          (nurbsSsi_bernstein_nonneg p.degV j hv0 hv1))
    exact nsp_div_lt_of_lt_mul hWPos (by
      rw [CReal.zero_mul]
      have hM10 : (-1 : CReal) < 0 := by
        have h := nsp_ofI_lt (a := -1) (b := 0) (by decide)
        rwa [nsp_ofI_neg 1] at h
      exact nsp_lt_of_le_of_lt h1 hM10)

/-- Export 5 Cylinder branch: zero-margin Jensen + local AABB pruning soundness. -/
private theorem nsp_analytic_prune_cylinder (s : VkabSurfModel) {p : NurbsSsiPatchModel}
    (hp : NurbsSsiPatchValid p 4096 64) (hPl : s.kind ≠ vkabSurfPlane)
    (hCyl : s.kind = vkabSurfCylinder)
    {u v : CReal} (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    (nurbsSsiAnalyticPrune s p = nurbsSsiPrunePos →
      (0 : CReal) < nurbsSsiSurfEvalCReal s (nurbsSsiPatchEvalCReal p u v)) ∧
    (nurbsSsiAnalyticPrune s p = nurbsSsiPruneNeg →
      nurbsSsiSurfEvalCReal s (nurbsSsiPatchEvalCReal p u v) < (0 : CReal)) := by
  have hWPos := nurbsSsi_patch_den_pos hp hu0 hu1 hv0 hv1
  have hLoc := nsp_local_coord_bernstein s hp hu0 hu1 hv0 hv1
  dsimp only at hLoc
  let loc := nurbsSsiSurfLocalCReal s (nurbsSsiPatchEvalCReal p u v)
  have hBx := nsp_local_coord_bound s hp hu0 hu1 hv0 hv1 0
  have hBy := nsp_local_coord_bound s hp hu0 hu1 hv0 hv1 1
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hBx hBy
  have hxMin := nurbsSsi_minSq_sound hBx.1 hBx.2
  have hyMin := nurbsSsi_minSq_sound hBy.1 hBy.2
  unfold nurbsSsiAnalyticPrune nurbsSsiSurfEvalCReal
  simp only [hPl, ↓reduceIte]
  simp only [hCyl, ↓reduceIte]
  constructor
  · intro hPos
    have hItePos : ∀ {P Q : Prop} [Decidable P] [Decidable Q],
        (if P then nurbsSsiPruneNeg else if Q then nurbsSsiPrunePos else nurbsSsiMayIntersect) =
          nurbsSsiPrunePos → Q := by
      intro P Q _ _ h
      by_cases hp' : P
      · rw [ite_eq_left hp'] at h; simp [nurbsSsiPrunePos, nurbsSsiPruneNeg] at h
      · rw [ite_eq_right hp'] at h
        by_cases hq' : Q
        · exact hq'
        · rw [ite_eq_right hq'] at h; simp [nurbsSsiPrunePos, nurbsSsiMayIntersect] at h
    have hgt := hItePos hPos
    have hltC := nsp_ofI_lt hgt
    simp only [nsp_ofI_add, nsp_ofI_mul] at hltC
    have hle := nsp_add_le hxMin hyMin
    have hlt := nsp_lt_of_lt_of_le hltC hle
    exact ⟨CReal.sub_nonneg_iff.mpr hlt.1,
      fun hz => hlt.2 (CReal.sub_eq_zero_iff.mp hz.symm).symm⟩
  · intro hNeg
    have hall : (nurbsSsiPatchIndices p.degU p.degV).all (fun x =>
        let pt := nurbsSsiCtrlAt p.ctrl (x.1 * 4 + x.2)
        let hlx := nurbsSsiLocalHl s pt 0; let hly := nurbsSsiLocalHl s pt 1
        let rhs := (pt.w * ((s.frameScale : Int) * s.r1)) * (pt.w * ((s.frameScale : Int) * s.r1))
        decide (hlx * hlx + hly * hly < rhs)) = true :=
      Classical.byContradiction fun hf => by
        rw [ite_eq_right hf] at hNeg
        have hNoNeg : ∀ (P : Prop) [Decidable P],
            (if P then nurbsSsiPrunePos else nurbsSsiMayIntersect) ≠ nurbsSsiPruneNeg :=
          fun P _ => by
            by_cases h : P <;> simp [h, nurbsSsiPrunePos, nurbsSsiMayIntersect, nurbsSsiPruneNeg]
        exact absurd hNeg (hNoNeg _)
    have hJx := nsp_jensen_local_axis s hp hu0 hu1 hv0 hv1 0 loc.1 hLoc.1
    have hJy := nsp_jensen_local_axis s hp hu0 hu1 hv0 hv1 1 loc.2.1 hLoc.2.1
    have hSum := nsp_add_le hJx hJy
    have hPtLt : sumUpTo (fun i => sumUpTo (fun j =>
        nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          ((nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) *
            nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) +
            nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) *
            nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1)) /
           nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)) p.degV) p.degU <
        (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
        (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
        nurbsSsiPatchHomog p 3 u v := by
      have h164 : (0 : CReal) < 1 / nurbsSsiCRealOfInt 64 :=
        nsp_lt_div_of_mul_lt (nsp_ofI_pos (by decide))
          (by rw [CReal.zero_mul]; exact (nsp_ofRat_lt_iff 0 1).mpr (by decide))
      have hsum1 : sumUpTo (fun i => sumUpTo (fun j =>
          nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
            (1 / nurbsSsiCRealOfInt 64)) p.degV) p.degU = 1 / nurbsSsiCRealOfInt 64 := by
        have hin (i : Nat) : sumUpTo (fun j =>
            nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
              (1 / nurbsSsiCRealOfInt 64)) p.degV =
            nurbsSsiBernstein p.degU i u * (1 / nurbsSsiCRealOfInt 64) := by
          rw [nsp_sumUpTo_mul_right, nsp_sumUpTo_mul_left,
            nurbsSsi_bernstein_sum_one p.degV hp.2.2.2.1 hp.2.2.2.2.1 v, CReal.mul_one]
        rw [nsp_sumUpTo_congr p.degU (fun i _ => hin i), nsp_sumUpTo_mul_right,
          nurbsSsi_bernstein_sum_one p.degU hp.2.1 hp.2.2.1 u, CReal.one_mul]
      have hDiff : sumUpTo (fun i => sumUpTo (fun j =>
          nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
            (1 / nurbsSsiCRealOfInt 64)) p.degV) p.degU ≤
          (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
          (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
          nurbsSsiPatchHomog p 3 u v -
          sumUpTo (fun i => sumUpTo (fun j =>
            nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
            ((nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) *
              nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) +
              nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) *
              nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1)) /
             nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)) p.degV) p.degU := by
        have hSub :
            (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
            (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
            nurbsSsiPatchHomog p 3 u v -
            sumUpTo (fun i => sumUpTo (fun j =>
              nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
              ((nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) *
                nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) +
                nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) *
                nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1)) /
               nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)) p.degV) p.degU =
            sumUpTo (fun i => sumUpTo (fun j =>
              nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
              (((nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
                (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
                nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w) -
               ((nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) *
                 nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) +
                 nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) *
                 nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1)) /
                nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w))) p.degV) p.degU := by
          unfold nurbsSsiPatchHomog
          have hneg (f : Nat → CReal) : ∀ n, -sumUpTo f n = sumUpTo (fun k => -f k) n := by
            intro n; induction n with
            | zero => rfl
            | succ n ih => simp only [sumUpTo, CReal.neg_add, ih]
          rw [CReal.sub_eq_add_neg, hneg, ← nsp_sumUpTo_mul_left, ← nsp_sumUpTo_add]
          refine nsp_sumUpTo_congr p.degU fun i _ => ?_
          rw [hneg, ← nsp_sumUpTo_mul_left, ← nsp_sumUpTo_add]
          refine nsp_sumUpTo_congr p.degV fun j _ => by simp only [nurbsSsiCtrlComp]; grind
        rw [hSub]
        refine nsp_sumUpTo_le p.degU fun i hi' => nsp_sumUpTo_le p.degV fun j hj' => ?_
        have hltI := of_decide_eq_true
          (List.all_eq_true.mp hall (i, j) (nsp_mem_patchIndices hi' hj'))
        dsimp only at hltI
        have hw1 := (hp.2.2.2.2.2 i j hi' hj').2.2.2.1
        have hw64 := (hp.2.2.2.2.2 i j hi' hj').2.2.2.2
        have hwPos : (0 : CReal) < nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w :=
          nsp_ofI_pos (by omega)
        have hwNe : nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w ≠ 0 :=
          fun z => hwPos.2 z.symm
        have hgapI : 1 ≤ ((nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w * ((s.frameScale : Int) * s.r1)) *
            ((nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w * ((s.frameScale : Int) * s.r1)) -
            (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0 *
             nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0 +
             nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1 *
             nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) := by omega
        have hgapC : (1 : CReal) ≤ _ := nsp_ofI_le hgapI
        simp only [nsp_ofI_sub, nsp_ofI_add, nsp_ofI_mul] at hgapC
        have h1w : 1 / nurbsSsiCRealOfInt 64 ≤
            1 / nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w := by
          apply nsp_le_div_of_mul_le hwPos
          rw [CReal.div_eq_mul_inv, CReal.one_mul, CReal.mul_comm, ← CReal.div_eq_mul_inv]
          exact nsp_div_le_of_le_mul (nsp_ofI_pos (by decide))
            (by rw [CReal.one_mul]; exact nsp_ofI_le hw64)
        have hdivGap : 1 / nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w ≤
            ((nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
             (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
             nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w) -
            ((nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) *
              nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) +
              nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) *
              nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1)) /
             nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w) := by
          have hle : 1 / nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w ≤
              (((nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w *
                (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1)) *
                (nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w *
                (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1)) -
                (nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) *
                 nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) +
                 nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) *
                 nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1))) /
                nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w) :=
            nsp_le_div_of_mul_le hwPos
              (by rw [CReal.div_eq_mul_inv, CReal.one_mul, CReal.inv_mul_cancel hwNe]; exact hgapC)
          have hEq : (((nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w *
              (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1)) *
              (nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w *
              (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1)) -
              (nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) *
               nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) +
               nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) *
               nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1))) /
              nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w) =
              ((nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
               (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
               nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w) -
              ((nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) *
                nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) +
                nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) *
                nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1)) /
               nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w) := by grind
          rwa [hEq] at hle
        exact CReal.mul_le_mul_of_nonneg_left (CReal.le_trans h1w hdivGap)
          (nsp_mul_nonneg (nurbsSsi_bernstein_nonneg p.degU i hu0 hu1)
            (nurbsSsi_bernstein_nonneg p.degV j hv0 hv1))
      rw [hsum1] at hDiff
      have hPosD := nsp_lt_of_lt_of_le h164 hDiff
      exact ⟨CReal.sub_nonneg_iff.mp hPosD.1, fun heq => hPosD.2 (by rw [heq, CReal.sub_self])⟩
    have hCombEq :
        sumUpTo (fun i => sumUpTo (fun j =>
          nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          (nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) *
           nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) /
           nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)) p.degV) p.degU +
        sumUpTo (fun i => sumUpTo (fun j =>
          nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          (nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) *
           nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) /
           nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)) p.degV) p.degU =
        sumUpTo (fun i => sumUpTo (fun j =>
          nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          ((nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) *
            nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) +
            nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) *
            nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1)) /
           nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)) p.degV) p.degU := by
      rw [← nsp_sumUpTo_add]; refine nsp_sumUpTo_congr p.degU fun i _ => ?_
      rw [← nsp_sumUpTo_add]; refine nsp_sumUpTo_congr p.degV fun j _ => by grind
    rw [hCombEq] at hSum
    have hLtW := nsp_lt_of_le_of_lt hSum hPtLt
    have hL : loc.1 * loc.1 * nurbsSsiPatchHomog p 3 u v +
        loc.2.1 * loc.2.1 * nurbsSsiPatchHomog p 3 u v =
        (loc.1 * loc.1 + loc.2.1 * loc.2.1) * nurbsSsiPatchHomog p 3 u v := by grind
    rw [hL] at hLtW
    have hdiv := nsp_div_lt_of_lt_mul hWPos hLtW
    have hWNe : nurbsSsiPatchHomog p 3 u v ≠ 0 := fun z => hWPos.2 z.symm
    have hEq : (loc.1 * loc.1 + loc.2.1 * loc.2.1) * nurbsSsiPatchHomog p 3 u v /
        nurbsSsiPatchHomog p 3 u v = loc.1 * loc.1 + loc.2.1 * loc.2.1 := by grind
    rw [hEq] at hdiv
    have hleN := CReal.neg_le_neg (CReal.sub_nonneg_iff.mpr hdiv.1)
    rw [CReal.neg_zero] at hleN
    have hSubEq : -((nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
        (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) -
        (loc.1 * loc.1 + loc.2.1 * loc.2.1)) =
        (loc.1 * loc.1 + loc.2.1 * loc.2.1) -
        (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
        (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) := by grind
    exact ⟨hSubEq ▸ hleN, fun hz => hdiv.2 (CReal.sub_eq_zero_iff.mp hz)⟩

/-- Export 5 Sphere branch: zero-margin Jensen + local AABB pruning soundness. -/
private theorem nsp_analytic_prune_sphere (s : VkabSurfModel) {p : NurbsSsiPatchModel}
    (hp : NurbsSsiPatchValid p 4096 64) (hPl : s.kind ≠ vkabSurfPlane)
    (hCyl : s.kind ≠ vkabSurfCylinder) (hSph : s.kind = vkabSurfSphere)
    {u v : CReal} (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    (nurbsSsiAnalyticPrune s p = nurbsSsiPrunePos →
      (0 : CReal) < nurbsSsiSurfEvalCReal s (nurbsSsiPatchEvalCReal p u v)) ∧
    (nurbsSsiAnalyticPrune s p = nurbsSsiPruneNeg →
      nurbsSsiSurfEvalCReal s (nurbsSsiPatchEvalCReal p u v) < (0 : CReal)) := by
  have hWPos := nurbsSsi_patch_den_pos hp hu0 hu1 hv0 hv1
  have hLoc := nsp_local_coord_bernstein s hp hu0 hu1 hv0 hv1
  dsimp only at hLoc
  let loc := nurbsSsiSurfLocalCReal s (nurbsSsiPatchEvalCReal p u v)
  have hBx := nsp_local_coord_bound s hp hu0 hu1 hv0 hv1 0
  have hBy := nsp_local_coord_bound s hp hu0 hu1 hv0 hv1 1
  have hBz := nsp_local_coord_bound s hp hu0 hu1 hv0 hv1 2
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
    show (2 : Nat) ≠ 1 by decide] at hBx hBy hBz
  have hxMin := nurbsSsi_minSq_sound hBx.1 hBx.2
  have hyMin := nurbsSsi_minSq_sound hBy.1 hBy.2
  have hzMin := nurbsSsi_minSq_sound hBz.1 hBz.2
  unfold nurbsSsiAnalyticPrune nurbsSsiSurfEvalCReal
  simp only [hPl, ↓reduceIte]
  simp only [hCyl, ↓reduceIte]
  simp only [hSph, ↓reduceIte]
  constructor
  · intro hPos
    have hItePos : ∀ {P Q : Prop} [Decidable P] [Decidable Q],
        (if P then nurbsSsiPruneNeg else if Q then nurbsSsiPrunePos else nurbsSsiMayIntersect) =
          nurbsSsiPrunePos → Q := by
      intro P Q _ _ h
      by_cases hp' : P
      · rw [ite_eq_left hp'] at h; simp [nurbsSsiPrunePos, nurbsSsiPruneNeg] at h
      · rw [ite_eq_right hp'] at h
        by_cases hq' : Q
        · exact hq'
        · rw [ite_eq_right hq'] at h; simp [nurbsSsiPrunePos, nurbsSsiMayIntersect] at h
    have hgt := hItePos hPos
    have hltC := nsp_ofI_lt hgt
    simp only [nsp_ofI_add, nsp_ofI_mul] at hltC
    have hle := nsp_add_le (nsp_add_le hxMin hyMin) hzMin
    have hlt := nsp_lt_of_lt_of_le hltC hle
    exact ⟨CReal.sub_nonneg_iff.mpr hlt.1,
      fun hz => hlt.2 (CReal.sub_eq_zero_iff.mp hz.symm).symm⟩
  · intro hNeg
    have hall : (nurbsSsiPatchIndices p.degU p.degV).all (fun x =>
        let pt := nurbsSsiCtrlAt p.ctrl (x.1 * 4 + x.2)
        let hlx := nurbsSsiLocalHl s pt 0; let hly := nurbsSsiLocalHl s pt 1
        let hlz := nurbsSsiLocalHl s pt 2
        let rhs := (pt.w * ((s.frameScale : Int) * s.r1)) * (pt.w * ((s.frameScale : Int) * s.r1))
        decide (hlx * hlx + hly * hly + hlz * hlz < rhs)) = true :=
      Classical.byContradiction fun hf => by
        rw [ite_eq_right hf] at hNeg
        have hNoNeg : ∀ (P : Prop) [Decidable P],
            (if P then nurbsSsiPrunePos else nurbsSsiMayIntersect) ≠ nurbsSsiPruneNeg :=
          fun P _ => by
            by_cases h : P <;> simp [h, nurbsSsiPrunePos, nurbsSsiMayIntersect, nurbsSsiPruneNeg]
        exact absurd hNeg (hNoNeg _)
    have hSum := nsp_add_le
      (nsp_add_le (nsp_jensen_local_axis s hp hu0 hu1 hv0 hv1 0 loc.1 hLoc.1)
        (nsp_jensen_local_axis s hp hu0 hu1 hv0 hv1 1 loc.2.1 hLoc.2.1))
      (nsp_jensen_local_axis s hp hu0 hu1 hv0 hv1 2 loc.2.2 hLoc.2.2)
    have h164 : (0 : CReal) < 1 / nurbsSsiCRealOfInt 64 :=
      nsp_lt_div_of_mul_lt (nsp_ofI_pos (by decide))
        (by rw [CReal.zero_mul]; exact (nsp_ofRat_lt_iff 0 1).mpr (by decide))
    have hsum1 : sumUpTo (fun i => sumUpTo (fun j =>
        nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          (1 / nurbsSsiCRealOfInt 64)) p.degV) p.degU = 1 / nurbsSsiCRealOfInt 64 := by
      have hin (i : Nat) : sumUpTo (fun j =>
          nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
            (1 / nurbsSsiCRealOfInt 64)) p.degV =
          nurbsSsiBernstein p.degU i u * (1 / nurbsSsiCRealOfInt 64) := by
        rw [nsp_sumUpTo_mul_right, nsp_sumUpTo_mul_left,
          nurbsSsi_bernstein_sum_one p.degV hp.2.2.2.1 hp.2.2.2.2.1 v, CReal.mul_one]
      rw [nsp_sumUpTo_congr p.degU (fun i _ => hin i), nsp_sumUpTo_mul_right,
        nurbsSsi_bernstein_sum_one p.degU hp.2.1 hp.2.2.1 u, CReal.one_mul]
    have hDiff : 1 / nurbsSsiCRealOfInt 64 ≤
        (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
        (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
        nurbsSsiPatchHomog p 3 u v -
        (loc.1 * loc.1 + loc.2.1 * loc.2.1 + loc.2.2 * loc.2.2) *
          nurbsSsiPatchHomog p 3 u v := by
      have hle1 : (loc.1 * loc.1 + loc.2.1 * loc.2.1 + loc.2.2 * loc.2.2) *
            nurbsSsiPatchHomog p 3 u v ≤
          sumUpTo (fun i => sumUpTo (fun j =>
            nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
            ((nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) *
              nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) +
              nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) *
              nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) +
              nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2) *
              nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2)) /
             nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)) p.degV) p.degU := by
        have hComb :
            sumUpTo (fun i => sumUpTo (fun j =>
              nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
              (nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) *
               nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) /
               nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)) p.degV) p.degU +
            sumUpTo (fun i => sumUpTo (fun j =>
              nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
              (nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) *
               nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) /
               nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)) p.degV) p.degU +
            sumUpTo (fun i => sumUpTo (fun j =>
              nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
              (nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2) *
               nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2) /
               nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)) p.degV) p.degU =
            sumUpTo (fun i => sumUpTo (fun j =>
              nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
              ((nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) *
                nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) +
                nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) *
                nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) +
                nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2) *
                nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2)) /
               nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)) p.degV) p.degU := by
          rw [← nsp_sumUpTo_add, ← nsp_sumUpTo_add]
          refine nsp_sumUpTo_congr p.degU fun i _ => ?_
          rw [← nsp_sumUpTo_add, ← nsp_sumUpTo_add]
          refine nsp_sumUpTo_congr p.degV fun j _ => by grind
        have hL : (loc.1 * loc.1 + loc.2.1 * loc.2.1 + loc.2.2 * loc.2.2) *
            nurbsSsiPatchHomog p 3 u v =
            loc.1 * loc.1 * nurbsSsiPatchHomog p 3 u v +
            loc.2.1 * loc.2.1 * nurbsSsiPatchHomog p 3 u v +
            loc.2.2 * loc.2.2 * nurbsSsiPatchHomog p 3 u v := by grind
        rw [hL, ← hComb]; exact hSum
      rw [CReal.sub_eq_add_neg]
      refine CReal.le_trans ?_ (CReal.add_le_add_left _ (CReal.neg_le_neg hle1))
      rw [← hsum1]
      have hneg (f : Nat → CReal) : ∀ n, -sumUpTo f n = sumUpTo (fun k => -f k) n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => simp only [sumUpTo, CReal.neg_add, ih]
      unfold nurbsSsiPatchHomog
      rw [hneg, ← nsp_sumUpTo_mul_left, ← nsp_sumUpTo_add]
      refine nsp_sumUpTo_le p.degU fun i hi' => ?_
      rw [hneg, ← nsp_sumUpTo_mul_left, ← nsp_sumUpTo_add]
      refine nsp_sumUpTo_le p.degV fun j hj' => ?_
      have hltI := of_decide_eq_true
        (List.all_eq_true.mp hall (i, j) (nsp_mem_patchIndices hi' hj'))
      dsimp only at hltI
      have hw1 := (hp.2.2.2.2.2 i j hi' hj').2.2.2.1
      have hw64 := (hp.2.2.2.2.2 i j hi' hj').2.2.2.2
      have hwPos : (0 : CReal) < nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w :=
        nsp_ofI_pos (by omega)
      have hwNe : nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w ≠ 0 :=
        fun z => hwPos.2 z.symm
      have hgapI : 1 ≤ ((nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w * ((s.frameScale : Int) * s.r1)) *
          ((nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w * ((s.frameScale : Int) * s.r1)) -
          (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0 *
           nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0 +
           nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1 *
           nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1 +
           nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2 *
           nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2) := by omega
      have hgapC : (1 : CReal) ≤ _ := nsp_ofI_le hgapI
      simp only [nsp_ofI_sub, nsp_ofI_add, nsp_ofI_mul] at hgapC
      have h1w : 1 / nurbsSsiCRealOfInt 64 ≤
          1 / nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w := by
        apply nsp_le_div_of_mul_le hwPos
        rw [CReal.div_eq_mul_inv, CReal.one_mul, CReal.mul_comm, ← CReal.div_eq_mul_inv]
        exact nsp_div_le_of_le_mul (nsp_ofI_pos (by decide))
          (by rw [CReal.one_mul]; exact nsp_ofI_le hw64)
      have hle : 1 / nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w ≤
          (((nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w *
            (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1)) *
            (nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w *
            (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1)) -
            (nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) *
             nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 0) +
             nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) *
             nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 1) +
             nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2) *
             nurbsSsiCRealOfInt (nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2))) /
            nurbsSsiCRealOfInt (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w) :=
        nsp_le_div_of_mul_le hwPos
          (by rw [CReal.div_eq_mul_inv, CReal.one_mul, CReal.inv_mul_cancel hwNe]; exact hgapC)
      have hm := CReal.mul_le_mul_of_nonneg_left (CReal.le_trans h1w hle)
        (nsp_mul_nonneg (nurbsSsi_bernstein_nonneg p.degU i hu0 hu1)
          (nurbsSsi_bernstein_nonneg p.degV j hv0 hv1))
      have h3 : nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 3 =
          (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w := rfl
      rw [h3]; grind
    have hPosD := nsp_lt_of_lt_of_le h164 hDiff
    have hLtW : (loc.1 * loc.1 + loc.2.1 * loc.2.1 + loc.2.2 * loc.2.2) *
          nurbsSsiPatchHomog p 3 u v <
        (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
        (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
        nurbsSsiPatchHomog p 3 u v :=
      ⟨CReal.sub_nonneg_iff.mp hPosD.1, fun heq => hPosD.2 (by rw [heq, CReal.sub_self])⟩
    have hdiv := nsp_div_lt_of_lt_mul hWPos hLtW
    have hWNe : nurbsSsiPatchHomog p 3 u v ≠ 0 := fun z => hWPos.2 z.symm
    have hEq : (loc.1 * loc.1 + loc.2.1 * loc.2.1 + loc.2.2 * loc.2.2) *
        nurbsSsiPatchHomog p 3 u v / nurbsSsiPatchHomog p 3 u v =
        loc.1 * loc.1 + loc.2.1 * loc.2.1 + loc.2.2 * loc.2.2 := by grind
    rw [hEq] at hdiv
    have hleN := CReal.neg_le_neg (CReal.sub_nonneg_iff.mpr hdiv.1)
    rw [CReal.neg_zero] at hleN
    have hSubEq : -((nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
        (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) -
        (loc.1 * loc.1 + loc.2.1 * loc.2.1 + loc.2.2 * loc.2.2)) =
        (loc.1 * loc.1 + loc.2.1 * loc.2.1 + loc.2.2 * loc.2.2) -
        (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) *
        (nurbsSsiCRealOfInt (s.frameScale : Int) * nurbsSsiCRealOfInt s.r1) := by grind
    exact ⟨hSubEq ▸ hleN, fun hz => hdiv.2 (CReal.sub_eq_zero_iff.mp hz)⟩

/-- Export 5 Cone branch: local AABB interval enclosure pruning soundness. -/
private theorem nsp_analytic_prune_cone (s : VkabSurfModel) {p : NurbsSsiPatchModel}
    (hp : NurbsSsiPatchValid p 4096 64) (hPl : s.kind ≠ vkabSurfPlane)
    (hCyl : s.kind ≠ vkabSurfCylinder) (hSph : s.kind ≠ vkabSurfSphere)
    (hCone : s.kind = vkabSurfCone)
    {u v : CReal} (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    (nurbsSsiAnalyticPrune s p = nurbsSsiPrunePos →
      (0 : CReal) < nurbsSsiSurfEvalCReal s (nurbsSsiPatchEvalCReal p u v)) ∧
    (nurbsSsiAnalyticPrune s p = nurbsSsiPruneNeg →
      nurbsSsiSurfEvalCReal s (nurbsSsiPatchEvalCReal p u v) < (0 : CReal)) := by
  let loc := nurbsSsiSurfLocalCReal s (nurbsSsiPatchEvalCReal p u v)
  have hBx := nsp_local_coord_bound s hp hu0 hu1 hv0 hv1 0
  have hBy := nsp_local_coord_bound s hp hu0 hu1 hv0 hv1 1
  have hBz := nsp_local_coord_bound s hp hu0 hu1 hv0 hv1 2
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
    show (2 : Nat) ≠ 1 by decide] at hBx hBy hBz
  have hxMin := nurbsSsi_minSq_sound hBx.1 hBx.2
  have hxMax := nurbsSsi_maxSq_sound hBx.1 hBx.2
  have hyMin := nurbsSsi_minSq_sound hBy.1 hBy.2
  have hyMax := nurbsSsi_maxSq_sound hBy.1 hBy.2
  have hzMin := nurbsSsi_minSq_sound hBz.1 hBz.2
  have hzMax := nurbsSsi_maxSq_sound hBz.1 hBz.2
  unfold nurbsSsiAnalyticPrune nurbsSsiSurfEvalCReal
  simp only [hPl, ↓reduceIte]
  simp only [hCyl, ↓reduceIte]
  simp only [hSph, ↓reduceIte]
  simp only [hCone, ↓reduceIte]
  have hr1Nn : (0 : CReal) ≤ nurbsSsiCRealOfInt s.r1 * nurbsSsiCRealOfInt s.r1 := CReal.sq_nonneg _
  have hr2Nn : (0 : CReal) ≤ nurbsSsiCRealOfInt s.r2 * nurbsSsiCRealOfInt s.r2 := CReal.sq_nonneg _
  constructor
  · intro hPos
    have hItePos : ∀ {P Q : Prop} [Decidable P] [Decidable Q],
        (if P then nurbsSsiPrunePos else if Q then nurbsSsiPruneNeg else nurbsSsiMayIntersect) =
          nurbsSsiPrunePos → P := by
      intro P Q _ _ h
      by_cases hp' : P
      · exact hp'
      · rw [ite_eq_right hp'] at h
        by_cases hq' : Q <;>
          simp [hq', nurbsSsiPrunePos, nurbsSsiPruneNeg, nurbsSsiMayIntersect] at h
    have hgt := hItePos hPos
    have hltC := nsp_ofI_lt hgt; simp only [nsp_ofI_add, nsp_ofI_mul] at hltC
    have h1 := CReal.mul_le_mul_of_nonneg_left hzMax hr1Nn
    have h2 := CReal.mul_le_mul_of_nonneg_left (nsp_add_le hxMin hyMin) hr2Nn
    have hlt := nsp_lt_of_le_of_lt h1 (nsp_lt_of_lt_of_le hltC h2)
    exact ⟨CReal.sub_nonneg_iff.mpr hlt.1,
      fun hz => hlt.2 (CReal.sub_eq_zero_iff.mp hz.symm).symm⟩
  · intro hNeg
    have hIteNeg : ∀ {P Q : Prop} [Decidable P] [Decidable Q],
        (if P then nurbsSsiPrunePos else if Q then nurbsSsiPruneNeg else nurbsSsiMayIntersect) =
          nurbsSsiPruneNeg → Q := by
      intro P Q _ _ h
      by_cases hp' : P
      · rw [ite_eq_left hp'] at h; simp [nurbsSsiPrunePos, nurbsSsiPruneNeg] at h
      · rw [ite_eq_right hp'] at h
        by_cases hq' : Q
        · exact hq'
        · rw [ite_eq_right hq'] at h; simp [nurbsSsiPruneNeg, nurbsSsiMayIntersect] at h
    have hltI := hIteNeg hNeg
    have hltC := nsp_ofI_lt hltI; simp only [nsp_ofI_add, nsp_ofI_mul] at hltC
    have h1 := CReal.mul_le_mul_of_nonneg_left (nsp_add_le hxMax hyMax) hr2Nn
    have h2 := CReal.mul_le_mul_of_nonneg_left hzMin hr1Nn
    have hlt := nsp_lt_of_le_of_lt h1 (nsp_lt_of_lt_of_le hltC h2)
    have hleN := CReal.neg_le_neg (CReal.sub_nonneg_iff.mpr hlt.1); rw [CReal.neg_zero] at hleN
    have hSubEq : -((nurbsSsiCRealOfInt s.r1 * nurbsSsiCRealOfInt s.r1) * (loc.2.2 * loc.2.2) -
        (nurbsSsiCRealOfInt s.r2 * nurbsSsiCRealOfInt s.r2) *
          (loc.1 * loc.1 + loc.2.1 * loc.2.1)) =
        (nurbsSsiCRealOfInt s.r2 * nurbsSsiCRealOfInt s.r2) *
          (loc.1 * loc.1 + loc.2.1 * loc.2.1) -
        (nurbsSsiCRealOfInt s.r1 * nurbsSsiCRealOfInt s.r1) * (loc.2.2 * loc.2.2) := by grind
    exact ⟨hSubEq ▸ hleN, fun hz => hlt.2 (CReal.sub_eq_zero_iff.mp hz)⟩

/-- **[EXPORT 5 FLAGSHIP — ALL 4 SURFACES]** Zero-false-pruning soundness in `CReal³` for
`Plane` (exact zero-margin Bernstein convex hull), `Cylinder` (zero-margin Jensen + local AABB),
`Sphere` (zero-margin Jensen + local AABB), and `Cone` (local AABB interval enclosure)! -/
public theorem nurbs_analytic_hull_prune_sound {s : VkabSurfModel} {p : NurbsSsiPatchModel}
    (hs : NurbsSsiAnalyticSurfValid s) (hp : NurbsSsiPatchValid p 4096 64)
    {u v : CReal} (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    (nurbsSsiAnalyticPrune s p = nurbsSsiPrunePos →
      (0 : CReal) < nurbsSsiSurfEvalCReal s (nurbsSsiPatchEvalCReal p u v)) ∧
    (nurbsSsiAnalyticPrune s p = nurbsSsiPruneNeg →
      nurbsSsiSurfEvalCReal s (nurbsSsiPatchEvalCReal p u v) < (0 : CReal)) := by
  by_cases hPl : s.kind = vkabSurfPlane
  · exact nsp_analytic_prune_plane s hp hPl hu0 hu1 hv0 hv1
  · by_cases hCyl : s.kind = vkabSurfCylinder
    · exact nsp_analytic_prune_cylinder s hp hPl hCyl hu0 hu1 hv0 hv1
    · by_cases hSph : s.kind = vkabSurfSphere
      · exact nsp_analytic_prune_sphere s hp hPl hCyl hSph hu0 hu1 hv0 hv1
      · have hCone : s.kind = vkabSurfCone := by
          have := hs.2.1
          unfold vkabSurfPlane vkabSurfCylinder vkabSurfCone vkabSurfSphere at *
          omega
        exact nsp_analytic_prune_cone s hp hPl hCyl hSph hCone hu0 hu1 hv0 hv1

/-- **[EXPORT 5 PLANE COROLLARY]** Direct zero-margin plane hull pruning specialization. -/
public theorem nurbs_plane_hull_prune_sound {s : VkabSurfModel} {p : NurbsSsiPatchModel}
    (hs : NurbsSsiAnalyticSurfValid s) (_hPlane : s.kind = vkabSurfPlane)
    (hp : NurbsSsiPatchValid p 4096 64)
    {u v : CReal} (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    (nurbsSsiAnalyticPrune s p = nurbsSsiPrunePos →
      (0 : CReal) < nurbsSsiSurfEvalCReal s (nurbsSsiPatchEvalCReal p u v)) ∧
    (nurbsSsiAnalyticPrune s p = nurbsSsiPruneNeg →
      nurbsSsiSurfEvalCReal s (nurbsSsiPatchEvalCReal p u v) < (0 : CReal)) :=
  nurbs_analytic_hull_prune_sound hs hp hu0 hu1 hv0 hv1

/-! ## 2. Export 6: NURBS ∩ NURBS Disjointness & Normal-Cone Transversality (`CReal³`) -/

/-- **[EXPORT 6 FLAGSHIP — DISJOINTNESS]** When `brep_nurbs_patch_pair_prune_and_cone` returns
`DISJOINT`, the two rational Bézier patches are provably disjoint everywhere in `CReal³`! -/
public theorem nurbs_patch_pair_disjoint_sound {p1 p2 : NurbsSsiPatchModel}
    (hp1 : NurbsSsiPatchValid p1 4096 64) (hp2 : NurbsSsiPatchValid p2 4096 64)
    (hdisj : (nurbsSsiPatchPairGate p1 p2).status = nurbsSsiPairDisjoint)
    {u1 v1 u2 v2 : CReal}
    (hu10 : (0 : CReal) ≤ u1) (hu11 : u1 ≤ 1) (hv10 : (0 : CReal) ≤ v1) (hv11 : v1 ≤ 1)
    (hu20 : (0 : CReal) ≤ u2) (hu21 : u2 ≤ 1) (hv20 : (0 : CReal) ≤ v2) (hv21 : v2 ≤ 1) :
    nurbsSsiPatchEvalCReal p1 u1 v1 ≠ nurbsSsiPatchEvalCReal p2 u2 v2 := by
  have hSep (ax : Nat)
      (hsep : nurbsSsiPatchAxisBound p1 ax true < nurbsSsiPatchAxisBound p2 ax false ∨
              nurbsSsiPatchAxisBound p2 ax true < nurbsSsiPatchAxisBound p1 ax false) :
      nurbsSsiPatchHomog p1 ax u1 v1 / nurbsSsiPatchHomog p1 3 u1 v1 ≠
      nurbsSsiPatchHomog p2 ax u2 v2 / nurbsSsiPatchHomog p2 3 u2 v2 := by
    have hb1 := nurbsSsi_patchAxisBound_sound hp1 ax hu10 hu11 hv10 hv11
    have hb2 := nurbsSsi_patchAxisBound_sound hp2 ax hu20 hu21 hv20 hv21
    have hSPos : (0 : CReal) < nurbsSsiCRealOfInt nurbsSsiAabbScale := nsp_ofI_pos (by decide)
    intro heq
    rcases hsep with hlt | hlt
    · have hltC := nsp_ofI_lt hlt
      have hdiv := nsp_div_lt_of_lt_mul hSPos (by
        have hSNe : nurbsSsiCRealOfInt nurbsSsiAabbScale ≠ 0 := fun z => hSPos.2 z.symm
        have := CReal.mul_inv_cancel hSNe
        have hEq : nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p2 ax false) /
            nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt nurbsSsiAabbScale =
            nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p2 ax false) := by grind
        rw [hEq]; exact hltC)
      have hcontra := nsp_lt_of_le_of_lt hb1.2 (nsp_lt_of_lt_of_le hdiv hb2.1)
      exact hcontra.2 heq
    · have hltC := nsp_ofI_lt hlt
      have hdiv := nsp_div_lt_of_lt_mul hSPos (by
        have hSNe : nurbsSsiCRealOfInt nurbsSsiAabbScale ≠ 0 := fun z => hSPos.2 z.symm
        have hEq : nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p1 ax false) /
            nurbsSsiCRealOfInt nurbsSsiAabbScale * nurbsSsiCRealOfInt nurbsSsiAabbScale =
            nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p1 ax false) := by grind
        rw [hEq]; exact hltC)
      have hcontra := nsp_lt_of_le_of_lt hb2.2 (nsp_lt_of_lt_of_le hdiv hb1.1)
      exact hcontra.2 heq.symm
  unfold nurbsSsiPatchPairGate at hdisj
  intro heq
  unfold nurbsSsiPatchEvalCReal at heq
  by_cases h0 : nurbsSsiPatchAxisBound p1 0 true < nurbsSsiPatchAxisBound p2 0 false ∨
      nurbsSsiPatchAxisBound p2 0 true < nurbsSsiPatchAxisBound p1 0 false
  · exact hSep 0 h0 (congrArg Prod.fst heq)
  · by_cases h1 : nurbsSsiPatchAxisBound p1 1 true < nurbsSsiPatchAxisBound p2 1 false ∨
        nurbsSsiPatchAxisBound p2 1 true < nurbsSsiPatchAxisBound p1 1 false
    · exact hSep 1 h1 (congrArg (fun x => x.2.1) heq)
    · by_cases h2 : nurbsSsiPatchAxisBound p1 2 true < nurbsSsiPatchAxisBound p2 2 false ∨
          nurbsSsiPatchAxisBound p2 2 true < nurbsSsiPatchAxisBound p1 2 false
      · exact hSep 2 h2 (congrArg (fun x => x.2.2) heq)
      · simp only [decide_eq_false h0, decide_eq_false h1, decide_eq_false h2,
          Bool.false_eq_true, ↓reduceIte] at hdisj
        split at hdisj
        · simp [nurbsSsiPairDisjoint, nurbsSsiPairTransverse] at hdisj
        · split at hdisj
          · simp [nurbsSsiPairDisjoint, nurbsSsiPairTransverse] at hdisj
          · split at hdisj <;>
              simp [nurbsSsiPairDisjoint, nurbsSsiPairTransverse, nurbsSsiPairIndet] at hdisj

/-- Control-net tangent interval soundness: `(W * ∂_dir H - H * ∂_dir W) / deg_dir` lies in
`[nurbsSsiPatchTanBound ... false, nurbsSsiPatchTanBound ... true]`. -/
private theorem nsp_patchTanBound_sound {p : NurbsSsiPatchModel} {cb wb : Int}
    (hv : NurbsSsiPatchValid p cb wb) (dir axis : Nat) {u v : CReal}
    (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    let val := if dir = 0 then
        (nurbsSsiPatchHomog p 3 u v * nurbsSsiPatchDuHomog p axis u v -
         nurbsSsiPatchHomog p axis u v * nurbsSsiPatchDuHomog p 3 u v) /
          nurbsSsiCRealOfInt (p.degU : Int)
      else
        (nurbsSsiPatchHomog p 3 u v * nurbsSsiPatchDvHomog p axis u v -
         nurbsSsiPatchHomog p axis u v * nurbsSsiPatchDvHomog p 3 u v) /
          nurbsSsiCRealOfInt (p.degV : Int)
    nurbsSsiCRealOfInt (nurbsSsiPatchTanBound p dir axis false) ≤ val ∧
    val ≤ nurbsSsiCRealOfInt (nurbsSsiPatchTanBound p dir axis true) := by
  unfold nurbsSsiPatchTanBound
  dsimp only
  have hW := nsp_bernstein2_bounds hv.2.2.1 hv.2.2.2.2.1 hu0 hu1 hv0 hv1
    (f := fun i j =>
      nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 3))
    (lo := nurbsSsiCRealOfInt (nurbsSsiListMin
      ((nurbsSsiPatchIndices p.degU p.degV).map fun (i, j) =>
        (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)))
    (hi := nurbsSsiCRealOfInt (nurbsSsiListMax
      ((nurbsSsiPatchIndices p.degU p.degV).map fun (i, j) =>
        (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)))
    (fun i j hi' hj' =>
      nsp_ofI_le (nsp_listMin_le (List.mem_map.mpr ⟨(i, j), nsp_mem_patchIndices hi' hj', rfl⟩)))
    (fun i j hi' hj' =>
      nsp_ofI_le (nsp_le_listMax (List.mem_map.mpr ⟨(i, j), nsp_mem_patchIndices hi' hj', rfl⟩)))
  have hH := nsp_bernstein2_bounds hv.2.2.1 hv.2.2.2.2.1 hu0 hu1 hv0 hv1
    (f := fun i j =>
      nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis))
    (lo := nurbsSsiCRealOfInt (nurbsSsiListMin
      ((nurbsSsiPatchIndices p.degU p.degV).map fun (i, j) =>
        nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis)))
    (hi := nurbsSsiCRealOfInt (nurbsSsiListMax
      ((nurbsSsiPatchIndices p.degU p.degV).map fun (i, j) =>
        nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis)))
    (fun i j hi' hj' =>
      nsp_ofI_le (nsp_listMin_le (List.mem_map.mpr ⟨(i, j), nsp_mem_patchIndices hi' hj', rfl⟩)))
    (fun i j hi' hj' =>
      nsp_ofI_le (nsp_le_listMax (List.mem_map.mpr ⟨(i, j), nsp_mem_patchIndices hi' hj', rfl⟩)))
  by_cases hd0 : dir = 0
  · subst hd0
    simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true]
    have hduNe : nurbsSsiCRealOfInt (p.degU : Int) ≠ 0 :=
      nsp_ofI_ne_zero (by have := hv.2.1; omega)
    have hDw := nsp_bernstein2_bounds (du := p.degU - 1) (dv := p.degV)
      (by have := hv.2.2.1; omega) hv.2.2.2.2.1 hu0 hu1 hv0 hv1
      (f := fun i j => nurbsSsiCRealOfInt
        (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl ((i + 1) * 4 + j)) 3 -
         nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 3))
      (lo := nurbsSsiCRealOfInt (nurbsSsiListMin
        ((nurbsSsiPatchIndices (p.degU - 1) p.degV).map fun (i, j) =>
          (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 4)).w - (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)))
      (hi := nurbsSsiCRealOfInt (nurbsSsiListMax
        ((nurbsSsiPatchIndices (p.degU - 1) p.degV).map fun (i, j) =>
          (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 4)).w - (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)))
      (fun i j hi' hj' => nsp_ofI_le (nsp_listMin_le (List.mem_map.mpr
        ⟨(i, j), nsp_mem_patchIndices hi' hj',
          by simp only [show i * 4 + j + 4 = (i + 1) * 4 + j by omega]; rfl⟩)))
      (fun i j hi' hj' => nsp_ofI_le (nsp_le_listMax (List.mem_map.mpr
        ⟨(i, j), nsp_mem_patchIndices hi' hj',
          by simp only [show i * 4 + j + 4 = (i + 1) * 4 + j by omega]; rfl⟩)))
    have hDh := nsp_bernstein2_bounds (du := p.degU - 1) (dv := p.degV)
      (by have := hv.2.2.1; omega) hv.2.2.2.2.1 hu0 hu1 hv0 hv1
      (f := fun i j => nurbsSsiCRealOfInt
        (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl ((i + 1) * 4 + j)) axis -
         nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis))
      (lo := nurbsSsiCRealOfInt (nurbsSsiListMin
        ((nurbsSsiPatchIndices (p.degU - 1) p.degV).map fun (i, j) =>
          nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 4)) axis -
          nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis)))
      (hi := nurbsSsiCRealOfInt (nurbsSsiListMax
        ((nurbsSsiPatchIndices (p.degU - 1) p.degV).map fun (i, j) =>
          nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 4)) axis -
          nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis)))
      (fun i j hi' hj' => nsp_ofI_le (nsp_listMin_le (List.mem_map.mpr
        ⟨(i, j), nsp_mem_patchIndices hi' hj',
          by simp only [show i * 4 + j + 4 = (i + 1) * 4 + j by omega]⟩)))
      (fun i j hi' hj' => nsp_ofI_le (nsp_le_listMax (List.mem_map.mpr
        ⟨(i, j), nsp_mem_patchIndices hi' hj',
          by simp only [show i * 4 + j + 4 = (i + 1) * 4 + j by omega]⟩)))
    have hp1 := nurbsSsi_ivMul_sound hW.1 hW.2 hDh.1 hDh.2
    have hp2 := nurbsSsi_ivMul_sound hH.1 hH.2 hDw.1 hDw.2
    unfold nurbsSsiPatchHomog nurbsSsiPatchDuHomog
    rw [nsp_cancel_factor hduNe, nsp_ofI_sub, nsp_ofI_sub]
    exact ⟨nsp_sub_le_sub hp1.1 hp2.2, nsp_sub_le_sub hp1.2 hp2.1⟩
  · simp only [hd0, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true]
    have hdvNe : nurbsSsiCRealOfInt (p.degV : Int) ≠ 0 :=
      nsp_ofI_ne_zero (by have := hv.2.2.2.1; omega)
    have hDw := nsp_bernstein2_bounds (du := p.degU) (dv := p.degV - 1)
      hv.2.2.1 (by have := hv.2.2.2.2.1; omega) hu0 hu1 hv0 hv1
      (f := fun i j => nurbsSsiCRealOfInt
        (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 1)) 3 -
         nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 3))
      (lo := nurbsSsiCRealOfInt (nurbsSsiListMin
        ((nurbsSsiPatchIndices p.degU (p.degV - 1)).map fun (i, j) =>
          (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 1)).w - (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)))
      (hi := nurbsSsiCRealOfInt (nurbsSsiListMax
        ((nurbsSsiPatchIndices p.degU (p.degV - 1)).map fun (i, j) =>
          (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 1)).w - (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w)))
      (fun i j hi' hj' =>
        nsp_ofI_le (nsp_listMin_le (List.mem_map.mpr ⟨(i, j), nsp_mem_patchIndices hi' hj', rfl⟩)))
      (fun i j hi' hj' =>
        nsp_ofI_le (nsp_le_listMax (List.mem_map.mpr ⟨(i, j), nsp_mem_patchIndices hi' hj', rfl⟩)))
    have hDh := nsp_bernstein2_bounds (du := p.degU) (dv := p.degV - 1)
      hv.2.2.1 (by have := hv.2.2.2.2.1; omega) hu0 hu1 hv0 hv1
      (f := fun i j => nurbsSsiCRealOfInt
        (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 1)) axis -
         nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis))
      (lo := nurbsSsiCRealOfInt (nurbsSsiListMin
        ((nurbsSsiPatchIndices p.degU (p.degV - 1)).map fun (i, j) =>
          nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 1)) axis -
          nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis)))
      (hi := nurbsSsiCRealOfInt (nurbsSsiListMax
        ((nurbsSsiPatchIndices p.degU (p.degV - 1)).map fun (i, j) =>
          nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 1)) axis -
          nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis)))
      (fun i j hi' hj' =>
        nsp_ofI_le (nsp_listMin_le (List.mem_map.mpr ⟨(i, j), nsp_mem_patchIndices hi' hj', rfl⟩)))
      (fun i j hi' hj' =>
        nsp_ofI_le (nsp_le_listMax (List.mem_map.mpr ⟨(i, j), nsp_mem_patchIndices hi' hj', rfl⟩)))
    have hp1 := nurbsSsi_ivMul_sound hW.1 hW.2 hDh.1 hDh.2
    have hp2 := nurbsSsi_ivMul_sound hH.1 hH.2 hDw.1 hDw.2
    unfold nurbsSsiPatchHomog nurbsSsiPatchDvHomog
    rw [nsp_cancel_factor hdvNe, nsp_ofI_sub, nsp_ofI_sub]
    exact ⟨nsp_sub_le_sub hp1.1 hp2.2, nsp_sub_le_sub hp1.2 hp2.1⟩

/-- Normal-cone interval soundness for `N(u, v) / (du * dv)`. -/
private theorem nsp_patchNormBound_sound {p : NurbsSsiPatchModel} {cb wb : Int}
    (hv : NurbsSsiPatchValid p cb wb) (axis : Nat) (hax : axis < 3) {u v : CReal}
    (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    let n := nurbsSsiPatchNormalCReal p u v
    let sc := nurbsSsiCRealOfInt (p.degU : Int) * nurbsSsiCRealOfInt (p.degV : Int)
    let nv := (if axis = 0 then n.1 else if axis = 1 then n.2.1 else n.2.2) / sc
    nurbsSsiCRealOfInt (nurbsSsiPatchNormBound p axis false) ≤ nv ∧
    nv ≤ nurbsSsiCRealOfInt (nurbsSsiPatchNormBound p axis true) := by
  have hduNe : nurbsSsiCRealOfInt (p.degU : Int) ≠ 0 := nsp_ofI_ne_zero (by have := hv.2.1; omega)
  have hdvNe : nurbsSsiCRealOfInt (p.degV : Int) ≠ 0 :=
    nsp_ofI_ne_zero (by have := hv.2.2.2.1; omega)
  have haxC : axis = 0 ∨ axis = 1 ∨ axis = 2 := by omega
  rcases haxC with rfl | rfl | rfl <;>
    (unfold nurbsSsiPatchNormBound nurbsSsiPatchNormalCReal; dsimp only
     simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
       show (2 : Nat) ≠ 1 by decide])
  · have hua := nsp_patchTanBound_sound hv 0 1 hu0 hu1 hv0 hv1
    have hub := nsp_patchTanBound_sound hv 0 2 hu0 hu1 hv0 hv1
    have hva := nsp_patchTanBound_sound hv 1 1 hu0 hu1 hv0 hv1
    have hvb := nsp_patchTanBound_sound hv 1 2 hu0 hu1 hv0 hv1
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hua hub hva hvb
    have hp1 := nurbsSsi_ivMul_sound hua.1 hua.2 hvb.1 hvb.2
    have hp2 := nurbsSsi_ivMul_sound hub.1 hub.2 hva.1 hva.2
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, nsp_ofI_sub]
    have hEq := nsp_cross_div hduNe hdvNe
      (nurbsSsiPatchHomog p 3 u v * nurbsSsiPatchDuHomog p 1 u v -
       nurbsSsiPatchHomog p 1 u v * nurbsSsiPatchDuHomog p 3 u v)
      (nurbsSsiPatchHomog p 3 u v * nurbsSsiPatchDuHomog p 2 u v -
       nurbsSsiPatchHomog p 2 u v * nurbsSsiPatchDuHomog p 3 u v)
      (nurbsSsiPatchHomog p 3 u v * nurbsSsiPatchDvHomog p 1 u v -
       nurbsSsiPatchHomog p 1 u v * nurbsSsiPatchDvHomog p 3 u v)
      (nurbsSsiPatchHomog p 3 u v * nurbsSsiPatchDvHomog p 2 u v -
       nurbsSsiPatchHomog p 2 u v * nurbsSsiPatchDvHomog p 3 u v)
    rw [hEq]
    exact ⟨nsp_sub_le_sub hp1.1 hp2.2, nsp_sub_le_sub hp1.2 hp2.1⟩
  · have hua := nsp_patchTanBound_sound hv 0 2 hu0 hu1 hv0 hv1
    have hub := nsp_patchTanBound_sound hv 0 0 hu0 hu1 hv0 hv1
    have hva := nsp_patchTanBound_sound hv 1 2 hu0 hu1 hv0 hv1
    have hvb := nsp_patchTanBound_sound hv 1 0 hu0 hu1 hv0 hv1
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hua hub hva hvb
    have hp1 := nurbsSsi_ivMul_sound hua.1 hua.2 hvb.1 hvb.2
    have hp2 := nurbsSsi_ivMul_sound hub.1 hub.2 hva.1 hva.2
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, nsp_ofI_sub]
    have hEq := nsp_cross_div hduNe hdvNe
      (nurbsSsiPatchHomog p 3 u v * nurbsSsiPatchDuHomog p 2 u v -
       nurbsSsiPatchHomog p 2 u v * nurbsSsiPatchDuHomog p 3 u v)
      (nurbsSsiPatchHomog p 3 u v * nurbsSsiPatchDuHomog p 0 u v -
       nurbsSsiPatchHomog p 0 u v * nurbsSsiPatchDuHomog p 3 u v)
      (nurbsSsiPatchHomog p 3 u v * nurbsSsiPatchDvHomog p 2 u v -
       nurbsSsiPatchHomog p 2 u v * nurbsSsiPatchDvHomog p 3 u v)
      (nurbsSsiPatchHomog p 3 u v * nurbsSsiPatchDvHomog p 0 u v -
       nurbsSsiPatchHomog p 0 u v * nurbsSsiPatchDvHomog p 3 u v)
    rw [hEq]
    exact ⟨nsp_sub_le_sub hp1.1 hp2.2, nsp_sub_le_sub hp1.2 hp2.1⟩
  · have hua := nsp_patchTanBound_sound hv 0 0 hu0 hu1 hv0 hv1
    have hub := nsp_patchTanBound_sound hv 0 1 hu0 hu1 hv0 hv1
    have hva := nsp_patchTanBound_sound hv 1 0 hu0 hu1 hv0 hv1
    have hvb := nsp_patchTanBound_sound hv 1 1 hu0 hu1 hv0 hv1
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hua hub hva hvb
    have hp1 := nurbsSsi_ivMul_sound hua.1 hua.2 hvb.1 hvb.2
    have hp2 := nurbsSsi_ivMul_sound hub.1 hub.2 hva.1 hva.2
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, nsp_ofI_sub]
    have hEq := nsp_cross_div hduNe hdvNe
      (nurbsSsiPatchHomog p 3 u v * nurbsSsiPatchDuHomog p 0 u v -
       nurbsSsiPatchHomog p 0 u v * nurbsSsiPatchDuHomog p 3 u v)
      (nurbsSsiPatchHomog p 3 u v * nurbsSsiPatchDuHomog p 1 u v -
       nurbsSsiPatchHomog p 1 u v * nurbsSsiPatchDuHomog p 3 u v)
      (nurbsSsiPatchHomog p 3 u v * nurbsSsiPatchDvHomog p 0 u v -
       nurbsSsiPatchHomog p 0 u v * nurbsSsiPatchDvHomog p 3 u v)
      (nurbsSsiPatchHomog p 3 u v * nurbsSsiPatchDvHomog p 1 u v -
       nurbsSsiPatchHomog p 1 u v * nurbsSsiPatchDvHomog p 3 u v)
    rw [hEq]
    exact ⟨nsp_sub_le_sub hp1.1 hp2.2, nsp_sub_le_sub hp1.2 hp2.1⟩

/-- **[EXPORT 6 FLAGSHIP — NORMAL-CONE TRANSVERSALITY]** When `brep_nurbs_patch_pair_prune_and_cone`
returns `TRANSVERSE`, the two surface normals are provably non-parallel (`n₁ × n₂ ≠ 0`) everywhere
on `[0, 1]² × [0, 1]²` in `CReal³`! -/
public theorem nurbs_patch_pair_transverse_sound {p1 p2 : NurbsSsiPatchModel}
    (hp1 : NurbsSsiPatchValid p1 4096 64) (hp2 : NurbsSsiPatchValid p2 4096 64)
    (htr : (nurbsSsiPatchPairGate p1 p2).status = nurbsSsiPairTransverse)
    {u1 v1 u2 v2 : CReal}
    (hu10 : (0 : CReal) ≤ u1) (hu11 : u1 ≤ 1) (hv10 : (0 : CReal) ≤ v1) (hv11 : v1 ≤ 1)
    (hu20 : (0 : CReal) ≤ u2) (hu21 : u2 ≤ 1) (hv20 : (0 : CReal) ≤ v2) (hv21 : v2 ≤ 1) :
    let n1 := nurbsSsiPatchNormalCReal p1 u1 v1
    let n2 := nurbsSsiPatchNormalCReal p2 u2 v2
    (n1.2.1 * n2.2.2 - n1.2.2 * n2.2.1,
     n1.2.2 * n2.1 - n1.1 * n2.2.2,
     n1.1 * n2.2.1 - n1.2.1 * n2.1) ≠ (0, 0, 0) := by
  have hConeAxis (ax : Nat) (hax : ax < 3) (hc : nurbsSsiConesTransverseAxis p1 p2 ax = true) :
      let n1 := nurbsSsiPatchNormalCReal p1 u1 v1
      let n2 := nurbsSsiPatchNormalCReal p2 u2 v2
      (n1.2.1 * n2.2.2 - n1.2.2 * n2.2.1,
       n1.2.2 * n2.1 - n1.1 * n2.2.2,
       n1.1 * n2.2.1 - n1.2.1 * n2.1) ≠ (0, 0, 0) := by
    let a := if ax = 0 then 1 else if ax = 1 then 2 else 0
    let b := if ax = 0 then 2 else if ax = 1 then 0 else 1
    have ha3 : a < 3 := by dsimp only [a]; split <;> (try split) <;> omega
    have hb3 : b < 3 := by dsimp only [b]; split <;> (try split) <;> omega
    have h1a := nsp_patchNormBound_sound hp1 a ha3 hu10 hu11 hv10 hv11
    have h1b := nsp_patchNormBound_sound hp1 b hb3 hu10 hu11 hv10 hv11
    have h2a := nsp_patchNormBound_sound hp2 a ha3 hu20 hu21 hv20 hv21
    have h2b := nsp_patchNormBound_sound hp2 b hb3 hu20 hu21 hv20 hv21
    have hScale {lo hi : Int} {x : CReal}
        (hlo : nurbsSsiCRealOfInt lo ≤ x) (hhi : x ≤ nurbsSsiCRealOfInt hi) :
        nurbsSsiCRealOfInt (nurbsSsiFloorDiv lo nurbsSsiNormShiftDen) ≤
          x / nurbsSsiCRealOfInt (nurbsSsiNormShiftDen : Int) ∧
        x / nurbsSsiCRealOfInt (nurbsSsiNormShiftDen : Int) ≤
          nurbsSsiCRealOfInt (nurbsSsiCeilDiv hi nurbsSsiNormShiftDen) := by
      have hdPos : (0 : CReal) < nurbsSsiCRealOfInt (nurbsSsiNormShiftDen : Int) :=
        nsp_ofI_pos (by decide)
      have hfl := nurbsSsi_floorDiv_spec (v := lo) (d := nurbsSsiNormShiftDen) (by decide)
      have hcl := nurbsSsi_ceilDiv_spec (v := hi) (d := nurbsSsiNormShiftDen) (by decide)
      exact ⟨nsp_le_div_of_mul_le hdPos
               (CReal.le_trans (by rw [← nsp_ofI_mul]; exact nsp_ofI_le hfl.1) hlo),
             nsp_div_le_of_le_mul hdPos
               (CReal.le_trans hhi (by rw [← nsp_ofI_mul]; exact nsp_ofI_le hcl.2))⟩
    unfold nurbsSsiConesTransverseAxis at hc
    dsimp only at hc
    let s1 : CReal := if nurbsSsiPatchNormBound p1 a false < -nurbsSsiNormShiftLim ∨
        nurbsSsiNormShiftLim < nurbsSsiPatchNormBound p1 a true ∨
        nurbsSsiPatchNormBound p1 b false < -nurbsSsiNormShiftLim ∨
        nurbsSsiNormShiftLim < nurbsSsiPatchNormBound p1 b true
      then nurbsSsiCRealOfInt (nurbsSsiNormShiftDen : Int) else 1
    let s2 : CReal := if nurbsSsiPatchNormBound p2 a false < -nurbsSsiNormShiftLim ∨
        nurbsSsiNormShiftLim < nurbsSsiPatchNormBound p2 a true ∨
        nurbsSsiPatchNormBound p2 b false < -nurbsSsiNormShiftLim ∨
        nurbsSsiNormShiftLim < nurbsSsiPatchNormBound p2 b true
      then nurbsSsiCRealOfInt (nurbsSsiNormShiftDen : Int) else 1
    have hs1Ne : s1 ≠ 0 := by
      dsimp only [s1]; split; exact nsp_ofI_ne_zero (by decide); exact CReal.one_ne_zero
    have hs2Ne : s2 ≠ 0 := by
      dsimp only [s2]; split; exact nsp_ofI_ne_zero (by decide); exact CReal.one_ne_zero
    have hdu1Ne : nurbsSsiCRealOfInt (p1.degU : Int) ≠ 0 :=
      nsp_ofI_ne_zero (by have := hp1.2.1; omega)
    have hdv1Ne : nurbsSsiCRealOfInt (p1.degV : Int) ≠ 0 :=
      nsp_ofI_ne_zero (by have := hp1.2.2.2.1; omega)
    have hdu2Ne : nurbsSsiCRealOfInt (p2.degU : Int) ≠ 0 :=
      nsp_ofI_ne_zero (by have := hp2.2.1; omega)
    have hdv2Ne : nurbsSsiCRealOfInt (p2.degV : Int) ≠ 0 :=
      nsp_ofI_ne_zero (by have := hp2.2.2.2.1; omega)
    let n1 := nurbsSsiPatchNormalCReal p1 u1 v1
    let n2 := nurbsSsiPatchNormalCReal p2 u2 v2
    let x1a := (if a = 0 then n1.1 else if a = 1 then n1.2.1 else n1.2.2) /
      (nurbsSsiCRealOfInt (p1.degU : Int) * nurbsSsiCRealOfInt (p1.degV : Int)) / s1
    let x1b := (if b = 0 then n1.1 else if b = 1 then n1.2.1 else n1.2.2) /
      (nurbsSsiCRealOfInt (p1.degU : Int) * nurbsSsiCRealOfInt (p1.degV : Int)) / s1
    let x2a := (if a = 0 then n2.1 else if a = 1 then n2.2.1 else n2.2.2) /
      (nurbsSsiCRealOfInt (p2.degU : Int) * nurbsSsiCRealOfInt (p2.degV : Int)) / s2
    let x2b := (if b = 0 then n2.1 else if b = 1 then n2.2.1 else n2.2.2) /
      (nurbsSsiCRealOfInt (p2.degU : Int) * nurbsSsiCRealOfInt (p2.degV : Int)) / s2
    let scaleP (p : NurbsSsiPatchModel) :=
      let naLo := nurbsSsiPatchNormBound p a false; let naHi := nurbsSsiPatchNormBound p a true
      let nbLo := nurbsSsiPatchNormBound p b false; let nbHi := nurbsSsiPatchNormBound p b true
      if naLo < -nurbsSsiNormShiftLim ∨ nurbsSsiNormShiftLim < naHi ∨
         nbLo < -nurbsSsiNormShiftLim ∨ nurbsSsiNormShiftLim < nbHi then
        (nurbsSsiFloorDiv naLo nurbsSsiNormShiftDen, nurbsSsiCeilDiv naHi nurbsSsiNormShiftDen,
         nurbsSsiFloorDiv nbLo nurbsSsiNormShiftDen, nurbsSsiCeilDiv nbHi nurbsSsiNormShiftDen)
      else (naLo, naHi, nbLo, nbHi)
    have hB1 : nurbsSsiCRealOfInt (scaleP p1).1 ≤ x1a ∧
        x1a ≤ nurbsSsiCRealOfInt (scaleP p1).2.1 ∧
        nurbsSsiCRealOfInt (scaleP p1).2.2.1 ≤ x1b ∧
        x1b ≤ nurbsSsiCRealOfInt (scaleP p1).2.2.2 := by
      dsimp only [scaleP, x1a, x1b, s1]
      split
      · exact ⟨(hScale h1a.1 h1a.2).1, (hScale h1a.1 h1a.2).2,
               (hScale h1b.1 h1b.2).1, (hScale h1b.1 h1b.2).2⟩
      · have hdiv1 (z : CReal) : z / 1 = z := by grind
        rw [hdiv1, hdiv1]; exact ⟨h1a.1, h1a.2, h1b.1, h1b.2⟩
    have hB2 : nurbsSsiCRealOfInt (scaleP p2).1 ≤ x2a ∧
        x2a ≤ nurbsSsiCRealOfInt (scaleP p2).2.1 ∧
        nurbsSsiCRealOfInt (scaleP p2).2.2.1 ≤ x2b ∧
        x2b ≤ nurbsSsiCRealOfInt (scaleP p2).2.2.2 := by
      dsimp only [scaleP, x2a, x2b, s2]
      split
      · exact ⟨(hScale h2a.1 h2a.2).1, (hScale h2a.1 h2a.2).2,
               (hScale h2b.1 h2b.2).1, (hScale h2b.1 h2b.2).2⟩
      · have hdiv1 (z : CReal) : z / 1 = z := by grind
        rw [hdiv1, hdiv1]; exact ⟨h2a.1, h2a.2, h2b.1, h2b.2⟩
    have hm1 := nurbsSsi_ivMul_sound hB1.1 hB1.2.1 hB2.2.2.1 hB2.2.2.2
    have hm2 := nurbsSsi_ivMul_sound hB1.2.2.1 hB1.2.2.2 hB2.1 hB2.2.1
    have hCNe : x1a * x2b - x1b * x2a ≠ 0 := by
      have hOr : 0 < nurbsSsiIvMul (scaleP p1).1 (scaleP p1).2.1
                       (scaleP p2).2.2.1 (scaleP p2).2.2.2 false -
                     nurbsSsiIvMul (scaleP p1).2.2.1 (scaleP p1).2.2.2
                       (scaleP p2).1 (scaleP p2).2.1 true ∨
                 nurbsSsiIvMul (scaleP p1).1 (scaleP p1).2.1
                       (scaleP p2).2.2.1 (scaleP p2).2.2.2 true -
                     nurbsSsiIvMul (scaleP p1).2.2.1 (scaleP p1).2.2.2
                       (scaleP p2).1 (scaleP p2).2.1 false < 0 :=
        of_decide_eq_true hc
      rcases hOr with hpos | hneg
      · have hlt := nsp_ofI_lt hpos; rw [nsp_ofI_sub] at hlt
        have hle : nurbsSsiCRealOfInt (nurbsSsiIvMul (scaleP p1).1 (scaleP p1).2.1
              (scaleP p2).2.2.1 (scaleP p2).2.2.2 false) -
            nurbsSsiCRealOfInt (nurbsSsiIvMul (scaleP p1).2.2.1 (scaleP p1).2.2.2
              (scaleP p2).1 (scaleP p2).2.1 true) ≤
            x1a * x2b - x1b * x2a := by
          rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
          exact nsp_add_le hm1.1 (CReal.neg_le_neg hm2.2)
        exact fun z => (nsp_lt_of_lt_of_le hlt hle).2 z.symm
      · have hlt := nsp_ofI_lt hneg; rw [nsp_ofI_sub] at hlt
        have hle : x1a * x2b - x1b * x2a ≤
            nurbsSsiCRealOfInt (nurbsSsiIvMul (scaleP p1).1 (scaleP p1).2.1
              (scaleP p2).2.2.1 (scaleP p2).2.2.2 true) -
            nurbsSsiCRealOfInt (nurbsSsiIvMul (scaleP p1).2.2.1 (scaleP p1).2.2.2
              (scaleP p2).1 (scaleP p2).2.1 false) := by
          rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
          exact nsp_add_le hm1.2 (CReal.neg_le_neg hm2.1)
        exact fun z => (nsp_lt_of_le_of_lt hle hlt).2 z
    dsimp only; intro heq
    have haxC : ax = 0 ∨ ax = 1 ∨ ax = 2 := by omega
    rcases haxC with rfl | rfl | rfl
    · have h0 : n1.2.1 * n2.2.2 - n1.2.2 * n2.2.1 = 0 := congrArg Prod.fst heq
      apply hCNe; simp only [x1a, x1b, x2a, x2b, a, b, ↓reduceIte, show (1 : Nat) ≠ 0 by decide,
        show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]; grind
    · have h0 : n1.2.2 * n2.1 - n1.1 * n2.2.2 = 0 := congrArg (fun (x : Pt3) => x.2.1) heq
      apply hCNe; simp only [x1a, x1b, x2a, x2b, a, b, ↓reduceIte, show (1 : Nat) ≠ 0 by decide,
        show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]; grind
    · have h0 : n1.1 * n2.2.1 - n1.2.1 * n2.1 = 0 := congrArg (fun (x : Pt3) => x.2.2) heq
      apply hCNe; simp only [x1a, x1b, x2a, x2b, a, b]; grind
  unfold nurbsSsiPatchPairGate at htr
  dsimp only at htr
  by_cases h0 : nurbsSsiPatchAxisBound p1 0 true < nurbsSsiPatchAxisBound p2 0 false ∨
      nurbsSsiPatchAxisBound p2 0 true < nurbsSsiPatchAxisBound p1 0 false
  · simp [h0, nurbsSsiPairDisjoint, nurbsSsiPairTransverse] at htr
  · by_cases h1 : nurbsSsiPatchAxisBound p1 1 true < nurbsSsiPatchAxisBound p2 1 false ∨
        nurbsSsiPatchAxisBound p2 1 true < nurbsSsiPatchAxisBound p1 1 false
    · simp [h0, h1, nurbsSsiPairDisjoint, nurbsSsiPairTransverse] at htr
    · by_cases h2 : nurbsSsiPatchAxisBound p1 2 true < nurbsSsiPatchAxisBound p2 2 false ∨
          nurbsSsiPatchAxisBound p2 2 true < nurbsSsiPatchAxisBound p1 2 false
      · simp [h0, h1, h2, nurbsSsiPairDisjoint, nurbsSsiPairTransverse] at htr
      · simp only [decide_eq_false h0, decide_eq_false h1, decide_eq_false h2,
          Bool.false_eq_true, ↓reduceIte] at htr
        by_cases hc0 : nurbsSsiConesTransverseAxis p1 p2 0 = true
        · exact hConeAxis 0 (by omega) hc0
        · by_cases hc1 : nurbsSsiConesTransverseAxis p1 p2 1 = true
          · exact hConeAxis 1 (by omega) hc1
          · by_cases hc2 : nurbsSsiConesTransverseAxis p1 p2 2 = true
            · exact hConeAxis 2 (by omega) hc2
            · simp [hc0, hc1, hc2, nurbsSsiPairIndet, nurbsSsiPairTransverse] at htr

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbs_analytic_hull_prune_sound
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbs_plane_hull_prune_sound
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbs_patch_pair_disjoint_sound
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbs_patch_pair_transverse_sound

end LeanQbe.T.Examples.BRep.Proofs
