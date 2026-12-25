/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Bsp3D
public import LeanQbe.T.Examples.BRep.Ref.VKernelPoly
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.BRep.Proofs.Bsp3DMath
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
# Flagship Mathematical Proofs (Part 2: Polyhedral-to-Analytic Promotion)
  (`BRep/Proofs/VKernelAnalyticXformPromoteMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `0` ISA imports,
`100%` `#assert_std3`, all public decls prefixed `vkax*` / `Vkax*`, every decl `<= 450` L):
1. `vkax_findOrigAxis_sound`, `vkax_findPlaneOrig_sound`, `vkax_buildPlaneFrame_eval_real`.
2. **`vkax_promote_poly_to_csg_set3_eq`**: exact Requicha `SetEq3` equivalence proving
   `(flatToBspTree bspNodes).toSet3 = vkabSolidSet3 (vkaxPromotePolyToCsg verts bspNodes)` for
   ANY valid `Bsp3DFlatWf` tree (arbitrary boxes, oblique prisms, rotated/Booleaned polyhedra).
3. **`vkax_promote_poly_shell_watertight_and_cones`**: proves `VkabShellLoopsOk`, exact edge/HE
   twin involution, `VkabShellConesOk`, and full `VkabShellWatertight` for promoted shells.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Proofs.Set3MathKit

/-! ## 0. Private `CReal` Field & Small Combinatorial Helpers -/

private noncomputable def vkaxPmPow (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkaxPmPow x n

private noncomputable def vkaxPmZPow (x : CReal) : Int → CReal
  | .ofNat n => vkaxPmPow x n
  | .negSucc n => (vkaxPmPow x (n + 1))⁻¹

private theorem vkax_pm_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vkax_pm_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h1 : a⁻¹ * (a⁻¹)⁻¹ = 1 := CReal.mul_inv_cancel hne
    have h2 : a * (a⁻¹ * (a⁻¹)⁻¹) = a * 1 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vkax_pm_zpow_neg (a : CReal) (n : Int) :
    vkaxPmZPow a (-n) = (vkaxPmZPow a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkax_pm_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkax_pm_inv_inv (vkaxPmPow a (j + 1))).symm

private noncomputable local instance : Pow CReal Nat := ⟨vkaxPmPow⟩
private noncomputable local instance : Pow CReal Int := ⟨vkaxPmZPow⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkaxPmPow a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkaxPmPow a n)
  zpow_neg := vkax_pm_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private theorem vkax_exists_min_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b := by
  rcases CReal.le_total a b with hle | hle
  · exact ⟨a, ha, CReal.le_refl a, hle⟩
  · exact ⟨b, hb, hle, CReal.le_refl b⟩

private theorem vkax_len_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      cases hx : p x <;> simp [hx] <;> omega

private theorem vkax_nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_,
        ih hnd.2 (fun a ha b hb heq => hinj a (by simp [ha]) b (by simp [hb]) heq)⟩
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
      have hxy := hinj y (by simp [hy]) x (by simp) hfy
      exact hnd.1 (hxy ▸ hy)

private theorem vkax_ball_mono {p q : Pt3} {r1 r2 : CReal}
    (hr1 : (0 : CReal) ≤ r1) (hle : r1 ≤ r2) (hb : Ball p r1 q) : Ball p r2 q := by
  have hsq : r1 * r1 ≤ r2 * r2 :=
    CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hr1)
      (CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hr1 hle))
  exact ⟨CReal.le_trans hb.1 hsq, fun heq => hb.2 (CReal.le_antisymm hb.1 (heq ▸ hsq))⟩

/-! ## 1. Origin Finder & Plane Frame Soundness -/

private theorem vkax_axis_mul_zero (k d : Int) (hk : k ≠ 0)
    (hdiv : ((-d).natAbs / k.natAbs) * k.natAbs = (-d).natAbs) :
    let q : Int := ((-d).natAbs / k.natAbs : Nat)
    let r : Int := if (-d < 0 ∧ 0 < k) ∨ (0 < -d ∧ k < 0) then -q else q
    k * r + d = 0 := by
  dsimp only
  have hdm : (((-d).natAbs / k.natAbs : Nat) : Int) * (k.natAbs : Int) = ((-d).natAbs : Int) := by
    rw [← Int.natCast_mul, hdiv]
  have hq : ∀ (s : Int), s * (k.natAbs : Int) = ((-d).natAbs : Int) →
      ((-d < 0 ∧ 0 < k) ∨ (0 < -d ∧ k < 0) → k * (-s) + d = 0) ∧
      (¬ ((-d < 0 ∧ 0 < k) ∨ (0 < -d ∧ k < 0)) → k * s + d = 0) := fun s hs => by
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hkE : k = (k.natAbs : Int) := by omega
        have hdE : ((-d).natAbs : Int) = d := by omega
        have h3 : k * (-s) = -(s * (k.natAbs : Int)) := by
          rw [Int.mul_neg, Int.mul_comm k s]; exact congrArg (fun t => -(s * t)) hkE
        rw [h3, hs, hdE]; omega
      · have hkE : k = -(k.natAbs : Int) := by omega
        have hdE : ((-d).natAbs : Int) = -d := by omega
        have h3 : k * (-s) = s * (k.natAbs : Int) := by
          rw [Int.mul_neg, Int.mul_comm k s, congrArg (fun t =>
            -(s * t)) hkE, Int.mul_neg, Int.neg_neg]
        rw [h3, hs, hdE]; omega
    · intro hnot
      by_cases hkP : 0 < k
      · have hkE : k = (k.natAbs : Int) := by omega
        have hdE : ((-d).natAbs : Int) = -d := by omega
        have h3 : k * s = s * (k.natAbs : Int) := by
          rw [Int.mul_comm k s]; exact congrArg (s * ·) hkE
        rw [h3, hs, hdE]; omega
      · have hkE : k = -(k.natAbs : Int) := by omega
        have hdE : ((-d).natAbs : Int) = d := by omega
        have h3 : k * s = -(s * (k.natAbs : Int)) := by
          rw [Int.mul_comm k s, congrArg (s * ·) hkE, Int.mul_neg]
        rw [h3, hs, hdE]; omega
  split
  · rename_i hneg; exact (hq _ hdm).1 hneg
  · rename_i hpos; exact (hq _ hdm).2 hpos

/-- Exact origin incidence for `vkaxFindOrigAxis?`. -/
public theorem vkax_findOrigAxis_sound {a b c d ox oy oz : Int}
    (h : vkaxFindOrigAxis? a b c d = some (ox, oy, oz)) :
    vkabInCoord ox ∧ vkabInCoord oy ∧ vkabInCoord oz ∧ a * ox + b * oy + c * oz + d = 0 := by
  unfold vkaxFindOrigAxis? at h
  dsimp only [vkabCoordBound] at h
  split at h
  · rename_i ha
    injection h with hp; injection hp with hx hyz; injection hyz with hy hz
    subst hy; subst hz; subst hx
    have hqLe : (((-d).natAbs / a.natAbs : Nat) : Int) ≤ 16384 := by have := ha.2.2; omega
    have hqGe : (0 : Int) ≤ (((-d).natAbs / a.natAbs : Nat) : Int) := Int.natCast_nonneg _
    refine ⟨?_, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
    · dsimp only [vkabInCoord, vkabCoordBound]; split <;> constructor <;> omega
    · have h0 := vkax_axis_mul_zero a d ha.1 ha.2.1
      rw [Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero]; exact h0
  · split at h
    · rename_i hb
      injection h with hp; injection hp with hx hyz; injection hyz with hy hz
      subst hx; subst hy; subst hz
      have hqLe : (((-d).natAbs / b.natAbs : Nat) : Int) ≤ 16384 := by have := hb.2.2; omega
      have hqGe : (0 : Int) ≤ (((-d).natAbs / b.natAbs : Nat) : Int) := Int.natCast_nonneg _
      refine ⟨⟨by decide, by decide⟩, ?_, ⟨by decide, by decide⟩, ?_⟩
      · dsimp only [vkabInCoord, vkabCoordBound]; split <;> constructor <;> omega
      · have h0 := vkax_axis_mul_zero b d hb.1 hb.2.1
        rw [Int.mul_zero, Int.mul_zero, Int.zero_add, Int.add_zero]; exact h0
    · split at h
      · rename_i hc
        injection h with hp; injection hp with hx hyz; injection hyz with hy hz
        subst hx; subst hy; subst hz
        have hqLe : (((-d).natAbs / c.natAbs : Nat) : Int) ≤ 16384 := by have := hc.2.2; omega
        have hqGe : (0 : Int) ≤ (((-d).natAbs / c.natAbs : Nat) : Int) := Int.natCast_nonneg _
        refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_, ?_⟩
        · dsimp only [vkabInCoord, vkabCoordBound]; split <;> constructor <;> omega
        · have h0 := vkax_axis_mul_zero c d hc.1 hc.2.1
          rw [Int.mul_zero, Int.mul_zero, Int.zero_add, Int.zero_add]; exact h0
      · simp at h

/-- Exact origin incidence for `vkaxFindPlaneOrig?`. -/
public theorem vkax_findPlaneOrig_sound {verts : List VkPolyVertModel} {a b c d ox oy oz : Int}
    (h : vkaxFindPlaneOrig? verts a b c d = some (ox, oy, oz)) :
    vkabInCoord ox ∧ vkabInCoord oy ∧ vkabInCoord oz ∧ a * ox + b * oy + c * oz + d = 0 := by
  have hScan : ∀ vs, vkaxScanVertsOrig? vs a b c d = some (ox, oy, oz) →
      vkabInCoord ox ∧ vkabInCoord oy ∧ vkabInCoord oz ∧ a * ox + b * oy + c * oz + d = 0 := by
    intro vs
    induction vs with
    | nil => intro h0; simp [vkaxScanVertsOrig?] at h0
    | cons v rest ih =>
        intro h0; unfold vkaxScanVertsOrig? at h0
        split at h0
        · rename_i hc
          injection h0 with hp; injection hp with hx hyz; injection hyz with hy hz
          subst hx; subst hy; subst hz
          exact ⟨⟨hc.2.1, hc.2.2.1⟩, ⟨hc.2.2.2.1, hc.2.2.2.2.1⟩,
            ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩, hc.2.2.2.2.2.2.2⟩
        · exact ih h0
  unfold vkaxFindPlaneOrig? at h
  cases hs : vkaxScanVertsOrig? verts a b c d with
  | some p => rw [hs] at h; injection h with heq; subst heq; exact hScan verts hs
  | none => rw [hs] at h; exact vkax_findOrigAxis_sound h

private theorem vkax_natMin_comm (a b : Nat) : Nat.min a b = Nat.min b a := by
  change min a b = min b a; exact Nat.min_comm a b

private theorem vkax_natMin_left {a b : Nat} (h : a ≤ b) : Nat.min a b = a := by
  change min a b = a; exact Nat.min_eq_left h

private theorem vkax_natMin_right {a b : Nat} (h : b ≤ a) : Nat.min a b = b := by
  change min a b = b; exact Nat.min_eq_right h

private theorem vkax_buildPlaneFrame_meta (a b c : Int) (sid : Nat) (ox oy oz : Int) :
    let s := vkaxBuildPlaneFrame a b c sid ox oy oz
    s.kind = vkabSurfPlane ∧ s.cx = ox ∧ s.cy = oy ∧ s.cz = oz := by
  dsimp only
  unfold vkaxBuildPlaneFrame
  dsimp only [vkaxReduceNormal]
  let gn := Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs)
  let na := vkaxSDivPos a gn; let nb := vkaxSDivPos b gn; let nc := vkaxSDivPos c gn
  let n2 := (na * na + nb * nb + nc * nc).toNat
  let sr := vkaxIsqrt n2
  by_cases h1 : sr * sr = n2 ∧ sr ≤ vkabFrameScaleMax
  · have h1' : vkaxIsqrt (vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs))).toNat *
        vkaxIsqrt (vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs))).toNat =
        (vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs))).toNat ∧
        vkaxIsqrt (vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs))).toNat ≤ vkabFrameScaleMax := h1
    simp only [h1']
    let pv : Int := if nc < 0 then (sr : Int) - nc else (sr : Int) + nc
    let sp : Int := (sr : Int) * pv
    let gf := Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd
      (Nat.gcd sp.natAbs (if nc < 0 then sp - na * na else na * na - sp).natAbs)
      (if nc < 0 then -(na * nb) else na * nb).natAbs) (na * pv).natAbs)
      (na * nb).natAbs) (nb * nb - sp).natAbs)
      (if nc < 0 then -(nb * pv) else nb * pv).natAbs)
      (pv * na).natAbs) (pv * nb).natAbs) (pv * nc).natAbs
    by_cases h2 : 1 ≤ sp.natAbs / gf ∧ sp.natAbs / gf ≤ vkabFrameScaleMax
    · have h2' := h2; dsimp only [sp, gf, pv, sr, n2, na, nb, nc, gn] at h2'
      simp only [h2']; exact ⟨rfl, rfl, rfl, rfl⟩
    · have h2' := h2; dsimp only [sp, gf, pv, sr, n2, na, nb, nc, gn] at h2'
      simp only [h2', ite_false]; exact ⟨rfl, rfl, rfl, rfl⟩
  · have h1' : ¬ (vkaxIsqrt (vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs))).toNat *
        vkaxIsqrt (vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs))).toNat =
        (vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs))).toNat ∧
        vkaxIsqrt (vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos a (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos b (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) +
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs)) *
          vkaxSDivPos c (a.natAbs.gcd (b.natAbs.gcd c.natAbs))).toNat ≤ vkabFrameScaleMax) := h1
    simp only [h1', ite_false]; exact ⟨trivial, trivial, trivial, trivial⟩

/-- Exact normal proportionality & `CReal³` half-space equivalence of `vkaxBuildPlaneFrame` for ALL
bounded non-zero planes (both Pythagorean AND non-Pythagorean oblique prism planes!). -/
public theorem vkax_buildPlaneFrame_eval_real {pl : Plane3D} {sid : Nat} {ox oy oz : Int}
    (hNz : pl.NonZero)
    (hInc : pl.a * ox + pl.b * oy + pl.c * oz + pl.d = 0) :
    let s := vkaxBuildPlaneFrame pl.a pl.b pl.c sid ox oy oz
    (∃ (kNum kDen : Int), 0 < kNum ∧ 0 < kDen ∧
      kDen * s.wx = kNum * pl.a ∧ kDen * s.wy = kNum * pl.b ∧ kDen * s.wz = kNum * pl.c) ∧
    (∀ p : Pt3,
      (vkabSurfHalfSet3 s 0 p ↔ evalPlaneReal p pl ≤ (0 : CReal)) ∧
      (vkabSurfHalfSet3 s 1 p ↔ (0 : CReal) ≤ evalPlaneReal p pl)) := by
  let gn := Nat.gcd pl.a.natAbs (Nat.gcd pl.b.natAbs pl.c.natAbs)
  have hgnPos : 0 < gn := by
    rcases hNz with ha | hb | hc
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha)
    · exact Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hb))
    · exact Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hc))
  have da : gn ∣ pl.a.natAbs := Nat.gcd_dvd_left _ _
  have db : gn ∣ pl.b.natAbs := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have dc : gn ∣ pl.c.natAbs := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  let na := vkaxSDivPos pl.a gn
  let nb := vkaxSDivPos pl.b gn
  let nc := vkaxSDivPos pl.c gn
  have hna : na * (gn : Int) = pl.a := vkax_sdiv_pos_exact (Nat.div_mul_cancel da)
  have hnb : nb * (gn : Int) = pl.b := vkax_sdiv_pos_exact (Nat.div_mul_cancel db)
  have hnc : nc * (gn : Int) = pl.c := vkax_sdiv_pos_exact (Nat.div_mul_cancel dc)
  have hnaNz : na ≠ 0 ∨ nb ≠ 0 ∨ nc ≠ 0 := by
    rcases hNz with ha | hb | hc
    · left; intro h0; rw [h0, Int.zero_mul] at hna; exact ha hna.symm
    · right; left; intro h0; rw [h0, Int.zero_mul] at hnb; exact hb hnb.symm
    · right; right; intro h0; rw [h0, Int.zero_mul] at hnc; exact hc hnc.symm
  have hProp : ∃ (kNum kDen : Int), 0 < kNum ∧ 0 < kDen ∧
      kDen * (vkaxBuildPlaneFrame pl.a pl.b pl.c sid ox oy oz).wx = kNum * pl.a ∧
      kDen * (vkaxBuildPlaneFrame pl.a pl.b pl.c sid ox oy oz).wy = kNum * pl.b ∧
      kDen * (vkaxBuildPlaneFrame pl.a pl.b pl.c sid ox oy oz).wz = kNum * pl.c := by
    unfold vkaxBuildPlaneFrame
    dsimp only [vkaxReduceNormal]
    split
    · rename_i hPyth
      let n2 := (na * na + nb * nb + nc * nc).toNat
      let sr := vkaxIsqrt n2
      have hsrPos : 0 < sr := by
        have hn2Pos : 0 < n2 := by
          have ha2 := vkax_sq_nonneg na
          have hb2 := vkax_sq_nonneg nb
          have hc2 := vkax_sq_nonneg nc
          have hPos : 0 < na * na + nb * nb + nc * nc := by
            rcases hnaNz with h | h | h
            · have : 0 < na * na := by
                rcases Int.lt_trichotomy na 0 with hn | hz | hp
                · exact Int.mul_pos_of_neg_of_neg hn hn
                · exact absurd hz h
                · exact Int.mul_pos hp hp
              omega
            · have : 0 < nb * nb := by
                rcases Int.lt_trichotomy nb 0 with hn | hz | hp
                · exact Int.mul_pos_of_neg_of_neg hn hn
                · exact absurd hz h
                · exact Int.mul_pos hp hp
              omega
            · have : 0 < nc * nc := by
                rcases Int.lt_trichotomy nc 0 with hn | hz | hp
                · exact Int.mul_pos_of_neg_of_neg hn hn
                · exact absurd hz h
                · exact Int.mul_pos hp hp
              omega
          dsimp only [n2]; omega
        apply Classical.byContradiction; intro h0
        have hsr0 : sr = 0 := by omega
        have h1 : sr * sr = n2 := hPyth.1
        rw [hsr0, Nat.zero_mul] at h1; omega
      let pv : Int := if nc < 0 then (sr : Int) - nc else (sr : Int) + nc
      have hpvPos : 0 < pv := by dsimp only [pv]; split <;> omega
      let sp : Int := (sr : Int) * pv
      have hspPos : 0 < sp.natAbs := by
        have : 0 < sp := Int.mul_pos (by omega) hpvPos
        omega
      let gf := Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd
        (Nat.gcd sp.natAbs (if nc < 0 then sp - na * na else na * na - sp).natAbs)
        (if nc < 0 then -(na * nb) else na * nb).natAbs) (na * pv).natAbs)
        (na * nb).natAbs) (nb * nb - sp).natAbs)
        (if nc < 0 then -(nb * pv) else nb * pv).natAbs)
        (pv * na).natAbs) (pv * nb).natAbs) (pv * nc).natAbs
      by_cases hFs : 1 ≤ sp.natAbs / gf ∧ sp.natAbs / gf ≤ vkabFrameScaleMax
      · have hFs' := hFs
        dsimp only [sp, gf, pv, sr, n2, na, nb, nc, gn] at hFs'
        simp only [hFs']
        have hgfD0 : gf ∣ sp.natAbs :=
          Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
          Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
          Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
          Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
          Nat.gcd_dvd_left _ _
        have hgfPos : 0 < gf := Nat.pos_of_dvd_of_pos hgfD0 hspPos
        have dwx : gf ∣ (pv * na).natAbs :=
          Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
          Nat.gcd_dvd_right _ _
        have dwy : gf ∣ (pv * nb).natAbs :=
          Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.gcd_dvd_right _ _
        have dwz : gf ∣ (pv * nc).natAbs := Nat.gcd_dvd_right _ _
        refine ⟨pv, (gf : Int) * (gn : Int), hpvPos, Int.mul_pos (by omega) (by omega), ?_, ?_, ?_⟩
        · have h1 := vkax_sdiv_pos_exact (Nat.div_mul_cancel dwx)
          calc ((gf : Int) * (gn : Int)) * vkaxSDivPos (pv * na) gf
              = (gn : Int) * (vkaxSDivPos (pv * na) gf * (gf : Int)) := by
                clear h1 hna hnb hnc; grind
            _ = (gn : Int) * (pv * na) := by rw [h1]
            _ = pv * (na * (gn : Int)) := by clear h1 hna hnb hnc; grind
            _ = pv * pl.a := by rw [hna]
        · have h1 := vkax_sdiv_pos_exact (Nat.div_mul_cancel dwy)
          calc ((gf : Int) * (gn : Int)) * vkaxSDivPos (pv * nb) gf
              = (gn : Int) * (vkaxSDivPos (pv * nb) gf * (gf : Int)) := by
                clear h1 hna hnb hnc; grind
            _ = (gn : Int) * (pv * nb) := by rw [h1]
            _ = pv * (nb * (gn : Int)) := by clear h1 hna hnb hnc; grind
            _ = pv * pl.b := by rw [hnb]
        · have h1 := vkax_sdiv_pos_exact (Nat.div_mul_cancel dwz)
          calc ((gf : Int) * (gn : Int)) * vkaxSDivPos (pv * nc) gf
              = (gn : Int) * (vkaxSDivPos (pv * nc) gf * (gf : Int)) := by
                clear h1 hna hnb hnc; grind
            _ = (gn : Int) * (pv * nc) := by rw [h1]
            _ = pv * (nc * (gn : Int)) := by clear h1 hna hnb hnc; grind
            _ = pv * pl.c := by rw [hnc]
      · have hFs' := hFs
        dsimp only [sp, gf, pv, sr, n2, na, nb, nc, gn] at hFs'
        simp only [hFs', ite_false]
        refine ⟨1, (gn : Int), by decide, by omega,
          by rw [Int.one_mul, Int.mul_comm]; exact hna,
          by rw [Int.one_mul, Int.mul_comm]; exact hnb,
          by rw [Int.one_mul, Int.mul_comm]; exact hnc⟩
    · refine ⟨1, (gn : Int), by decide, by omega,
        by rw [Int.one_mul, Int.mul_comm]; exact hna,
        by rw [Int.one_mul, Int.mul_comm]; exact hnb,
        by rw [Int.one_mul, Int.mul_comm]; exact hnc⟩
  refine ⟨hProp, fun p => ?_⟩
  obtain ⟨kNum, kDen, hkN, hkD, hwx, hwy, hwz⟩ := hProp
  let s := vkaxBuildPlaneFrame pl.a pl.b pl.c sid ox oy oz
  have ⟨hKind, hCx, hCy, hCz⟩ := vkax_buildPlaneFrame_meta pl.a pl.b pl.c sid ox oy oz
  let ofI := fun (v : Int) => CReal.ofRat (v : Rat)
  have hkNPos : (0 : CReal) < ofI kNum := vkax_ofI_pos hkN
  have hkDPos : (0 : CReal) < ofI kDen := vkax_ofI_pos hkD
  have hkDInv : (ofI kDen)⁻¹ * ofI kDen = (1 : CReal) := by
    rw [CReal.mul_comm]; exact CReal.mul_inv_cancel (fun h => hkDPos.2 h.symm)
  have hLamPos : (0 : CReal) < ofI kNum * (ofI kDen)⁻¹ :=
    vkax_mul_pos hkNPos (vkax_inv_pos hkDPos)
  have hDivD : ∀ (x y : CReal), ofI kDen * x = y → x = (ofI kDen)⁻¹ * y := fun x y h => by
    rw [← h, ← CReal.mul_assoc, hkDInv, CReal.one_mul]
  have hwxR : ofI s.wx = (ofI kDen)⁻¹ * (ofI kNum * ofI pl.a) :=
    hDivD _ _ (by simpa only [ofI, vkax_ofI_mul] using congrArg ofI hwx)
  have hwyR : ofI s.wy = (ofI kDen)⁻¹ * (ofI kNum * ofI pl.b) :=
    hDivD _ _ (by simpa only [ofI, vkax_ofI_mul] using congrArg ofI hwy)
  have hwzR : ofI s.wz = (ofI kDen)⁻¹ * (ofI kNum * ofI pl.c) :=
    hDivD _ _ (by simpa only [ofI, vkax_ofI_mul] using congrArg ofI hwz)
  have hIncR : ofI pl.a * ofI ox + ofI pl.b * ofI oy + ofI pl.c * ofI oz + ofI pl.d = (0 : CReal) :=
    by
    have h := congrArg ofI hInc
    change ofI (pl.a * ox + pl.b * oy + pl.c * oz + pl.d) = (0 : CReal) at h
    simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using h
  have hEvalEq : vkabSurfEvalReal s p = (ofI kNum * (ofI kDen)⁻¹) * evalPlaneReal p pl := by
    unfold vkabSurfEvalReal evalPlaneReal
    rw [hKind, hCx, hCy, hCz]
    simp only [ite_true]
    dsimp only [ofI] at hwxR hwyR hwzR hIncR ⊢
    rw [hwxR, hwyR, hwzR]
    clear hwxR hwyR hwzR hkNPos hkDPos hkDInv hLamPos hDivD hwx hwy hwz hInc hna hnb hnc
    grind
  unfold vkabSurfHalfSet3
  simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]
  rw [hEvalEq]
  exact ⟨vkax_mul_le_zero_iff hLamPos, vkax_zero_le_mul_iff hLamPos⟩

/-! ## 2. Flagship Theorem 4: Exact `Bsp3D -> VkabSolidDesc` `SetEq3` Promotion -/

private theorem vkax_promote_nodes_len (n : Nat) (bspNodes : List Bsp3DNodeModel) :
    ((List.range n).flatMap fun k =>
      vkaxPromoteBspStepNodes bspNodes.length k (bspNodes.getD (bspNodes.length - 1 -
        k) default)).length =
    5 * n := by
  have hEach : ∀ k, (vkaxPromoteBspStepNodes bspNodes.length k
      (bspNodes.getD (bspNodes.length - 1 - k) default)).length = 5 := fun k => by
    unfold vkaxPromoteBspStepNodes; split <;> rfl
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
        hEach]
      omega

private theorem vkax_promote_poly_to_csg_off_planes
    {verts : List VkPolyVertModel} {bspNodes : List Bsp3DNodeModel}
    {gridDen sCap nCap : Nat} (hOk : VkaxPromoteCsgOk verts bspNodes gridDen sCap nCap) :
    let sol := vkaxPromotePolyToCsg verts bspNodes
    let rawSets := vkabSolidRawSet3Aux sol.surfs sol.nodes []
    ∀ (r : Nat), r < bspNodes.length → ∀ p : Pt3,
      let bidx := bspNodes.length - 1 - r
      let t := flatToBspTree bspNodes bidx
      ¬ t.planesSet p →
      (rawSets.getD (8 + 5 * r) (fun _ => False) p ↔ t.InOpenSet p) := by
  have hAuxSplit : ∀ (surfs : List VkabSurfModel) (a b : List VkabCsgNodeModel) (acc : List Set3),
      vkabSolidRawSet3Aux surfs (a ++ b) acc =
      vkabSolidRawSet3Aux surfs b (vkabSolidRawSet3Aux surfs a acc) := by
    intro surfs a
    induction a with
    | nil => intro _ _; rfl
    | cons x xs ih => intro b acc; simp only [List.cons_append, vkabSolidRawSet3Aux, ih]
  have hAuxLen : ∀ (surfs : List VkabSurfModel) (nds : List VkabCsgNodeModel) (acc : List Set3),
      (vkabSolidRawSet3Aux surfs nds acc).length = acc.length + nds.length := by
    intro surfs nds
    induction nds with
    | nil => intro acc; simp [vkabSolidRawSet3Aux]
    | cons x xs ih =>
        intro acc
        rw [vkabSolidRawSet3Aux, ih, List.length_append, List.length_singleton, List.length_cons]
        omega
  have hAuxPrefix : ∀ (surfs : List VkabSurfModel) (nds : List VkabCsgNodeModel) (acc : List Set3)
      (j : Nat), j < acc.length →
      (vkabSolidRawSet3Aux surfs nds acc).getD j (fun _ => False) =
      acc.getD j (fun _ => False) := by
    intro surfs nds
    induction nds with
    | nil => intro _ _ _; rfl
    | cons x xs ih =>
        intro acc j hj
        simp only [vkabSolidRawSet3Aux]
        rw [ih _ j (by simp; omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  let sol := vkaxPromotePolyToCsg verts bspNodes
  let n := bspNodes.length
  let pre := vkabSolidRawSet3Aux sol.surfs vkaxConstCsgNodes []
  have hPreLen : pre.length = 4 := by simp [pre, hAuxLen, vkaxConstCsgNodes]
  have hPre2 : ∀ p : Pt3, pre.getD 2 (fun _ => False) p ↔ True := by
    intro p
    simp only [pre, vkaxConstCsgNodes, vkabSolidRawSet3Aux, List.nil_append, List.cons_append,
      List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some,
      vkabCsgLeaf, vkabCsgUnion, ite_true, ite_false, show (1 : Nat) ≠ 0 by decide,
      vkabSurfHalfSet3]
    exact ⟨fun _ => trivial, fun _ => CReal.le_total _ _⟩
  have hPre3 : ∀ p : Pt3, pre.getD 3 (fun _ => False) p ↔ False := by
    intro p
    have h2 := hPre2 p
    simp only [pre, vkaxConstCsgNodes, vkabSolidRawSet3Aux, List.nil_append, List.cons_append,
      List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some,
      vkabCsgLeaf, vkabCsgUnion, vkabCsgComp, ite_true, ite_false,
      show (1 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 0 by decide,
      show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide]
    simp only [pre, vkaxConstCsgNodes, vkabSolidRawSet3Aux, List.nil_append, List.cons_append,
      List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some,
      vkabCsgLeaf, vkabCsgUnion, ite_true, ite_false, show (1 : Nat) ≠ 0 by decide] at h2
    exact ⟨fun h => h (h2.mpr trivial), False.elim⟩
  dsimp only
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
      intro hr p
      let bidx := n - 1 - r
      have hbLt : bidx < n := by omega
      have hRangeSplit : List.range n = List.range r ++ [r] ++ (List.range n).drop (r + 1) := by
        have h2 : (List.range n).take (r + 1) = List.range (r + 1) := by
          rw [List.take_range, Nat.min_eq_left (by omega : r + 1 ≤ n)]
        calc List.range n
            = (List.range n).take (r + 1) ++ (List.range n).drop (r + 1) :=
              (List.take_append_drop (r + 1) _).symm
          _ = List.range (r + 1) ++ (List.range n).drop (r + 1) := by rw [h2]
          _ = List.range r ++ [r] ++ (List.range n).drop (r + 1) := by rw [List.range_succ]
      have hNodesSplit : sol.nodes =
          (vkaxConstCsgNodes ++ (List.range r).flatMap fun k =>
            vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default)) ++
          vkaxPromoteBspStepNodes n r (bspNodes.getD bidx default) ++
          ((List.range n).drop (r + 1)).flatMap fun k =>
            vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default) := by
        have hF : ((List.range n).flatMap fun k =>
            vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default)) =
            ((List.range r).flatMap fun k =>
              vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default)) ++
            vkaxPromoteBspStepNodes n r (bspNodes.getD bidx default) ++
            (((List.range n).drop (r + 1)).flatMap fun k =>
              vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default)) := by
          calc ((List.range n).flatMap fun k =>
                  vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default))
              = ((List.range r ++ [r] ++ (List.range n).drop (r + 1)).flatMap fun k =>
                  vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default)) := by
                  rw [← hRangeSplit]
            _ = ((List.range r).flatMap fun k =>
                  vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default)) ++
                vkaxPromoteBspStepNodes n r (bspNodes.getD bidx default) ++
                (((List.range n).drop (r + 1)).flatMap fun k =>
                  vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default)) := by
                  simp only [List.flatMap_append, List.flatMap_singleton, bidx]
        calc sol.nodes
            = vkaxConstCsgNodes ++ ((List.range n).flatMap fun k =>
                vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default)) := rfl
          _ = vkaxConstCsgNodes ++ (((List.range r).flatMap fun k =>
                vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default)) ++
              vkaxPromoteBspStepNodes n r (bspNodes.getD bidx default) ++
              (((List.range n).drop (r + 1)).flatMap fun k =>
                vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default))) := by rw [hF]
          _ = (vkaxConstCsgNodes ++ (List.range r).flatMap fun k =>
                vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default)) ++
              vkaxPromoteBspStepNodes n r (bspNodes.getD bidx default) ++
              (((List.range n).drop (r + 1)).flatMap fun k =>
                vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default)) := by
              simp only [List.append_assoc]
      let prefNodes := vkaxConstCsgNodes ++ (List.range r).flatMap fun k =>
        vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default)
      let stepNodes := vkaxPromoteBspStepNodes n r (bspNodes.getD bidx default)
      let accBefore := vkabSolidRawSet3Aux sol.surfs prefNodes []
      let accAfter := vkabSolidRawSet3Aux sol.surfs stepNodes accBefore
      have hLenStep : stepNodes.length = 5 := by
        dsimp only [stepNodes]; unfold vkaxPromoteBspStepNodes; split <;> rfl
      have hPrefLen : accBefore.length = 4 + 5 * r := by
        dsimp only [accBefore, prefNodes]
        rw [hAuxLen, List.length_nil, Nat.zero_add, List.length_append]
        have h1 := vkax_promote_nodes_len r bspNodes
        have h2 : vkaxConstCsgNodes.length = 4 := rfl
        dsimp only [n]; rw [h2, h1]
      have hAfterLen : accAfter.length = 9 + 5 * r := by
        dsimp only [accAfter]; rw [hAuxLen, hPrefLen, hLenStep]; omega
      have hRawEq : (vkabSolidRawSet3Aux sol.surfs sol.nodes []).getD (8 + 5 * r) (fun _ => False) =
          accAfter.getD (8 + 5 * r) (fun _ => False) := by
        rw [hNodesSplit, hAuxSplit, hAuxSplit]
        have hLt : 8 + 5 * r < accAfter.length := by omega
        exact hAuxPrefix _ _ _ _ hLt
      have hPreInBefore : ∀ j, j < 4 →
          accBefore.getD j (fun _ => False) = pre.getD j (fun _ => False) := fun j hj => by
        dsimp only [accBefore, prefNodes]
        rw [hAuxSplit]
        have hLt : j < pre.length := by omega
        exact hAuxPrefix _ _ _ j hLt
      have hRawAt : ∀ j, j < 4 + 5 * r →
          accBefore.getD j (fun _ => False) =
          (vkabSolidRawSet3Aux sol.surfs sol.nodes []).getD j (fun _ => False) := fun j hj => by
        symm
        rw [hNodesSplit, hAuxSplit, hAuxSplit]
        have hLtA : j < accAfter.length := by omega
        have hLtB : j < accBefore.length := by omega
        have h1 := hAuxPrefix sol.surfs
          (((List.range n).drop (r + 1)).flatMap fun k =>
            vkaxPromoteBspStepNodes n k (bspNodes.getD (n - 1 - k) default)) accAfter j hLtA
        have h2 := hAuxPrefix sol.surfs stepNodes accBefore j hLtB
        exact h1.trans h2
      have hRawGoal :
          (vkabSolidRawSet3Aux (vkaxPromotePolyToCsg verts bspNodes).surfs
            (vkaxPromotePolyToCsg verts bspNodes).nodes []).getD (8 + 5 * r) (fun _ => False) =
          accAfter.getD (8 + 5 * r) (fun _ => False) := hRawEq
      rw [hRawGoal]
      let nd := bspNodes[bidx]'hbLt
      have hGetNd : bspNodes.getD bidx default = nd := by
        simp [nd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbLt]
      have hUnfold := flatToBspTree_unfold hOk.1 hbLt
      have hWfNd := hOk.1.2.2 bidx hbLt
      intro hoff
      rw [hUnfold] at hoff ⊢
      rcases hWfNd with ⟨hLeaf, hSol, _, _⟩ | ⟨hNotLeaf, _, hCnGt, hCnLt, hCpGt, hCpLt, hPlB⟩
      · -- Leaf BSP node
        have hL0 : (bspNodes[bidx]'hbLt).isLeaf = 1 := hLeaf
        simp only [hL0, ite_true] at hoff ⊢
        have hStepDef : stepNodes = List.replicate 5
            { op := vkabCsgUnion, leftIdx := if nd.solid = 1 then 2 else 3
              rightIdx := if nd.solid = 1 then 2 else 3, hasSlab := 0, zLo := 0, zHi := 0 } := by
          dsimp only [stepNodes]; rw [hGetNd]; unfold vkaxPromoteBspStepNodes
          have hL : nd.isLeaf = 1 := hLeaf
          simp only [hL, ite_true]
        have hGetLast : accAfter.getD (8 + 5 * r) (fun _ => False) =
            fun q => accBefore.getD (if nd.solid = 1 then 2 else 3) (fun _ => False) q ∨
              accBefore.getD (if nd.solid = 1 then 2 else 3) (fun _ => False) q := by
          have hGetL : ∀ (a : List Set3) (x : Set3), (a ++ [x]).getD a.length (fun _ =>
            False) = x :=
            fun a x => by simp [List.getD_eq_getElem?_getD]
          have hGetP : ∀ (a : List Set3) (x : Set3) (j : Nat), j < a.length →
              (a ++ [x]).getD j (fun _ => False) = a.getD j (fun _ => False) := fun a x j hj => by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
          dsimp only [accAfter]; rw [hStepDef]
          simp only [List.replicate_succ, List.replicate_zero, vkabSolidRawSet3Aux,
            vkabCsgUnion, vkabCsgLeaf, show (1 : Nat) ≠ 0 by decide, ite_false, ite_true]
          have hIdx : (if nd.solid = 1 then 2 else 3) < accBefore.length := by split <;> omega
          have hStepL : ∀ (l : List Set3) (x : Set3),
              (if nd.solid = 1 then 2 else 3) < l.length →
              (if nd.solid = 1 then 2 else 3) < (l ++ [x]).length := fun l x h => by
            simp only [List.length_append, List.length_singleton]; omega
          rw [hGetP _ _ _ (hStepL _ _ (hStepL _ _ (hStepL _ _ hIdx))),
              hGetP _ _ _ (hStepL _ _ (hStepL _ _ hIdx)),
              hGetP _ _ _ (hStepL _ _ hIdx), hGetP _ _ _ hIdx]
          have hLen4 : ∀ (x0 x1 x2 x3 : Set3),
              ((((accBefore ++ [x0]) ++ [x1]) ++ [x2]) ++ [x3]).length = 8 + 5 * r := fun _ _ _ _ =>
                by
            simp only [List.length_append, List.length_singleton, hPrefLen]; omega
          rw [← hLen4 _ _ _ _, hGetL]
        rw [hGetLast]
        have hCidx : accBefore.getD (if nd.solid = 1 then 2 else 3) (fun _ => False) p ↔
            (nd.solid == 1) = true := by
          rw [hPreInBefore _ (by split <;> omega)]
          have hSol1 : nd.solid ≤ 1 := hSol
          by_cases hs1 : nd.solid = 1
          · simp [hs1, hPre2]
          · have hs0 : nd.solid = 0 := by omega
            simp [hs0, hPre3]
        dsimp only [nd] at hCidx ⊢
        simp [BspTree.InOpenSet, hCidx]
      · -- Internal BSP node
        have hNotL : (bspNodes[bidx]'hbLt).isLeaf ≠ 1 := by omega
        simp only [hNotL, ite_false] at hoff ⊢
        let rNeg := n - 1 - nd.childNeg
        let rPos := n - 1 - nd.childPos
        have h1 : bidx < nd.childNeg := hCnGt
        have h2 : nd.childNeg < n := hCnLt
        have h3 : bidx < nd.childPos := hCpGt
        have h4 : nd.childPos < n := hCpLt
        have hrNegLt : rNeg < r := by dsimp only [rNeg, bidx]; omega
        have hrPosLt : rPos < r := by dsimp only [rPos, bidx]; omega
        have hCnIdx : n - 1 - rNeg = nd.childNeg := by dsimp only [rNeg]; omega
        have hCpIdx : n - 1 - rPos = nd.childPos := by dsimp only [rPos]; omega
        have hOffPl : evalPlaneReal p nd.plane ≠ (0 : CReal) := fun hz => hoff (Or.inl hz)
        have hOffNeg : ¬ (flatToBspTree bspNodes nd.childNeg).planesSet p :=
          fun h => hoff (Or.inr (Or.inl h))
        have hOffPos : ¬ (flatToBspTree bspNodes nd.childPos).planesSet p :=
          fun h => hoff (Or.inr (Or.inr h))
        have ihNeg := ih rNeg hrNegLt (by omega) p (by rwa [hCnIdx])
        rw [hCnIdx] at ihNeg
        have ihPos := ih rPos hrPosLt (by omega) p (by rwa [hCpIdx])
        rw [hCpIdx] at ihPos
        have hStepDef : stepNodes = vkaxPromoteBspStepNodes n r nd := by
          dsimp only [stepNodes]; rw [hGetNd]
        have hSurfAt : sol.surfs.getD (1 + r) default =
            vkaxPromoteBspStepSurf verts r nd := by
          rw [Nat.add_comm 1 r, List.getD_eq_getElem?_getD]
          dsimp only [sol, vkaxPromotePolyToCsg]
          rw [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range hr]
          simp only [Option.map_some, Option.getD_some]
          rw [show bspNodes.length - 1 - r = bidx from rfl, hGetNd]
        have hProm := hOk.2.2.2.2.2.2.2 bidx hbLt hNotLeaf
        obtain ⟨⟨ox, oy, oz⟩, hOrigSome⟩ := Option.isSome_iff_exists.mp hProm.2.2.2.2
        have ⟨_, _, _, hInc⟩ := vkax_findPlaneOrig_sound hOrigSome
        have hSurfEq : vkaxPromoteBspStepSurf verts r nd =
            vkaxBuildPlaneFrame nd.a nd.b nd.c (1 + r) ox oy oz := by
          have hNL : nd.isLeaf ≠ 1 := by have : nd.isLeaf = 0 := hNotLeaf; omega
          unfold vkaxPromoteBspStepSurf
          simp only [hNL, ite_false]
          have hO : vkaxFindPlaneOrig? verts nd.a nd.b nd.c nd.d = some (ox, oy, oz) := hOrigSome
          rw [hO]; rfl
        have hHalf := (vkax_buildPlaneFrame_eval_real (sid := 1 + r) hPlB.2.2.2.2.2.2.2.2 hInc).2 p
        have hGetLast : accAfter.getD (8 + 5 * r) (fun _ => False) p ↔
            (vkabSurfHalfSet3 (sol.surfs.getD (1 + r) default) 0 p ∧
              accBefore.getD (8 + 5 * rNeg) (fun _ => False) p) ∨
            (vkabSurfHalfSet3 (sol.surfs.getD (1 + r) default) 1 p ∧
              accBefore.getD (8 + 5 * rPos) (fun _ => False) p) := by
          have hGetL : ∀ (a : List Set3) (x : Set3), (a ++ [x]).getD a.length (fun _ =>
            False) = x :=
            fun a x => by simp [List.getD_eq_getElem?_getD]
          have hGetP : ∀ (a : List Set3) (x : Set3) (j : Nat), j < a.length →
              (a ++ [x]).getD j (fun _ => False) = a.getD j (fun _ => False) := fun a x j hj => by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
          have hNL : nd.isLeaf ≠ 1 := by have : nd.isLeaf = 0 := hNotLeaf; omega
          dsimp only [accAfter]; rw [hStepDef]
          simp only [vkaxPromoteBspStepNodes, hNL, ite_false,
            vkabSolidRawSet3Aux, vkabCsgLeaf, vkabCsgInter, vkabCsgUnion,
            show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
            show (1 : Nat) ≠ 0 by decide, ite_true]
          let b := 4 + 5 * r
          let s0 := vkabSurfHalfSet3 (sol.surfs.getD (1 + r) default) 0
          let s1 := vkabSurfHalfSet3 (sol.surfs.getD (1 + r) default) 1
          have hbLen : accBefore.length = b := hPrefLen
          have h0 : (accBefore ++ [s0] ++ [s1]).getD b (fun _ => False) = s0 := by
            rw [hGetP _ _ b (by simp [hbLen]), ← hbLen, hGetL]
          have h1 : (accBefore ++ [s0] ++ [s1]).getD (8 + 5 * rNeg) (fun _ => False) =
              accBefore.getD (8 + 5 * rNeg) (fun _ => False) := by
            rw [hGetP _ _ _ (by simp [hbLen]; omega), hGetP _ _ _ (by omega)]
          let s2 : Set3 := fun q =>
            (accBefore ++ [s0] ++ [s1]).getD b (fun _ => False) q ∧
            (accBefore ++ [s0] ++ [s1]).getD (8 + 5 * rNeg) (fun _ => False) q
          have h2a : (accBefore ++ [s0] ++ [s1] ++ [s2]).getD (b + 1) (fun _ => False) = s1 := by
            rw [hGetP _ _ (b + 1) (by simp [hbLen])]
            have : (accBefore ++ [s0]).length = b + 1 := by simp [hbLen]
            rw [← this, hGetL]
          have h2b : (accBefore ++ [s0] ++ [s1] ++ [s2]).getD (8 + 5 * rPos) (fun _ => False) =
              accBefore.getD (8 + 5 * rPos) (fun _ => False) := by
            rw [hGetP _ _ _ (by simp [hbLen]; omega), hGetP _ _ _ (by simp [hbLen]; omega),
                hGetP _ _ _ (by omega)]
          let s3 : Set3 := fun q =>
            (accBefore ++ [s0] ++ [s1] ++ [s2]).getD (b + 1) (fun _ => False) q ∧
            (accBefore ++ [s0] ++ [s1] ++ [s2]).getD (8 + 5 * rPos) (fun _ => False) q
          have h3a : (accBefore ++ [s0] ++ [s1] ++ [s2] ++ [s3]).getD (b + 2) (fun _ =>
            False) = s2 := by
            rw [hGetP _ _ (b + 2) (by simp [hbLen])]
            have : (accBefore ++ [s0] ++ [s1]).length = b + 2 := by simp [hbLen]
            rw [← this, hGetL]
          have h3b : (accBefore ++ [s0] ++ [s1] ++ [s2] ++ [s3]).getD (b + 3) (fun _ =>
            False) = s3 := by
            have : (accBefore ++ [s0] ++ [s1] ++ [s2]).length = b + 3 := by simp [hbLen]
            rw [← this, hGetL]
          have hLen4 : (accBefore ++ [s0] ++ [s1] ++ [s2] ++ [s3]).length = 8 + 5 * r := by
            simp [hbLen, b]; omega
          rw [← hLen4, hGetL]
          dsimp only [b] at h0 h1 h2a h2b h3a h3b ⊢
          rw [h3a, h3b]; dsimp only [s3, b]; rw [h2a, h2b]; dsimp only [s2, b]; rw [h0, h1]
        rw [hGetLast, hRawAt (8 + 5 * rNeg) (by omega), hRawAt (8 + 5 * rPos) (by omega),
            ihNeg, ihPos, hSurfAt, hSurfEq]
        dsimp only [nd, Bsp3DNodeModel.plane] at hHalf hOffPl ⊢
        rw [hHalf.1, hHalf.2]
        simp only [BspTree.InOpenSet]
        have hLtIff : evalPlaneReal p (bspNodes[bidx]'hbLt).plane ≤ (0 : CReal) ↔
            evalPlaneReal p (bspNodes[bidx]'hbLt).plane < (0 : CReal) :=
          ⟨fun hle => ⟨hle, hOffPl⟩, fun hlt => hlt.1⟩
        have hGtIff : (0 : CReal) ≤ evalPlaneReal p (bspNodes[bidx]'hbLt).plane ↔
            (0 : CReal) < evalPlaneReal p (bspNodes[bidx]'hbLt).plane :=
          ⟨fun hge => ⟨hge, fun h => hOffPl h.symm⟩, fun hgt => hgt.1⟩
        dsimp only [Bsp3DNodeModel.plane] at hLtIff hGtIff
        rw [hLtIff, hGtIff]

/-- **Flagship Theorem 4 (`vkax_promote_poly_to_csg_set3_eq`):**
Exact Requicha `SetEq3` equivalence proving that for ANY valid `Bsp3DFlatWf` tree (arbitrary
non-axis-aligned boxes, prisms, rotated/Booleaned polyhedra!), promoting to a planar
`VkabSolidDesc` CSG DAG preserves the EXACT regularized `CReal³` point set! -/
public theorem vkax_promote_poly_to_csg_set3_eq
    {verts : List VkPolyVertModel} {bspNodes : List Bsp3DNodeModel}
    {gridDen sCap nCap : Nat} (hOk : VkaxPromoteCsgOk verts bspNodes gridDen sCap nCap) :
    SetEq3 (flatToBspTree bspNodes).toSet3
           (vkabSolidSet3 (vkaxPromotePolyToCsg verts bspNodes)) := by
  let t := flatToBspTree bspNodes
  let sol := vkaxPromotePolyToCsg verts bspNodes
  have hSReg : IsRegularClosed t.toSet3 := bspToSet3_isRegularClosed t
  have hTReg : IsRegularClosed (vkabSolidSet3 sol) := at_isRegularClosed_regularize _
  have hKCl : IsClosed3 t.planesSet := bspPlanesSet_isClosed3 t
  have hPos : 0 < bspNodes.length := hOk.1.1
  have hKEmp : EmptyInterior3 t.planesSet :=
    bspPlanesSet_emptyInterior3 (flatToBspTree_allNonZero hOk.1 hPos)
  have hOff := vkax_promote_poly_to_csg_off_planes hOk (bspNodes.length - 1) (by omega)
  have hRootBidx : bspNodes.length - 1 - (bspNodes.length - 1) = 0 := by omega
  have hRootCsg : sol.nodes.length - 1 = 8 + 5 * (bspNodes.length - 1) := by
    have h1 : sol.nodes.length = 4 + 5 * bspNodes.length := by
      simp only [sol, vkaxPromotePolyToCsg, List.length_append, vkax_promote_nodes_len]
      rfl
    omega
  apply at_dense_agreement_uniqueness hSReg hTReg hKCl hKEmp
  intro p hoff
  obtain ⟨r, hr, hBallOff⟩ := at_not_closure_iff.mp (fun hcl => hoff (hKCl p hcl))
  have hAgreeBall : ∀ q : Pt3, Ball p r q →
      (t.InOpenSet q ↔
        (vkabSolidRawSet3Aux sol.surfs sol.nodes []).getD (sol.nodes.length - 1) (fun _ =>
          False) q) := by
    intro q hq
    have hqOff : ¬ t.planesSet q := hBallOff q hq
    have h1 := hOff q (by simpa [t, flatToBspTree, hRootBidx] using hqOff)
    rw [hRootCsg]
    simpa [t, flatToBspTree, hRootBidx] using h1.symm
  rw [bspToSet3_iff_inOpenSet_off_planes t hoff]
  unfold vkabSolidSet3
  constructor
  · intro hpIn
    obtain ⟨r1, hr1, hb1⟩ := bspInOpenSet_open t hpIn
    obtain ⟨ρ, hρ, hρ1, hρ2⟩ := vkax_exists_min_pos hr hr1
    exact at_subset_closure ⟨ρ, hρ, fun q hq =>
      (hAgreeBall q (vkax_ball_mono hρ.1 hρ1 hq)).mp (hb1 q (vkax_ball_mono hρ.1 hρ2 hq))⟩
  · intro hpReg
    apply Classical.byContradiction
    intro hpOut
    obtain ⟨r1, hr1, hb1⟩ := bspInOpenSet_neg_open t hoff hpOut
    obtain ⟨ρ, hρ, hρ1, hρ2⟩ := vkax_exists_min_pos hr hr1
    obtain ⟨q, hqBall, hqInt⟩ := hpReg ρ hρ
    have hqRaw := at_interior_subset hqInt
    have hqIn := (hAgreeBall q (vkax_ball_mono hρ.1 hρ1 hqBall)).mpr hqRaw
    exact hb1 q (vkax_ball_mono hρ.1 hρ2 hqBall) hqIn

/-! ## 3. Flagship Theorem 5: Promoted Polyhedral Shell Watertightness & Cones -/

private theorem vkax_promote_edges_count {verts : List VkPolyVertModel} {sd : Int}
    {hes : List VkPolyHeModel} :
    ∀ (rem ne : Nat), rem ≤ hes.length →
      let start := hes.length - rem
      let eds := vkaxPromotePolyEdgesAux verts sd hes rem ne
      eds.length = (((List.range hes.length).drop start).filter
        fun k => decide (k < (hes.getD k default).twin)).length ∧
      ∀ (h : Nat), start ≤ h → h < hes.length → h < (hes.getD h default).twin →
        let rank := (((List.range h).drop start).filter
          fun k => decide (k < (hes.getD k default).twin)).length
        rank < eds.length ∧
        let ed := eds.getD rank default
        let he := hes.getD h default
        ed.geomEdgeId = ne + rank ∧ ed.curveKind = vkabCurveLine ∧
        ed.vStart = he.v0 ∧ ed.vEnd = he.v1 ∧ ed.hePos = h ∧ ed.heNeg = he.twin := by
  intro rem
  induction rem with
  | zero =>
      intro ne _
      simp only [Nat.sub_zero, vkaxPromotePolyEdgesAux, List.length_nil]
      refine ⟨by rw [List.drop_eq_nil_of_le (by simp)]; rfl, fun h hge hlt _ => by omega⟩
  | succ rem ih =>
      intro ne hrem
      let cur := hes.length - (rem + 1)
      have hCurLt : cur < hes.length := by omega
      have hDrop : (List.range hes.length).drop cur =
          cur :: (List.range hes.length).drop (hes.length - rem) := by
        have h1 : (List.range hes.length).drop cur =
            (List.range hes.length)[cur]'(by simp; omega) ::
            (List.range hes.length).drop (cur + 1) :=
          List.drop_eq_getElem_cons (by simp; omega)
        rw [h1, List.getElem_range]
        have : cur + 1 = hes.length - rem := by omega
        rw [this]
      have hDropH : ∀ h, cur < h → (List.range h).drop cur =
          cur :: (List.range h).drop (hes.length - rem) := fun h hh => by
        have h1 : (List.range h).drop cur =
            (List.range h)[cur]'(by simp; omega) :: (List.range h).drop (cur + 1) :=
          List.drop_eq_getElem_cons (by simp; omega)
        rw [h1, List.getElem_range]
        have : cur + 1 = hes.length - rem := by omega
        rw [this]
      dsimp only
      unfold vkaxPromotePolyEdgesAux
      dsimp only
      dsimp only [cur] at hDrop hDropH
      rw [hDrop]
      by_cases hCurGood : hes.length - (rem + 1) < (hes.getD (hes.length - (rem + 1)) default).twin
      · simp only [hCurGood, ite_true]
        have ⟨hL, hAt⟩ := ih (ne + 1) (by omega)
        simp only [List.filter_cons, decide_eq_true hCurGood, ite_true, List.length_cons]
        refine ⟨by rw [hL], fun h hge hlt hgood => ?_⟩
        by_cases heq : h = hes.length - (rem + 1)
        · subst heq
          have hEmpty : (List.range (hes.length - (rem + 1))).drop (hes.length - (rem + 1)) = [] :=
            List.drop_eq_nil_of_le (by simp)
          simp only [hEmpty, List.filter_nil, List.length_nil, List.getD_eq_getElem?_getD,
            List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
          exact ⟨Nat.succ_pos _, trivial, trivial, trivial, trivial, trivial, trivial⟩
        · have hgt : hes.length - (rem + 1) < h := by omega
          rw [hDropH h hgt]
          simp only [List.filter_cons, decide_eq_true hCurGood, ite_true, List.length_cons]
          have ⟨hrk, hed⟩ := hAt h (by omega) hlt hgood
          refine ⟨by omega, ?_⟩
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at hed ⊢
          rcases hed with ⟨a1, a2, a3, a4, a5, a6⟩
          exact ⟨by rw [a1]; omega, a2, a3, a4, a5, a6⟩
      · simp only [hCurGood, ite_false]
        have ⟨hL, hAt⟩ := ih ne (by omega)
        simp only [List.filter_cons, decide_eq_false hCurGood, Bool.false_eq_true, ite_false]
        refine ⟨hL, fun h hge hlt hgood => ?_⟩
        have hgt : hes.length - (rem + 1) < h := by
          by_cases heq : h = hes.length - (rem + 1)
          · subst heq; exact False.elim (hCurGood hgood)
          · omega
        rw [hDropH h hgt]
        simp only [List.filter_cons, decide_eq_false hCurGood, Bool.false_eq_true, ite_false]
        exact hAt h (by omega) hlt hgood

private theorem vkax_promote_edges_props {verts : List VkPolyVertModel} {sd : Int}
    {hes : List VkPolyHeModel}
    (hInv : ∀ (h : Nat) (hh : h < hes.length),
      let he := hes[h]'hh
      he.twin < hes.length ∧ he.twin ≠ h ∧ (hes.getD he.twin default).twin = h) :
    let eds := vkaxPromotePolyEdgesAux verts sd hes hes.length 0
    eds.length * 2 = hes.length ∧
    (∀ (h : Nat) (hh : h < hes.length),
      let he := hes[h]'hh
      let eid := vkaxPromoteHeEdgeId hes h
      eid < eds.length ∧
      (h < he.twin →
        let ed := eds.getD eid default
        ed.geomEdgeId = eid ∧ ed.curveKind = vkabCurveLine ∧
        ed.vStart = he.v0 ∧ ed.vEnd = he.v1 ∧ ed.hePos = h ∧ ed.heNeg = he.twin)) := by
  have hPairCount :
      ((List.range hes.length).filter fun k => decide (k < (hes.getD k default).twin)).length * 2 =
      hes.length := by
    let p : Nat → Bool := fun k => decide (k < (hes.getD k default).twin)
    let good := (List.range hes.length).filter p
    let bad := (List.range hes.length).filter (fun k => !p k)
    have hSum : good.length + bad.length = hes.length := by
      simpa [good, bad] using vkax_len_filter_add_not (List.range hes.length) p
    have hNodupG : good.Nodup := (List.nodup_range).filter _
    have hNodupB : bad.Nodup := (List.nodup_range).filter _
    have hTwinG : ∀ k ∈ good, (hes.getD k default).twin ∈ bad := fun k hk => by
      simp only [good, bad, p, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at hk ⊢
      have ⟨h1, h2, h3⟩ := hInv k hk.1
      have hGetK : hes.getD k default = hes[k]'hk.1 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk.1]
      rw [hGetK] at hk ⊢
      exact ⟨h1, by rw [h3]; omega⟩
    have hTwinB : ∀ k ∈ bad, (hes.getD k default).twin ∈ good := fun k hk => by
      simp only [good, bad, p, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at hk ⊢
      have ⟨h1, h2, h3⟩ := hInv k hk.1
      have hGetK : hes.getD k default = hes[k]'hk.1 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk.1]
      rw [hGetK] at hk ⊢
      exact ⟨h1, by rw [h3]; omega⟩
    have hInj : ∀ a b, a < hes.length → b < hes.length →
        (hes.getD a default).twin = (hes.getD b default).twin → a = b := fun a b ha hb heq => by
      have h3a := (hInv a ha).2.2
      have h3b := (hInv b hb).2.2
      have hGa : hes.getD a default = hes[a]'ha := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
      have hGb : hes.getD b default = hes[b]'hb := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
      rw [hGa, hGb] at heq
      rw [← h3a, heq, h3b]
    have hSubLen : ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
      intro l1
      induction l1 with
      | nil => intro _ _ _; simp
      | cons a tl ih =>
          intro l2 hnd hsub
          have ⟨hna, hntl⟩ := List.nodup_cons.mp hnd
          have ha2 : a ∈ l2 := hsub a (by simp)
          have h1 := ih (l2.erase a) hntl fun x hx =>
            (List.mem_erase_of_ne (fun h => hna (by subst h; exact hx))).mpr (hsub x (by simp [hx]))
          have h2 := List.length_erase_of_mem ha2
          have hPos : 0 < l2.length := List.length_pos_of_mem ha2
          simp only [List.length_cons]; omega
    have hGB : good.length ≤ bad.length := by
      have hMapNd : (good.map fun k => (hes.getD k default).twin).Nodup :=
        vkax_nodup_map_inj hNodupG fun a ha b hb heq => by
          have ha' : a < hes.length := List.mem_range.mp (List.mem_filter.mp ha).1
          have hb' : b < hes.length := List.mem_range.mp (List.mem_filter.mp hb).1
          exact hInj a b ha' hb' heq
      have hLe := hSubLen _ bad hMapNd fun x hx => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx; exact hTwinG k hk
      simpa using hLe
    have hBG : bad.length ≤ good.length := by
      have hMapNd : (bad.map fun k => (hes.getD k default).twin).Nodup :=
        vkax_nodup_map_inj hNodupB fun a ha b hb heq => by
          have ha' : a < hes.length := List.mem_range.mp (List.mem_filter.mp ha).1
          have hb' : b < hes.length := List.mem_range.mp (List.mem_filter.mp hb).1
          exact hInj a b ha' hb' heq
      have hLe := hSubLen _ good hMapNd fun x hx => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx; exact hTwinB k hk
      simpa using hLe
    have hG : good.length =
        ((List.range hes.length).filter fun k =>
          decide (k < (hes.getD k default).twin)).length := rfl
    omega
  have ⟨hL0, hAt0⟩ := vkax_promote_edges_count (verts := verts) (sd := sd) (hes := hes)
    hes.length 0 (Nat.le_refl _)
  simp only [Nat.sub_self, List.drop_zero, Nat.zero_add] at hL0 hAt0
  refine ⟨by rw [hL0]; exact hPairCount, fun h hh => ?_⟩
  let he := hes[h]'hh
  have hGetH : hes.getD h default = he := by
    simp [he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]
  have ⟨htwLt, htwNe, htwInv⟩ := hInv h hh
  by_cases hlt : h < he.twin
  · have hMin : Nat.min h he.twin = h := vkax_natMin_left (by omega)
    have ⟨hrk, hed⟩ := hAt0 h (Nat.zero_le _) hh (by rwa [hGetH])
    have hEid : vkaxPromoteHeEdgeId hes h =
        ((List.range h).filter fun k => decide (k < (hes.getD k default).twin)).length := by
      unfold vkaxPromoteHeEdgeId; dsimp only; rw [hGetH, hMin]
    rw [hEid]
    exact ⟨hrk, fun _ => by simpa only [hGetH] using hed⟩
  · have hMin : Nat.min h he.twin = he.twin := vkax_natMin_right (by omega)
    have htwGood : he.twin < (hes.getD he.twin default).twin := by
      have : he.twin ≠ h := htwNe; rw [htwInv]; omega
    have ⟨hrk, _⟩ := hAt0 he.twin (Nat.zero_le _) htwLt htwGood
    have hEid : vkaxPromoteHeEdgeId hes h =
        ((List.range he.twin).filter fun k => decide (k < (hes.getD k default).twin)).length := by
      unfold vkaxPromoteHeEdgeId; dsimp only; rw [hGetH, hMin]
    rw [hEid]
    exact ⟨hrk, fun h0 => absurd h0 hlt⟩

private theorem vkax_promote_poly_edges_getElem
    {sh : VkPolyShellModel} (hInv : ∀ (h : Nat) (hh : h < sh.hes.length),
      let he := sh.hes[h]'hh
      he.v0 < sh.hdr.nVerts ∧ he.v1 < sh.hdr.nVerts ∧ he.v0 ≠ he.v1 ∧
      he.twin < sh.hdr.nHes ∧ he.twin ≠ h ∧ (sh.hes.getD he.twin default).twin = h)
    (lH : sh.hes.length = sh.hdr.nHes) :
    ∀ (rem ne : Nat), rem ≤ sh.hes.length →
      ne = ((List.range (sh.hes.length - rem)).filter
        fun k => decide (k < (sh.hes.getD k default).twin)).length →
      ∀ (j : Nat) (hj : j <
        (vkaxPromotePolyEdgesAux sh.verts sh.hdr.scaleDen sh.hes rem ne).length),
        let ed := (vkaxPromotePolyEdgesAux sh.verts sh.hdr.scaleDen sh.hes rem ne)[j]'hj
        ed.geomEdgeId = ne + j ∧ ed.curveKind = vkabCurveLine ∧ 0 < ed.param0S ∧
        ed.vStart < sh.hdr.nVerts ∧ ed.vEnd < sh.hdr.nVerts ∧ ed.vStart ≠ ed.vEnd ∧
        ed.hePos < sh.hdr.nHes ∧ ed.heNeg < sh.hdr.nHes ∧ ed.hePos ≠ ed.heNeg ∧
        ed.hePos < ed.heNeg ∧
        (sh.hes.getD ed.hePos default).twin = ed.heNeg ∧
        (sh.hes.getD ed.heNeg default).twin = ed.hePos ∧
        vkaxPromoteHeEdgeId sh.hes ed.hePos = ne + j ∧
        vkaxPromoteHeEdgeId sh.hes ed.heNeg = ne + j := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hj; simp [vkaxPromotePolyEdgesAux] at hj
  | succ rem ih =>
      intro ne hrem hne j hj
      let cur := sh.hes.length - (rem + 1)
      have hCurLt : cur < sh.hes.length := by omega
      have hStepR : sh.hes.length - rem = cur + 1 := by omega
      unfold vkaxPromotePolyEdgesAux at hj ⊢
      dsimp only at hj ⊢
      by_cases hgood : cur < (sh.hes.getD cur default).twin
      · simp only [cur] at hgood
        simp only [hgood, ite_true] at hj ⊢
        cases j with
        | zero =>
            simp only [List.getElem_cons_zero]
            have hGetC : sh.hes.getD cur default = sh.hes[cur]'hCurLt := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCurLt]
            have hw := hInv cur hCurLt
            have hTwEq : (sh.hes.getD cur default).twin = (sh.hes[cur]'hCurLt).twin := by rw [hGetC]
            have hEidP : vkaxPromoteHeEdgeId sh.hes cur = ne := by
              unfold vkaxPromoteHeEdgeId; dsimp only
              have hLe : cur ≤ (sh.hes.getD cur default).twin := by dsimp only [cur]; omega
              rw [vkax_natMin_left hLe]
              exact hne.symm
            have hEidN : vkaxPromoteHeEdgeId sh.hes (sh.hes.getD cur default).twin = ne := by
              unfold vkaxPromoteHeEdgeId; dsimp only
              have hLe : cur ≤ (sh.hes[cur]'hCurLt).twin := by rw [← hTwEq]; dsimp only [cur]; omega
              rw [hTwEq, hw.2.2.2.2.2, vkax_natMin_right hLe]
              exact hne.symm
            refine ⟨by omega, trivial, by decide, by rw [hGetC]; exact hw.1,
              by rw [hGetC]; exact hw.2.1,
              by rw [hGetC]; exact hw.2.2.1, by omega, by rw [hGetC]; exact hw.2.2.2.1,
              by omega, hgood, trivial, by rw [hTwEq]; exact hw.2.2.2.2.2, by omega, by omega⟩
        | succ j' =>
            simp only [List.getElem_cons_succ]
            have hne' : ne + 1 = ((List.range (sh.hes.length - rem)).filter
                fun k => decide (k < (sh.hes.getD k default).twin)).length := by
              rw [hStepR, List.range_succ, List.filter_append, List.length_append, hne]
              simp only [List.filter_cons, List.filter_nil, cur, decide_eq_true hgood, ite_true,
                List.length_singleton]
            have hrec := ih (ne + 1) (by omega) hne' j' (by simpa using hj)
            rcases hrec with ⟨a1, a2, a2p, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
            exact ⟨by omega, a2, a2p, a3, a4, a5, a6, a7, a8, a9, a10, a11, by omega, by omega⟩
      · simp only [cur] at hgood
        simp only [hgood, ite_false] at hj ⊢
        have hne' : ne = ((List.range (sh.hes.length - rem)).filter
            fun k => decide (k < (sh.hes.getD k default).twin)).length := by
          rw [hStepR, List.range_succ, List.filter_append, List.length_append, hne]
          simp only [List.filter_cons, List.filter_nil, cur, decide_eq_false hgood,
            Bool.false_eq_true, ite_false, List.length_nil, Nat.add_zero]
        exact ih ne (by omega) hne' j hj

private theorem vkax_promote_cones_ok {sh : VkPolyShellModel}
    (lF : sh.faces.length = sh.hdr.nFaces)
    (hFacesWf : ∀ (f : Nat) (hf : f < sh.faces.length), (sh.faces[f]'hf).surfId < sh.hdr.nSurfs) :
    ∀ sf, VkabShellConesOk (vkaxPromotePolyShell sh) sf := by
  intro sf f hf
  have hf' : f < sh.faces.length := by simp [vkaxPromotePolyShell] at hf; omega
  have hSid : ((vkaxPromotePolyShell sh).faces[f]'hf).surfId < sh.hdr.nSurfs := by
    have h1 := hFacesWf f hf'
    simp only [vkaxPromotePolyShell, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf']; exact h1
  have hKind : ((vkaxPromotePolyShell sh).surfs.getD
      ((vkaxPromotePolyShell sh).faces[f]'hf).surfId default).kind = vkabSurfPlane := by
    have hGetS : (vkaxPromotePolyShell sh).surfs.getD
        ((vkaxPromotePolyShell sh).faces[f]'hf).surfId default =
        let sf0 := sh.surfs.getD ((vkaxPromotePolyShell sh).faces[f]'hf).surfId default
        let pl := sf0.toPlane3D
        let (ox, oy, oz) := (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).getD (0, 0, 0)
        vkaxBuildPlaneFrame pl.a pl.b pl.c ((vkaxPromotePolyShell sh).faces[f]'hf).surfId
          ox oy oz := by
      rw [List.getD_eq_getElem?_getD]
      let sIdx := ((vkaxPromotePolyShell sh).faces[f]'hf).surfId
      change ((List.range sh.hdr.nSurfs).map _)[sIdx]?.getD default = _
      rw [List.getElem?_map, List.getElem?_range hSid]; rfl
    rw [hGetS]; exact (vkax_buildPlaneFrame_meta _ _ _ _ _ _ _).1
  dsimp only; rw [hKind]; intro h0; cases h0

/-- **Flagship Theorem 5 (`vkax_promote_poly_shell_watertight_and_cones`):**
Promoting ANY watertight planar integer-grid `VkPolyShell` produces a valid `VkabShellModel`
satisfying `VkabShellLoopsOk`, `VkabShellConesOk`, positive `LINE` edge `param0S > 0`
(`StepExportV3` `StepV3EdgeGeomValid`), exact edge/half-edge twin involution, AND full
`VkabShellWatertight` whenever all promoted plane frames satisfy `VkabSurfValid` (i.e.,
Pythagorean face normals; non-Pythagorean planes yield exact orthogonal unnormalized frames
matching `Bsp3D` `SetEq3`)! -/
public theorem vkax_promote_poly_shell_watertight_and_cones
    {sh : VkPolyShellModel} {heCap : Nat} {outC : VkaxShellCaps}
    (hOk : VkaxPromoteShellOk sh heCap outC) :
    let out := vkaxPromotePolyShell sh
    VkabShellLoopsOk out ∧
    (∀ sf, VkabShellConesOk out sf) ∧
    (∀ e ∈ out.edges, 0 < e.param0S) ∧
    ((∀ s ∈ out.surfs, VkabSurfValid s) → VkabShellWatertight out) := by
  rcases hOk with ⟨⟨hWf, hSh1, hGrid, hPlanar⟩, hnvM, hnsM, hnfM, hnlM, hnheM, hnheEv,
    hsdM, _, _, _, _, _, hLoopC, hFaceC⟩
  rcases hWf with ⟨lV, lS, lF, lL, lH, nv1, _, ns1, _, nf1, _, nl1, _, nhe1, _,
    sd1, _, _, _, _, _, _, hFacesWf, hLoopsWf, hHesWf, hSumFL, hSumLH⟩
  let out := vkaxPromotePolyShell sh
  have hInv : ∀ (h : Nat) (hh : h < sh.hes.length),
      let he := sh.hes[h]'hh
      he.twin < sh.hes.length ∧ he.twin ≠ h ∧ (sh.hes.getD he.twin default).twin = h := by
    intro h hh; have hw := hHesWf h hh
    exact ⟨by omega, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1⟩
  have ⟨hEds2, hEdsAt⟩ := vkax_promote_edges_props (verts := sh.verts) (sd := sh.hdr.scaleDen) hInv
  have hEdsLen : out.edges.length = sh.hdr.nHes / 2 := by
    change (vkaxPromotePolyEdgesAux sh.verts sh.hdr.scaleDen sh.hes sh.hes.length 0).length =
      sh.hdr.nHes / 2
    omega
  have hOutHe : ∀ idx, idx < sh.hdr.nHes →
      out.hes.getD idx default =
      let he0 := sh.hes.getD idx default
      { geomEdgeId := vkaxPromoteHeEdgeId sh.hes idx
        sense := if idx < he0.twin then 1 else 0
        loopId := he0.loopId, twin := he0.twin, next := he0.next, prev := he0.prev
        shellId := 0 } := fun idx hi => by
    simp [out, vkaxPromotePolyShell, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hi]
  have hWalkEq : ∀ start k, k ≤ sh.hdr.nHes →
      (∀ j, j < k → vkPolyHeWalk sh.hes start j < sh.hdr.nHes) →
      vkabWalkHeNext out.hes start k = vkPolyHeWalk sh.hes start k := by
    intro start k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro hk hIn
        simp only [vkabWalkHeNext, vkPolyHeWalk]
        rw [ih (by omega) (fun j hj => hIn j (by omega)), hOutHe _ (hIn k (by omega))]
  have hHeEdgeVerts : ∀ (h : Nat) (hh : h < sh.hes.length),
      let he0 := sh.hes[h]'hh
      let he1 := out.hes.getD h default
      he1.geomEdgeId < out.hdr.nEdges ∧ he1.sense ≤ 1 ∧
      vkabHeStartVert out.edges he1 = he0.v0 ∧ vkabHeEndVert out.edges he1 = he0.v1 := by
    intro h hh
    let he0 := sh.hes[h]'hh
    have hGet0 : sh.hes.getD h default = he0 := by
      simp [he0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]
    have hGet1 := hOutHe h (by omega)
    rw [hGet0] at hGet1
    have ⟨hEidLt, hGood⟩ := hEdsAt h hh
    have hEidLt' : vkaxPromoteHeEdgeId sh.hes h < out.hdr.nEdges := by
      have : out.hdr.nEdges = out.edges.length := by
        change sh.hdr.nHes / 2 = out.edges.length; omega
      omega
    dsimp only; rw [hGet1]
    refine ⟨hEidLt', by dsimp only; split <;> omega, ?_, ?_⟩
    · unfold vkabHeStartVert; dsimp only
      by_cases hlt : h < he0.twin
      · simp only [hlt, ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]
        exact (hGood hlt).2.2.1
      · simp only [hlt, ite_false, ite_true]
        have hw := hHesWf h hh
        have htwLt : he0.twin < sh.hes.length := by have := hw.2.2.2.2.1; omega
        have hGtw : sh.hes.getD he0.twin default = sh.hes[he0.twin]'htwLt := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htwLt]
        have htwInv : (sh.hes.getD he0.twin default).twin = h := hw.2.2.2.2.2.2.2.2.2.2.1
        have htwGood : he0.twin < (sh.hes[he0.twin]'htwLt).twin := by
          have hNe : he0.twin ≠ h := hw.2.2.2.2.2.1
          rw [← hGtw, htwInv]; omega
        have hEidSame : vkaxPromoteHeEdgeId sh.hes h = vkaxPromoteHeEdgeId sh.hes he0.twin := by
          unfold vkaxPromoteHeEdgeId; dsimp only
          rw [hGet0, htwInv, vkax_natMin_comm]
        rw [hEidSame]
        have hTwEd := (hEdsAt he0.twin htwLt).2 htwGood
        change (out.edges.getD (vkaxPromoteHeEdgeId sh.hes he0.twin) default).vEnd = he0.v0
        rw [show out.edges =
          vkaxPromotePolyEdgesAux sh.verts sh.hdr.scaleDen sh.hes sh.hes.length 0 from rfl,
            hTwEd.2.2.2.1, ← hGtw]
        exact hw.2.2.2.2.2.2.2.2.2.2.2.2.1
    · unfold vkabHeEndVert; dsimp only
      by_cases hlt : h < he0.twin
      · simp only [hlt, ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]
        exact (hGood hlt).2.2.2.1
      · simp only [hlt, ite_false, ite_true]
        have hw := hHesWf h hh
        have htwLt : he0.twin < sh.hes.length := by have := hw.2.2.2.2.1; omega
        have hGtw : sh.hes.getD he0.twin default = sh.hes[he0.twin]'htwLt := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htwLt]
        have htwInv : (sh.hes.getD he0.twin default).twin = h := hw.2.2.2.2.2.2.2.2.2.2.1
        have htwGood : he0.twin < (sh.hes[he0.twin]'htwLt).twin := by
          have hNe : he0.twin ≠ h := hw.2.2.2.2.2.1
          rw [← hGtw, htwInv]; omega
        have hEidSame : vkaxPromoteHeEdgeId sh.hes h = vkaxPromoteHeEdgeId sh.hes he0.twin := by
          unfold vkaxPromoteHeEdgeId; dsimp only
          rw [hGet0, htwInv, vkax_natMin_comm]
        rw [hEidSame]
        have hTwEd := (hEdsAt he0.twin htwLt).2 htwGood
        change (out.edges.getD (vkaxPromoteHeEdgeId sh.hes he0.twin) default).vStart = he0.v1
        rw [show out.edges =
          vkaxPromotePolyEdgesAux sh.verts sh.hdr.scaleDen sh.hes sh.hes.length 0 from rfl,
            hTwEd.2.2.1, ← hGtw]
        exact hw.2.2.2.2.2.2.2.2.2.2.2.1
  have hFoldFGen : ∀ (k : Nat), k ≤ sh.faces.length →
      ((List.range k).map fun f =>
        let fc := sh.faces.getD f default
        ({ faceId := f, shellId := 0, surfId := fc.surfId, orient := 1
           loopStart := fc.firstLoop, loopCnt := fc.nLoops, coneROrigS := 0, coneSemiS :=
             0 } : VkabFaceModel)
      ).foldl (fun a x => a + x.loopCnt) 0 =
      (sh.faces.take k).foldl (fun a x => a + x.nLoops) 0 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega),
            List.take_succ_eq_append_getElem (by omega : k < sh.faces.length), List.foldl_append]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < sh.faces.length)]
  have hFoldLGen : ∀ (ls : List VkPolyLoopModel) (acc : Nat),
      (ls.map fun lp =>
        ({ heStart := lp.firstHe, heCnt := lp.nHes, isOuter := 1 - lp.isHole, faceId :=
          lp.faceId } : VkabStepLoopModel)
      ).foldl (fun a x => a + x.heCnt) acc = ls.foldl (fun a x => a + x.nHes) acc := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons x xs ih => intro acc; simp [ih]
  have hFoldF : out.faces.foldl (fun a x => a + x.loopCnt) 0 = sh.hdr.nLoops := by
    have := hFoldFGen sh.faces.length (Nat.le_refl _)
    rw [List.take_length] at this
    simpa [out, vkaxPromotePolyShell, lF, vkPolySumFaceLoops] using this.trans hSumFL
  have hFoldL : out.loops.foldl (fun a x => a + x.heCnt) 0 = sh.hdr.nHes := by
    simpa [out, vkaxPromotePolyShell, vkPolySumLoopHes] using (hFoldLGen sh.loops 0).trans hSumLH
  have hLoopsOk : VkabShellLoopsOk out := by
    refine ⟨by change 0 < sh.hdr.nVerts; omega,
      by change sh.hdr.nVerts ≤ vkabMaxCount; exact hnvM,
      by simp [out, vkaxPromotePolyShell],
      by change 0 < sh.hdr.nSurfs; omega,
      by change sh.hdr.nSurfs ≤ vkabMaxCount; exact hnsM,
      by simp [out, vkaxPromotePolyShell],
      by change 0 ≤ vkabMaxCount; omega, by simp [out, vkaxPromotePolyShell],
      by change 0 ≤ vkabMaxCount; omega, by simp [out, vkaxPromotePolyShell],
      by change 0 ≤ vkabMaxCount; omega, by simp [out, vkaxPromotePolyShell],
      by change 0 ≤ vkabMaxCount; omega, by simp [out, vkaxPromotePolyShell],
      by change 0 < sh.hdr.nHes / 2; omega,
      by change sh.hdr.nHes / 2 ≤ vkabMaxCount; omega,
      by exact hEdsLen,
      by change 0 < sh.hdr.nHes; omega,
      by change sh.hdr.nHes ≤ vkabMaxCount; exact hnheM,
      by change sh.hdr.nHes = sh.hdr.nHes / 2 * 2; omega,
      by simp [out, vkaxPromotePolyShell],
      by change 0 < sh.hdr.nLoops; omega,
      by change sh.hdr.nLoops ≤ vkabMaxCount; exact hnlM,
      by simp [out, vkaxPromotePolyShell, lL],
      by change 0 < sh.hdr.nFaces; omega,
      by change sh.hdr.nFaces ≤ vkabMaxCount; exact hnfM,
      by simp [out, vkaxPromotePolyShell],
      by change 0 < 1; omega, by change 1 ≤ vkabMaxCount; omega,
        by simp [out, vkaxPromotePolyShell],
      by change 0 < 1; omega, by change 1 ≤ vkabMaxCount; omega,
        by simp [out, vkaxPromotePolyShell],
      by change 1 ≤ sh.hdr.scaleDen.toNat; omega,
      by change sh.hdr.scaleDen.toNat ≤
        vkabMaxScaleMul; dsimp only [vkabMaxScaleMul] at hsdM ⊢; omega,
      by simp [out, vkaxPromotePolyShell], by simp [out, vkaxPromotePolyShell],
      hFoldF, hFoldL, ?_, ?_, ?_, ?_⟩
    · intro sol hsol
      have hsol0 : sol = 0 := by simp [out, vkaxPromotePolyShell] at hsol; omega
      subst hsol0
      simp only [out, vkaxPromotePolyShell, List.getElem_cons_zero, List.take_zero, List.foldl_nil,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      refine ⟨trivial, by decide, trivial, by decide, trivial, trivial, fun k hk1 hk2 => by omega⟩
    · intro si hsi
      have hsi0 : si = 0 := by simp [out, vkaxPromotePolyShell] at hsi; omega
      subst hsi0
      simp only [out, vkaxPromotePolyShell, List.getElem_cons_zero, List.take_zero, List.foldl_nil]
      refine ⟨trivial, by omega, trivial, by omega, fun k hk => ?_⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    · intro fi hfi
      have hfi' : fi < sh.faces.length := by simp [out, vkaxPromotePolyShell] at hfi; omega
      have hFw := hFacesWf fi hfi'
      have hFc := hFaceC fi hfi'
      have hGetF : out.faces[fi]'hfi =
          let fc := sh.faces[fi]'hfi'
          { faceId := fi, shellId := 0, surfId := fc.surfId, orient := 1
            loopStart := fc.firstLoop, loopCnt := fc.nLoops, coneROrigS := 0, coneSemiS := 0 } := by
        simp [out, vkaxPromotePolyShell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi']
      dsimp only; rw [hGetF]
      have hTakeEq : (out.faces.take fi).foldl (fun a x => a + x.loopCnt) 0 =
          (sh.faces.take fi).foldl (fun a x => a + x.nLoops) 0 := by
        have hTakeMap : out.faces.take fi = (List.range fi).map fun f =>
            let fc := sh.faces.getD f default
            { faceId := f, shellId := 0, surfId := fc.surfId, orient := 1
              loopStart := fc.firstLoop, loopCnt := fc.nLoops, coneROrigS := 0, coneSemiS := 0 } :=
                by
          change ((List.range sh.hdr.nFaces).map _).take fi = _
          rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega : fi ≤ sh.hdr.nFaces)]
        rw [hTakeMap]; exact hFoldFGen fi (by omega)
      have hGetL : ∀ k, k < (sh.faces[fi]'hfi').nLoops →
          out.loops.getD ((sh.faces[fi]'hfi').firstLoop + k) default =
          let lp := sh.loops.getD ((sh.faces[fi]'hfi').firstLoop + k) default
          { heStart := lp.firstHe, heCnt := lp.nHes, isOuter := 1 - lp.isHole, faceId :=
            lp.faceId } := by
        intro k hk
        have h1 : (sh.faces[fi]'hfi').firstLoop ≤ sh.hdr.nLoops := hFw.2.2.1
        have h2 : (sh.faces[fi]'hfi').nLoops ≤ sh.hdr.nLoops - (sh.faces[fi]'hfi').firstLoop :=
          hFw.2.2.2.1
        have hLt : (sh.faces[fi]'hfi').firstLoop + k < sh.loops.length := by omega
        simp [out, vkaxPromotePolyShell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt]
      have hOuter1 : (((List.range (sh.faces[fi]'hfi').nLoops).filter fun k =>
          (out.loops.getD ((sh.faces[fi]'hfi').firstLoop + k) default).isOuter == 1).length) ≤ 1 :=
            by
        have hSub : ∀ k ∈ (List.range (sh.faces[fi]'hfi').nLoops).filter (fun k =>
            (out.loops.getD ((sh.faces[fi]'hfi').firstLoop + k) default).isOuter == 1), k = 0 := by
          intro k hk
          simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hk
          rw [hGetL k hk.1] at hk
          by_cases hk0 : k = 0
          · exact hk0
          · have h1 : (sh.loops.getD ((sh.faces[fi]'hfi').firstLoop + k) default).isHole = 1 :=
              hFc.2 k (by omega) hk.1
            have h2 : 1 - (sh.loops.getD ((sh.faces[fi]'hfi').firstLoop + k) default).isHole = 1 :=
              hk.2
            omega
        have hNd : ((List.range (sh.faces[fi]'hfi').nLoops).filter fun k =>
            (out.loops.getD ((sh.faces[fi]'hfi').firstLoop + k) default).isOuter == 1).Nodup :=
          (List.nodup_range).filter _
        cases hl : ((List.range (sh.faces[fi]'hfi').nLoops).filter fun k =>
            (out.loops.getD ((sh.faces[fi]'hfi').firstLoop + k) default).isOuter == 1) with
        | nil => simp
        | cons x xs =>
            cases xs with
            | nil => simp
            | cons y ys =>
                have hx0 := hSub x (by rw [hl]; simp)
                have hy0 := hSub y (by rw [hl]; simp)
                rw [hl, List.nodup_cons] at hNd
                exact False.elim (hNd.1 (by simp [hx0, hy0]))
      have hFl1 : (sh.faces[fi]'hfi').firstLoop ≤ sh.hdr.nLoops := hFw.2.2.1
      have hFl2 : (sh.faces[fi]'hfi').nLoops ≤ sh.hdr.nLoops - (sh.faces[fi]'hfi').firstLoop :=
        hFw.2.2.2.1
      have hNlPos : 1 ≤ (sh.faces[fi]'hfi').nLoops := hFw.2.1
      refine ⟨rfl, hFw.1, Nat.le_refl 1, by dsimp only; omega, hFc.1.trans hTakeEq.symm,
        by change (sh.faces[fi]'hfi').firstLoop + (sh.faces[fi]'hfi').nLoops ≤ sh.hdr.nLoops; omega,
        hOuter1, fun k hk => ?_⟩
      have hLIdx : (sh.faces[fi]'hfi').firstLoop + k < sh.loops.length := by
        change k < (sh.faces[fi]'hfi').nLoops at hk; omega
      rw [hGetL k hk]
      have hLh := hLoopsWf ((sh.faces[fi]'hfi').firstLoop + k) hLIdx
      have hIh : (sh.loops.getD ((sh.faces[fi]'hfi').firstLoop + k) default).isHole ≤ 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLIdx]; exact hLh.2.2.2.2.1
      exact ⟨hFw.2.2.2.2.2.2 k hk, by dsimp only; omega⟩
    · intro li hli
      have hli' : li < sh.loops.length := by simpa [out, vkaxPromotePolyShell] using hli
      have hLw := hLoopsWf li hli'
      have hLc := hLoopC li hli'
      have hGetLp : out.loops[li]'hli =
          let lp := sh.loops[li]'hli'
          { heStart := lp.firstHe, heCnt := lp.nHes, isOuter := 1 - lp.isHole, faceId :=
            lp.faceId } :=
        by simp [out, vkaxPromotePolyShell]
      dsimp only; rw [hGetLp]
      let lp := sh.loops[li]'hli'
      have hTakeL : (out.loops.take li).foldl (fun a x => a + x.heCnt) 0 =
          (sh.loops.take li).foldl (fun a x => a + x.nHes) 0 := by
        change ((sh.loops.map _).take li).foldl _ 0 = _
        rw [← List.map_take]; exact hFoldLGen (sh.loops.take li) 0
      have hWalkIn : ∀ j, j < lp.nHes →
        vkPolyHeWalk sh.hes lp.firstHe j < sh.hdr.nHes := fun j hj => by
        have h1 : vkPolyHeWalk sh.hes lp.firstHe j < lp.firstHe + lp.nHes := (hLc.2 j hj).2
        have h2 : lp.firstHe ≤ sh.hdr.nHes := hLw.2.2.1
        have h3 : lp.nHes ≤ sh.hdr.nHes - lp.firstHe := hLw.2.2.2.1
        omega
      have hClose : vkabWalkHeNext out.hes lp.firstHe lp.nHes = lp.firstHe := by
        have hLe : lp.nHes ≤ sh.hdr.nHes := by
          have : lp.nHes ≤ sh.hdr.nHes - lp.firstHe := hLw.2.2.2.1; omega
        rw [hWalkEq lp.firstHe lp.nHes hLe hWalkIn]
        exact hLw.2.2.2.2.2.2.2
      have hLpN2 : 2 ≤ lp.nHes := hLw.2.1
      have hLpF : lp.firstHe ≤ sh.hdr.nHes := hLw.2.2.1
      have hLpN : lp.nHes ≤ sh.hdr.nHes - lp.firstHe := hLw.2.2.2.1
      refine ⟨by change 0 < lp.nHes; omega, hLc.1.trans hTakeL.symm,
        by change lp.firstHe + lp.nHes ≤ sh.hdr.nHes; omega,
        hLw.1, hClose, fun k hk => ?_⟩
      change k < lp.nHes at hk
      have hCurEq : vkabWalkHeNext out.hes lp.firstHe k = vkPolyHeWalk sh.hes lp.firstHe k :=
        hWalkEq lp.firstHe k (by omega) (fun j hj => hWalkIn j (by omega))
      dsimp only; rw [hCurEq]
      let cur := vkPolyHeWalk sh.hes lp.firstHe k
      have hCurB := hLc.2 k hk
      have hCurLt : cur < sh.hes.length := by
        have : cur < lp.firstHe + lp.nHes := hCurB.2; omega
      have hCurWf := hHesWf cur hCurLt
      have hCurGet0 : sh.hes.getD cur default = sh.hes[cur]'hCurLt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCurLt]
      have hCurLoop : (sh.hes[cur]'hCurLt).loopId = li := by
        have hGe : lp.firstHe ≤ cur := hCurB.1
        have hLt : cur < lp.firstHe + lp.nHes := hCurB.2
        have hkOff : cur - lp.firstHe < lp.nHes := by omega
        have h1 := hLw.2.2.2.2.2.1 (cur - lp.firstHe) hkOff
        have h2 : lp.firstHe + (cur - lp.firstHe) = cur := by omega
        rw [h2, hCurGet0] at h1; exact h1
      have hNxLt : (sh.hes[cur]'hCurLt).next < sh.hes.length := by
        have : (sh.hes[cur]'hCurLt).next < sh.hdr.nHes := hCurWf.2.2.2.2.2.2.1; omega
      have hPvLt : (sh.hes[cur]'hCurLt).prev < sh.hes.length := by
        have : (sh.hes[cur]'hCurLt).prev < sh.hdr.nHes := hCurWf.2.2.2.2.2.2.2.2.1; omega
      have ⟨hE1, hS1, _, hEnd1⟩ := hHeEdgeVerts cur hCurLt
      have ⟨hE2, hS2, hSt2, _⟩ := hHeEdgeVerts (sh.hes[cur]'hCurLt).next hNxLt
      have hFacSh : (out.faces.getD lp.faceId default).shellId = 0 := by
        have hfLt : lp.faceId < sh.hdr.nFaces := hLw.1
        simp [out, vkaxPromotePolyShell, List.getD_eq_getElem?_getD, hfLt]
      rw [hFacSh]
      have hCurNext : (out.hes.getD cur default).next = (sh.hes[cur]'hCurLt).next := by
        rw [hOutHe cur (by omega), hCurGet0]
      have hCurPrev : (out.hes.getD cur default).prev = (sh.hes[cur]'hCurLt).prev := by
        rw [hOutHe cur (by omega), hCurGet0]
      have hNxPrev : (out.hes.getD (out.hes.getD cur default).next default).prev = cur := by
        rw [hCurNext, hOutHe _ (by omega)]
        exact hCurWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hPvNext : (out.hes.getD (out.hes.getD cur default).prev default).next = cur := by
        rw [hCurPrev, hOutHe _ (by omega)]
        exact hCurWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hEndEq : vkabHeEndVert out.edges (out.hes.getD cur default) =
          vkabHeStartVert out.edges (out.hes.getD (out.hes.getD cur default).next default) := by
        rw [hEnd1, hCurNext, hSt2]
        have hNxGet : sh.hes.getD (sh.hes[cur]'hCurLt).next default =
            sh.hes[(sh.hes[cur]'hCurLt).next]'hNxLt := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hNxLt]
        have h1 := hCurWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hNxGet] at h1; exact h1.symm
      refine ⟨hCurB.1, hCurB.2, (hLw.2.2.2.2.2.2.1 k hk).1,
        by rw [hCurNext]; exact hCurWf.2.2.2.2.2.2.1,
        by rw [hCurPrev]; exact hCurWf.2.2.2.2.2.2.2.2.1,
        by rw [hOutHe cur (by omega), hCurGet0]; exact hCurLoop,
        by rw [hOutHe cur (by omega)],
        hNxPrev, hPvNext, hE1, by rw [hCurNext]; exact hE2, hS1, by rw [hCurNext]; exact hS2,
        hEndEq⟩
  have hConesOk : ∀ sf, VkabShellConesOk out sf :=
    vkax_promote_cones_ok lF fun f hf => (hFacesWf f hf).1
  have hInvFull : ∀ (h : Nat) (hh : h < sh.hes.length),
      let he := sh.hes[h]'hh
      he.v0 < sh.hdr.nVerts ∧ he.v1 < sh.hdr.nVerts ∧ he.v0 ≠ he.v1 ∧
      he.twin < sh.hdr.nHes ∧ he.twin ≠ h ∧ (sh.hes.getD he.twin default).twin = h := by
    intro h hh; have hw := hHesWf h hh
    exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1⟩
  have hParam0Pos : ∀ e ∈ out.edges, 0 < e.param0S := by
    intro ed hed
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hed
    exact (vkax_promote_poly_edges_getElem hInvFull lH sh.hes.length 0
      (Nat.le_refl _) (by simp) j hj).2.2.1
  refine ⟨hLoopsOk, hConesOk, hParam0Pos, fun hSurfsOk => ⟨hLoopsOk, hSurfsOk, ?_, ?_⟩⟩
  · intro e he
    have he' : e <
      (vkaxPromotePolyEdgesAux sh.verts sh.hdr.scaleDen sh.hes sh.hes.length 0).length := he
    have hF := vkax_promote_poly_edges_getElem hInvFull lH sh.hes.length 0
      (Nat.le_refl _) (by simp) e he'
    let ed := (vkaxPromotePolyEdgesAux sh.verts sh.hdr.scaleDen sh.hes sh.hes.length 0)[e]'he'
    rcases hF with ⟨a1, a2, _, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
    change
      ed.geomEdgeId = e ∧ ed.vStart < sh.hdr.nVerts ∧ ed.vEnd < sh.hdr.nVerts ∧
      ed.hePos < sh.hdr.nHes ∧ ed.heNeg < sh.hdr.nHes ∧ ed.hePos ≠ ed.heNeg ∧
      vkabCurveLine ≤ ed.curveKind ∧ ed.curveKind ≤ vkabCurveRatBspline ∧
      (ed.curveKind = vkabCurveLine → ed.vStart ≠ ed.vEnd) ∧
      (out.hes.getD ed.hePos default).geomEdgeId = e ∧
      (out.hes.getD ed.hePos default).sense = 1 ∧
      (out.hes.getD ed.hePos default).twin = ed.heNeg ∧
      (out.hes.getD ed.heNeg default).geomEdgeId = e ∧
      (out.hes.getD ed.heNeg default).sense = 0 ∧
      (out.hes.getD ed.heNeg default).twin = ed.hePos ∧
      (out.hes.getD ed.hePos default).shellId = (out.hes.getD ed.heNeg default).shellId
    refine ⟨by have : ed.geomEdgeId = 0 + e := a1; omega,
      a3, a4, a6, a7, a8, by rw [a2]; decide, by rw [a2]; decide, fun _ => a5,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hOutHe _ a6]; dsimp only; omega
    · rw [hOutHe _ a6]; dsimp only; simp only [a10, a9, ite_true]
    · rw [hOutHe _ a6]; exact a10
    · rw [hOutHe _ a7]; dsimp only; omega
    · rw [hOutHe _ a7]; dsimp only
      have hNot : ¬ ed.heNeg < ed.hePos := by have : ed.hePos < ed.heNeg := a9; omega
      rw [a11]; dsimp only [ed] at hNot ⊢; simp only [hNot, ite_false]
    · rw [hOutHe _ a7]; exact a11
    · rw [hOutHe _ a6, hOutHe _ a7]
  · intro hi hhi
    have hhi' : hi < sh.hes.length := by simp [vkaxPromotePolyShell] at hhi; omega
    have hw := hHesWf hi hhi'
    have hGet0 : sh.hes.getD hi default = sh.hes[hi]'hhi' := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhi']
    have hSelf : out.hes[hi]'hhi =
        let he0 := sh.hes[hi]'hhi'
        { geomEdgeId := vkaxPromoteHeEdgeId sh.hes hi
          sense := if hi < he0.twin then 1 else 0
          loopId := he0.loopId, twin := he0.twin, next := he0.next, prev := he0.prev
          shellId := 0 } := by
      simp only [out, vkaxPromotePolyShell, List.getElem_map, List.getElem_range, hGet0]
    have hTwLt : (sh.hes[hi]'hhi').twin < sh.hes.length := by have := hw.2.2.2.2.1; omega
    have hTwGet := hOutHe (sh.hes[hi]'hhi').twin hw.2.2.2.2.1
    have hEidEq : vkaxPromoteHeEdgeId sh.hes (sh.hes[hi]'hhi').twin =
        vkaxPromoteHeEdgeId sh.hes hi := by
      unfold vkaxPromoteHeEdgeId; dsimp only
      rw [hGet0, hw.2.2.2.2.2.2.2.2.2.2.1, vkax_natMin_comm]
    have ⟨hEidLt, hGood⟩ := hEdsAt hi hhi'
    have hEidLt' : vkaxPromoteHeEdgeId sh.hes hi < out.hdr.nEdges := by
      change vkaxPromoteHeEdgeId sh.hes hi < sh.hdr.nHes / 2; omega
    change
      let he := out.hes[hi]'hhi
      let tw := out.hes.getD he.twin default
      he.twin < sh.hdr.nHes ∧ he.twin ≠ hi ∧ he.geomEdgeId < out.hdr.nEdges ∧ he.sense ≤ 1 ∧
      tw.twin = hi ∧ tw.geomEdgeId = he.geomEdgeId ∧ tw.sense = 1 - he.sense ∧
      tw.shellId = he.shellId ∧
      (if he.sense = 1 then hi = (out.edges.getD he.geomEdgeId default).hePos
       else hi = (out.edges.getD he.geomEdgeId default).heNeg)
    dsimp only; rw [hSelf, hTwGet]; dsimp only
    refine ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.1, hEidLt', by split <;> omega,
      hw.2.2.2.2.2.2.2.2.2.2.1, hEidEq, ?_, rfl, ?_⟩
    · rw [hw.2.2.2.2.2.2.2.2.2.2.1]
      have hne := hw.2.2.2.2.2.1
      split <;> split <;> omega
    · by_cases hlt : hi < (sh.hes[hi]'hhi').twin
      · simp only [hlt, ite_true]
        exact (hGood hlt).2.2.2.2.1.symm
      · simp only [hlt, ite_false, show (0 : Nat) ≠ 1 by decide]
        have hGtw : sh.hes.getD (sh.hes[hi]'hhi').twin default =
            sh.hes[(sh.hes[hi]'hhi').twin]'hTwLt := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTwLt]
        have htwGood : (sh.hes[hi]'hhi').twin < (sh.hes[(sh.hes[hi]'hhi').twin]'hTwLt).twin := by
          rw [← hGtw, hw.2.2.2.2.2.2.2.2.2.2.1]; have := hw.2.2.2.2.2.1; omega
        rw [← hEidEq]
        have h1 := ((hEdsAt (sh.hes[hi]'hhi').twin hTwLt).2 htwGood).2.2.2.2.2
        rw [← hGtw, hw.2.2.2.2.2.2.2.2.2.2.1] at h1
        exact h1.symm

#assert_std3 vkax_findOrigAxis_sound
#assert_std3 vkax_findPlaneOrig_sound
#assert_std3 vkax_buildPlaneFrame_eval_real
#assert_std3 vkax_promote_poly_to_csg_set3_eq
#assert_std3 vkax_promote_poly_shell_watertight_and_cones

end LeanQbe.T.Examples.BRep.Proofs
