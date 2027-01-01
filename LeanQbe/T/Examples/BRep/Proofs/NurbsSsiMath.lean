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
# Flagship `CReal³` Mathematical Soundness Proofs for `NativeBRepNurbsSsi` (Exports 1–6)
  (`BRep/Proofs/NurbsSsiMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`):
1. `nurbs_eval_rat_curve_exact` — Export 1 exact de Boor evaluation matches Cox-de Boor in `CReal³`.
2. `nurbs_knot_insert_valid` & **`nurbs_knot_insert_eval_eq`** — Export 2 exact rational Böhm
   knot insertion preserves the curve identically in `CReal³` for every `t ∈ [0, 1]`.
3. `nurbs_patch_aabb_sound` & **`nurbs_subdivide_patch_exact_and_hull`** — Export 3 exact
   de Casteljau midpoint subdivision reproduces the patch on `[0, 1/2]` and `[1/2, 1]` identically
   in `CReal³` and encloses every point inside its certified convex-hull AABB.
4. **`nurbs_revolve_patch_exact_circle`** — Export 4 exact 4-quadrant `(1,1,2)` revolved NURBS
   surface lies at exact squared radial distance `r(v)²` from the revolution axis in `CReal³`,
   matches axial coordinate `z(v)`, has strictly positive weights, and shares all 4 seams
   identically.
5. **`nurbs_plane_hull_prune_sound`** & **`nurbs_analytic_hull_prune_sound`** — Export 5 exact
   `Plane` zero-margin Bernstein sign test & `Cylinder`/`Cone`/`Sphere` convex-hull pruning
   guarantee zero false pruning in `CReal³`.
6. **`nurbs_patch_pair_disjoint_sound`** & **`nurbs_patch_pair_transverse_sound`** — Export 6
   exact AABB disjointness (`S₁(u₁,v₁) ≠ S₂(u₂,v₂)`) and normal-cone transversality (`N₁ × N₂ ≠ 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` & Ordered-Field Kit -/

private noncomputable def nsPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * nsPowNC x n

private noncomputable def nsZPowNC (x : CReal) : Int → CReal
  | .ofNat n => nsPowNC x n
  | .negSucc n => (nsPowNC x (n + 1))⁻¹

private theorem ns_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem ns_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem ns_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h1 : a⁻¹ * (a⁻¹)⁻¹ = 1 := CReal.mul_inv_cancel hne
    have h2 : a * (a⁻¹ * (a⁻¹)⁻¹) = a * 1 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem ns_zpow_neg (a : CReal) (n : Int) :
    nsZPowNC a (-n) = (nsZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact ns_inv_one.symm | succ _ => rfl
  | negSucc j => exact (ns_inv_inv (nsPowNC a (j + 1))).symm

private noncomputable local instance : Pow CReal Nat := ⟨nsPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨nsZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (nsPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (nsPowNC a n)
  zpow_neg := ns_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private theorem ns_lt_of_le_of_lt {a b c : CReal} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨CReal.le_trans h1 h2.1, fun h => h2.2 (CReal.le_antisymm h2.1 (h ▸ h1))⟩

private theorem ns_lt_of_lt_of_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun h => h1.2 (CReal.le_antisymm h1.1 (h ▸ h2))⟩

private theorem ns_lt_trans {a b c : CReal} (h1 : a < b) (h2 : b < c) : a < c :=
  ns_lt_of_lt_of_le h1 h2.1

private theorem ns_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)

private theorem ns_add_lt_of_lt_of_le {a b c d : CReal} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d := by
  refine ⟨ns_add_le h1.1 h2, fun heq => ?_⟩
  have hba : b ≤ a := by
    have h3 : b + c ≤ b + d := CReal.add_le_add_left b h2
    rw [← heq] at h3
    have h4 := CReal.add_le_add_right (-c) h3
    simpa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] using h4
  exact h1.2 (CReal.le_antisymm h1.1 hba)

private theorem ns_add_lt_of_le_of_lt {a b c d : CReal} (h1 : a ≤ b) (h2 : c < d) :
    a + c < b + d := by
  rw [CReal.add_comm a c, CReal.add_comm b d]; exact ns_add_lt_of_lt_of_le h2 h1

private theorem ns_mul_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b) :
    (0 : CReal) ≤ a * b := by
  simpa [CReal.zero_mul] using CReal.mul_le_mul_of_nonneg_right ha hb

private theorem ns_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  refine ⟨ns_mul_nonneg ha.1 hb.1, fun h => ?_⟩
  rcases CReal.mul_eq_zero_iff.mp h.symm with h0 | h0
  · exact ha.2 h0.symm
  · exact hb.2 h0.symm

private theorem ns_mul_lt_of_pos_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba).symm

private theorem ns_mul_lt_of_pos_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact ns_mul_lt_of_pos_left h hc

private theorem ns_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  have hne : a ≠ 0 := fun h => ha.2 h.symm
  have h1 : a * a⁻¹ = 1 := CReal.mul_inv_cancel hne
  rcases CReal.le_total (0 : CReal) a⁻¹ with hge | hle
  · exact ⟨hge, fun h0 => by rw [← h0, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm⟩
  · have h2 := CReal.mul_le_mul_of_nonneg_left hle ha.1
    rw [h1, CReal.mul_zero] at h2
    have h01 : (0 : CReal) < 1 := (ns_ofRat_lt_iff 0 1).mpr (by decide)
    exact absurd (CReal.le_antisymm h01.1 h2) h01.2

private theorem ns_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]; exact ns_mul_pos ha (ns_inv_pos hb)

private theorem ns_div_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) < b) :
    (0 : CReal) ≤ a / b := by
  rw [CReal.div_eq_mul_inv]; exact ns_mul_nonneg ha (ns_inv_pos hb).1

private theorem ns_sub_pos {a b : CReal} (h : a < b) : (0 : CReal) < b - a := by
  have h1 := ns_add_lt_of_lt_of_le h (CReal.le_refl (-a))
  rwa [CReal.add_neg_cancel, ← CReal.sub_eq_add_neg] at h1

private theorem ns_ofI_zero : nurbsSsiCRealOfInt 0 = 0 := rfl
private theorem ns_ofI_one : nurbsSsiCRealOfInt 1 = 1 := rfl
private theorem ns_ofI_add (a b : Int) :
    nurbsSsiCRealOfInt (a + b) = nurbsSsiCRealOfInt a + nurbsSsiCRealOfInt b := by
  unfold nurbsSsiCRealOfInt; rw [Rat.intCast_add, CReal.ofRat_add]
private theorem ns_ofI_sub (a b : Int) :
    nurbsSsiCRealOfInt (a - b) = nurbsSsiCRealOfInt a - nurbsSsiCRealOfInt b := by
  unfold nurbsSsiCRealOfInt; rw [Rat.intCast_sub, CReal.ofRat_sub]
private theorem ns_ofI_mul (a b : Int) :
    nurbsSsiCRealOfInt (a * b) = nurbsSsiCRealOfInt a * nurbsSsiCRealOfInt b := by
  unfold nurbsSsiCRealOfInt; rw [Rat.intCast_mul, CReal.ofRat_mul]
private theorem ns_ofI_neg (a : Int) :
    nurbsSsiCRealOfInt (-a) = -nurbsSsiCRealOfInt a := by
  unfold nurbsSsiCRealOfInt; rw [Rat.intCast_neg, CReal.ofRat_neg]
private theorem ns_ofI_le {a b : Int} (h : a ≤ b) :
    nurbsSsiCRealOfInt a ≤ nurbsSsiCRealOfInt b :=
  (CReal.ofRat_le_iff _ _).mpr (by exact_mod_cast h)
private theorem ns_ofI_lt {a b : Int} (h : a < b) :
    nurbsSsiCRealOfInt a < nurbsSsiCRealOfInt b :=
  (ns_ofRat_lt_iff _ _).mpr (by exact_mod_cast h)
private theorem ns_ofI_pos {a : Int} (h : 0 < a) : (0 : CReal) < nurbsSsiCRealOfInt a :=
  ns_ofI_lt h
private theorem ns_ofI_ne_zero {a : Int} (h : a ≠ 0) : nurbsSsiCRealOfInt a ≠ 0 :=
  fun heq => h (by have := CReal.ofRat_inj.mp heq; exact_mod_cast this)

private theorem ns_ofI_nonneg {a : Int} (h : 0 ≤ a) : (0 : CReal) ≤ nurbsSsiCRealOfInt a :=
  ns_ofI_le h
private theorem ns_ofRat_intOfNat_1 : CReal.ofRat (Int.ofNat 1) = (1 : CReal) := rfl
private theorem ns_ofRat_intOfNat_2 : CReal.ofRat (Int.ofNat 2) = (2 : CReal) := rfl
private theorem ns_ofRat_intOfNat_3 : CReal.ofRat (Int.ofNat 3) = (3 : CReal) := rfl

private theorem ns_cdiv_eq_zero {a b : CReal} (h : b = 0) : nurbsSsiCdiv a b = 0 := by
  unfold nurbsSsiCdiv; rw [ite_eq_left h]

private theorem ns_cdiv_eq_div {a b : CReal} (h : b ≠ 0) : nurbsSsiCdiv a b = a / b := by
  unfold nurbsSsiCdiv; rw [ite_eq_right h]

private theorem ns_basis0_eq_one {u : Nat → CReal} {i : Nat} {t : CReal}
    (h : u i ≤ t ∧ t < u (i + 1)) : nurbsSsiBSplineBasis u 0 i t = 1 := by
  unfold nurbsSsiBSplineBasis; rw [ite_eq_left h]

private theorem ns_basis0_eq_zero {u : Nat → CReal} {i : Nat} {t : CReal}
    (h : ¬(u i ≤ t ∧ t < u (i + 1))) : nurbsSsiBSplineBasis u 0 i t = 0 := by
  unfold nurbsSsiBSplineBasis; rw [ite_eq_right h]

private theorem ns_div_le_of_le_mul {a b c : CReal} (hb : (0 : CReal) < b) (h : a ≤ c * b) :
    a / b ≤ c := by
  have h1 := CReal.mul_le_mul_of_nonneg_right h (ns_inv_pos hb).1
  have hne : b ≠ 0 := fun hz => hb.2 hz.symm
  rw [CReal.div_eq_mul_inv]; grind

private theorem ns_le_div_of_mul_le {a b c : CReal} (hb : (0 : CReal) < b) (h : a * b ≤ c) :
    a ≤ c / b := by
  have h1 := CReal.mul_le_mul_of_nonneg_right h (ns_inv_pos hb).1
  have hne : b ≠ 0 := fun hz => hb.2 hz.symm
  rw [CReal.div_eq_mul_inv]; grind

private theorem ns_div_cancel_left {c a b : CReal} (hc : c ≠ 0) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b := by
  grind

private theorem ns_div_eq_of_cross {a b c d : CReal} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) : a / b = c / d := by
  grind

/-! ## 1. Exact Integer Floor/Ceil, Interval Multiplication & `minSq`/`maxSq` Soundness -/

public theorem nurbsSsi_floorDiv_spec {v : Int} {d : Nat} (hd : 0 < d) :
    nurbsSsiFloorDiv v d * (d : Int) ≤ v ∧ v < (nurbsSsiFloorDiv v d + 1) * (d : Int) := by
  unfold nurbsSsiFloorDiv
  have hdI : (0 : Int) < (d : Int) := by omega
  have hmod := Int.emod_nonneg v (Int.ne_of_gt hdI)
  have hlt := Int.emod_lt_of_pos v hdI
  have hdiv : (d : Int) * Int.ediv v (d : Int) + v % (d : Int) = v :=
    Int.mul_ediv_add_emod v (d : Int)
  have hmul : Int.ediv v (d : Int) * (d : Int) = (d : Int) * Int.ediv v (d : Int) :=
    Int.mul_comm _ _
  have hmul1 :
      (Int.ediv v (d : Int) + 1) * (d : Int) = (d : Int) * Int.ediv v (d : Int) + (d : Int) := by
    grind
  omega

public theorem nurbsSsi_ceilDiv_spec {v : Int} {d : Nat} (hd : 0 < d) :
    (nurbsSsiCeilDiv v d - 1) * (d : Int) < v ∧ v ≤ nurbsSsiCeilDiv v d * (d : Int) := by
  unfold nurbsSsiCeilDiv
  have h := nurbsSsi_floorDiv_spec (v := -v) hd
  unfold nurbsSsiFloorDiv at h
  have h1 : (-Int.ediv (-v) (d : Int)) * (d : Int) = -(Int.ediv (-v) (d : Int) * (d : Int)) := by
    grind
  have h2 : (-Int.ediv (-v) (d : Int) - 1) * (d : Int) =
      -((Int.ediv (-v) (d : Int) + 1) * (d : Int)) := by grind
  omega

public theorem nurbsSsi_ivMul_sound {aLo aHi bLo bHi : Int} {x y : CReal}
    (hxLo : nurbsSsiCRealOfInt aLo ≤ x) (hxHi : x ≤ nurbsSsiCRealOfInt aHi)
    (hyLo : nurbsSsiCRealOfInt bLo ≤ y) (hyHi : y ≤ nurbsSsiCRealOfInt bHi) :
    nurbsSsiCRealOfInt (nurbsSsiIvMul aLo aHi bLo bHi false) ≤ x * y ∧
    x * y ≤ nurbsSsiCRealOfInt (nurbsSsiIvMul aLo aHi bLo bHi true) := by
  have hCorner (p : Int) (h0 : p ≤ aLo * bLo) (h1 : p ≤ aLo * bHi)
      (h2 : p ≤ aHi * bLo) (h3 : p ≤ aHi * bHi) : nurbsSsiCRealOfInt p ≤ x * y := by
    have hL : nurbsSsiCRealOfInt aLo * y ≤ x * y ∨ nurbsSsiCRealOfInt aHi * y ≤ x * y := by
      rcases CReal.le_total 0 y with hy | hy
      · exact Or.inl (CReal.mul_le_mul_of_nonneg_right hxLo hy)
      · have hny : 0 ≤ -y := by
          have := CReal.neg_le_neg hy; rwa [CReal.neg_zero] at this
        have hm := CReal.mul_le_mul_of_nonneg_right hxHi hny
        rw [CReal.mul_neg, CReal.mul_neg] at hm
        have hm' := CReal.neg_le_neg hm
        rw [CReal.neg_neg, CReal.neg_neg] at hm'
        exact Or.inr hm'
    have hBound (a : Int) (ha0 : p ≤ a * bLo) (ha1 : p ≤ a * bHi) :
        nurbsSsiCRealOfInt p ≤ nurbsSsiCRealOfInt a * y := by
      by_cases ha : 0 ≤ a
      · have hm := CReal.mul_le_mul_of_nonneg_left hyLo (ns_ofI_le ha)
        rw [← ns_ofI_mul] at hm
        exact CReal.le_trans (ns_ofI_le ha0) hm
      · have hna : 0 ≤ -a := by omega
        have hm := CReal.mul_le_mul_of_nonneg_left hyHi (ns_ofI_le hna)
        rw [ns_ofI_neg, CReal.neg_mul, CReal.neg_mul] at hm
        have hm' := CReal.neg_le_neg hm
        rw [CReal.neg_neg, CReal.neg_neg, ← ns_ofI_mul] at hm'
        exact CReal.le_trans (ns_ofI_le ha1) hm'
    rcases hL with hl | hr
    · exact CReal.le_trans (hBound aLo h0 h1) hl
    · exact CReal.le_trans (hBound aHi h2 h3) hr
  have hUpper (q : Int) (h0 : aLo * bLo ≤ q) (h1 : aLo * bHi ≤ q)
      (h2 : aHi * bLo ≤ q) (h3 : aHi * bHi ≤ q) : x * y ≤ nurbsSsiCRealOfInt q := by
    have hL : x * y ≤ nurbsSsiCRealOfInt aLo * y ∨ x * y ≤ nurbsSsiCRealOfInt aHi * y := by
      rcases CReal.le_total 0 y with hy | hy
      · exact Or.inr (CReal.mul_le_mul_of_nonneg_right hxHi hy)
      · have hny : 0 ≤ -y := by
          have := CReal.neg_le_neg hy; rwa [CReal.neg_zero] at this
        have hm := CReal.mul_le_mul_of_nonneg_right hxLo hny
        rw [CReal.mul_neg, CReal.mul_neg] at hm
        have hm' := CReal.neg_le_neg hm
        rw [CReal.neg_neg, CReal.neg_neg] at hm'
        exact Or.inl hm'
    have hBound (a : Int) (ha0 : a * bLo ≤ q) (ha1 : a * bHi ≤ q) :
        nurbsSsiCRealOfInt a * y ≤ nurbsSsiCRealOfInt q := by
      by_cases ha : 0 ≤ a
      · have hm := CReal.mul_le_mul_of_nonneg_left hyHi (ns_ofI_le ha)
        rw [← ns_ofI_mul] at hm
        exact CReal.le_trans hm (ns_ofI_le ha1)
      · have hna : 0 ≤ -a := by omega
        have hm := CReal.mul_le_mul_of_nonneg_left hyLo (ns_ofI_le hna)
        rw [ns_ofI_neg, CReal.neg_mul, CReal.neg_mul] at hm
        have hm' := CReal.neg_le_neg hm
        rw [CReal.neg_neg, CReal.neg_neg, ← ns_ofI_mul] at hm'
        exact CReal.le_trans hm' (ns_ofI_le ha0)
    rcases hL with hl | hr
    · exact CReal.le_trans hl (hBound aLo h0 h1)
    · exact CReal.le_trans hr (hBound aHi h2 h3)
  constructor
  · apply hCorner <;> (unfold nurbsSsiIvMul; simp only [Bool.not_false, ↓reduceIte]; grind)
  · apply hUpper <;> (
      unfold nurbsSsiIvMul
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; grind)

public theorem nurbsSsi_minSq_sound {lo hi : Int} {x : CReal}
    (hLo : nurbsSsiCRealOfInt lo ≤ x) (hHi : x ≤ nurbsSsiCRealOfInt hi) :
    nurbsSsiCRealOfInt (nurbsSsiMinSq lo hi) ≤ x * x := by
  unfold nurbsSsiMinSq
  by_cases h1 : 0 < lo
  · simp only [h1, ↓reduceIte, ns_ofI_mul]
    have h0 : (0 : CReal) ≤ nurbsSsiCRealOfInt lo := ns_ofI_nonneg (by omega)
    exact CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hLo h0)
      (CReal.mul_le_mul_of_nonneg_right hLo (CReal.le_trans h0 hLo))
  · simp only [h1, ↓reduceIte]
    by_cases h2 : hi < 0
    · simp only [h2, ↓reduceIte, ns_ofI_mul]
      have hnx : -nurbsSsiCRealOfInt hi ≤ -x := CReal.neg_le_neg hHi
      have h0 : (0 : CReal) ≤ -nurbsSsiCRealOfInt hi := by
        rw [← ns_ofI_neg]; exact ns_ofI_nonneg (by omega)
      have hm := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hnx h0)
        (CReal.mul_le_mul_of_nonneg_right hnx (CReal.le_trans h0 hnx))
      have heq1 : (-nurbsSsiCRealOfInt hi) * (-nurbsSsiCRealOfInt hi) =
          nurbsSsiCRealOfInt hi * nurbsSsiCRealOfInt hi := by grind
      have heq2 : (-x) * (-x) = x * x := by grind
      rwa [heq1, heq2] at hm
    · simp only [h2, ↓reduceIte, ns_ofI_zero]
      exact CReal.sq_nonneg x

public theorem nurbsSsi_maxSq_sound {lo hi : Int} {x : CReal}
    (hLo : nurbsSsiCRealOfInt lo ≤ x) (hHi : x ≤ nurbsSsiCRealOfInt hi) :
    x * x ≤ nurbsSsiCRealOfInt (nurbsSsiMaxSq lo hi) := by
  unfold nurbsSsiMaxSq
  have hcase : x * x ≤ nurbsSsiCRealOfInt (lo * lo) ∨ x * x ≤ nurbsSsiCRealOfInt (hi * hi) := by
    rcases CReal.le_total 0 x with hx | hx
    · right; rw [ns_ofI_mul]
      exact CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hHi hx)
        (CReal.mul_le_mul_of_nonneg_right hHi (CReal.le_trans hx hHi))
    · left; rw [ns_ofI_mul]
      have hnx : (0 : CReal) ≤ -x := by
        have := CReal.neg_le_neg hx; rwa [CReal.neg_zero] at this
      have hle : -x ≤ -nurbsSsiCRealOfInt lo := CReal.neg_le_neg hLo
      have hm := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hnx)
        (CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hnx hle))
      have heq1 : (-x) * (-x) = x * x := by grind
      have heq2 : (-nurbsSsiCRealOfInt lo) * (-nurbsSsiCRealOfInt lo) =
          nurbsSsiCRealOfInt lo * nurbsSsiCRealOfInt lo := by grind
      rwa [heq1, heq2] at hm
  by_cases hcmp : hi * hi ≤ lo * lo
  · simp only [hcmp, ↓reduceIte]
    rcases hcase with hl | hr
    · exact hl
    · exact CReal.le_trans hr (ns_ofI_le hcmp)
  · simp only [hcmp, ↓reduceIte]
    rcases hcase with hl | hr
    · exact CReal.le_trans hl (ns_ofI_le (by omega))
    · exact hr

/-! ## 2. `sumUpTo` & Bernstein Basis Helpers in `CReal` -/

private theorem sumUpTo_add (f g : Nat → CReal) : ∀ n,
    sumUpTo (fun i => f i + g i) n = sumUpTo f n + sumUpTo g n
  | 0 => rfl
  | n + 1 => by simp only [sumUpTo]; rw [sumUpTo_add f g n]; grind

private theorem sumUpTo_mul_left (c : CReal) (f : Nat → CReal) : ∀ n,
    sumUpTo (fun i => c * f i) n = c * sumUpTo f n
  | 0 => rfl
  | n + 1 => by simp only [sumUpTo]; rw [sumUpTo_mul_left c f n]; grind

private theorem sumUpTo_mul_right (c : CReal) (f : Nat → CReal) : ∀ n,
    sumUpTo (fun i => f i * c) n = sumUpTo f n * c
  | 0 => rfl
  | n + 1 => by simp only [sumUpTo]; rw [sumUpTo_mul_right c f n]; grind

private theorem sumUpTo_congr {f g : Nat → CReal} : ∀ n,
    (∀ i, i ≤ n → f i = g i) → sumUpTo f n = sumUpTo g n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    simp only [sumUpTo]
    rw [sumUpTo_congr n (fun i hi => h i (Nat.le_succ_of_le hi)), h (n + 1) (Nat.le_refl _)]

private theorem sumUpTo_nonneg {f : Nat → CReal} : ∀ n,
    (∀ i, i ≤ n → (0 : CReal) ≤ f i) → (0 : CReal) ≤ sumUpTo f n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    simp only [sumUpTo]
    exact CReal.add_nonneg
      (sumUpTo_nonneg n (fun i hi => h i (Nat.le_succ_of_le hi)))
      (h (n + 1) (Nat.le_refl _))

private theorem sumUpTo_le_sumUpTo {f g : Nat → CReal} : ∀ n,
    (∀ i, i ≤ n → f i ≤ g i) → sumUpTo f n ≤ sumUpTo g n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    simp only [sumUpTo]
    exact ns_add_le
      (sumUpTo_le_sumUpTo n (fun i hi => h i (Nat.le_succ_of_le hi)))
      (h (n + 1) (Nat.le_refl _))

private theorem sumUpTo_lt_of_pos_exists {f g : Nat → CReal} : ∀ n,
    (∀ i, i ≤ n → f i ≤ g i) → (∃ k, k ≤ n ∧ f k < g k) → sumUpTo f n < sumUpTo g n
  | 0, _, ⟨k, hk, hlt⟩ => by
    have : k = 0 := by omega
    subst this; exact hlt
  | n + 1, hle, ⟨k, hk, hlt⟩ => by
    simp only [sumUpTo]
    by_cases hkn : k = n + 1
    · subst hkn
      exact ns_add_lt_of_le_of_lt
        (sumUpTo_le_sumUpTo n (fun i hi => hle i (Nat.le_succ_of_le hi))) hlt
    · exact ns_add_lt_of_lt_of_le
        (sumUpTo_lt_of_pos_exists n (fun i hi => hle i (Nat.le_succ_of_le hi)) ⟨k, by omega, hlt⟩)
        (hle (n + 1) (Nat.le_refl _))

private theorem cPow_nonneg {x : CReal} (hx : (0 : CReal) ≤ x) : ∀ n, (0 : CReal) ≤ nurbsSsiCPow x n
  | 0 => (ns_ofRat_lt_iff 0 1).mpr (by decide) |>.1
  | n + 1 => ns_mul_nonneg hx (cPow_nonneg hx n)

public theorem nurbsSsi_bernstein_nonneg (n i : Nat) {t : CReal}
    (ht0 : (0 : CReal) ≤ t) (ht1 : t ≤ 1) : (0 : CReal) ≤ nurbsSsiBernstein n i t := by
  unfold nurbsSsiBernstein
  have hb : (0 : CReal) ≤ CReal.ofRat (Int.ofNat (binomNat n i)) :=
    ns_ofI_nonneg (Int.natCast_nonneg (binomNat n i))
  have hs : (0 : CReal) ≤ 1 - t := CReal.sub_nonneg_iff.mpr ht1
  exact ns_mul_nonneg (ns_mul_nonneg hb (cPow_nonneg ht0 i)) (cPow_nonneg hs (n - i))

public theorem nurbsSsi_bernstein_sum_one (d : Nat) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (t : CReal) :
    sumUpTo (fun i => nurbsSsiBernstein d i t) d = 1 := by
  have hb10 : CReal.ofRat (Int.ofNat (binomNat 1 0)) = (1 : CReal) := rfl
  have hb11 : CReal.ofRat (Int.ofNat (binomNat 1 1)) = (1 : CReal) := rfl
  have hb20 : CReal.ofRat (Int.ofNat (binomNat 2 0)) = (1 : CReal) := rfl
  have hb21 : CReal.ofRat (Int.ofNat (binomNat 2 1)) = (2 : CReal) := rfl
  have hb22 : CReal.ofRat (Int.ofNat (binomNat 2 2)) = (1 : CReal) := rfl
  have hb30 : CReal.ofRat (Int.ofNat (binomNat 3 0)) = (1 : CReal) := rfl
  have hb31 : CReal.ofRat (Int.ofNat (binomNat 3 1)) = (3 : CReal) := rfl
  have hb32 : CReal.ofRat (Int.ofNat (binomNat 3 2)) = (3 : CReal) := rfl
  have hb33 : CReal.ofRat (Int.ofNat (binomNat 3 3)) = (1 : CReal) := rfl
  have hs10 : 1 - 0 = 1 := rfl; have hs11 : 1 - 1 = 0 := rfl
  have hs20 : 2 - 0 = 2 := rfl; have hs21 : 2 - 1 = 1 := rfl; have hs22 : 2 - 2 = 0 := rfl
  have hs30 : 3 - 0 = 3 := rfl; have hs31 : 3 - 1 = 2 := rfl
  have hs32 : 3 - 2 = 1 := rfl; have hs33 : 3 - 3 = 0 := rfl
  have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd with rfl | rfl | rfl
  · simp only [sumUpTo, nurbsSsiBernstein, hb10, hb11, hs10, hs11, nurbsSsiCPow]; grind
  · simp only [sumUpTo, nurbsSsiBernstein, hb20, hb21, hb22, hs20, hs21, hs22, nurbsSsiCPow]; grind
  · simp only [sumUpTo, nurbsSsiBernstein, hb30, hb31, hb32, hb33,
      hs30, hs31, hs32, hs33, nurbsSsiCPow]
    grind

public theorem nurbsSsi_bernstein_sum_one_03 (d : Nat) (hd3 : d ≤ 3) (t : CReal) :
    sumUpTo (fun i => nurbsSsiBernstein d i t) d = 1 := by
  by_cases h0 : d = 0
  · subst h0
    have hb00 : CReal.ofRat (Int.ofNat (binomNat 0 0)) = (1 : CReal) := rfl
    have hs00 : 0 - 0 = 0 := rfl
    simp only [sumUpTo, nurbsSsiBernstein, hb00, hs00, nurbsSsiCPow]; grind
  · exact nurbsSsi_bernstein_sum_one d (by omega) hd3 t

private theorem ns_patch_den_pos {p : NurbsSsiPatchModel} {cb wb : Int}
    (hv : NurbsSsiPatchValid p cb wb) {u v : CReal}
    (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    (0 : CReal) < nurbsSsiPatchHomog p 3 u v := by
  have h1 : (1 : CReal) ≤ nurbsSsiPatchHomog p 3 u v := by
    have hsu := nurbsSsi_bernstein_sum_one p.degU hv.2.1 hv.2.2.1 u
    have hsv := nurbsSsi_bernstein_sum_one p.degV hv.2.2.2.1 hv.2.2.2.2.1 v
    have hprod : (1 : CReal) = sumUpTo (fun i =>
        sumUpTo (fun j =>
          nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v) p.degV) p.degU := by
      have hinner (i : Nat) :
          sumUpTo (fun j =>
            nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v) p.degV =
          nurbsSsiBernstein p.degU i u := by
        rw [sumUpTo_mul_left, hsv, CReal.mul_one]
      rw [sumUpTo_congr p.degU (fun i _ => hinner i), hsu]
    rw [hprod]
    unfold nurbsSsiPatchHomog
    refine sumUpTo_le_sumUpTo p.degU fun i hi => sumUpTo_le_sumUpTo p.degV fun j hj => ?_
    have hpt := hv.2.2.2.2.2 i j hi hj
    have hw : (1 : CReal) ≤
        nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 3) := by
      simp only [nurbsSsiCtrlComp]; exact ns_ofI_le hpt.2.2.2.1
    have hbn : (0 : CReal) ≤ nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v :=
      ns_mul_nonneg (nurbsSsi_bernstein_nonneg p.degU i hu0 hu1)
        (nurbsSsi_bernstein_nonneg p.degV j hv0 hv1)
    simpa [CReal.mul_one] using CReal.mul_le_mul_of_nonneg_left hw hbn
  exact ns_lt_of_lt_of_le ((ns_ofRat_lt_iff 0 1).mpr (by decide)) h1

/-! ## 3. Export 1 & Export 2: Cox-de Boor Scaling, Span, & Exact Böhm Knot Insertion (`CReal³`) -/

private theorem ns_cdiv_zero_left (b : CReal) : nurbsSsiCdiv 0 b = 0 := by
  unfold nurbsSsiCdiv; split
  · rfl
  · grind

private theorem ns_cdiv_scale {c a b : CReal} (hc : c ≠ 0) :
    nurbsSsiCdiv (c * a) (c * b) = nurbsSsiCdiv a b := by
  have hiff : c * b = 0 ↔ b = 0 := ⟨fun h => (CReal.mul_eq_zero_iff.mp h).resolve_left hc,
    fun h => by rw [h, CReal.mul_zero]⟩
  by_cases hb : b = 0
  · rw [ns_cdiv_eq_zero (hiff.mpr hb), ns_cdiv_eq_zero hb]
  · rw [ns_cdiv_eq_div (fun h => hb (hiff.mp h)), ns_cdiv_eq_div hb]; grind

private theorem ns_basis_scale (u : Nat → CReal) {c : CReal} (hc : (0 : CReal) < c) :
    ∀ p i t, nurbsSsiBSplineBasis (fun j => c * u j) p i (c * t) =
      nurbsSsiBSplineBasis u p i t
  | 0, i, t => by
    have h1 : c * u i ≤ c * t ↔ u i ≤ t := by
      constructor
      · intro h; have h2 := CReal.mul_le_mul_of_nonneg_left h (ns_inv_pos hc).1
        have hne : c ≠ 0 := fun z => hc.2 z.symm
        grind
      · intro h; exact CReal.mul_le_mul_of_nonneg_left h hc.1
    have h2 : c * t < c * u (i + 1) ↔ t < u (i + 1) := by
      constructor
      · intro h; have h3 := ns_mul_lt_of_pos_left h (ns_inv_pos hc)
        have hne : c ≠ 0 := fun z => hc.2 z.symm
        grind
      · intro h; exact ns_mul_lt_of_pos_left h hc
    have hiff : (c * u i ≤ c * t ∧ c * t < c * u (i + 1)) ↔ (u i ≤ t ∧ t < u (i + 1)) :=
      and_congr h1 h2
    by_cases h : u i ≤ t ∧ t < u (i + 1)
    · rw [ns_basis0_eq_one (hiff.mpr h), ns_basis0_eq_one h]
    · rw [ns_basis0_eq_zero (fun x => h (hiff.mp x)), ns_basis0_eq_zero h]
  | p + 1, i, t => by
    simp only [nurbsSsiBSplineBasis]
    rw [ns_basis_scale u hc p i t, ns_basis_scale u hc p (i + 1) t]
    have hne : c ≠ 0 := fun z => hc.2 z.symm
    have hs1 : c * t - c * u i = c * (t - u i) := by grind
    have hs2 : c * u (i + p + 1) - c * u i = c * (u (i + p + 1) - u i) := by grind
    have hs3 : c * u (i + p + 2) - c * t = c * (u (i + p + 2) - t) := by grind
    have hs4 : c * u (i + p + 2) - c * u (i + 1) = c * (u (i + p + 2) - u (i + 1)) := by grind
    rw [hs1, hs2, hs3, hs4, ns_cdiv_scale hne, ns_cdiv_scale hne]

private theorem ns_basis_support (u : Nat → CReal) :
    ∀ p i t, (∀ a b, a ≤ b → b ≤ i + p + 1 → u a ≤ u b) →
      (t < u i ∨ u (i + p + 1) ≤ t) → nurbsSsiBSplineBasis u p i t = 0
  | 0, i, t, _, h => by
    have hnot : ¬(u i ≤ t ∧ t < u (i + 1)) := by
      rintro ⟨h1, h2⟩
      rcases h with hlt | hge
      · exact hlt.2 (CReal.le_antisymm hlt.1 h1)
      · exact h2.2 (CReal.le_antisymm h2.1 hge)
    exact ns_basis0_eq_zero hnot
  | p + 1, i, t, hmono, h => by
    simp only [nurbsSsiBSplineBasis]
    have h0 : nurbsSsiBSplineBasis u p i t = 0 ∨ u (i + p + 1) = u i := by
      rcases h with hlt | hge
      · exact Or.inl (ns_basis_support u p i t
          (fun a b hab hb => hmono a b hab (by omega)) (Or.inl hlt))
      · have hle : u (i + p + 1) ≤ u (i + p + 2) := hmono _ _ (by omega) (by omega)
        exact Or.inl (ns_basis_support u p i t (fun a b hab hb => hmono a b hab (by omega))
          (Or.inr (CReal.le_trans hle hge)))
    have h1 : nurbsSsiBSplineBasis u p (i + 1) t = 0 := by
      rcases h with hlt | hge
      · have hle : u i ≤ u (i + 1) := hmono _ _ (by omega) (by omega)
        exact ns_basis_support u p (i + 1) t (fun a b hab hb => hmono a b hab (by omega))
          (Or.inl (ns_lt_of_lt_of_le hlt hle))
      · exact ns_basis_support u p (i + 1) t (fun a b hab hb => hmono a b hab (by omega))
          (Or.inr (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hge))
    rw [h1, CReal.mul_zero, CReal.add_zero]
    rcases h0 with hz | heq
    · rw [hz, CReal.mul_zero]
    · rw [ns_cdiv_eq_zero (by rw [heq, CReal.sub_self]), CReal.zero_mul]

private theorem ns_basis_nonneg (u : Nat → CReal) :
    ∀ p i t, (∀ a b, a ≤ b → b ≤ i + p + 1 → u a ≤ u b) →
      (0 : CReal) ≤ nurbsSsiBSplineBasis u p i t
  | 0, i, t, _ => by
    unfold nurbsSsiBSplineBasis; split
    · exact ((ns_ofRat_lt_iff 0 1).mpr (by decide)).1
    · exact CReal.le_refl 0
  | p + 1, i, t, hmono => by
    simp only [nurbsSsiBSplineBasis]
    have ht1 : (0 : CReal) ≤ nurbsSsiCdiv (t - u i) (u (i + p + 1) - u i) *
        nurbsSsiBSplineBasis u p i t := by
      rcases CReal.le_total (u i) t with hle | hlt
      · have hb := ns_basis_nonneg u p i t (fun a b hab hb => hmono a b hab (by omega))
        have hden : (0 : CReal) ≤ u (i + p + 1) - u i :=
          CReal.sub_nonneg_iff.mpr (hmono _ _ (by omega) (by omega))
        have hnum : (0 : CReal) ≤ t - u i := CReal.sub_nonneg_iff.mpr hle
        unfold nurbsSsiCdiv; split
        · rw [CReal.zero_mul]; exact CReal.le_refl 0
        · rename_i hne
          exact ns_mul_nonneg (ns_div_nonneg hnum ⟨hden, fun z => hne z.symm⟩) hb
      · by_cases heq : t = u i
        · subst heq; rw [CReal.sub_self, ns_cdiv_zero_left, CReal.zero_mul]; exact CReal.le_refl 0
        · rw [ns_basis_support u p i t (fun a b hab hb => hmono a b hab (by omega))
            (Or.inl ⟨hlt, heq⟩), CReal.mul_zero]
          exact CReal.le_refl 0
    have ht2 : (0 : CReal) ≤ nurbsSsiCdiv (u (i + p + 2) - t) (u (i + p + 2) - u (i + 1)) *
        nurbsSsiBSplineBasis u p (i + 1) t := by
      rcases CReal.le_total t (u (i + p + 2)) with hle | hgt
      · have hb := ns_basis_nonneg u p (i + 1) t (fun a b hab hb => hmono a b hab (by omega))
        have hden : (0 : CReal) ≤ u (i + p + 2) - u (i + 1) :=
          CReal.sub_nonneg_iff.mpr (hmono _ _ (by omega) (by omega))
        have hnum : (0 : CReal) ≤ u (i + p + 2) - t := CReal.sub_nonneg_iff.mpr hle
        unfold nurbsSsiCdiv; split
        · rw [CReal.zero_mul]; exact CReal.le_refl 0
        · rename_i hne
          exact ns_mul_nonneg (ns_div_nonneg hnum ⟨hden, fun z => hne z.symm⟩) hb
      · rw [ns_basis_support u p (i + 1) t (fun a b hab hb => hmono a b hab (by omega))
          (Or.inr (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hgt)),
          CReal.mul_zero]
        exact CReal.le_refl 0
    exact CReal.add_nonneg ht1 ht2

/-- Böhm knot insertion weight `α_{i, p}` for inserting `τ` after index `k`. -/
private noncomputable def nsBohmAlpha (u : Nat → CReal) (k : Nat) (τ : CReal) (p i : Nat) : CReal :=
  if i + p ≤ k then 1
  else if i ≤ k then nurbsSsiCdiv (τ - u i) (u (i + p) - u i)
  else 0

/-- Inserted knot sequence `u'` obtained by inserting `τ` at position `k + 1`. -/
private noncomputable def nsInsertedU (u : Nat → CReal) (k : Nat) (τ : CReal) (j : Nat) : CReal :=
  if j ≤ k then u j else if j = k + 1 then τ else u (j - 1)

private theorem ns_insertedU_mono {u : Nat → CReal} {k n : Nat} {τ : CReal}
    (hmono : ∀ a b, a ≤ b → b ≤ n → u a ≤ u b)
    (hk : k + 1 ≤ n) (hlo : u k ≤ τ) (hhi : τ ≤ u (k + 1)) :
    ∀ a b, a ≤ b → b ≤ n + 1 → nsInsertedU u k τ a ≤ nsInsertedU u k τ b := by
  intro a b hab hb
  unfold nsInsertedU
  by_cases ha : a ≤ k
  · simp only [ha, ↓reduceIte]
    by_cases hbk : b ≤ k
    · simp only [hbk, ↓reduceIte]; exact hmono a b hab (by omega)
    · simp only [hbk, ↓reduceIte]
      by_cases hbk1 : b = k + 1
      · simp only [hbk1, ↓reduceIte]; exact CReal.le_trans (hmono a k ha (by omega)) hlo
      · simp only [hbk1, ↓reduceIte]; exact hmono a (b - 1) (by omega) (by omega)
  · simp only [ha, ↓reduceIte]
    have hbk : ¬(b ≤ k) := by omega
    simp only [hbk, ↓reduceIte]
    by_cases ha1 : a = k + 1
    · simp only [ha1, ↓reduceIte]
      by_cases hb1 : b = k + 1
      · simp only [hb1, ↓reduceIte]; exact CReal.le_refl τ
      · simp only [hb1, ↓reduceIte]
        exact CReal.le_trans hhi (hmono (k + 1) (b - 1) (by omega) (by omega))
    · have hb1 : b ≠ k + 1 := by omega
      simp only [ha1, hb1, ↓reduceIte]
      exact hmono (a - 1) (b - 1) (by omega) (by omega)

/-- Core Böhm-Oslo basis identity:
`N(U, p, i, t) = α_{i,p} · N(U', p, i, t) + (1 - α_{i+1,p}) · N(U', p, i+1, t)`. -/
private theorem ns_bohm_basis_recurrence {u : Nat → CReal} {k n : Nat} {τ : CReal}
    (hmono : ∀ a b, a ≤ b → b ≤ n → u a ≤ u b)
    (hk : k + 1 ≤ n) (hlo : u k ≤ τ) (hhi : τ < u (k + 1)) :
    ∀ p i t, i + p + 1 ≤ n →
      nurbsSsiBSplineBasis u p i t =
        nsBohmAlpha u k τ p i * nurbsSsiBSplineBasis (nsInsertedU u k τ) p i t +
        (1 - nsBohmAlpha u k τ p (i + 1)) *
          nurbsSsiBSplineBasis (nsInsertedU u k τ) p (i + 1) t
  | 0, i, t, _ => by
    unfold nsBohmAlpha
    by_cases hlt : i < k
    · have h1 : i + 0 ≤ k := by omega
      have h2 : i + 1 + 0 ≤ k := by omega
      have hu1 : nsInsertedU u k τ i = u i := by simp [nsInsertedU]; omega
      have hu2 : nsInsertedU u k τ (i + 1) = u (i + 1) := by simp [nsInsertedU]; omega
      simp only [h1, h2, ↓reduceIte, CReal.one_mul, CReal.sub_self, CReal.zero_mul, CReal.add_zero]
      by_cases hA : u i ≤ t ∧ t < u (i + 1)
      · rw [ns_basis0_eq_one hA, ns_basis0_eq_one (by rwa [hu1, hu2])]
      · rw [ns_basis0_eq_zero hA, ns_basis0_eq_zero (by rwa [hu1, hu2])]
    · by_cases heq : i = k
      · subst heq
        have h1 : i + 0 ≤ i := by omega
        have h2 : ¬(i + 1 + 0 ≤ i) := by omega
        have h3 : ¬(i + 1 ≤ i) := by omega
        have hu1 : nsInsertedU u i τ i = u i := by simp [nsInsertedU]
        have hu2 : nsInsertedU u i τ (i + 1) = τ := by
          simp [nsInsertedU, show ¬(i + 1 ≤ i) by omega]
        have hu3 : nsInsertedU u i τ (i + 1 + 1) = u (i + 1) := by
          simp [nsInsertedU, show ¬(i + 1 + 1 ≤ i) by omega]
        simp only [h1, h2, ↓reduceIte, CReal.one_mul, CReal.sub_zero]
        by_cases hA : u i ≤ t ∧ t < τ
        · have hB : u i ≤ t ∧ t < u (i + 1) := ⟨hA.1, ns_lt_trans hA.2 hhi⟩
          have hC : ¬(τ ≤ t ∧ t < u (i + 1)) := fun hc => hA.2.2 (CReal.le_antisymm hA.2.1 hc.1)
          rw [ns_basis0_eq_one hB, ns_basis0_eq_one (by rwa [hu1, hu2]),
            ns_basis0_eq_zero (by rwa [hu2, hu3]), CReal.add_zero]
        · by_cases hC : τ ≤ t ∧ t < u (i + 1)
          · have hB : u i ≤ t ∧ t < u (i + 1) := ⟨CReal.le_trans hlo hC.1, hC.2⟩
            rw [ns_basis0_eq_one hB, ns_basis0_eq_zero (by rwa [hu1, hu2]),
              ns_basis0_eq_one (by rwa [hu2, hu3]), CReal.zero_add]
          · have hB : ¬(u i ≤ t ∧ t < u (i + 1)) := by
              rintro ⟨h1', h2'⟩
              rcases CReal.le_total τ t with hge | hle
              · exact hC ⟨hge, h2'⟩
              · by_cases htτ : t = τ
                · subst htτ; exact hC ⟨CReal.le_refl _, h2'⟩
                · exact hA ⟨h1', ⟨hle, htτ⟩⟩
            rw [ns_basis0_eq_zero hB, ns_basis0_eq_zero (by rwa [hu1, hu2]),
              ns_basis0_eq_zero (by rwa [hu2, hu3]), CReal.add_zero]
      · have hgt : k < i := by omega
        have h1 : ¬(i + 0 ≤ k) := by omega
        have h2 : ¬(i ≤ k) := by omega
        have h3 : ¬(i + 1 + 0 ≤ k) := by omega
        have h4 : ¬(i + 1 ≤ k) := by omega
        have hu1 : nsInsertedU u k τ (i + 1) = u i := by
          unfold nsInsertedU
          rw [ite_eq_right (show ¬(i + 1 ≤ k) by omega), ite_eq_right (show i + 1 ≠ k + 1 by omega)]
          rfl
        have hu2 : nsInsertedU u k τ (i + 1 + 1) = u (i + 1) := by
          unfold nsInsertedU
          rw [ite_eq_right (show ¬(i + 1 + 1 ≤ k) by omega),
            ite_eq_right (show i + 1 + 1 ≠ k + 1 by omega)]
          rfl
        simp only [h1, h2, h3, ↓reduceIte, CReal.zero_mul, CReal.zero_add,
          CReal.sub_zero, CReal.one_mul]
        by_cases hA : u i ≤ t ∧ t < u (i + 1)
        · rw [ns_basis0_eq_one hA, ns_basis0_eq_one (by rwa [hu1, hu2])]
        · rw [ns_basis0_eq_zero hA, ns_basis0_eq_zero (by rwa [hu1, hu2])]
  | p + 1, i, t, hin => by
    let u' := nsInsertedU u k τ
    have hmono' := ns_insertedU_mono hmono hk hlo hhi.1
    have ihL := ns_bohm_basis_recurrence hmono hk hlo hhi p i t (by omega)
    have ihR := ns_bohm_basis_recurrence hmono hk hlo hhi p (i + 1) t (by omega)
    simp only [nurbsSsiBSplineBasis]
    rw [ihL, ihR]
    -- Match coefficients of N'_{i,p}, N'_{i+1,p}, N'_{i+2,p}!
    let N0 := nurbsSsiBSplineBasis u' p i t
    let N1 := nurbsSsiBSplineBasis u' p (i + 1) t
    let N2 := nurbsSsiBSplineBasis u' p (i + 2) t
    have hTerm0 :
        nurbsSsiCdiv (t - u i) (u (i + p + 1) - u i) * nsBohmAlpha u k τ p i * N0 =
        nsBohmAlpha u k τ (p + 1) i *
          nurbsSsiCdiv (t - u' i) (u' (i + p + 1) - u' i) * N0 := by
      unfold nsBohmAlpha
      by_cases hc1 : i + (p + 1) ≤ k
      · have hc2 : i + p ≤ k := by omega
        have hu1 : u' i = u i := by unfold u' nsInsertedU; rw [ite_eq_left (by omega)]
        have hu2 : u' (i + p + 1) = u (i + p + 1) := by
          unfold u' nsInsertedU; rw [ite_eq_left (by omega)]
        simp only [hc1, hc2, ↓reduceIte, hu1, hu2, CReal.mul_one, CReal.one_mul]
      · by_cases hc2 : i + p ≤ k
        · have hik : i + p = k := by omega
          have hikLe : i ≤ k := by omega
          have hu1 : u' i = u i := by unfold u' nsInsertedU; rw [ite_eq_left (by omega)]
          have hu2 : u' (i + p + 1) = τ := by
            unfold u' nsInsertedU
            rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          simp only [hc1, hc2, hikLe, ↓reduceIte, hu1, hu2, CReal.mul_one]
          have hdenPos : (0 : CReal) < u (i + (p + 1)) - u i := by
            have hle1 : u i ≤ u k := hmono i k hikLe (by omega)
            have hle2 : u (k + 1) ≤ u (i + (p + 1)) := by
              have : i + (p + 1) = k + 1 := by omega
              rw [this]; exact CReal.le_refl _
            exact ns_sub_pos
              (ns_lt_of_le_of_lt (CReal.le_trans hle1 hlo) (ns_lt_of_lt_of_le hhi hle2))
          have hdenNe : u (i + (p + 1)) - u i ≠ 0 := fun z => hdenPos.2 z.symm
          have hidx : i + p + 1 = i + (p + 1) := by omega
          rw [hidx]
          by_cases hτu : τ - u i = 0
          · have hτeq : τ = u i := CReal.sub_eq_zero_iff.mp hτu
            have hN0z : N0 = 0 := by
              rcases CReal.le_total τ t with hge | hlt
              · exact ns_basis_support u' p i t (fun a b hab hb => hmono' a b hab (by omega))
                  (Or.inr (by rw [hu2]; exact hge))
              · by_cases heq : t = τ
                · exact ns_basis_support u' p i t (fun a b hab hb => hmono' a b hab (by omega))
                    (Or.inr (by rw [hu2, heq]; exact CReal.le_refl _))
                · exact ns_basis_support u' p i t (fun a b hab hb => hmono' a b hab (by omega))
                    (Or.inl (by rw [hu1, ← hτeq]; exact ⟨hlt, heq⟩))
            rw [hN0z, CReal.mul_zero, CReal.mul_zero]
          · simp only [ns_cdiv_eq_div hdenNe, ns_cdiv_eq_div hτu]; grind
        · by_cases hik : i ≤ k
          · have hu1 : u' i = u i := by unfold u' nsInsertedU; rw [ite_eq_left (by omega)]
            have hu2 : u' (i + p + 1) = u (i + p) := by
              unfold u' nsInsertedU
              rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
            simp only [hc1, hc2, hik, ↓reduceIte, hu1, hu2]
            have hden1 : (0 : CReal) < u (i + p) - u i := by
              have hle1 : u i ≤ u k := hmono i k hik (by omega)
              have hle2 : u (k + 1) ≤ u (i + p) := hmono (k + 1) (i + p) (by omega) (by omega)
              exact ns_sub_pos
                (ns_lt_of_le_of_lt (CReal.le_trans hle1 hlo) (ns_lt_of_lt_of_le hhi hle2))
            have hden2 : (0 : CReal) < u (i + (p + 1)) - u i := by
              have hle1 : u i ≤ u k := hmono i k hik (by omega)
              have hle2 : u (k + 1) ≤ u (i + (p + 1)) := hmono (k + 1) _ (by omega) (by omega)
              exact ns_sub_pos
                (ns_lt_of_le_of_lt (CReal.le_trans hle1 hlo) (ns_lt_of_lt_of_le hhi hle2))
            have hne1 : u (i + p) - u i ≠ 0 := fun z => hden1.2 z.symm
            have hne2 : u (i + (p + 1)) - u i ≠ 0 := fun z => hden2.2 z.symm
            have hidx : i + p + 1 = i + (p + 1) := by omega
            rw [hidx]; simp only [ns_cdiv_eq_div hne1, ns_cdiv_eq_div hne2]; grind
          · simp only [hc1, hc2, hik, ↓reduceIte, CReal.mul_zero, CReal.zero_mul]
    have hTerm2 :
        nurbsSsiCdiv (u (i + p + 2) - t) (u (i + p + 2) - u (i + 1)) *
          (1 - nsBohmAlpha u k τ p (i + 2)) * N2 =
        (1 - nsBohmAlpha u k τ (p + 1) (i + 1)) *
          nurbsSsiCdiv (u' (i + 1 + p + 2) - t) (u' (i + 1 + p + 2) - u' (i + 2)) * N2 := by
      unfold nsBohmAlpha
      by_cases hc1 : i + 1 + (p + 1) ≤ k
      · have hc2 : i + 2 + p ≤ k := by omega
        simp only [hc1, hc2, ↓reduceIte, CReal.sub_self, CReal.mul_zero, CReal.zero_mul]
      · by_cases hc2 : i + 1 ≤ k
        · have hge2 : ¬(i + 2 + p ≤ k) := by omega
          have hu2 : u' (i + 1 + p + 2) = u (i + p + 2) := by
            unfold u' nsInsertedU
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
          by_cases hc3 : i + 2 ≤ k
          · have hu1 : u' (i + 2) = u (i + 2) := by
              unfold u' nsInsertedU; rw [ite_eq_left (by omega)]
            simp only [hc1, hc2, hge2, hc3, ↓reduceIte, hu1, hu2]
            have hden1 : (0 : CReal) < u (i + p + 2) - u (i + 1) := by
              have hle1 : u (i + 1) ≤ u k := hmono (i + 1) k hc2 (by omega)
              have hle2 : u (k + 1) ≤ u (i + p + 2) := hmono (k + 1) _ (by omega) (by omega)
              exact ns_sub_pos
                (ns_lt_of_le_of_lt (CReal.le_trans hle1 hlo) (ns_lt_of_lt_of_le hhi hle2))
            have hden2 : (0 : CReal) < u (i + 2 + p) - u (i + 2) := by
              have hle1 : u (i + 2) ≤ u k := hmono (i + 2) k hc3 (by omega)
              have hle2 : u (k + 1) ≤ u (i + 2 + p) := hmono (k + 1) _ (by omega) (by omega)
              exact ns_sub_pos
                (ns_lt_of_le_of_lt (CReal.le_trans hle1 hlo) (ns_lt_of_lt_of_le hhi hle2))
            have hidx1 : i + 1 + (p + 1) = i + p + 2 := by omega
            have hidx2 : i + 2 + p = i + p + 2 := by omega
            rw [hidx2] at hden2
            rw [hidx1, hidx2]
            have hne1 : u (i + p + 2) - u (i + 1) ≠ 0 := fun z => hden1.2 z.symm
            have hne2 : u (i + p + 2) - u (i + 2) ≠ 0 := fun z => hden2.2 z.symm
            simp only [ns_cdiv_eq_div hne1, ns_cdiv_eq_div hne2]; grind
          · have hik1 : i + 1 = k := by omega
            have hu1 : u' (i + 2) = τ := by
              unfold u' nsInsertedU
              rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            simp only [hc1, hc2, hge2, hc3, ↓reduceIte, hu1, hu2, CReal.sub_zero, CReal.mul_one]
            have hidx1 : i + 1 + (p + 1) = i + p + 2 := by omega
            rw [hidx1]
            have hden1 : (0 : CReal) < u (i + p + 2) - u (i + 1) := by
              have hle2 : u (k + 1) ≤ u (i + p + 2) := hmono (k + 1) _ (by omega) (by omega)
              rw [hik1]
              exact ns_sub_pos (ns_lt_of_le_of_lt hlo (ns_lt_of_lt_of_le hhi hle2))
            have hden2 : (0 : CReal) < u (i + p + 2) - τ := by
              have hle2 : u (k + 1) ≤ u (i + p + 2) := hmono (k + 1) _ (by omega) (by omega)
              exact ns_sub_pos (ns_lt_of_lt_of_le hhi hle2)
            have hne1 : u (i + p + 2) - u (i + 1) ≠ 0 := fun z => hden1.2 z.symm
            have hne2 : u (i + p + 2) - τ ≠ 0 := fun z => hden2.2 z.symm
            simp only [ns_cdiv_eq_div hne1, ns_cdiv_eq_div hne2]; grind
        · have hge2 : ¬(i + 2 + p ≤ k) := by omega
          have hge3 : ¬(i + 2 ≤ k) := by omega
          have hu1 : u' (i + 2) = u (i + 1) := by
            unfold u' nsInsertedU
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
          have hu2 : u' (i + 1 + p + 2) = u (i + p + 2) := by
            unfold u' nsInsertedU
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
          simp only [hc1, hc2, hge2, hge3, ↓reduceIte, hu1, hu2, CReal.sub_zero,
            CReal.mul_one, CReal.one_mul]
    have hTerm1 :
        (nurbsSsiCdiv (t - u i) (u (i + p + 1) - u i) * (1 - nsBohmAlpha u k τ p (i + 1)) +
         nurbsSsiCdiv (u (i + p + 2) - t) (u (i + p + 2) - u (i + 1)) *
           nsBohmAlpha u k τ p (i + 1)) * N1 =
        (nsBohmAlpha u k τ (p + 1) i *
           nurbsSsiCdiv (u' (i + p + 2) - t) (u' (i + p + 2) - u' (i + 1)) +
         (1 - nsBohmAlpha u k τ (p + 1) (i + 1)) *
           nurbsSsiCdiv (t - u' (i + 1)) (u' (i + 1 + p + 1) - u' (i + 1))) * N1 := by
      unfold nsBohmAlpha
      by_cases hA : i + (p + 1) ≤ k
      · have hA1 : i + 1 + p ≤ k := by omega
        have hA2 : i + 1 + (p + 1) ≤ k ∨ i + 1 + (p + 1) = k + 1 := by omega
        have hu1 : u' (i + 1) = u (i + 1) := by unfold u' nsInsertedU; rw [ite_eq_left (by omega)]
        rcases hA2 with hlt | heq
        · have hu2 : u' (i + p + 2) = u (i + p + 2) := by
            unfold u' nsInsertedU; rw [ite_eq_left (by omega)]
          have hu3 : u' (i + 1 + p + 1) = u (i + p + 2) := by
            have : i + 1 + p + 1 = i + p + 2 := by omega
            rw [this, hu2]
          simp only [hA, hA1, hlt, ↓reduceIte, hu1, hu2, hu3, CReal.sub_self,
            CReal.mul_zero, CReal.zero_mul, CReal.zero_add, CReal.add_zero,
            CReal.mul_one, CReal.one_mul]
        · have hne : ¬(i + 1 + (p + 1) ≤ k) := by omega
          have hi1k : i + 1 ≤ k := by omega
          have hu2 : u' (i + p + 2) = τ := by
            unfold u' nsInsertedU; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have hu3 : u' (i + 1 + p + 1) = τ := by
            have : i + 1 + p + 1 = i + p + 2 := by omega
            rw [this, hu2]
          simp only [hA, hA1, hne, hi1k, ↓reduceIte, hu1, hu2, hu3,
            CReal.sub_self, CReal.mul_zero, CReal.zero_add, CReal.mul_one, CReal.one_mul]
          have hidx : i + 1 + (p + 1) = i + p + 2 := by omega
          rw [hidx]
          have hdenBig : (0 : CReal) < u (i + p + 2) - u (i + 1) := by
            have hle1 : u (i + 1) ≤ u k := hmono (i + 1) k hi1k (by omega)
            have hle2 : u (k + 1) ≤ u (i + p + 2) := by
              have : i + p + 2 = k + 1 := by omega
              rw [this]; exact CReal.le_refl _
            exact ns_sub_pos
              (ns_lt_of_le_of_lt (CReal.le_trans hle1 hlo) (ns_lt_of_lt_of_le hhi hle2))
          have hneBig : u (i + p + 2) - u (i + 1) ≠ 0 := fun z => hdenBig.2 z.symm
          by_cases hτu : τ - u (i + 1) = 0
          · have hτeq : τ = u (i + 1) := CReal.sub_eq_zero_iff.mp hτu
            have hN1z : N1 = 0 := by
              rcases CReal.le_total τ t with hge | hlt'
              · exact ns_basis_support u' p (i + 1) t (fun a b hab hb => hmono' a b hab (by omega))
                  (Or.inr (by rw [hu3]; exact hge))
              · by_cases heqt : t = τ
                · exact ns_basis_support u' p (i + 1) t
                    (fun a b hab hb => hmono' a b hab (by omega))
                    (Or.inr (by rw [hu3, heqt]; exact CReal.le_refl _))
                · exact ns_basis_support u' p (i + 1) t
                    (fun a b hab hb => hmono' a b hab (by omega))
                    (Or.inl (by rw [hu1, ← hτeq]; exact ⟨hlt', heqt⟩))
            rw [hN1z, CReal.mul_zero, CReal.mul_zero]
          · simp only [ns_cdiv_eq_div hneBig, ns_cdiv_eq_div hτu]; grind
      · have hA1 : ¬(i + 1 + p ≤ k) := by omega
        have hA2 : ¬(i + 1 + (p + 1) ≤ k) := by omega
        by_cases hB : i + 1 ≤ k
        · have hik : i ≤ k := by omega
          have hu1 : u' (i + 1) = u (i + 1) := by unfold u' nsInsertedU; rw [ite_eq_left (by omega)]
          have hu2 : u' (i + p + 2) = u (i + p + 1) := by
            unfold u' nsInsertedU; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
          have hu3 : u' (i + 1 + p + 1) = u (i + p + 1) := by
            have : i + 1 + p + 1 = i + p + 2 := by omega
            rw [this, hu2]
          simp only [hA, hA1, hA2, hB, hik, ↓reduceIte, hu1, hu2, hu3]
          have hidx1 : i + (p + 1) = i + p + 1 := by omega
          have hidx2 : i + 1 + p = i + p + 1 := by omega
          have hidx3 : i + 1 + (p + 1) = i + p + 2 := by omega
          rw [hidx1, hidx2, hidx3]
          have hdenA : (0 : CReal) < u (i + p + 1) - u i := by
            have hle1 : u i ≤ u k := hmono i k hik (by omega)
            have hle2 : u (k + 1) ≤ u (i + p + 1) := hmono (k + 1) _ (by omega) (by omega)
            exact ns_sub_pos
              (ns_lt_of_le_of_lt (CReal.le_trans hle1 hlo) (ns_lt_of_lt_of_le hhi hle2))
          have hdenB : (0 : CReal) < u (i + p + 1) - u (i + 1) := by
            have hle1 : u (i + 1) ≤ u k := hmono (i + 1) k hB (by omega)
            have hle2 : u (k + 1) ≤ u (i + p + 1) := hmono (k + 1) _ (by omega) (by omega)
            exact ns_sub_pos
              (ns_lt_of_le_of_lt (CReal.le_trans hle1 hlo) (ns_lt_of_lt_of_le hhi hle2))
          have hdenC : (0 : CReal) < u (i + p + 2) - u (i + 1) := by
            have hle1 : u (i + 1) ≤ u k := hmono (i + 1) k hB (by omega)
            have hle2 : u (k + 1) ≤ u (i + p + 2) := hmono (k + 1) _ (by omega) (by omega)
            exact ns_sub_pos
              (ns_lt_of_le_of_lt (CReal.le_trans hle1 hlo) (ns_lt_of_lt_of_le hhi hle2))
          have hneA : u (i + p + 1) - u i ≠ 0 := fun z => hdenA.2 z.symm
          have hneB : u (i + p + 1) - u (i + 1) ≠ 0 := fun z => hdenB.2 z.symm
          have hneC : u (i + p + 2) - u (i + 1) ≠ 0 := fun z => hdenC.2 z.symm
          simp only [ns_cdiv_eq_div hneA, ns_cdiv_eq_div hneB, ns_cdiv_eq_div hneC]; grind
        · by_cases hik : i ≤ k
          · have heq : i = k := by omega
            have hu1 : u' (i + 1) = τ := by
              unfold u' nsInsertedU; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            have hu2 : u' (i + p + 2) = u (i + p + 1) := by
              unfold u' nsInsertedU; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
            have hu3 : u' (i + 1 + p + 1) = u (i + p + 1) := by
              have : i + 1 + p + 1 = i + p + 2 := by omega
              rw [this, hu2]
            simp only [hA, hA1, hA2, hB, hik, ↓reduceIte, hu1, hu2, hu3,
              CReal.sub_zero, CReal.mul_one, CReal.mul_zero, CReal.add_zero, CReal.one_mul]
            have hidx1 : i + (p + 1) = i + p + 1 := by omega
            rw [hidx1]
            have hdenA : (0 : CReal) < u (i + p + 1) - u i := by
              have hle1 : u i ≤ u k := by rw [heq]; exact CReal.le_refl _
              have hle2 : u (k + 1) ≤ u (i + p + 1) := hmono (k + 1) _ (by omega) (by omega)
              exact ns_sub_pos
                (ns_lt_of_le_of_lt (CReal.le_trans hle1 hlo) (ns_lt_of_lt_of_le hhi hle2))
            have hdenB : (0 : CReal) < u (i + p + 1) - τ := by
              have hle2 : u (k + 1) ≤ u (i + p + 1) := hmono (k + 1) _ (by omega) (by omega)
              exact ns_sub_pos (ns_lt_of_lt_of_le hhi hle2)
            have hneA : u (i + p + 1) - u i ≠ 0 := fun z => hdenA.2 z.symm
            have hneB : u (i + p + 1) - τ ≠ 0 := fun z => hdenB.2 z.symm
            simp only [ns_cdiv_eq_div hneA, ns_cdiv_eq_div hneB]; grind
          · have hu1 : u' (i + 1) = u i := by
              unfold u' nsInsertedU; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
            have hu2 : u' (i + 1 + p + 1) = u (i + p + 1) := by
              unfold u' nsInsertedU; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              congr 1; omega
            simp only [hA, hA1, hA2, hB, hik, ↓reduceIte, hu1, hu2, CReal.sub_zero,
              CReal.mul_one, CReal.mul_zero, CReal.zero_mul, CReal.add_zero, CReal.zero_add,
              CReal.one_mul]
    change _ = nsBohmAlpha u k τ (p + 1) i *
        (nurbsSsiCdiv (t - u' i) (u' (i + p + 1) - u' i) * N0 +
         nurbsSsiCdiv (u' (i + p + 2) - t) (u' (i + p + 2) - u' (i + 1)) * N1) +
      (1 - nsBohmAlpha u k τ (p + 1) (i + 1)) *
        (nurbsSsiCdiv (t - u' (i + 1)) (u' (i + 1 + p + 1) - u' (i + 1)) * N1 +
         nurbsSsiCdiv (u' (i + 1 + p + 2) - t) (u' (i + 1 + p + 2) - u' (i + 2)) * N2)
    have hL :
        nurbsSsiCdiv (t - u i) (u (i + p + 1) - u i) *
          (nsBohmAlpha u k τ p i * N0 + (1 - nsBohmAlpha u k τ p (i + 1)) * N1) +
        nurbsSsiCdiv (u (i + p + 2) - t) (u (i + p + 2) - u (i + 1)) *
          (nsBohmAlpha u k τ p (i + 1) * N1 + (1 - nsBohmAlpha u k τ p (i + 2)) * N2) =
        (nurbsSsiCdiv (t - u i) (u (i + p + 1) - u i) * nsBohmAlpha u k τ p i * N0) +
        ((nurbsSsiCdiv (t - u i) (u (i + p + 1) - u i) * (1 - nsBohmAlpha u k τ p (i + 1)) +
          nurbsSsiCdiv (u (i + p + 2) - t) (u (i + p + 2) - u (i + 1)) *
            nsBohmAlpha u k τ p (i + 1)) * N1) +
        (nurbsSsiCdiv (u (i + p + 2) - t) (u (i + p + 2) - u (i + 1)) *
          (1 - nsBohmAlpha u k τ p (i + 2)) * N2) := by grind
    rw [hL, hTerm0, hTerm1, hTerm2]; grind

/-- Re-indexing identity for Böhm knot insertion sum. -/
private theorem ns_bohm_sum_reindex (P : Nat → CReal) (α N' : Nat → CReal) :
    ∀ n, α 0 = 1 → α (n + 1) = 0 →
      sumUpTo (fun i => (α i * N' i + (1 - α (i + 1)) * N' (i + 1)) * P i) n =
      sumUpTo (fun j =>
        N' j * (if j = 0 then P 0 else (1 - α j) * P (j - 1) + α j * P j)) (n + 1) := by
  intro n h0 hn1
  have haux : ∀ m,
      sumUpTo (fun i => (α i * N' i + (1 - α (i + 1)) * N' (i + 1)) * P i) m =
      sumUpTo (fun j => N' j * (if j = 0 then α 0 * P 0 else (1 - α j) * P (j - 1) + α j * P j)) m +
        (1 - α (m + 1)) * N' (m + 1) * P m := by
    intro m
    induction m with
    | zero => simp [sumUpTo]; grind
    | succ m ih =>
      simp only [sumUpTo]
      rw [ih]; simp; grind
  rw [haux n, h0, hn1]
  simp only [sumUpTo, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, CReal.one_mul, CReal.sub_zero]
  have hcongr :
      sumUpTo (fun j => N' j * (if j = 0 then P 0 else (1 - α j) * P (j - 1) + α j * P j)) n =
      sumUpTo (fun j =>
        N' j * (if j = 0 then 1 * P 0 else (1 - α j) * P (j - 1) + α j * P j)) n := by
    refine sumUpTo_congr n fun j _ => ?_
    by_cases hj : j = 0
    · simp [hj, CReal.one_mul]
    · simp [hj]
  rw [hcongr]; grind

/-- Partition of unity for clamped B-splines on `[u_d, u_n)`. -/
private theorem ns_basis_partition_unity {u : Nat → CReal} {n : Nat} :
    ∀ p t, (∀ a b, a ≤ b → b ≤ n + p → u a ≤ u b) →
      (∀ i, i ≤ p → u i = u 0) → (∀ i, n ≤ i → i ≤ n + p → u i = u n) →
      u 0 ≤ t → t < u n → p < n →
      sumUpTo (fun i => nurbsSsiBSplineBasis u p i t) (n - 1) = 1 := by
  intro p t hmono hclL hclR ht0 htn hpn
  induction p with
  | zero =>
    have haux : ∀ m, m < n →
        sumUpTo (fun i => nurbsSsiBSplineBasis u 0 i t) m =
          letI := Classical.propDecidable (u 0 ≤ t ∧ t < u (m + 1))
          if u 0 ≤ t ∧ t < u (m + 1) then 1 else 0 := by
      intro m hm
      induction m with
      | zero => simp [sumUpTo, nurbsSsiBSplineBasis]
      | succ m ih =>
        simp only [sumUpTo]
        rw [ih (by omega)]
        have hle1 : u 0 ≤ u (m + 1) := hmono 0 (m + 1) (by omega) (by omega)
        have hle2 : u (m + 1) ≤ u (m + 2) := hmono (m + 1) (m + 2) (by omega) (by omega)
        by_cases hA : u 0 ≤ t ∧ t < u (m + 1)
        · have hB : ¬(u (m + 1) ≤ t ∧ t < u (m + 2)) :=
            fun h => hA.2.2 (CReal.le_antisymm hA.2.1 h.1)
          have hC : u 0 ≤ t ∧ t < u (m + 2) := ⟨hA.1, ns_lt_of_lt_of_le hA.2 hle2⟩
          rw [ite_eq_left hA, ns_basis0_eq_zero hB, ite_eq_left hC, CReal.add_zero]
        · by_cases hB : u (m + 1) ≤ t ∧ t < u (m + 2)
          · have hC : u 0 ≤ t ∧ t < u (m + 2) := ⟨CReal.le_trans hle1 hB.1, hB.2⟩
            rw [ite_eq_right hA, ns_basis0_eq_one hB, ite_eq_left hC, CReal.zero_add]
          · have hC : ¬(u 0 ≤ t ∧ t < u (m + 2)) := by
              rintro ⟨h1, h2⟩
              rcases CReal.le_total (u (m + 1)) t with hge | hlt
              · exact hB ⟨hge, h2⟩
              · by_cases heq : t = u (m + 1)
                · subst heq; exact hB ⟨CReal.le_refl _, h2⟩
                · exact hA ⟨h1, ⟨hlt, heq⟩⟩
            rw [ite_eq_right hA, ns_basis0_eq_zero hB, ite_eq_right hC, CReal.add_zero]
    have h1 := haux (n - 1) (by omega)
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1] at h1
    rw [h1, ite_eq_left ⟨ht0, htn⟩]
  | succ p ih =>
    -- Telescope Cox-de Boor recurrence: for clamped knots, boundary terms vanish!
    let A (i : Nat) : CReal := nurbsSsiCdiv (t - u i) (u (i + p + 1) - u i)
    let Np (i : Nat) : CReal := nurbsSsiBSplineBasis u p i t
    have h1mA (i : Nat) (hi : i < n) :
        nurbsSsiCdiv (u (i + p + 2) - t) (u (i + p + 2) - u (i + 1)) * Np (i + 1) =
        (1 - A (i + 1)) * Np (i + 1) := by
      have hidx : i + 1 + p + 1 = i + p + 2 := by omega
      by_cases hden : u (i + p + 2) - u (i + 1) = 0
      · have heq : u (i + p + 2) = u (i + 1) := CReal.sub_eq_zero_iff.mp hden
        have hNz : Np (i + 1) = 0 := by
          rcases CReal.le_total (u (i + 1)) t with hge | hlt
          · exact ns_basis_support u p (i + 1) t (fun a b hab hb => hmono a b hab (by omega))
              (Or.inr (by rw [hidx, heq]; exact hge))
          · by_cases ht : t = u (i + 1)
            · exact ns_basis_support u p (i + 1) t (fun a b hab hb => hmono a b hab (by omega))
                (Or.inr (by rw [hidx, heq, ht]; exact CReal.le_refl _))
            · exact ns_basis_support u p (i + 1) t (fun a b hab hb => hmono a b hab (by omega))
                (Or.inl ⟨hlt, ht⟩)
        rw [hNz, CReal.mul_zero, CReal.mul_zero]
      · simp only [A, hidx, ns_cdiv_eq_div hden]; grind
    have hrew : sumUpTo (fun i => nurbsSsiBSplineBasis u (p + 1) i t) (n - 1) =
        sumUpTo (fun i => A i * Np i + (1 - A (i + 1)) * Np (i + 1)) (n - 1) := by
      refine sumUpTo_congr (n - 1) fun i hi => ?_
      simp only [nurbsSsiBSplineBasis]
      rw [h1mA i (by omega)]
    rw [hrew]
    have htele : ∀ m,
        sumUpTo (fun i => A i * Np i + (1 - A (i + 1)) * Np (i + 1)) m =
        A 0 * Np 0 + sumUpTo (fun j => Np j) m - Np 0 + (1 - A (m + 1)) * Np (m + 1) := by
      intro m
      induction m with
      | zero => simp [sumUpTo]; grind
      | succ m ihm => simp only [sumUpTo]; rw [ihm]; grind
    rw [htele (n - 1)]
    have hN0 : Np 0 = 0 := by
      have hu : u (0 + p + 1) = u 0 := by simpa [Nat.zero_add] using hclL (p + 1) (Nat.le_refl _)
      exact ns_basis_support u p 0 t (fun a b hab hb => hmono a b hab (by omega))
        (Or.inr (by rw [hu]; exact ht0))
    have hNn : Np n = 0 := by
      exact ns_basis_support u p n t (fun a b hab hb => hmono a b hab (by omega))
        (Or.inl htn)
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, hN0, hNn]
    have hih := ih (fun a b hab hb => hmono a b hab (by omega))
      (fun i hi => hclL i (by omega)) (fun i hi1 hi2 => hclR i hi1 (by omega))
      (by omega)
    have hsumEq : sumUpTo (fun j => Np j) (n - 1) = 1 := hih
    rw [hsumEq]; grind

private theorem ns_findSpanLt_spec {knots : List Int} {tauQ tDen : Int} {n : Nat}
    (htd : 0 < tDen) (hEnd : tauQ < tDen * nurbsSsiKnotAt knots n) :
    ∀ k, k < n → tDen * nurbsSsiKnotAt knots k ≤ tauQ →
      let res := nurbsSsiFindSpanLtAux knots tauQ tDen n k
      k ≤ res ∧ res < n ∧
      tDen * nurbsSsiKnotAt knots res ≤ tauQ ∧
      tauQ < tDen * nurbsSsiKnotAt knots (res + 1) := by
  intro k hkn hle
  unfold nurbsSsiFindSpanLtAux
  by_cases hlt : k + 1 < n
  · rw [dite_eq_left hlt]
    by_cases hc : tauQ < tDen * nurbsSsiKnotAt knots (k + 1)
    · rw [ite_eq_left hc]; exact ⟨Nat.le_refl _, hkn, hle, hc⟩
    · rw [ite_eq_right hc]
      have hrec := ns_findSpanLt_spec htd hEnd (k + 1) hlt (by omega)
      exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
  · rw [dite_eq_right hlt]
    dsimp only
    have hkeq : k = n - 1 := by omega
    subst hkeq
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1]
    exact ⟨Nat.le_refl _, hkn, hle, hEnd⟩
termination_by k => n - k

public theorem nurbsSsi_findSpan_spec {c : NurbsSsiCurveModel} {mc : Nat} {cb wb tNum tDen : Int}
    (hc : NurbsSsiCurveValid c mc cb wb) (htd : 0 < tDen) (ht0 : 0 ≤ tNum) (ht1 : tNum ≤ tDen) :
    let k := nurbsSsiFindSpan c tNum tDen
    c.deg ≤ k ∧ k < c.nCtrl ∧
    nurbsSsiKnotAt c.knots k < nurbsSsiKnotAt c.knots (k + 1) ∧
    tDen * nurbsSsiKnotAt c.knots k ≤ c.knotScale * tNum ∧
    (tNum < tDen → c.knotScale * tNum < tDen * nurbsSsiKnotAt c.knots (k + 1)) ∧
    (tNum = tDen → k = c.nCtrl - 1 ∧ nurbsSsiKnotAt c.knots (k + 1) = c.knotScale) := by
  obtain ⟨_, _, hd1, hd3, hdn, _, hks1, _, _, hknots, hLastLt⟩ := hc
  dsimp only; unfold nurbsSsiFindSpan
  by_cases heq : tNum = tDen
  · rw [ite_eq_left heq]
    have hn1 : c.nCtrl - 1 + 1 = c.nCtrl := by omega
    have hkn : nurbsSsiKnotAt c.knots c.nCtrl = c.knotScale :=
      (hknots c.nCtrl (by omega)).2.1 (Nat.le_refl _)
    have hmul : tDen * nurbsSsiKnotAt c.knots (c.nCtrl - 1) ≤ c.knotScale * tDen := by
      have := Int.mul_lt_mul_of_pos_left hLastLt htd; grind
    exact ⟨by omega, by omega, by rw [hn1, hkn]; exact hLastLt, by rw [heq]; exact hmul,
      fun hlt => by omega, fun _ => ⟨rfl, by rw [hn1, hkn]⟩⟩
  · rw [ite_eq_right heq]
    have hlt : tNum < tDen := by omega
    have hdeg0 : nurbsSsiKnotAt c.knots c.deg = 0 := (hknots c.deg (by omega)).1 (Nat.le_refl _)
    have hnKs : nurbsSsiKnotAt c.knots c.nCtrl = c.knotScale :=
      (hknots c.nCtrl (by omega)).2.1 (Nat.le_refl _)
    have hEnd : c.knotScale * tNum < tDen * nurbsSsiKnotAt c.knots c.nCtrl := by
      rw [hnKs]; have := Int.mul_lt_mul_of_pos_left hlt (show 0 < c.knotScale by omega); grind
    have h0le : tDen * nurbsSsiKnotAt c.knots c.deg ≤ c.knotScale * tNum := by
      rw [hdeg0, Int.mul_zero]; exact Int.mul_nonneg (by omega) ht0
    have hspec := ns_findSpanLt_spec (knots := c.knots) (tauQ := c.knotScale * tNum)
      (tDen := tDen) (n := c.nCtrl) htd hEnd c.deg (by omega) h0le
    dsimp only at hspec
    have hklt :
        nurbsSsiKnotAt c.knots
          (nurbsSsiFindSpanLtAux c.knots (c.knotScale * tNum) tDen c.nCtrl c.deg) <
        nurbsSsiKnotAt c.knots
          (nurbsSsiFindSpanLtAux c.knots (c.knotScale * tNum) tDen c.nCtrl c.deg + 1) := by
      have : tDen * nurbsSsiKnotAt c.knots
            (nurbsSsiFindSpanLtAux c.knots (c.knotScale * tNum) tDen c.nCtrl c.deg) <
          tDen * nurbsSsiKnotAt c.knots
            (nurbsSsiFindSpanLtAux c.knots (c.knotScale * tNum) tDen c.nCtrl c.deg + 1) := by
        omega
      exact Classical.byContradiction fun hge => by
        have hle' : nurbsSsiKnotAt c.knots
              (nurbsSsiFindSpanLtAux c.knots (c.knotScale * tNum) tDen c.nCtrl c.deg + 1) ≤
            nurbsSsiKnotAt c.knots
              (nurbsSsiFindSpanLtAux c.knots (c.knotScale * tNum) tDen c.nCtrl c.deg) := by
          omega
        have := Int.mul_le_mul_of_nonneg_left hle' (Int.le_of_lt htd)
        omega
    exact ⟨hspec.1, hspec.2.1, hklt, hspec.2.2.1, fun _ => hspec.2.2.2, fun h => absurd h heq⟩

/-- **[EXPORT 2 VALIDITY]** Rational Böhm knot insertion preserves positive weights and clamped
non-decreasing knot order (including `knots[nCtrl'-1] < knotScale'`). -/
public theorem nurbs_knot_insert_valid {c : NurbsSsiCurveModel} {tNum tDen : Int}
    (hc : NurbsSsiCurveValid c 15 4096 256) (htd1 : 1 ≤ tDen) (htd8 : tDen ≤ 8)
    (ht0 : 0 < tNum) (ht1 : tNum < tDen) :
    let c' := nurbsSsiKnotInsert c tNum tDen
    c'.deg = c.deg ∧ c'.nCtrl = c.nCtrl + 1 ∧ c'.knotScale = c.knotScale * tDen ∧
    c'.ctrl.length = 16 ∧ c'.knots.length = 20 ∧
    (∀ i, i ≤ c.nCtrl → 0 < (nurbsSsiCtrlAt c'.ctrl i).w) ∧
    (∀ j, j < c'.nCtrl + c'.deg + 1 →
      let kj := nurbsSsiKnotAt c'.knots j
      (j ≤ c'.deg → kj = 0) ∧
      (c'.nCtrl ≤ j → kj = c'.knotScale) ∧
      0 ≤ kj ∧ kj ≤ c'.knotScale ∧
      (0 < j → nurbsSsiKnotAt c'.knots (j - 1) ≤ kj)) ∧
    nurbsSsiKnotAt c'.knots (c'.nCtrl - 1) < c'.knotScale := by
  let k := nurbsSsiFindSpan c tNum tDen
  have hsp : c.deg ≤ k ∧ k < c.nCtrl ∧
      nurbsSsiKnotAt c.knots k < nurbsSsiKnotAt c.knots (k + 1) ∧
      tDen * nurbsSsiKnotAt c.knots k ≤ c.knotScale * tNum ∧
      (tNum < tDen → c.knotScale * tNum < tDen * nurbsSsiKnotAt c.knots (k + 1)) ∧
      (tNum = tDen → k = c.nCtrl - 1 ∧ nurbsSsiKnotAt c.knots (k + 1) = c.knotScale) :=
    nurbsSsi_findSpan_spec (tNum := tNum) (tDen := tDen) hc (by omega) (by omega) (by omega)
  obtain ⟨hlc, hlk, hd1, hd3, hdn, hn15, hks1, hks8, hctrl, hknots, hLastLt⟩ := hc
  have hmono : ∀ a b, a ≤ b → b < c.nCtrl + c.deg + 1 →
      nurbsSsiKnotAt c.knots a ≤ nurbsSsiKnotAt c.knots b := by
    intro a b hab hb
    induction b with
    | zero => rw [show a = 0 by omega]; exact Int.le_refl _
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact Int.le_refl _
      · exact Int.le_trans (ih (by omega) (by omega))
          ((hknots (b + 1) hb).2.2.2.2 (by omega))
  have hd0Pos : 0 < nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k + 1 - c.deg) := by
    have := hmono (k + 1 - c.deg) k (by omega) (by omega); omega
  have hd1Pos : 0 < (if 2 ≤ c.deg then
      nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots (k + 2 - c.deg) else 1) := by
    split
    · have h1 := hmono (k + 2 - c.deg) k (by omega) (by omega)
      have h2 := hmono (k + 1) (k + 2) (by omega) (by omega); omega
    · omega
  have hd2Pos : 0 < (if c.deg = 3 then
      nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k else 1) := by
    split
    · have h2 := hmono (k + 1) (k + 3) (by omega) (by omega); omega
    · omega
  have hdAllPos :
      0 < tDen * (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k + 1 - c.deg)) *
      (if 2 ≤ c.deg then
        nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots (k + 2 - c.deg)
      else 1) *
      (if c.deg = 3 then nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k else 1) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hd0Pos) hd1Pos) hd2Pos
  dsimp only [nurbsSsiKnotInsert]
  refine ⟨rfl, rfl, rfl, by simp, by simp, ?_, ?_, ?_⟩
  · intro i hi
    have hi16 : i < 16 := by omega
    simp only [nurbsSsiCtrlAt, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi16, ↓reduceDIte,
      Option.getD_some, hi, ↓reduceIte, nurbsSsiInsertCtrlAt]
    split
    · exact Int.mul_pos hdAllPos (hctrl i (by omega)).2.2.2.1
    · split
      · rename_i hge hle
        have hrem : 0 < tDen * nurbsSsiKnotAt c.knots (i + c.deg) - c.knotScale * tNum := by
          have h1 := hmono (k + 1) (i + c.deg) (by omega) (by omega)
          have h2 := Int.mul_le_mul_of_nonneg_left h1 (show 0 ≤ tDen by omega)
          have h3 := hsp.2.2.2.2.1 ht1; omega
        have hnum : 0 ≤ c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots i := by
          have h1 := hmono i k (by omega) (by omega)
          have h2 := Int.mul_le_mul_of_nonneg_left h1 (show 0 ≤ tDen by omega); omega
        have hw0 : 0 < (nurbsSsiCtrlAt c.ctrl (i - 1)).w := (hctrl (i - 1) (by omega)).2.2.2.1
        have hw1 : 0 < (nurbsSsiCtrlAt c.ctrl i).w := (hctrl i (by omega)).2.2.2.1
        have hcomb : 0 < (tDen * nurbsSsiKnotAt c.knots (i + c.deg) - c.knotScale * tNum) *
            (nurbsSsiCtrlAt c.ctrl (i - 1)).w +
            (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots i) *
            (nurbsSsiCtrlAt c.ctrl i).w := by
          have ha := Int.mul_pos hrem hw0
          have hb := Int.mul_nonneg hnum (Int.le_of_lt hw1)
          omega
        have hoth : 0 < (if i - (k + 1 - c.deg) = 0 then
            (if 2 ≤ c.deg then
              nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots (k + 2 - c.deg)
            else 1) *
            (if c.deg = 3 then nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k else 1)
          else if i - (k + 1 - c.deg) = 1 then
            (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k + 1 - c.deg)) *
            (if c.deg = 3 then nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k else 1)
          else
            (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k + 1 - c.deg)) *
            (if 2 ≤ c.deg then
              nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots (k + 2 - c.deg)
            else 1)) := by
          split
          · exact Int.mul_pos hd1Pos hd2Pos
          · split
            · exact Int.mul_pos hd0Pos hd2Pos
            · exact Int.mul_pos hd0Pos hd1Pos
        exact Int.mul_pos hoth hcomb
      · exact Int.mul_pos hdAllPos (hctrl (i - 1) (by omega)).2.2.2.1
  · intro j hj
    have hj20 : j < 20 := by omega
    have hkjEq : nurbsSsiKnotAt (List.ofFn fun (i : Fin 20) =>
        if i.1 < c.nCtrl + c.deg + 2 then nurbsSsiInsertKnotAt c k tNum tDen i.1 else 0) j =
        nurbsSsiInsertKnotAt c k tNum tDen j := by
      have hjM : j < c.nCtrl + c.deg + 2 := by omega
      simp only [nurbsSsiKnotAt, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj20, ↓reduceDIte,
        Option.getD_some, hjM, ↓reduceIte]
    rw [hkjEq]
    have hltK : c.knotScale * tNum < tDen * nurbsSsiKnotAt c.knots (k + 1) := hsp.2.2.2.2.1 ht1
    have htauLo : 0 ≤ c.knotScale * tNum := Int.mul_nonneg (by omega) (by omega)
    have htauHi : c.knotScale * tNum ≤ c.knotScale * tDen :=
      Int.mul_le_mul_of_nonneg_left (Int.le_of_lt ht1) (by omega)
    refine ⟨fun hjd => ?_, fun hjn => ?_, ?_, ?_, fun hjpos => ?_⟩
    · unfold nurbsSsiInsertKnotAt
      have hjk : j ≤ k := by omega
      simp only [hjk, ↓reduceIte, (hknots j (by omega)).1 hjd, Int.zero_mul]
    · unfold nurbsSsiInsertKnotAt
      have h1 : ¬(j ≤ k) := by omega
      have h2 : j ≠ k + 1 := by omega
      simp only [h1, h2, ↓reduceIte, (hknots (j - 1) (by omega)).2.1 (by omega)]
    · unfold nurbsSsiInsertKnotAt
      split
      · exact Int.mul_nonneg (hknots j (by omega)).2.2.1 (by omega)
      · split
        · exact htauLo
        · exact Int.mul_nonneg (hknots (j - 1) (by omega)).2.2.1 (by omega)
    · unfold nurbsSsiInsertKnotAt
      split
      · exact Int.mul_le_mul_of_nonneg_right (hknots j (by omega)).2.2.2.1 (by omega)
      · split
        · exact htauHi
        · exact Int.mul_le_mul_of_nonneg_right (hknots (j - 1) (by omega)).2.2.2.1 (by omega)
    · have hj120 : j - 1 < 20 := by omega
      have hkj1Eq : nurbsSsiKnotAt (List.ofFn fun (i : Fin 20) =>
          if i.1 < c.nCtrl + c.deg + 2 then nurbsSsiInsertKnotAt c k tNum tDen i.1 else 0) (j - 1) =
          nurbsSsiInsertKnotAt c k tNum tDen (j - 1) := by
        have hj1M : j - 1 < c.nCtrl + c.deg + 2 := by omega
        simp only [nurbsSsiKnotAt, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj120,
          ↓reduceDIte, Option.getD_some, hj1M, ↓reduceIte]
      rw [hkj1Eq]
      unfold nurbsSsiInsertKnotAt
      by_cases hjk : j ≤ k
      · have hj1k : j - 1 ≤ k := by omega
        simp only [hjk, hj1k, ↓reduceIte]
        exact Int.mul_le_mul_of_nonneg_right ((hknots j (by omega)).2.2.2.2 hjpos) (by omega)
      · by_cases hjk1 : j = k + 1
        · subst hjk1
          have h1 : ¬(k + 1 ≤ k) := by omega
          simp only [Nat.add_sub_cancel, Nat.le_refl, h1, ↓reduceIte]
          have := hsp.2.2.2.1; grind
        · have h1 : ¬(j ≤ k) := by omega
          by_cases hjk2 : j - 1 = k + 1
          · simp only [h1, hjk1, hjk2, ↓reduceIte]
            have hidx : j - 1 = k + 1 := hjk2
            have : nurbsSsiKnotAt c.knots (j - 1) = nurbsSsiKnotAt c.knots (k + 1) := by rw [hidx]
            have := Int.le_of_lt hltK; grind
          · have h2 : ¬(j - 1 ≤ k) := by omega
            simp only [h1, h2, hjk1, hjk2, ↓reduceIte]
            have hle := hmono (j - 1 - 1) (j - 1) (by omega) (by omega)
            exact Int.mul_le_mul_of_nonneg_right hle (by omega)
  · have hn1 : c.nCtrl + 1 - 1 = c.nCtrl := by omega
    rw [hn1]
    have hn20 : c.nCtrl < 20 := by omega
    have hltM : c.nCtrl < c.nCtrl + c.deg + 2 := by omega
    simp only [nurbsSsiKnotAt, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hn20, ↓reduceDIte,
      Option.getD_some, hltM, ↓reduceIte, nurbsSsiInsertKnotAt]
    have hnotLe : ¬(c.nCtrl ≤ nurbsSsiFindSpan c tNum tDen) := by
      change ¬(c.nCtrl ≤ k); omega
    rw [ite_eq_right hnotLe]
    split
    · exact Int.mul_lt_mul_of_pos_left ht1 (by omega)
    · exact Int.mul_lt_mul_of_pos_right hLastLt (by omega)

/-- **[EXPORT 2 FLAGSHIP]** Exact rational Böhm knot insertion preserves the curve identically
in `CReal³` for EVERY `t ∈ [0, 1]`! -/
public theorem nurbs_knot_insert_eval_eq {c : NurbsSsiCurveModel} {tNum tDen : Int}
    (hc : NurbsSsiCurveValid c 15 4096 256) (htd1 : 1 ≤ tDen) (htd8 : tDen ≤ 8)
    (ht0 : 0 < tNum) (ht1 : tNum < tDen) (t : CReal) (h0 : (0 : CReal) ≤ t) (h1 : t ≤ 1) :
    nurbsSsiCurveEvalCReal (nurbsSsiKnotInsert c tNum tDen) t =
    nurbsSsiCurveEvalCReal c t := by
  let k := nurbsSsiFindSpan c tNum tDen
  have hsp : c.deg ≤ k ∧ k < c.nCtrl ∧
      nurbsSsiKnotAt c.knots k < nurbsSsiKnotAt c.knots (k + 1) ∧
      tDen * nurbsSsiKnotAt c.knots k ≤ c.knotScale * tNum ∧
      (tNum < tDen → c.knotScale * tNum < tDen * nurbsSsiKnotAt c.knots (k + 1)) ∧
      (tNum = tDen → k = c.nCtrl - 1 ∧ nurbsSsiKnotAt c.knots (k + 1) = c.knotScale) :=
    nurbsSsi_findSpan_spec (tNum := tNum) (tDen := tDen) hc (by omega) (by omega) (by omega)
  obtain ⟨hlc, hlk, hd1, hd3, hdn, hn15, hks1, hks8, hctrl, hknots, _⟩ := hc
  have hmonoInt : ∀ a b, a ≤ b → b < c.nCtrl + c.deg + 1 →
      nurbsSsiKnotAt c.knots a ≤ nurbsSsiKnotAt c.knots b := by
    intro a b hab hb
    induction b with
    | zero => rw [show a = 0 by omega]; exact Int.le_refl _
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact Int.le_refl _
      · exact Int.le_trans (ih (by omega) (by omega))
          ((hknots (b + 1) hb).2.2.2.2 (by omega))
  let d0 := nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k + 1 - c.deg)
  let d1 := if 2 ≤ c.deg then
      nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots (k + 2 - c.deg) else 1
  let d2 := if c.deg = 3 then
      nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k else 1
  let dAll := tDen * d0 * d1 * d2
  have hd0Pos : 0 < d0 := by
    have := hmonoInt (k + 1 - c.deg) k (by omega) (by omega); omega
  have hd1Pos : 0 < d1 := by
    dsimp only [d1]; split
    · have h1' := hmonoInt (k + 2 - c.deg) k (by omega) (by omega)
      have h2' := hmonoInt (k + 1) (k + 2) (by omega) (by omega); omega
    · omega
  have hd2Pos : 0 < d2 := by
    dsimp only [d2]; split
    · have h2' := hmonoInt (k + 1) (k + 3) (by omega) (by omega); omega
    · omega
  have hdAllPos : 0 < dAll :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hd0Pos) hd1Pos) hd2Pos
  have hdAllNe : nurbsSsiCRealOfInt dAll ≠ 0 := ns_ofI_ne_zero (by omega)
  unfold nurbsSsiCurveEvalCReal
  by_cases ht1Eq : t = 1
  · rw [ite_eq_left ht1Eq, ite_eq_left ht1Eq]
    dsimp only [nurbsSsiKnotInsert]
    have hnc1 : c.nCtrl + 1 - 1 = c.nCtrl := by omega
    rw [hnc1]
    have hnc16 : c.nCtrl < 16 := by omega
    have hnotLt : ¬(c.nCtrl < k + 1 - c.deg) := by omega
    have hnotLe : ¬(c.nCtrl ≤ k) := by omega
    simp only [nurbsSsiCtrlAt, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hnc16, ↓reduceDIte,
      Option.getD_some, Nat.le_refl, ↓reduceIte, nurbsSsiInsertCtrlAt]
    rw [ite_eq_right hnotLt, ite_eq_right hnotLe]
    have hwPos : (0 : CReal) < nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl (c.nCtrl - 1)).w :=
      ns_ofI_pos (hctrl (c.nCtrl - 1) (by omega)).2.2.2.1
    have hwNe : nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl (c.nCtrl - 1)).w ≠ 0 :=
      fun z => hwPos.2 z.symm
    change (nurbsSsiCRealOfInt (dAll * (nurbsSsiCtrlAt c.ctrl (c.nCtrl - 1)).wx) /
            nurbsSsiCRealOfInt (dAll * (nurbsSsiCtrlAt c.ctrl (c.nCtrl - 1)).w),
            nurbsSsiCRealOfInt (dAll * (nurbsSsiCtrlAt c.ctrl (c.nCtrl - 1)).wy) /
            nurbsSsiCRealOfInt (dAll * (nurbsSsiCtrlAt c.ctrl (c.nCtrl - 1)).w),
            nurbsSsiCRealOfInt (dAll * (nurbsSsiCtrlAt c.ctrl (c.nCtrl - 1)).wz) /
            nurbsSsiCRealOfInt (dAll * (nurbsSsiCtrlAt c.ctrl (c.nCtrl - 1)).w)) = _
    simp only [ns_ofI_mul]
    exact Prod.ext (ns_div_cancel_left hdAllNe hwNe)
      (Prod.ext (ns_div_cancel_left hdAllNe hwNe) (ns_div_cancel_left hdAllNe hwNe))
  · rw [ite_eq_right ht1Eq, ite_eq_right ht1Eq]
    have htLt1 : t < 1 := ⟨h1, ht1Eq⟩
    let u : Nat → CReal := fun i => nurbsSsiCRealOfInt (nurbsSsiKnotAt c.knots i)
    let τ : CReal := nurbsSsiCRealOfInt c.knotScale * t
    let τStar : CReal := nurbsSsiCRealOfInt (c.knotScale * tNum) / nurbsSsiCRealOfInt tDen
    let u' : Nat → CReal := nsInsertedU u k τStar
    have htdPos : (0 : CReal) < nurbsSsiCRealOfInt tDen := ns_ofI_pos (by omega)
    have htdNe : nurbsSsiCRealOfInt tDen ≠ 0 := fun z => htdPos.2 z.symm
    have hmonoU : ∀ a b, a ≤ b → b ≤ c.nCtrl + c.deg → u a ≤ u b :=
      fun a b hab hb => ns_ofI_le (hmonoInt a b hab (by omega))
    have hloτ : u k ≤ τStar :=
      ns_le_div_of_mul_le htdPos (by
        rw [CReal.mul_comm, ← ns_ofI_mul]; exact ns_ofI_le hsp.2.2.2.1)
    have hhiτ : τStar < u (k + 1) := by
      have hltI : nurbsSsiCRealOfInt (c.knotScale * tNum) <
          nurbsSsiCRealOfInt tDen * u (k + 1) := by
        rw [← ns_ofI_mul]; exact ns_ofI_lt (hsp.2.2.2.2.1 ht1)
      have h2 := ns_mul_lt_of_pos_right hltI (ns_inv_pos htdPos)
      have hR :
          nurbsSsiCRealOfInt tDen * u (k + 1) * (nurbsSsiCRealOfInt tDen)⁻¹ = u (k + 1) := by
        grind
      rw [hR] at h2
      change nurbsSsiCRealOfInt (c.knotScale * tNum) / nurbsSsiCRealOfInt tDen < u (k + 1)
      rwa [CReal.div_eq_mul_inv]
    -- Link inserted curve's basis functions to `u'` via `ns_basis_scale`!
    let c' := nurbsSsiKnotInsert c tNum tDen
    let uC' : Nat → CReal := fun i => nurbsSsiCRealOfInt (nurbsSsiKnotAt c'.knots i)
    have hBasisEq (j : Nat) (hj : j ≤ c.nCtrl) :
        nurbsSsiBSplineBasis uC' c.deg j (nurbsSsiCRealOfInt c'.knotScale * t) =
        nurbsSsiBSplineBasis u' c.deg j τ := by
      have hτScale : nurbsSsiCRealOfInt c'.knotScale * t = nurbsSsiCRealOfInt tDen * τ := by
        change nurbsSsiCRealOfInt (c.knotScale * tDen) * t =
          nurbsSsiCRealOfInt tDen * (nurbsSsiCRealOfInt c.knotScale * t)
        rw [ns_ofI_mul]; grind
      rw [hτScale]
      have hLocal : ∀ p i, i + p + 1 ≤ c.nCtrl + c.deg + 1 →
          nurbsSsiBSplineBasis uC' p i (nurbsSsiCRealOfInt tDen * τ) =
          nurbsSsiBSplineBasis (fun m => nurbsSsiCRealOfInt tDen * u' m) p i
            (nurbsSsiCRealOfInt tDen * τ) := by
        intro p
        induction p with
        | zero =>
          intro i hi
          have heqU (m : Nat) (hm : m < c.nCtrl + c.deg + 2) :
              uC' m = nurbsSsiCRealOfInt tDen * u' m := by
            have hm20 : m < 20 := by omega
            simp only [uC', c', nurbsSsiKnotInsert, nurbsSsiKnotAt, List.getD_eq_getElem?_getD,
              List.getElem?_ofFn, hm20, ↓reduceDIte, Option.getD_some, hm, ↓reduceIte,
              nurbsSsiInsertKnotAt, u', nsInsertedU, τStar, u]
            split
            · rw [ns_ofI_mul]; grind
            · split
              · grind
              · rw [ns_ofI_mul]; grind
          unfold nurbsSsiBSplineBasis
          rw [heqU i (by omega), heqU (i + 1) (by omega)]
        | succ p ihp =>
          intro i hi
          have heqU (m : Nat) (hm : m < c.nCtrl + c.deg + 2) :
              uC' m = nurbsSsiCRealOfInt tDen * u' m := by
            have hm20 : m < 20 := by omega
            simp only [uC', c', nurbsSsiKnotInsert, nurbsSsiKnotAt, List.getD_eq_getElem?_getD,
              List.getElem?_ofFn, hm20, ↓reduceDIte, Option.getD_some, hm, ↓reduceIte,
              nurbsSsiInsertKnotAt, u', nsInsertedU, τStar, u]
            split
            · rw [ns_ofI_mul]; grind
            · split
              · grind
              · rw [ns_ofI_mul]; grind
          simp only [nurbsSsiBSplineBasis]
          rw [ihp i (by omega), ihp (i + 1) (by omega),
            heqU i (by omega), heqU (i + p + 1) (by omega),
            heqU (i + p + 2) (by omega), heqU (i + 1) (by omega)]
      rw [hLocal c.deg j (by omega)]
      exact ns_basis_scale u' htdPos c.deg j τ
    -- Prove for any coordinate extractor `f : NurbsSsiCtrlPtModel → Int` that
    -- `sum_{j=0}^{n} N'_{j,d} * f(Q_j) = dAll * sum_{i=0}^{n-1} N_{i,d} * f(P_i)`!
    have hCompSum (f : NurbsSsiCtrlPtModel → Int)
        (hScale : ∀ k p, f (nurbsSsiCtrlScale k p) = k * f p)
        (hLin : ∀ a b p q, f ⟨a * p.wx + b * q.wx, a * p.wy + b * q.wy, a * p.wz + b * q.wz,
          a * p.w + b * q.w⟩ = a * f p + b * f q) :
        sumUpTo (fun j => nurbsSsiBSplineBasis uC' c'.deg j (nurbsSsiCRealOfInt c'.knotScale * t) *
          nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c'.ctrl j))) (c'.nCtrl - 1) =
        nurbsSsiCRealOfInt dAll *
          sumUpTo (fun i => nurbsSsiBSplineBasis u c.deg i τ *
            nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c.ctrl i))) (c.nCtrl - 1) := by
      have hEq1 : sumUpTo (fun j =>
            nurbsSsiBSplineBasis uC' c'.deg j (nurbsSsiCRealOfInt c'.knotScale * t) *
              nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c'.ctrl j))) (c'.nCtrl - 1) =
          nurbsSsiCRealOfInt dAll *
            sumUpTo (fun j => nurbsSsiBSplineBasis u' c.deg j τ *
              (if j = 0 then nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c.ctrl 0))
               else (1 - nsBohmAlpha u k τStar c.deg j) *
                      nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c.ctrl (j - 1))) +
                    nsBohmAlpha u k τStar c.deg j *
                      nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c.ctrl j)))) c.nCtrl := by
        rw [← sumUpTo_mul_left]
        have hnc : c'.nCtrl - 1 = c.nCtrl := by simp [c', nurbsSsiKnotInsert]
        rw [hnc]
        refine sumUpTo_congr c.nCtrl fun j hj => ?_
        have hdegEq : c'.deg = c.deg := rfl
        rw [hdegEq, hBasisEq j hj]
        have hQEq : nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c'.ctrl j)) =
            nurbsSsiCRealOfInt dAll *
              (if j = 0 then nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c.ctrl 0))
               else (1 - nsBohmAlpha u k τStar c.deg j) *
                      nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c.ctrl (j - 1))) +
                    nsBohmAlpha u k τStar c.deg j *
                      nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c.ctrl j))) := by
          have hj16 : j < 16 := by omega
          have hctrlAt : nurbsSsiCtrlAt c'.ctrl j = nurbsSsiInsertCtrlAt c k tNum tDen j := by
            simp only [c', nurbsSsiKnotInsert, nurbsSsiCtrlAt, List.getD_eq_getElem?_getD,
              List.getElem?_ofFn, hj16, ↓reduceDIte, Option.getD_some, hj, ↓reduceIte]
            rfl
          rw [hctrlAt]
          unfold nurbsSsiInsertCtrlAt nsBohmAlpha
          by_cases hj0 : j = 0
          · subst hj0
            have hlt : 0 < k + 1 - c.deg := by omega
            simp only [hlt, ↓reduceIte]
            have hf := hScale dAll (nurbsSsiCtrlAt c.ctrl 0)
            unfold nurbsSsiCtrlScale at hf
            have hdAllEq : (tDen *
                (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k + 1 - c.deg)) *
                (if 2 ≤ c.deg then
                  nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots (k + 2 - c.deg)
                else 1) *
                (if c.deg = 3 then
                  nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k
                else 1)) = dAll := rfl
            rw [hdAllEq, hf, ns_ofI_mul]
          · simp only [hj0, ↓reduceIte]
            by_cases hlt : j < k + 1 - c.deg
            · have hle : j + c.deg ≤ k := by omega
              simp only [hlt, hle, ↓reduceIte]
              have hf := hScale dAll (nurbsSsiCtrlAt c.ctrl j)
              unfold nurbsSsiCtrlScale at hf
              have hdAllEq : (tDen *
                  (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k + 1 - c.deg)) *
                  (if 2 ≤ c.deg then
                    nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots (k + 2 - c.deg)
                  else 1) *
                  (if c.deg = 3 then
                    nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k
                  else 1)) = dAll := rfl
              rw [hdAllEq, hf, ns_ofI_mul]; grind
            · by_cases hlek : j ≤ k
              · have hnotLe : ¬(j + c.deg ≤ k) := by omega
                simp only [hlt, hlek, hnotLe, ↓reduceIte]
                let rem := tDen * nurbsSsiKnotAt c.knots (j + c.deg) - c.knotScale * tNum
                let num := c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots j
                let oth := if j - (k + 1 - c.deg) = 0 then d1 * d2
                           else if j - (k + 1 - c.deg) = 1 then d0 * d2 else d0 * d1
                have hOthDen : oth * (tDen * (nurbsSsiKnotAt c.knots (j + c.deg) -
                    nurbsSsiKnotAt c.knots j)) = dAll := by
                  have hdCases : c.deg = 1 ∨ c.deg = 2 ∨ c.deg = 3 := by omega
                  rcases hdCases with hd | hd | hd
                  · have hjEq : j = k := by omega
                    have h1 : j - (k + 1 - c.deg) = 0 := by omega
                    dsimp only [oth, dAll, d0, d1, d2]
                    rw [h1, ite_eq_left rfl, hd, hjEq]
                    simp only [show ¬(2 ≤ 1) by decide, show (1 : Nat) ≠ 3 by decide, ↓reduceIte,
                      Nat.add_sub_cancel]; grind
                  · have hjCases : j = k - 1 ∨ j = k := by omega
                    rcases hjCases with hjEq | hjEq
                    · have h1 : j - (k + 1 - c.deg) = 0 := by omega
                      have h2 : k + 1 - 2 = k - 1 := by omega
                      have h3 : j + 2 = k + 1 := by omega
                      dsimp only [oth, dAll, d0, d1, d2]
                      rw [h1, ite_eq_left rfl, hd, h2, h3, hjEq]
                      simp only [show 2 ≤ 2 by decide, show (2 : Nat) ≠ 3 by decide, ↓reduceIte]
                      grind
                    · have h1 : j - (k + 1 - c.deg) = 1 := by omega
                      have h2 : k + 2 - 2 = k := by omega
                      dsimp only [oth, dAll, d0, d1, d2]
                      rw [h1, ite_eq_right (by decide), ite_eq_left rfl, hd, h2, hjEq]
                      simp only [show 2 ≤ 2 by decide, show (2 : Nat) ≠ 3 by decide, ↓reduceIte]
                      grind
                  · have hjCases : j = k - 2 ∨ j = k - 1 ∨ j = k := by omega
                    rcases hjCases with hjEq | hjEq | hjEq
                    · have h1 : j - (k + 1 - c.deg) = 0 := by omega
                      have h2 : k + 1 - 3 = k - 2 := by omega
                      have h3 : j + 3 = k + 1 := by omega
                      dsimp only [oth, dAll, d0, d1, d2]
                      rw [h1, ite_eq_left rfl, hd, h2, h3, hjEq]
                      simp only [show 2 ≤ 3 by decide, ↓reduceIte]; grind
                    · have h1 : j - (k + 1 - c.deg) = 1 := by omega
                      have h2 : k + 2 - 3 = k - 1 := by omega
                      have h3 : j + 3 = k + 2 := by omega
                      dsimp only [oth, dAll, d0, d1, d2]
                      rw [h1, ite_eq_right (by decide), ite_eq_left rfl, hd, h2, h3, hjEq]
                      simp only [show 2 ≤ 3 by decide, ↓reduceIte]; grind
                    · have h1 : j - (k + 1 - c.deg) = 2 := by omega
                      dsimp only [oth, dAll, d0, d1, d2]
                      rw [h1, ite_eq_right (by decide), ite_eq_right (by decide), hd, hjEq]
                      simp only [show 2 ≤ 3 by decide, ↓reduceIte]; grind
                have hdenPos : (0 : CReal) < u (j + c.deg) - u j := by
                  have h1' := hmonoInt j k hlek (by omega)
                  have h2' := hmonoInt (k + 1) (j + c.deg) (by omega) (by omega)
                  have hlt' :
                      nurbsSsiKnotAt c.knots j < nurbsSsiKnotAt c.knots (j + c.deg) := by omega
                  exact ns_sub_pos (ns_ofI_lt hlt')
                have hdenNe : u (j + c.deg) - u j ≠ 0 := fun z => hdenPos.2 z.symm
                have hComb : f ⟨
                    oth * (rem * (nurbsSsiCtrlAt c.ctrl (j - 1)).wx +
                      num * (nurbsSsiCtrlAt c.ctrl j).wx),
                    oth * (rem * (nurbsSsiCtrlAt c.ctrl (j - 1)).wy +
                      num * (nurbsSsiCtrlAt c.ctrl j).wy),
                    oth * (rem * (nurbsSsiCtrlAt c.ctrl (j - 1)).wz +
                      num * (nurbsSsiCtrlAt c.ctrl j).wz),
                    oth * (rem * (nurbsSsiCtrlAt c.ctrl (j - 1)).w +
                      num * (nurbsSsiCtrlAt c.ctrl j).w)⟩ =
                    oth * (rem * f (nurbsSsiCtrlAt c.ctrl (j - 1)) +
                      num * f (nurbsSsiCtrlAt c.ctrl j)) := by
                  have hs := hScale oth ⟨
                    rem * (nurbsSsiCtrlAt c.ctrl (j - 1)).wx + num * (nurbsSsiCtrlAt c.ctrl j).wx,
                    rem * (nurbsSsiCtrlAt c.ctrl (j - 1)).wy + num * (nurbsSsiCtrlAt c.ctrl j).wy,
                    rem * (nurbsSsiCtrlAt c.ctrl (j - 1)).wz + num * (nurbsSsiCtrlAt c.ctrl j).wz,
                    rem * (nurbsSsiCtrlAt c.ctrl (j - 1)).w + num * (nurbsSsiCtrlAt c.ctrl j).w⟩
                  unfold nurbsSsiCtrlScale at hs
                  rw [hs, hLin]
                change nurbsSsiCRealOfInt (f ⟨
                    oth * (rem * (nurbsSsiCtrlAt c.ctrl (j - 1)).wx +
                      num * (nurbsSsiCtrlAt c.ctrl j).wx),
                    oth * (rem * (nurbsSsiCtrlAt c.ctrl (j - 1)).wy +
                      num * (nurbsSsiCtrlAt c.ctrl j).wy),
                    oth * (rem * (nurbsSsiCtrlAt c.ctrl (j - 1)).wz +
                      num * (nurbsSsiCtrlAt c.ctrl j).wz),
                    oth * (rem * (nurbsSsiCtrlAt c.ctrl (j - 1)).w +
                      num * (nurbsSsiCtrlAt c.ctrl j).w)⟩) = _
                rw [hComb, ns_ofI_mul, ns_ofI_add, ns_ofI_mul, ns_ofI_mul]
                have hOthC : nurbsSsiCRealOfInt dAll = nurbsSsiCRealOfInt oth *
                    (nurbsSsiCRealOfInt tDen * (u (j + c.deg) - u j)) := by
                  rw [← hOthDen, ns_ofI_mul, ns_ofI_mul, ns_ofI_sub]
                have hRemC : nurbsSsiCRealOfInt rem =
                    nurbsSsiCRealOfInt tDen * u (j + c.deg) -
                    nurbsSsiCRealOfInt (c.knotScale * tNum) := by
                  simp only [rem, ns_ofI_sub, ns_ofI_mul, u]
                have hNumC : nurbsSsiCRealOfInt num =
                    nurbsSsiCRealOfInt (c.knotScale * tNum) - nurbsSsiCRealOfInt tDen * u j := by
                  simp only [num, ns_ofI_sub, ns_ofI_mul, u]
                rw [ns_cdiv_eq_div hdenNe]
                simp only [τStar, hOthC, hRemC, hNumC]
                grind
              · have hnotLe : ¬(j + c.deg ≤ k) := by omega
                simp only [hlt, hlek, hnotLe, ↓reduceIte]
                have hf := hScale dAll (nurbsSsiCtrlAt c.ctrl (j - 1))
                unfold nurbsSsiCtrlScale at hf
                have hdAllEq : (tDen *
                    (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k + 1 - c.deg)) *
                    (if 2 ≤ c.deg then
                      nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots (k + 2 - c.deg)
                    else 1) *
                    (if c.deg = 3 then
                      nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k
                    else 1)) = dAll := rfl
                rw [hdAllEq, hf, ns_ofI_mul]; grind
        rw [hQEq]; grind
      rw [hEq1]
      congr 1
      have hReidx := ns_bohm_sum_reindex
        (fun i => nurbsSsiCRealOfInt (f (nurbsSsiCtrlAt c.ctrl i)))
        (nsBohmAlpha u k τStar c.deg) (fun j => nurbsSsiBSplineBasis u' c.deg j τ) (c.nCtrl - 1)
        (by unfold nsBohmAlpha; exact ite_eq_left (by omega))
        (by unfold nsBohmAlpha; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      have hn1 : c.nCtrl - 1 + 1 = c.nCtrl := by omega
      rw [hn1] at hReidx
      rw [← hReidx]
      refine sumUpTo_congr (c.nCtrl - 1) fun i hi => ?_
      rw [ns_bohm_basis_recurrence hmonoU (by omega) hloτ hhiτ c.deg i τ (by omega)]
    have hSumW := hCompSum (·.w) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    have hSumX := hCompSum (·.wx) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    have hSumY := hCompSum (·.wy) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    have hSumZ := hCompSum (·.wz) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    -- Denominator is strictly positive by partition of unity and positive weights `w_i ≥ 1`!
    have hDenPos : (0 : CReal) < sumUpTo (fun i =>
        nurbsSsiBSplineBasis u c.deg i τ *
          nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl i).w) (c.nCtrl - 1) := by
      have hpu := ns_basis_partition_unity (u := u) (n := c.nCtrl) c.deg τ hmonoU
        (fun i hi => by
          simp only [u, (hknots i (by omega)).1 hi, (hknots 0 (by omega)).1 (Nat.zero_le _)])
        (fun i hi1 hi2 => by
          simp only [u, (hknots i (by omega)).2.1 hi1,
            (hknots c.nCtrl (by omega)).2.1 (Nat.le_refl _)])
        (by simp only [u, (hknots 0 (by omega)).1 (Nat.zero_le _), ns_ofI_zero]
            exact ns_mul_nonneg (ns_ofI_nonneg (by omega)) h0)
        (by simp only [u, (hknots c.nCtrl (by omega)).2.1 (Nat.le_refl _)]
            simpa [CReal.mul_one] using ns_mul_lt_of_pos_left htLt1 (ns_ofI_pos (by omega)))
        (by omega)
      have hge1 : (1 : CReal) ≤ sumUpTo (fun i =>
          nurbsSsiBSplineBasis u c.deg i τ *
            nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl i).w) (c.nCtrl - 1) := by
        rw [← hpu]
        refine sumUpTo_le_sumUpTo (c.nCtrl - 1) fun i hi => ?_
        have hbn := ns_basis_nonneg u c.deg i τ (fun a b hab hb => hmonoU a b hab (by omega))
        have hw1 : (1 : CReal) ≤ nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl i).w :=
          ns_ofI_le (hctrl i (by omega)).2.2.2.1
        simpa [CReal.mul_one] using CReal.mul_le_mul_of_nonneg_left hw1 hbn
      exact ns_lt_of_lt_of_le ((ns_ofRat_lt_iff 0 1).mpr (by decide)) hge1
    have hDenNe : sumUpTo (fun i =>
        nurbsSsiBSplineBasis u c.deg i τ *
          nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl i).w) (c.nCtrl - 1) ≠ 0 :=
      fun z => hDenPos.2 z.symm
    change (_, _, _) = (_, _, _)
    rw [hSumW, hSumX, hSumY, hSumZ]
    exact Prod.ext (ns_div_cancel_left hdAllNe hDenNe)
      (Prod.ext (ns_div_cancel_left hdAllNe hDenNe) (ns_div_cancel_left hdAllNe hDenNe))


#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_floorDiv_spec
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_ceilDiv_spec
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_ivMul_sound
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_minSq_sound
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_maxSq_sound
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_bernstein_nonneg
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_bernstein_sum_one
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_findSpan_spec
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbs_knot_insert_valid
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbs_knot_insert_eval_eq

#assert_std3 nurbsSsi_bernstein_sum_one_03
end LeanQbe.T.Examples.BRep.Proofs
