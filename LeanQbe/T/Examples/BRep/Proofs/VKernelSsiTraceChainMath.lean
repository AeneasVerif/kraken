/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceMath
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
# Chain, Splitter, & Hermite-Bezier Math Theorems for `NativeBRepVKernelSsiTrace`
  (`BRep/Proofs/VKernelSsiTraceChainMath.lean`)

Zero-Mathlib, `<= std3`, `0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`:
1. **`vkst_march_ssi_chain_certified`**: universal `CReal³` residual, AABB, chord-length,
   forward tangent orientation, and closed-loop guarantees for every emitted march sample.
2. **`vkst_detect_split_strict_asc`**: strictly ascending split indices, exact singularity &
   `CReal` plane sign-change crossing guarantees.
3. **`vkst_hermite_bezier_endpoints_and_tangents`**: exact `CReal³` endpoint interpolation
   `B(0) = p0 ∧ B(1) = p1`, exact endpoint tangent alignment `B'(0) = c·T0 ∧ B'(1) = c·T1`,
   and Bernstein convex-hull 3D AABB containment `∀ t ∈ [0, 1]`.
4. Concrete witnesses: Plane∩Cylinder ellipse tangent & Steinmetz Cyl∩Cyl march!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` Setup -/

private noncomputable def vkstCPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkstCPowNC x n

private noncomputable def vkstCZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkstCPowNC x n
  | .negSucc n => (vkstCPowNC x (n + 1))⁻¹

private theorem vkstC_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem vkstC_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem vkstC_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vkstC_ofRat_lt_iff 0 1).mpr (by decide)

private theorem vkstC_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vkstC_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vkstC_zpow_neg (a : CReal) (n : Int) :
    vkstCZPowNC a (-n) = (vkstCZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkstC_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkstC_inv_inv (vkstCPowNC a (j + 1))).symm

private theorem vkstC_mul_lt_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem vkstC_mul_lt_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vkstC_mul_lt_left h hc

private theorem vkstC_ne_of_pos {a : CReal} (h : (0 : CReal) < a) : a ≠ 0 :=
  fun h0 => h.2 h0.symm

private theorem vkstC_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := vkstC_mul_lt_left hb ha; rwa [CReal.mul_zero] at this

private theorem vkstC_add_le_add {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1)
    (by have h := CReal.add_le_add_right b h2
        rwa [CReal.add_comm c b, CReal.add_comm d b] at h)

private theorem vkstC_mul_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b) :
    (0 : CReal) ≤ a * b := by
  have := CReal.mul_le_mul_of_nonneg_left hb ha; rwa [CReal.mul_zero] at this

private noncomputable local instance : Pow CReal Nat := ⟨vkstCPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkstCZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkstCPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkstCPowNC a n)
  zpow_neg := vkstC_zpow_neg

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

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vkstC_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vkstC_zero_lt_one
  mul_lt_mul_of_pos_left := vkstC_mul_lt_left
  mul_lt_mul_of_pos_right := vkstC_mul_lt_right

private noncomputable abbrev crZ (z : Int) : CReal := CReal.ofRat (z : Rat)

private theorem crZ_add (a b : Int) : crZ (a + b) = crZ a + crZ b := by
  rw [crZ, Rat.intCast_add, CReal.ofRat_add]

private theorem crZ_sub (a b : Int) : crZ (a - b) = crZ a - crZ b := by
  rw [crZ, Rat.intCast_sub, CReal.ofRat_sub]

private theorem crZ_mul (a b : Int) : crZ (a * b) = crZ a * crZ b := by
  rw [crZ, Rat.intCast_mul, CReal.ofRat_mul]

private theorem crZ_le_iff (a b : Int) : crZ a ≤ crZ b ↔ a ≤ b := by
  rw [crZ, CReal.ofRat_le_iff, Rat.intCast_le_intCast]

private theorem crZ_lt_iff (a b : Int) : crZ a < crZ b ↔ a < b := by
  rw [vkstC_lt_iff, crZ_le_iff, crZ_le_iff]; omega

private theorem crZ_pos {a : Int} (h : 0 < a) : (0 : CReal) < crZ a :=
  (crZ_lt_iff 0 a).mpr h

private theorem crZ_ne_zero {a : Int} (h : a ≠ 0) : crZ a ≠ (0 : CReal) :=
  fun heq => by
    have h1 := (crZ_le_iff a 0).mp (heq ▸ CReal.le_refl _)
    have h2 := (crZ_le_iff 0 a).mp (heq ▸ CReal.le_refl _)
    omega

/-! ## 1. Certified SSI Curve Marcher Chain Invariant Theorem -/

/-- Certified chain predicate for every sample emitted by `brep_vkst_march_ssi_segment`. -/
@[expose] public noncomputable def VkstMarchChainProp (sa sb : VkabSurfModel)
    (cfg : VkstMarchCfgModel) (pts : List VkstRatPt3Model) : Prop :=
  let tolA : CReal := CReal.ofRat (cfg.tolANum : Rat) / CReal.ofRat (cfg.tolADen : Rat)
  let tolB : CReal := CReal.ofRat (cfg.tolBNum : Rat) / CReal.ofRat (cfg.tolBDen : Rat)
  1 ≤ pts.length ∧
  (∀ k, (hk : k < pts.length) →
    let pk := pts[k]
    let p := vkstRatPt3Real pk
    pk.q = cfg.pStart.q ∧
    vkstInAabbQB cfg pk.xQ pk.yQ pk.zQ = true ∧
    (-tolA ≤ vkabSurfEvalReal sa p ∧ vkabSurfEvalReal sa p ≤ tolA) ∧
    (-tolB ≤ vkabSurfEvalReal sb p ∧ vkabSurfEvalReal sb p ≤ tolB)) ∧
  (∀ k, (hk : k + 1 < pts.length) →
    let p0 := vkstRatPt3Real pts[k]
    let p1 := vkstRatPt3Real pts[k + 1]
    let dp : Pt3 := (p1.1 - p0.1, p1.2.1 - p0.2.1, p1.2.2 - p0.2.2)
    let T0 := vkstCross3Real (vkstSurfGradReal sa p0) (vkstSurfGradReal sb p0)
    (0 : CReal) < vkstNormSq3Real dp ∧
    vkstNormSq3Real dp ≤ CReal.ofRat (cfg.stepMaxSq : Rat) ∧
    (0 : CReal) < CReal.ofRat (cfg.dirSgn : Rat) * vkstDot3Real T0 dp)

private theorem vkst_inAabb_to_inScaledQ {cfg : VkstMarchCfgModel} {x y z : Int}
    (hXmn : vkstInCoord cfg.xmin) (hXmx : vkstInCoord cfg.xmax)
    (hYmn : vkstInCoord cfg.ymin) (hYmx : vkstInCoord cfg.ymax)
    (hZmn : vkstInCoord cfg.zmin) (hZmx : vkstInCoord cfg.zmax)
    (hIn : vkstInAabbQB cfg x y z = true) :
    vkstInScaledQ cfg.pStart.q x ∧ vkstInScaledQ cfg.pStart.q y ∧
    vkstInScaledQ cfg.pStart.q z := by
  unfold vkstInAabbQB at hIn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hIn
  unfold vkstInCoord vkstCoordBound at hXmn hXmx hYmn hYmx hZmn hZmx
  unfold vkstInScaledQ vkstCoordBound
  have hq0 : (0 : Int) ≤ (cfg.pStart.q : Int) := by omega
  have hx1 := Int.mul_le_mul_of_nonneg_right hXmn.1 hq0
  have hx2 := Int.mul_le_mul_of_nonneg_right hXmx.2 hq0
  have hy1 := Int.mul_le_mul_of_nonneg_right hYmn.1 hq0
  have hy2 := Int.mul_le_mul_of_nonneg_right hYmx.2 hq0
  have hz1 := Int.mul_le_mul_of_nonneg_right hZmn.1 hq0
  have hz2 := Int.mul_le_mul_of_nonneg_right hZmx.2 hq0
  omega

private theorem vkst_chord_sq_real_eq {p0 p1 : VkstRatPt3Model} {q : Nat}
    (hq : 0 < q) (hq0 : p0.q = q) (hq1 : p1.q = q) :
    let dx := p1.xQ - p0.xQ; let dy := p1.yQ - p0.yQ; let dz := p1.zQ - p0.zQ
    let d2 := dx * dx + dy * dy + dz * dz
    let r0 := vkstRatPt3Real p0; let r1 := vkstRatPt3Real p1
    crZ d2 = crZ ((q * q : Nat) : Int) *
      vkstNormSq3Real (r1.1 - r0.1, r1.2.1 - r0.2.1, r1.2.2 - r0.2.2) := by
  dsimp only [vkstRatPt3Real, vkcbRatPt3Real, vkstNormSq3Real, vkstDot3Real]
  rw [hq0, hq1]
  have hqNe : crZ (q : Int) ≠ 0 := crZ_ne_zero (by omega)
  have hq2 : crZ ((q * q : Nat) : Int) = crZ (q : Int) * crZ (q : Int) := by
    have : ((q * q : Nat) : Int) = (q : Int) * (q : Int) := by push_cast; rfl
    rw [this, crZ_mul]
  rw [hq2]; simp only [crZ_add, crZ_sub, crZ_mul]; grind

private theorem vkst_march_step_le_real {p0 p1 : VkstRatPt3Model} {q lim : Nat}
    (hq : 0 < q) (hq0 : p0.q = q) (hq1 : p1.q = q)
    (hle : ((p1.xQ - p0.xQ) * (p1.xQ - p0.xQ) + (p1.yQ - p0.yQ) * (p1.yQ - p0.yQ) +
      (p1.zQ - p0.zQ) * (p1.zQ - p0.zQ)).toNat ≤ lim * (q * q)) :
    let r0 := vkstRatPt3Real p0; let r1 := vkstRatPt3Real p1
    vkstNormSq3Real (r1.1 - r0.1, r1.2.1 - r0.2.1, r1.2.2 - r0.2.2) ≤
      CReal.ofRat (lim : Rat) := by
  have hRel := vkst_chord_sq_real_eq hq hq0 hq1
  have hq2Pos : (0 : CReal) < crZ ((q * q : Nat) : Int) :=
    crZ_pos (by have := Nat.mul_pos hq hq; omega)
  have hNonneg : 0 ≤ (p1.xQ - p0.xQ) * (p1.xQ - p0.xQ) + (p1.yQ - p0.yQ) * (p1.yQ - p0.yQ) +
      (p1.zQ - p0.zQ) * (p1.zQ - p0.zQ) := by
    have := vkst_int_sq_nonneg (p1.xQ - p0.xQ)
    have := vkst_int_sq_nonneg (p1.yQ - p0.yQ)
    have := vkst_int_sq_nonneg (p1.zQ - p0.zQ); omega
  have hLeI : (p1.xQ - p0.xQ) * (p1.xQ - p0.xQ) + (p1.yQ - p0.yQ) * (p1.yQ - p0.yQ) +
      (p1.zQ - p0.zQ) * (p1.zQ - p0.zQ) ≤ (lim : Int) * ((q * q : Nat) : Int) := by omega
  have hLeR := (crZ_le_iff _ _).mpr hLeI
  rw [hRel, crZ_mul] at hLeR
  exact Classical.byContradiction fun hgt => by
    have hLt : CReal.ofRat (lim : Rat) < vkstNormSq3Real _ :=
      vkstC_lt_iff.mpr ⟨(CReal.le_total _ _).resolve_left hgt, hgt⟩
    have hM := vkstC_mul_lt_left hLt hq2Pos
    have hComm : crZ ((q * q : Nat) : Int) * CReal.ofRat (lim : Rat) =
        crZ (lim : Int) * crZ ((q * q : Nat) : Int) := by
      change _ * crZ (lim : Int) = _; grind
    rw [hComm] at hM; exact (vkstC_lt_iff.mp hM).2 hLeR

private theorem vkst_march_step_pos_real {p0 p1 : VkstRatPt3Model} {q : Nat}
    (hq : 0 < q) (hq0 : p0.q = q) (hq1 : p1.q = q)
    (hpos : 0 < ((p1.xQ - p0.xQ) * (p1.xQ - p0.xQ) + (p1.yQ - p0.yQ) * (p1.yQ - p0.yQ) +
      (p1.zQ - p0.zQ) * (p1.zQ - p0.zQ)).toNat) :
    let r0 := vkstRatPt3Real p0; let r1 := vkstRatPt3Real p1
    (0 : CReal) < vkstNormSq3Real (r1.1 - r0.1, r1.2.1 - r0.2.1, r1.2.2 - r0.2.2) := by
  have hRel := vkst_chord_sq_real_eq hq hq0 hq1
  have hq2Pos : (0 : CReal) < crZ ((q * q : Nat) : Int) :=
    crZ_pos (by have := Nat.mul_pos hq hq; omega)
  have hPosI : 0 < (p1.xQ - p0.xQ) * (p1.xQ - p0.xQ) + (p1.yQ - p0.yQ) * (p1.yQ - p0.yQ) +
      (p1.zQ - p0.zQ) * (p1.zQ - p0.zQ) := by omega
  have hL := crZ_pos hPosI; rw [hRel] at hL
  exact Classical.byContradiction fun hle => by
    have hNp : vkstNormSq3Real _ ≤ 0 :=
      (CReal.le_total _ _).resolve_left fun hge =>
        hle ⟨hge, fun heq => by rw [← heq, CReal.mul_zero] at hL; exact hL.2 rfl⟩
    have := CReal.mul_le_mul_of_nonneg_left hNp hq2Pos.1
    rw [CReal.mul_zero] at this; exact (vkstC_lt_iff.mp hL).2 this

private theorem vkst_march_fwd_pos_real {sa sb : VkabSurfModel} {cur nxt : VkstRatPt3Model}
    {tout : VkstTangentOutModel} {dirSgn : Int} {q : Nat}
    (hq : 0 < q) (hq0 : cur.q = q) (hq1 : nxt.q = q)
    (hDir : dirSgn = 1 ∨ dirSgn = -1)
    (hVa : VkstSurfEvalQValid sa cur) (hVb : VkstSurfEvalQValid sb cur)
    (hTanOk : vkstSsiTangentEval sa sb cur = (vkstOk, tout))
    (hDotB : vkstDot3PosB tout.tx tout.ty tout.tz dirSgn
      (nxt.xQ - cur.xQ) (nxt.yQ - cur.yQ) (nxt.zQ - cur.zQ) = true) :
    (0 : CReal) < CReal.ofRat (dirSgn : Rat) *
      vkstDot3Real
        (vkstCross3Real (vkstSurfGradReal sa (vkstRatPt3Real cur))
          (vkstSurfGradReal sb (vkstRatPt3Real cur)))
        ((vkstRatPt3Real nxt).1 - (vkstRatPt3Real cur).1,
         (vkstRatPt3Real nxt).2.1 - (vkstRatPt3Real cur).2.1,
         (vkstRatPt3Real nxt).2.2 - (vkstRatPt3Real cur).2.2) := by
  have hTanMath := vkst_ssi_tangent_ortho_and_sing hVa hVb hTanOk
  unfold vkstDot3PosB at hDotB; rw [decide_eq_true_eq] at hDotB
  have hDotIntPos : 0 < dirSgn * (tout.tx * (nxt.xQ - cur.xQ) +
      tout.ty * (nxt.yQ - cur.yQ) + tout.tz * (nxt.zQ - cur.zQ)) := by
    rcases hDir with h1 | h1
    · rw [h1] at hDotB ⊢; simp only [show ¬ ((1 : Int) < 0) by decide, ↓reduceIte] at hDotB; grind
    · rw [h1] at hDotB ⊢; simp only [show ((-1 : Int) < 0) by decide, ↓reduceIte] at hDotB; grind
  have hDotRealPos := crZ_pos hDotIntPos
  have hgaEq : tout.gaScale = vkstSurfGScale sa.kind cur.q := by
    unfold vkstSsiTangentEval at hTanOk; dsimp only at hTanOk
    split at hTanOk
    · exfalso; have h := congrArg Prod.fst hTanOk; simp [vkstErrCertFail, vkstOk] at h
    · injection hTanOk with _ hO; rw [← hO]
  have hgbEq : tout.gbScale = vkstSurfGScale sb.kind cur.q := by
    unfold vkstSsiTangentEval at hTanOk; dsimp only at hTanOk
    split at hTanOk
    · exfalso; have h := congrArg Prod.fst hTanOk; simp [vkstErrCertFail, vkstOk] at h
    · injection hTanOk with _ hO; rw [← hO]
  have hGPos : ∀ kind : Nat, 0 < vkstSurfGScale kind q := by
    intro kind; unfold vkstSurfGScale; split
    · decide
    · split
      · exact Nat.mul_pos (Nat.mul_pos hq hq) hq
      · exact hq
  have hgaPos : 0 < tout.gaScale := by rw [hgaEq, hq0]; exact hGPos sa.kind
  have hgbPos : 0 < tout.gbScale := by rw [hgbEq, hq0]; exact hGPos sb.kind
  have hScPos : (0 : CReal) < CReal.ofRat (tout.gaScale : Rat) *
      CReal.ofRat (tout.gbScale : Rat) * crZ (q : Int) :=
    vkstC_mul_pos (vkstC_mul_pos (crZ_pos (by omega)) (crZ_pos (by omega))) (crZ_pos (by omega))
  have hTxE : crZ tout.tx = (CReal.ofRat (tout.gaScale : Rat) * CReal.ofRat (tout.gbScale : Rat)) *
      (vkstCross3Real (vkstSurfGradReal sa (vkstRatPt3Real cur))
        (vkstSurfGradReal sb (vkstRatPt3Real cur))).1 := congrArg Prod.fst hTanMath.1
  have hTyE : crZ tout.ty = (CReal.ofRat (tout.gaScale : Rat) * CReal.ofRat (tout.gbScale : Rat)) *
      (vkstCross3Real (vkstSurfGradReal sa (vkstRatPt3Real cur))
        (vkstSurfGradReal sb (vkstRatPt3Real cur))).2.1 := congrArg (fun x => x.2.1) hTanMath.1
  have hTzE : crZ tout.tz = (CReal.ofRat (tout.gaScale : Rat) * CReal.ofRat (tout.gbScale : Rat)) *
      (vkstCross3Real (vkstSurfGradReal sa (vkstRatPt3Real cur))
        (vkstSurfGradReal sb (vkstRatPt3Real cur))).2.2 := congrArg (fun x => x.2.2) hTanMath.1
  have hqNe : crZ (q : Int) ≠ 0 := crZ_ne_zero (by omega)
  have hDpX : crZ (nxt.xQ - cur.xQ) =
      crZ (q : Int) * ((vkstRatPt3Real nxt).1 - (vkstRatPt3Real cur).1) := by
    dsimp only [vkstRatPt3Real, vkcbRatPt3Real]; rw [hq1, hq0, crZ_sub]; grind
  have hDpY : crZ (nxt.yQ - cur.yQ) =
      crZ (q : Int) * ((vkstRatPt3Real nxt).2.1 - (vkstRatPt3Real cur).2.1) := by
    dsimp only [vkstRatPt3Real, vkcbRatPt3Real]; rw [hq1, hq0, crZ_sub]; grind
  have hDpZ : crZ (nxt.zQ - cur.zQ) =
      crZ (q : Int) * ((vkstRatPt3Real nxt).2.2 - (vkstRatPt3Real cur).2.2) := by
    dsimp only [vkstRatPt3Real, vkcbRatPt3Real]; rw [hq1, hq0, crZ_sub]; grind
  have hProdEq : crZ (dirSgn * (tout.tx * (nxt.xQ - cur.xQ) +
      tout.ty * (nxt.yQ - cur.yQ) + tout.tz * (nxt.zQ - cur.zQ))) =
      (CReal.ofRat (tout.gaScale : Rat) * CReal.ofRat (tout.gbScale : Rat) * crZ (q : Int)) *
      (CReal.ofRat (dirSgn : Rat) *
        vkstDot3Real (vkstCross3Real (vkstSurfGradReal sa (vkstRatPt3Real cur))
          (vkstSurfGradReal sb (vkstRatPt3Real cur)))
          ((vkstRatPt3Real nxt).1 - (vkstRatPt3Real cur).1,
           (vkstRatPt3Real nxt).2.1 - (vkstRatPt3Real cur).2.1,
           (vkstRatPt3Real nxt).2.2 - (vkstRatPt3Real cur).2.2)) := by
    simp only [crZ_mul, crZ_add, hDpX, hDpY, hDpZ, vkstDot3Real]
    rw [hTxE, hTyE, hTzE]; change crZ dirSgn * _ = _; grind
  rw [hProdEq] at hDotRealPos
  exact Classical.byContradiction fun hle => by
    have hNp : CReal.ofRat (dirSgn : Rat) * _ ≤ 0 :=
      (CReal.le_total _ _).resolve_left fun hge =>
        hle ⟨hge, fun heq => by rw [← heq, CReal.mul_zero] at hDotRealPos; exact hDotRealPos.2 rfl⟩
    have := CReal.mul_le_mul_of_nonneg_left hNp hScPos.1
    rw [CReal.mul_zero] at this; exact (vkstC_lt_iff.mp hDotRealPos).2 this

private theorem vkst_getD_eq_getElem {α : Type} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem vkst_march_one_step_inv {sa sb : VkabSurfModel} {cfg : VkstMarchCfgModel}
    (hCfg : VkstMarchCfgValid sa sb cfg) (step : Nat) (acc : List VkstRatPt3Model)
    (ltx lty ltz : Int) (hLen : acc.length = step + 1) (hHd : acc[0]? = some cfg.pStart)
    (hInv : VkstMarchChainProp sa sb cfg acc) :
    match vkstMarchOneStep sa sb cfg step acc ltx lty ltz with
    | Sum.inl (rc, pts, info) =>
      info.nPts = pts.length ∧
      pts[0]? = some cfg.pStart ∧
      VkstMarchChainProp sa sb cfg pts ∧
      (rc = vkstOk ∧ info.stopReason = vkstStopClosedLoop →
        4 ≤ pts.length ∧
        let pS := vkstRatPt3Real cfg.pStart
        let pL := vkstRatPt3Real (pts.getD (pts.length - 1) cfg.pStart)
        let dc : Pt3 := (pL.1 - pS.1, pL.2.1 - pS.2.1, pL.2.2 - pS.2.2)
        vkstNormSq3Real dc ≤ CReal.ofRat (cfg.closeTolSq : Rat))
    | Sum.inr (acc', _, _, _) =>
      acc'.length = (step + 1) + 1 ∧ acc'[0]? = some cfg.pStart ∧
      VkstMarchChainProp sa sb cfg acc' := by
  unfold vkstMarchOneStep
  dsimp only
  generalize hTanCall : vkstSsiTangentEval sa sb (acc.getD step cfg.pStart) = tanRes
  rcases tanRes with ⟨trc, tout⟩
  dsimp only
  by_cases hTanBad : trc ≠ vkstOk ∨ tout.status = vkstTanSingular
  · rw [ite_eq_left hTanBad]
    exact ⟨hLen.symm, hHd, hInv, fun ⟨_, hs⟩ => by simp [vkstStopSingular,
      vkstStopClosedLoop] at hs⟩
  · rw [ite_eq_right hTanBad]
    generalize hPredCall : vkstPredictStepEval (acc.getD step cfg.pStart) tout.tx tout.ty tout.tz
        cfg.dirSgn cfg.hNum cfg.hDen = predRes
    cases predRes with
    | none =>
      exact ⟨hLen.symm, hHd, hInv, fun ⟨_, hs⟩ => by
        simp [vkstStopSingular, vkstStopClosedLoop] at hs⟩
    | some pred =>
      dsimp only
      cases hPredBox : vkstInAabbQB cfg pred.xQ pred.yQ pred.zQ
      · exact ⟨hLen.symm, hHd, hInv, fun ⟨_, hs⟩ => by
          simp [vkstStopBoundaryBox, vkstStopClosedLoop] at hs⟩
      · let ncfg : VkstNewtonCfgModel :=
          ⟨cfg.pStart.q, cfg.tolANum, cfg.tolADen, cfg.tolBNum, cfg.tolBDen, cfg.newtonIters⟩
        generalize hNewtCall : vkstNewtonProjectEval sa sb pred ncfg = newtRes
        rcases newtRes with ⟨nrc, nout⟩
        dsimp only
        by_cases hNrcDeg : nrc = vkstErrDegenerate
        · rw [ite_eq_left hNrcDeg]
          exact ⟨hLen.symm, hHd, hInv, fun ⟨_, hs⟩ => by
            simp [vkstStopSingular, vkstStopClosedLoop] at hs⟩
        · rw [ite_eq_right hNrcDeg]
          by_cases hNrcNeOk : nrc ≠ vkstOk
          · rw [ite_eq_left hNrcNeOk]
            exact ⟨hLen.symm, hHd, hInv, fun ⟨_, hs⟩ => by
              simp [vkstStopCorrectorFail, vkstStopClosedLoop] at hs⟩
          · rw [ite_eq_right hNrcNeOk]
            have hNrcOk : nrc = vkstOk := Classical.byContradiction hNrcNeOk
            let nxt := nout.pOut
            cases hNxtBox : vkstInAabbQB cfg nxt.xQ nxt.yQ nxt.zQ
            · exact ⟨hLen.symm, hHd, hInv, fun ⟨_, hs⟩ => by
                simp [vkstStopBoundaryBox, vkstStopClosedLoop] at hs⟩
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              let cur := acc.getD step cfg.pStart
              let ddx := nxt.xQ - cur.xQ; let ddy := nxt.yQ - cur.yQ; let ddz := nxt.zQ - cur.zQ
              let d2 := (ddx * ddx + ddy * ddy + ddz * ddz).toNat
              let qq := cfg.pStart.q * cfg.pStart.q
              by_cases hStepBad : d2 = 0 ∨ cfg.stepMaxSq * qq < d2 ∨
                  (!vkstDot3PosB tout.tx tout.ty tout.tz cfg.dirSgn ddx ddy ddz) = true
              · rw [ite_eq_left hStepBad]
                exact ⟨hLen.symm, hHd, hInv, fun ⟨_, hs⟩ => by
                  simp [vkstStopCorrectorFail, vkstStopClosedLoop] at hs⟩
              · rw [ite_eq_right hStepBad]
                by_cases hCap : cfg.outCap ≤ step + 1
                · rw [ite_eq_left hCap]
                  exact ⟨hLen.symm, hHd, hInv, fun ⟨hr, _⟩ => by
                    simp [vkstErrCapacity, vkstOk] at hr⟩
                · rw [ite_eq_right hCap]
                  have hCurEq : cur = acc[step]'(by omega) := by
                    dsimp only [cur]; exact vkst_getD_eq_getElem acc step cfg.pStart (by omega)
                  have hCurInv := hInv.2.1 step (by omega)
                  rcases hCfg with ⟨hDir, _, _, _, _, hXmn, hYmn, hZmn, hXmx, hYmx, hZmx,
                    _, _, _, _, _, _, _, _, hta1, hta2, hta3, htb1, htb2, htb3,
                    hni1, hni2, hSa, hSb, hq1, hq2, hqsA, hqsB⟩
                  have hNcfgV : VkstNewtonCfgValid sa sb ncfg :=
                    ⟨hq1, hq2, hni1, hni2, hta1, hta2, hta3, htb1, htb2, htb3,
                      hSa, hSb, hqsA, hqsB⟩
                  have hNxtCert := vkst_newton_project_certified hNcfgV (hNrcOk ▸ hNewtCall)
                  have hCurInS := vkst_inAabb_to_inScaledQ hXmn hXmx hYmn hYmx hZmn hZmx
                    hCurInv.2.1
                  have hCurVa : VkstSurfEvalQValid sa cur := by
                    rw [hCurEq]
                    exact ⟨hSa, by rw [hCurInv.1]; exact hq1, by rw [hCurInv.1]; exact hq2,
                      by rw [hCurInv.1]; exact hqsA, hCurInv.1 ▸ hCurInS.1,
                      hCurInv.1 ▸ hCurInS.2.1, hCurInv.1 ▸ hCurInS.2.2⟩
                  have hCurVb : VkstSurfEvalQValid sb cur := by
                    rw [hCurEq]
                    exact ⟨hSb, by rw [hCurInv.1]; exact hq1, by rw [hCurInv.1]; exact hq2,
                      by rw [hCurInv.1]; exact hqsB, hCurInv.1 ▸ hCurInS.1,
                      hCurInv.1 ▸ hCurInS.2.1, hCurInv.1 ▸ hCurInS.2.2⟩
                  have hTrcOk : trc = vkstOk :=
                    Classical.byContradiction fun h => hTanBad (Or.inl h)
                  have hTanOk : vkstSsiTangentEval sa sb cur = (vkstOk, tout) :=
                    hTrcOk ▸ hTanCall
                  have hqPos : 0 < cfg.pStart.q := by omega
                  have hD2Pos : 0 < d2 := Classical.byContradiction fun h =>
                    hStepBad (Or.inl (by omega))
                  have hD2Le : d2 ≤ cfg.stepMaxSq * qq := Classical.byContradiction fun h =>
                    hStepBad (Or.inr (Or.inl (by omega)))
                  have hDotPosB : vkstDot3PosB tout.tx tout.ty tout.tz cfg.dirSgn
                      ddx ddy ddz = true := by
                    cases hb : vkstDot3PosB tout.tx tout.ty tout.tz cfg.dirSgn ddx ddy ddz
                    · exfalso; exact hStepBad (Or.inr (Or.inr (by simp [hb])))
                    · rfl
                  have hCurQ : cur.q = cfg.pStart.q := by rw [hCurEq]; exact hCurInv.1
                  have hChordPos := vkst_march_step_pos_real hqPos hCurQ hNxtCert.2.1 hD2Pos
                  have hChordLe := vkst_march_step_le_real hqPos hCurQ hNxtCert.2.1 hD2Le
                  have hFwdPos := vkst_march_fwd_pos_real hqPos hCurQ hNxtCert.2.1 hDir
                    hCurVa hCurVb hTanOk hDotPosB
                  have hAccInv' : VkstMarchChainProp sa sb cfg (acc ++ [nxt]) := by
                    refine ⟨by simp, ?_, ?_⟩
                    · intro k hk
                      by_cases hlt : k < acc.length
                      · rw [List.getElem_append_left hlt]; exact hInv.2.1 k hlt
                      · have hkEq : k = acc.length := by simp at hk; omega
                        subst hkEq; rw [List.getElem_append_right (Nat.le_refl _)]
                        simp only [Nat.sub_self, List.getElem_cons_zero]
                        exact ⟨hNxtCert.2.1, hNxtBox, hNxtCert.2.2.2.2.1, hNxtCert.2.2.2.2.2⟩
                    · intro k hk
                      by_cases hlt : k + 1 < acc.length
                      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
                        exact hInv.2.2 k hlt
                      · have hkEq : k = step := by simp at hk; omega
                        subst hkEq
                        rw [List.getElem_append_left (by omega),
                          List.getElem_append_right (by omega)]
                        have hSub : k + 1 - acc.length = 0 := by omega
                        simp only [hSub, List.getElem_cons_zero]
                        rw [← hCurEq]; exact ⟨hChordPos, hChordLe, hFwdPos⟩
                  have hAccLen' : (acc ++ [nxt]).length = (step + 1) + 1 := by simp; omega
                  have hAccHd' : (acc ++ [nxt])[0]? = some cfg.pStart := by
                    rw [List.getElem?_append_left (by omega)]; exact hHd
                  by_cases hStepGe3 : 3 ≤ step + 1
                  · rw [ite_eq_left hStepGe3]
                    by_cases hCloseLe :
                        ((nxt.xQ - cfg.pStart.xQ) * (nxt.xQ - cfg.pStart.xQ) +
                         (nxt.yQ - cfg.pStart.yQ) * (nxt.yQ - cfg.pStart.yQ) +
                         (nxt.zQ - cfg.pStart.zQ) * (nxt.zQ - cfg.pStart.zQ)).toNat ≤
                        cfg.closeTolSq * qq
                    · rw [ite_eq_left hCloseLe]
                      refine ⟨hAccLen'.symm, hAccHd', hAccInv', fun _ => ⟨by simp; omega, ?_⟩⟩
                      have hLast : (acc ++ [nxt]).getD ((acc ++ [nxt]).length - 1) cfg.pStart =
                        nxt := by
                        rw [vkst_getD_eq_getElem _ _ _ (by simp),
                          List.getElem_append_right (by simp)]
                        simp
                      rw [hLast]
                      exact vkst_march_step_le_real hqPos rfl hNxtCert.2.1 hCloseLe
                    · rw [ite_eq_right hCloseLe]
                      exact ⟨hAccLen', hAccHd', hAccInv'⟩
                  · rw [ite_eq_right hStepGe3]
                    exact ⟨hAccLen', hAccHd', hAccInv'⟩

private theorem vkst_march_loop_inv {sa sb : VkabSurfModel} {cfg : VkstMarchCfgModel}
    (hCfg : VkstMarchCfgValid sa sb cfg) :
    ∀ (fuel step : Nat) (acc : List VkstRatPt3Model) (ltx lty ltz : Int)
      {rc : Nat} {pts : List VkstRatPt3Model} {info : VkstMarchOutModel},
      acc.length = step + 1 →
      acc[0]? = some cfg.pStart →
      VkstMarchChainProp sa sb cfg acc →
      vkstMarchLoop sa sb cfg fuel step acc ltx lty ltz = (rc, pts, info) →
      info.nPts = pts.length ∧
      pts[0]? = some cfg.pStart ∧
      VkstMarchChainProp sa sb cfg pts ∧
      (rc = vkstOk ∧ info.stopReason = vkstStopClosedLoop →
        4 ≤ pts.length ∧
        let pS := vkstRatPt3Real cfg.pStart
        let pL := vkstRatPt3Real (pts.getD (pts.length - 1) cfg.pStart)
        let dc : Pt3 := (pL.1 - pS.1, pL.2.1 - pS.2.1, pL.2.2 - pS.2.2)
        vkstNormSq3Real dc ≤ CReal.ofRat (cfg.closeTolSq : Rat)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro step acc ltx lty ltz rc pts info hLen hHd hInv hEq
    change (vkstOk, acc, ⟨step + 1, vkstStopMaxSteps, ltx, lty, ltz, 0, 0, 0⟩) =
      (rc, pts, info) at hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩
    exact ⟨hLen.symm, hHd, hInv, fun ⟨_, hs⟩ => by
      simp [vkstStopMaxSteps, vkstStopClosedLoop] at hs⟩
  | succ f ih =>
    intro step acc ltx lty ltz rc pts info hLen hHd hInv hEq
    change (match vkstMarchOneStep sa sb cfg step acc ltx lty ltz with
      | Sum.inl done => done
      | Sum.inr (acc', ltx', lty', ltz') =>
        vkstMarchLoop sa sb cfg f (step + 1) acc' ltx' lty' ltz') = (rc, pts, info) at hEq
    have hStep := vkst_march_one_step_inv hCfg step acc ltx lty ltz hLen hHd hInv
    cases hOne : vkstMarchOneStep sa sb cfg step acc ltx lty ltz with
    | inl done =>
      rw [hOne] at hEq hStep
      rcases done with ⟨rc0, pts0, info0⟩
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact hStep
    | inr cont =>
      rw [hOne] at hEq hStep
      rcases cont with ⟨acc', ltx', lty', ltz'⟩
      exact ih (step + 1) acc' ltx' lty' ltz' hStep.1 hStep.2.1 hStep.2.2 hEq

/-- Headline Theorem 4 (`vkst_march_ssi_chain_certified`):
Every sample emitted by `brep_vkst_march_ssi_segment` satisfies `|F_A(p_k)| ≤ tol_a ∧
|F_B(p_k)| ≤ tol_b` in `CReal³`, lies inside the AABB `[xmin..zmax]`, satisfies strict bounded
step chords `0 < ||p_{k+1} - p_k||² ≤ step_max_sq`, positive forward tangent orientation
`dir_sgn * (∇F_A(p_k) × ∇F_B(p_k)) · (p_{k+1} - p_k) > 0`, and when `STOP_CLOSED_LOOP` is
returned, `pts.length ≥ 4 ∧ ||p_last - p_start||² ≤ close_tol_sq`! -/
public theorem vkst_march_ssi_chain_certified {sa sb : VkabSurfModel} {cfg : VkstMarchCfgModel}
    (hCfg : VkstMarchCfgValid sa sb cfg) (hStart : VkstMarchStartOk sa sb cfg)
    {rc : Nat} {pts : List VkstRatPt3Model} {info : VkstMarchOutModel}
    (hEval : vkstMarchSsiEval sa sb cfg = (rc, pts, info)) :
    info.nPts = pts.length ∧
    VkstMarchChainProp sa sb cfg pts ∧
    (rc = vkstOk ∧ info.stopReason = vkstStopClosedLoop →
      4 ≤ pts.length ∧
      let pS := vkstRatPt3Real cfg.pStart
      let pL := vkstRatPt3Real (pts.getD (pts.length - 1) cfg.pStart)
      let dc : Pt3 := (pL.1 - pS.1, pL.2.1 - pS.2.1, pL.2.2 - pS.2.2)
      vkstNormSq3Real dc ≤ CReal.ofRat (cfg.closeTolSq : Rat)) := by
  rcases hStart with ⟨hIn0, hTa0, hTb0⟩
  have hCfgCopy := hCfg
  rcases hCfgCopy with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hTaD, _, _, hTbD, _, _, _, hSa, hSb, hq1, _, _, _⟩
  have hqPos : 0 < cfg.pStart.q := by omega
  have hInit : VkstMarchChainProp sa sb cfg [cfg.pStart] := by
    refine ⟨Nat.le_refl 1, ?_, ?_⟩
    · intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simp only [List.getElem_cons_zero]
      exact ⟨trivial, hIn0,
        (vkst_abs_le_tol_real_iff sa cfg.pStart cfg.tolANum cfg.tolADen hSa.2.1 hqPos
          (by omega)).mp hTa0,
        (vkst_abs_le_tol_real_iff sb cfg.pStart cfg.tolBNum cfg.tolBDen hSb.2.1 hqPos
          (by omega)).mp hTb0⟩
    · intro k hk; simp at hk
  have hRes := vkst_march_loop_inv hCfg cfg.maxSteps 0 [cfg.pStart] 0 0 0 rfl rfl hInit hEval
  exact ⟨hRes.1, hRes.2.2.1, hRes.2.2.2⟩

#assert_std3 vkst_march_ssi_chain_certified

/-! ## 2. Strictly Ascending Branch/Plane Split Index Soundness -/

/-- Exact `CReal` plane evaluation `ax*x + ay*y + az*z + d`. -/
@[expose] public noncomputable def vkstPlaneEvalReal (pl : VkstPlaneModel) (p : Pt3) : CReal :=
  CReal.ofRat (pl.ax : Rat) * p.1 + CReal.ofRat (pl.ay : Rat) * p.2.1 +
  CReal.ofRat (pl.az : Rat) * p.2.2 + CReal.ofRat (pl.d : Rat)

private theorem vkst_plane_eval_q_real_eq (pl : VkstPlaneModel) (pt : VkstRatPt3Model)
    (hq : 0 < pt.q) :
    crZ (vkstPlaneEvalQ pl pt) = crZ (pt.q : Int) * vkstPlaneEvalReal pl (vkstRatPt3Real pt) := by
  dsimp only [vkstPlaneEvalQ, vkstPlaneEvalReal, vkstRatPt3Real, vkcbRatPt3Real]
  have hqNe : crZ (pt.q : Int) ≠ 0 := crZ_ne_zero (by omega)
  simp only [crZ_add, crZ_mul]; grind

private theorem vkst_find_cross_plane_sound (planes : List VkstPlaneModel)
    (p0 p1 : VkstRatPt3Model) {j : Nat}
    (hFind : vkstFindCrossPlane planes p0 p1 = some j) :
    j < planes.length ∧ vkstPlaneCrossesB (planes.getD j default) p0 p1 = true := by
  suffices ∀ (idx : Nat) (l : List VkstPlaneModel),
      vkstFindCrossPlane.go p0 p1 idx l = some j →
      idx ≤ j ∧ j < idx + l.length ∧
        vkstPlaneCrossesB (l.getD (j - idx) default) p0 p1 = true by
    have h := this 0 planes hFind
    exact ⟨by omega, by simpa using h.2.2⟩
  intro idx l
  induction l generalizing idx with
  | nil => intro h; simp [vkstFindCrossPlane.go] at h
  | cons hd tl ih =>
    intro h; simp only [vkstFindCrossPlane.go] at h
    split at h
    · rename_i hCr; injection h with hEq; subst hEq
      exact ⟨Nat.le_refl _, by simp, by simpa using hCr⟩
    · have hRec := ih (idx + 1) h
      have hSub : j - idx = (j - (idx + 1)) + 1 := by omega
      exact ⟨by omega, by simp; omega, by rw [hSub]; simpa using hRec.2.2⟩

private theorem vkst_detect_split_loop_sound {sa sb : VkabSurfModel}
    {pts : List VkstRatPt3Model} {planes : List VkstPlaneModel} {outCap : Nat}
    (hPts : ∀ pt ∈ pts, VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt) :
    ∀ (fuel k : Nat) (acc : List VkstSplitEvtModel) {rc : Nat} {evts : List VkstSplitEvtModel},
      k + fuel = pts.length →
      (∀ e ∈ acc, e.sampleIdx < k) →
      (∀ i j, (hi : i < acc.length) → (hj : j < acc.length) → i < j →
        acc[i].sampleIdx < acc[j].sampleIdx) →
      (∀ e ∈ acc,
        e.sampleIdx < pts.length ∧
        (e.kind = vkstSplitSingular →
          let p := vkstRatPt3Real (pts.getD e.sampleIdx default)
          vkstCross3Real (vkstSurfGradReal sa p) (vkstSurfGradReal sb p) = (0, 0, 0)) ∧
        (e.kind = vkstSplitPlaneCross →
          e.sampleIdx + 1 < pts.length ∧ e.planeIdx < planes.length ∧
          let pl := planes.getD e.planeIdx default
          vkstPlaneEvalReal pl (vkstRatPt3Real (pts.getD e.sampleIdx default)) *
            vkstPlaneEvalReal pl
              (vkstRatPt3Real (pts.getD (e.sampleIdx + 1) default)) ≤ 0)) →
      vkstDetectSplitLoop sa sb pts planes outCap fuel k acc = (rc, evts) →
      (∀ i j, (hi : i < evts.length) → (hj : j < evts.length) → i < j →
        evts[i].sampleIdx < evts[j].sampleIdx) ∧
      (∀ e ∈ evts,
        e.sampleIdx < pts.length ∧
        (e.kind = vkstSplitSingular →
          let p := vkstRatPt3Real (pts.getD e.sampleIdx default)
          vkstCross3Real (vkstSurfGradReal sa p) (vkstSurfGradReal sb p) = (0, 0, 0)) ∧
        (e.kind = vkstSplitPlaneCross →
          e.sampleIdx + 1 < pts.length ∧ e.planeIdx < planes.length ∧
          let pl := planes.getD e.planeIdx default
          vkstPlaneEvalReal pl (vkstRatPt3Real (pts.getD e.sampleIdx default)) *
            vkstPlaneEvalReal pl
              (vkstRatPt3Real (pts.getD (e.sampleIdx + 1) default)) ≤ 0)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc rc evts _ _ hAsc hSound hEq
    unfold vkstDetectSplitLoop at hEq
    injection hEq with _ hE; subst hE; exact ⟨hAsc, hSound⟩
  | succ f ih =>
    intro k acc rc evts hSum hLtK hAsc hSound hEq
    unfold vkstDetectSplitLoop at hEq; dsimp only at hEq
    have hkLt : k < pts.length := by omega
    have hPtMem : pts.getD k default ∈ pts := by
      rw [vkst_getD_eq_getElem _ _ _ hkLt]; exact List.getElem_mem hkLt
    have hPtV := hPts _ hPtMem
    generalize hTanCall : vkstSsiTangentEval sa sb (pts.getD k default) = tanRes at hEq
    rcases tanRes with ⟨trc, tout⟩
    dsimp only at hEq
    by_cases hTrcNe : trc ≠ vkstOk
    · rw [ite_eq_left hTrcNe] at hEq
      injection hEq with _ hE; subst hE; exact ⟨hAsc, hSound⟩
    · rw [ite_eq_right hTrcNe] at hEq
      have hTrcOk : trc = vkstOk := Classical.byContradiction hTrcNe
      by_cases hSing : tout.status = vkstTanSingular
      · rw [ite_eq_left hSing] at hEq
        by_cases hCap : outCap ≤ acc.length
        · rw [ite_eq_left hCap] at hEq
          injection hEq with _ hE; subst hE; exact ⟨hAsc, hSound⟩
        · rw [ite_eq_right hCap] at hEq
          have hTanM := vkst_ssi_tangent_ortho_and_sing hPtV.1 hPtV.2 (hTrcOk ▸ hTanCall)
          have hSingZero := hTanM.2.2.2.2 hSing
          let evt : VkstSplitEvtModel := ⟨k, vkstSplitSingular, 0, 0⟩
          have hLtK' : ∀ e ∈ acc ++ [evt], e.sampleIdx < k + 1 := by
            intro e he; simp only [List.mem_append, List.mem_singleton] at he
            rcases he with h | rfl
            · have := hLtK e h; omega
            · dsimp only [evt]; omega
          have hAsc' : ∀ i j, (hi : i < (acc ++ [evt]).length) →
              (hj : j < (acc ++ [evt]).length) → i < j →
              (acc ++ [evt])[i].sampleIdx < (acc ++ [evt])[j].sampleIdx := by
            intro i j hi hj hij
            by_cases hjL : j < acc.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hjL]
              exact hAsc i j (by omega) hjL hij
            · have hjE : j = acc.length := by simp at hj; omega
              subst hjE
              rw [List.getElem_append_left (by omega), List.getElem_append_right (Nat.le_refl _)]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              exact hLtK _ (List.getElem_mem (by omega))
          refine ih (k + 1) (acc ++ [evt]) (by omega) hLtK' hAsc' (fun e he => ?_) hEq
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with h | rfl
          · exact hSound e h
          · exact ⟨hkLt, fun _ => hSingZero, fun h => by
              simp [evt, vkstSplitSingular, vkstSplitPlaneCross] at h⟩
      · rw [ite_eq_right hSing] at hEq
        by_cases hk1Lt : k + 1 < pts.length
        · rw [ite_eq_left hk1Lt] at hEq
          generalize hFindCall : vkstFindCrossPlane planes (pts.getD k default)
              (pts.getD (k + 1) default) = findRes at hEq
          cases findRes with
          | none =>
            have hLtK' : ∀ e ∈ acc, e.sampleIdx < k + 1 := fun e he => by
              have := hLtK e he; omega
            exact ih (k + 1) acc (by omega) hLtK' hAsc hSound hEq
          | some j =>
            dsimp only at hEq
            by_cases hCap : outCap ≤ acc.length
            · rw [ite_eq_left hCap] at hEq
              injection hEq with _ hE; subst hE; exact ⟨hAsc, hSound⟩
            · rw [ite_eq_right hCap] at hEq
              have hCr := vkst_find_cross_plane_sound planes _ _ hFindCall
              have hPt1Mem : pts.getD (k + 1) default ∈ pts := by
                rw [vkst_getD_eq_getElem _ _ _ hk1Lt]; exact List.getElem_mem hk1Lt
              have hPt1V := hPts _ hPt1Mem
              have hq0 : 0 < (pts.getD k default).q := by have := hPtV.1.2.1; omega
              have hq1 : 0 < (pts.getD (k + 1) default).q := by have := hPt1V.1.2.1; omega
              have hCrProd : vkstPlaneEvalReal (planes.getD j default)
                  (vkstRatPt3Real (pts.getD k default)) *
                  vkstPlaneEvalReal (planes.getD j default)
                  (vkstRatPt3Real (pts.getD (k + 1) default)) ≤ 0 := by
                unfold vkstPlaneCrossesB at hCr
                have hDisj := of_decide_eq_true hCr.2
                have hMulLe0 : vkstPlaneEvalQ (planes.getD j default) (pts.getD k default) *
                    vkstPlaneEvalQ (planes.getD j default) (pts.getD (k + 1) default) ≤ 0 := by
                  rcases hDisj with h0 | h1 | ⟨hn, hp⟩ | ⟨hp, hn⟩
                  · rw [h0]; simp
                  · rw [h1]; simp
                  · exact Int.le_of_lt (Int.mul_neg_of_neg_of_pos hn hp)
                  · exact Int.le_of_lt (Int.mul_neg_of_pos_of_neg hp hn)
                have hMulR := (crZ_le_iff _ 0).mpr hMulLe0
                rw [crZ_mul, vkst_plane_eval_q_real_eq _ _ hq0,
                  vkst_plane_eval_q_real_eq _ _ hq1] at hMulR
                have hQPos : (0 : CReal) < crZ ((pts.getD k default).q : Int) *
                    crZ ((pts.getD (k + 1) default).q : Int) :=
                  vkstC_mul_pos (crZ_pos (by omega)) (crZ_pos (by omega))
                have hRearr : (crZ ((pts.getD k default).q : Int) *
                    crZ ((pts.getD (k + 1) default).q : Int)) *
                    (vkstPlaneEvalReal (planes.getD j default)
                      (vkstRatPt3Real (pts.getD k default)) *
                     vkstPlaneEvalReal (planes.getD j default)
                      (vkstRatPt3Real (pts.getD (k + 1) default))) ≤ (0 : CReal) := by
                  have h0 : crZ 0 = (0 : CReal) := rfl
                  rw [h0] at hMulR
                  have heq : (crZ ((pts.getD k default).q : Int) *
                      crZ ((pts.getD (k + 1) default).q : Int)) *
                      (vkstPlaneEvalReal (planes.getD j default)
                        (vkstRatPt3Real (pts.getD k default)) *
                       vkstPlaneEvalReal (planes.getD j default)
                        (vkstRatPt3Real (pts.getD (k + 1) default))) =
                      (crZ ((pts.getD k default).q : Int) *
                        vkstPlaneEvalReal (planes.getD j default)
                        (vkstRatPt3Real (pts.getD k default))) *
                      (crZ ((pts.getD (k + 1) default).q : Int) *
                        vkstPlaneEvalReal (planes.getD j default)
                        (vkstRatPt3Real (pts.getD (k + 1) default))) := by grind
                  rw [heq]; exact hMulR
                exact Classical.byContradiction fun hgt => by
                  have hPos : (0 : CReal) < _ :=
                    vkstC_lt_iff.mpr ⟨(CReal.le_total _ _).resolve_left hgt, hgt⟩
                  have hMP := vkstC_mul_pos hQPos hPos
                  exact (vkstC_lt_iff.mp hMP).2 hRearr
              let evt : VkstSplitEvtModel := ⟨k, vkstSplitPlaneCross, j, 0⟩
              have hLtK' : ∀ e ∈ acc ++ [evt], e.sampleIdx < k + 1 := by
                intro e he; simp only [List.mem_append, List.mem_singleton] at he
                rcases he with h | rfl
                · have := hLtK e h; omega
                · dsimp only [evt]; omega
              have hAsc' : ∀ i j', (hi : i < (acc ++ [evt]).length) →
                  (hj : j' < (acc ++ [evt]).length) → i < j' →
                  (acc ++ [evt])[i].sampleIdx < (acc ++ [evt])[j'].sampleIdx := by
                intro i j' hi hj hij
                by_cases hjL : j' < acc.length
                · rw [List.getElem_append_left (by omega), List.getElem_append_left hjL]
                  exact hAsc i j' (by omega) hjL hij
                · have hjE : j' = acc.length := by simp at hj; omega
                  subst hjE
                  rw [List.getElem_append_left (by omega),
                    List.getElem_append_right (Nat.le_refl _)]
                  simp only [Nat.sub_self, List.getElem_cons_zero]
                  exact hLtK _ (List.getElem_mem (by omega))
              refine ih (k + 1) (acc ++ [evt]) (by omega) hLtK' hAsc' (fun e he => ?_) hEq
              simp only [List.mem_append, List.mem_singleton] at he
              rcases he with h | rfl
              · exact hSound e h
              · exact ⟨hkLt, fun h => by simp [evt, vkstSplitPlaneCross, vkstSplitSingular] at h,
                  fun _ => ⟨hk1Lt, hCr.1, hCrProd⟩⟩
        · rw [ite_eq_right hk1Lt] at hEq
          have hLtK' : ∀ e ∈ acc, e.sampleIdx < k + 1 := fun e he => by
            have := hLtK e he; omega
          exact ih (k + 1) acc (by omega) hLtK' hAsc hSound hEq

/-- Headline Theorem 5 (`vkst_detect_split_strict_asc`):
Every emitted split event from `brep_vkst_detect_branch_and_split` has strictly ascending
`sampleIdx`, every `SPLIT_SINGULAR` event has `∇F_A(p_k) × ∇F_B(p_k) = (0,0,0)` in `CReal³`,
and every `SPLIT_PLANE_CROSS` event satisfies `F_plane(p_k) * F_plane(p_{k+1}) ≤ 0` in `CReal`! -/
public theorem vkst_detect_split_strict_asc {sa sb : VkabSurfModel}
    {pts : List VkstRatPt3Model} {planes : List VkstPlaneModel} {outCap rc : Nat}
    {evts : List VkstSplitEvtModel}
    (hPts : ∀ pt ∈ pts, VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt)
    (hEval : vkstDetectSplitEval sa sb pts planes outCap = (rc, evts)) :
    (∀ i j, (hi : i < evts.length) → (hj : j < evts.length) → i < j →
      evts[i].sampleIdx < evts[j].sampleIdx) ∧
    (∀ e ∈ evts,
      e.sampleIdx < pts.length ∧
      (e.kind = vkstSplitSingular →
        let p := vkstRatPt3Real (pts.getD e.sampleIdx default)
        vkstCross3Real (vkstSurfGradReal sa p) (vkstSurfGradReal sb p) = (0, 0, 0)) ∧
      (e.kind = vkstSplitPlaneCross →
        e.sampleIdx + 1 < pts.length ∧ e.planeIdx < planes.length ∧
        let pl := planes.getD e.planeIdx default
        vkstPlaneEvalReal pl (vkstRatPt3Real (pts.getD e.sampleIdx default)) *
          vkstPlaneEvalReal pl
            (vkstRatPt3Real (pts.getD (e.sampleIdx + 1) default)) ≤ 0)) :=
  vkst_detect_split_loop_sound hPts pts.length 0 [] (by omega)
    (fun _ h => by simp at h) (fun _ _ hi => by simp at hi) (fun _ h => by simp at h) hEval

#assert_std3 vkst_detect_split_strict_asc

/-! ## 3. Exact Cubic Hermite-to-Bezier Interpolation, Tangent Alignment, & Convex-Hull AABB -/

/-- Headline Theorem 6 (`vkst_hermite_bezier_endpoints_and_tangents`):
For any valid Hermite input `inp`, `b := vkstFitHermiteBezier inp` certifies in `CReal³`:
1. Exact endpoint interpolation: `B(0) = p0 ∧ B(1) = p1`.
2. Exact endpoint tangent alignment: `B'(0) = c · T0 ∧ B'(1) = c · T1` (`c = cNum / cDen > 0`).
3. Tight Bernstein convex-hull 3D AABB containment: `∀ t ∈ [0, 1]`, `B(t) ∈ [min..max]`. -/
public theorem vkst_hermite_bezier_endpoints_and_tangents {inp : VkstHermiteInModel}
    (hV : VkstHermiteInValid inp) :
    let b := vkstFitHermiteBezier inp
    let c : CReal := CReal.ofRat (inp.cNum : Rat) / CReal.ofRat (inp.cDen : Rat)
    vkstCubicBezierReal b 0 = vkstRatPt3Real inp.p0 ∧
    vkstCubicBezierReal b 1 = vkstRatPt3Real inp.p1 ∧
    vkstCubicBezierDerivReal b 0 =
      (c * CReal.ofRat (inp.t0x : Rat), c * CReal.ofRat (inp.t0y : Rat),
       c * CReal.ofRat (inp.t0z : Rat)) ∧
    vkstCubicBezierDerivReal b 1 =
      (c * CReal.ofRat (inp.t1x : Rat), c * CReal.ofRat (inp.t1y : Rat),
       c * CReal.ofRat (inp.t1z : Rat)) ∧
    (∀ t : CReal, (0 : CReal) ≤ t → t ≤ (1 : CReal) →
      vkstPtInAabbReal b.minX b.minY b.minZ b.maxX b.maxY b.maxZ (vkstCubicBezierReal b t)) := by
  rcases hV with ⟨hq01, _, hq11, _, _, _, hcd1, _, _⟩
  have hq0Ne : crZ (inp.p0.q : Int) ≠ 0 := crZ_ne_zero (by omega)
  have hq1Ne : crZ (inp.p1.q : Int) ≠ 0 := crZ_ne_zero (by omega)
  have hcdNe : crZ (inp.cDen : Int) ≠ 0 := crZ_ne_zero (by omega)
  have hwPos : 0 < 3 * inp.p0.q * inp.p1.q * inp.cDen :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have hwNe : crZ ((3 * inp.p0.q * inp.p1.q * inp.cDen : Nat) : Int) ≠ 0 :=
    crZ_ne_zero (by omega)
  have hwCast : crZ ((3 * inp.p0.q * inp.p1.q * inp.cDen : Nat) : Int) =
      (3 : CReal) * crZ (inp.p0.q : Int) * crZ (inp.p1.q : Int) * crZ (inp.cDen : Int) := by
    have : ((3 * inp.p0.q * inp.p1.q * inp.cDen : Nat) : Int) =
        3 * (inp.p0.q : Int) * (inp.p1.q : Int) * (inp.cDen : Int) := by push_cast; rfl
    rw [this]; simp only [crZ_mul]; rfl
  have hk0Cast : crZ ((3 * inp.p1.q * inp.cDen : Nat) : Int) =
      (3 : CReal) * crZ (inp.p1.q : Int) * crZ (inp.cDen : Int) := by
    have : ((3 * inp.p1.q * inp.cDen : Nat) : Int) =
        3 * (inp.p1.q : Int) * (inp.cDen : Int) := by push_cast; rfl
    rw [this]; simp only [crZ_mul]; rfl
  have hk1Cast : crZ ((3 * inp.p0.q * inp.cDen : Nat) : Int) =
      (3 : CReal) * crZ (inp.p0.q : Int) * crZ (inp.cDen : Int) := by
    have : ((3 * inp.p0.q * inp.cDen : Nat) : Int) =
        3 * (inp.p0.q : Int) * (inp.cDen : Int) := by push_cast; rfl
    rw [this]; simp only [crZ_mul]; rfl
  have hktCast : crZ ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) =
      crZ (inp.p0.q : Int) * crZ (inp.p1.q : Int) * crZ (inp.cNum : Int) := by
    have : ((inp.p0.q * inp.p1.q * inp.cNum : Nat) : Int) =
        (inp.p0.q : Int) * (inp.p1.q : Int) * (inp.cNum : Int) := by push_cast; rfl
    rw [this]; simp only [crZ_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [vkstFitHermiteBezier, vkstCubicBezierReal, vkstRatPt3Real, vkcbRatPt3Real]
    change (_ / crZ ((3 * inp.p0.q * inp.p1.q * inp.cDen : Nat) : Int),
            _ / crZ ((3 * inp.p0.q * inp.p1.q * inp.cDen : Nat) : Int),
            _ / crZ ((3 * inp.p0.q * inp.p1.q * inp.cDen : Nat) : Int)) =
           (crZ inp.p0.xQ / crZ (inp.p0.q : Int),
            crZ inp.p0.yQ / crZ (inp.p0.q : Int),
            crZ inp.p0.zQ / crZ (inp.p0.q : Int))
    simp only [crZ_mul, hwCast, hk0Cast] at hwNe ⊢
    refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  · dsimp only [vkstFitHermiteBezier, vkstCubicBezierReal, vkstRatPt3Real, vkcbRatPt3Real]
    change (_ / crZ ((3 * inp.p0.q * inp.p1.q * inp.cDen : Nat) : Int),
            _ / crZ ((3 * inp.p0.q * inp.p1.q * inp.cDen : Nat) : Int),
            _ / crZ ((3 * inp.p0.q * inp.p1.q * inp.cDen : Nat) : Int)) =
           (crZ inp.p1.xQ / crZ (inp.p1.q : Int),
            crZ inp.p1.yQ / crZ (inp.p1.q : Int),
            crZ inp.p1.zQ / crZ (inp.p1.q : Int))
    simp only [crZ_mul, hwCast, hk1Cast] at hwNe ⊢
    refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  · dsimp only [vkstFitHermiteBezier, vkstCubicBezierDerivReal]
    change (_ / crZ ((3 * inp.p0.q * inp.p1.q * inp.cDen : Nat) : Int),
            _ / crZ ((3 * inp.p0.q * inp.p1.q * inp.cDen : Nat) : Int),
            _ / crZ ((3 * inp.p0.q * inp.p1.q * inp.cDen : Nat) : Int)) =
           ((crZ (inp.cNum : Int) / crZ (inp.cDen : Int)) * crZ inp.t0x,
            (crZ (inp.cNum : Int) / crZ (inp.cDen : Int)) * crZ inp.t0y,
            (crZ (inp.cNum : Int) / crZ (inp.cDen : Int)) * crZ inp.t0z)
    simp only [crZ_add, crZ_mul, hwCast, hktCast] at hwNe ⊢
    refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  · dsimp only [vkstFitHermiteBezier, vkstCubicBezierDerivReal]
    change (_ / crZ ((3 * inp.p0.q * inp.p1.q * inp.cDen : Nat) : Int),
            _ / crZ ((3 * inp.p0.q * inp.p1.q * inp.cDen : Nat) : Int),
            _ / crZ ((3 * inp.p0.q * inp.p1.q * inp.cDen : Nat) : Int)) =
           ((crZ (inp.cNum : Int) / crZ (inp.cDen : Int)) * crZ inp.t1x,
            (crZ (inp.cNum : Int) / crZ (inp.cDen : Int)) * crZ inp.t1y,
            (crZ (inp.cNum : Int) / crZ (inp.cDen : Int)) * crZ inp.t1z)
    simp only [crZ_sub, crZ_mul, hwCast, hktCast] at hwNe ⊢
    refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  · intro t ht0 ht1
    let wN := 3 * inp.p0.q * inp.p1.q * inp.cDen
    have hAxis : ∀ (v0 v1 v2 v3 : Int),
        let mn := min (min (min v0 v1) v2) v3
        let mx := max (max (max v0 v1) v2) v3
        let s := (1 : CReal) - t
        let w : CReal := crZ (wN : Int)
        let num := (s * s * s) * crZ v0 + ((3 : CReal) * s * s * t) * crZ v1 +
          ((3 : CReal) * s * t * t) * crZ v2 + (t * t * t) * crZ v3
        crZ (vkstFloorDivU64 mn wN) ≤ num / w ∧ num / w ≤ crZ (vkstCeilDivU64 mx wN) := by
      intro v0 v1 v2 v3; dsimp only
      let mn := min (min (min v0 v1) v2) v3
      let mx := max (max (max v0 v1) v2) v3
      have hFcMn := vkst_floor_ceil_div_exact mn wN hwPos
      have hFcMx := vkst_floor_ceil_div_exact mx wN hwPos
      have hs0 : (0 : CReal) ≤ (1 : CReal) - t := by grind
      have hb0 : (0 : CReal) ≤ ((1 : CReal) - t) * ((1 : CReal) - t) * ((1 : CReal) - t) :=
        vkstC_mul_nonneg (vkstC_mul_nonneg hs0 hs0) hs0
      have hb1 : (0 : CReal) ≤ (3 : CReal) * ((1 : CReal) - t) * ((1 : CReal) - t) * t :=
        vkstC_mul_nonneg (vkstC_mul_nonneg (vkstC_mul_nonneg
          (crZ_le_iff 0 3 |>.mpr (by decide)) hs0) hs0) ht0
      have hb2 : (0 : CReal) ≤ (3 : CReal) * ((1 : CReal) - t) * t * t :=
        vkstC_mul_nonneg (vkstC_mul_nonneg (vkstC_mul_nonneg
          (crZ_le_iff 0 3 |>.mpr (by decide)) hs0) ht0) ht0
      have hb3 : (0 : CReal) ≤ t * t * t := vkstC_mul_nonneg (vkstC_mul_nonneg ht0 ht0) ht0
      have hLeV : ∀ u, mn ≤ u → crZ mn ≤ crZ u := fun u h => (crZ_le_iff mn u).mpr h
      have hGeV : ∀ u, u ≤ mx → crZ u ≤ crZ mx := fun u h => (crZ_le_iff u mx).mpr h
      have hLoSum : crZ mn ≤
          ((1 : CReal) - t) * ((1 : CReal) - t) * ((1 : CReal) - t) * crZ v0 +
          (3 : CReal) * ((1 : CReal) - t) * ((1 : CReal) - t) * t * crZ v1 +
          (3 : CReal) * ((1 : CReal) - t) * t * t * crZ v2 + t * t * t * crZ v3 := by
        have m0 := CReal.mul_le_mul_of_nonneg_left (hLeV v0 (by omega)) hb0
        have m1 := CReal.mul_le_mul_of_nonneg_left (hLeV v1 (by omega)) hb1
        have m2 := CReal.mul_le_mul_of_nonneg_left (hLeV v2 (by omega)) hb2
        have m3 := CReal.mul_le_mul_of_nonneg_left (hLeV v3 (by omega)) hb3
        have hSum := vkstC_add_le_add (vkstC_add_le_add (vkstC_add_le_add m0 m1) m2) m3
        have hPou : ((1 : CReal) - t) * ((1 : CReal) - t) * ((1 : CReal) - t) * crZ mn +
            (3 : CReal) * ((1 : CReal) - t) * ((1 : CReal) - t) * t * crZ mn +
            (3 : CReal) * ((1 : CReal) - t) * t * t * crZ mn + t * t * t * crZ mn = crZ mn := by
          grind
        rwa [hPou] at hSum
      have hHiSum :
          ((1 : CReal) - t) * ((1 : CReal) - t) * ((1 : CReal) - t) * crZ v0 +
          (3 : CReal) * ((1 : CReal) - t) * ((1 : CReal) - t) * t * crZ v1 +
          (3 : CReal) * ((1 : CReal) - t) * t * t * crZ v2 + t * t * t * crZ v3 ≤ crZ mx := by
        have m0 := CReal.mul_le_mul_of_nonneg_left (hGeV v0 (by omega)) hb0
        have m1 := CReal.mul_le_mul_of_nonneg_left (hGeV v1 (by omega)) hb1
        have m2 := CReal.mul_le_mul_of_nonneg_left (hGeV v2 (by omega)) hb2
        have m3 := CReal.mul_le_mul_of_nonneg_left (hGeV v3 (by omega)) hb3
        have hSum := vkstC_add_le_add (vkstC_add_le_add (vkstC_add_le_add m0 m1) m2) m3
        have hPou : ((1 : CReal) - t) * ((1 : CReal) - t) * ((1 : CReal) - t) * crZ mx +
            (3 : CReal) * ((1 : CReal) - t) * ((1 : CReal) - t) * t * crZ mx +
            (3 : CReal) * ((1 : CReal) - t) * t * t * crZ mx + t * t * t * crZ mx = crZ mx := by
          grind
        rwa [hPou] at hSum
      have hWPosR : (0 : CReal) < crZ (wN : Int) := crZ_pos (by omega)
      have hInvPos : (0 : CReal) ≤ (crZ (wN : Int))⁻¹ :=
        (Classical.byContradiction (p := (0 : CReal) < (crZ (wN : Int))⁻¹) fun hle => by
          have hNp : (crZ (wN : Int))⁻¹ ≤ 0 :=
            (CReal.le_total _ _).resolve_left fun hge =>
              hle ⟨hge, fun heq => by
                have h1 := CReal.mul_inv_cancel (vkstC_ne_of_pos hWPosR)
                rw [← heq, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm⟩
          have := CReal.mul_le_mul_of_nonneg_left hNp hWPosR.1
          rw [CReal.mul_inv_cancel (vkstC_ne_of_pos hWPosR), CReal.mul_zero] at this
          exact (vkstC_lt_iff.mp vkstC_zero_lt_one).2 this).1
      have hFlLe : crZ (vkstFloorDivU64 mn wN) * crZ (wN : Int) ≤ crZ mn := by
        rw [← crZ_mul]; exact (crZ_le_iff _ _).mpr hFcMn.1
      have hClGe : crZ mx ≤ crZ (vkstCeilDivU64 mx wN) * crZ (wN : Int) := by
        rw [← crZ_mul]; exact (crZ_le_iff _ _).mpr hFcMx.2
      constructor
      · have h1 := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans hFlLe hLoSum) hInvPos
        rw [CReal.mul_assoc, CReal.mul_inv_cancel (vkstC_ne_of_pos hWPosR), CReal.mul_one] at h1
        simpa only [CReal.div_eq_mul_inv] using h1
      · have h1 := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans hHiSum hClGe) hInvPos
        have hR : (crZ (vkstCeilDivU64 mx wN) * crZ (wN : Int)) * (crZ (wN : Int))⁻¹ =
            crZ (vkstCeilDivU64 mx wN) := by
          rw [CReal.mul_assoc, CReal.mul_inv_cancel (vkstC_ne_of_pos hWPosR), CReal.mul_one]
        rw [hR] at h1
        simpa only [CReal.div_eq_mul_inv] using h1
    dsimp only [vkstPtInAabbReal, vkstCubicBezierReal, vkstFitHermiteBezier]
    let k0 : Int := (3 * inp.p1.q * inp.cDen : Nat)
    let k1 : Int := (3 * inp.p0.q * inp.cDen : Nat)
    let kt : Int := (inp.p0.q * inp.p1.q * inp.cNum : Nat)
    have hx := hAxis (k0 * inp.p0.xQ) (k0 * inp.p0.xQ + kt * inp.t0x)
      (k1 * inp.p1.xQ - kt * inp.t1x) (k1 * inp.p1.xQ)
    have hy := hAxis (k0 * inp.p0.yQ) (k0 * inp.p0.yQ + kt * inp.t0y)
      (k1 * inp.p1.yQ - kt * inp.t1y) (k1 * inp.p1.yQ)
    have hz := hAxis (k0 * inp.p0.zQ) (k0 * inp.p0.zQ + kt * inp.t0z)
      (k1 * inp.p1.zQ - kt * inp.t1z) (k1 * inp.p1.zQ)
    exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩

#assert_std3 vkst_hermite_bezier_endpoints_and_tangents

/-! ## 4. Concrete Non-Vacuity Witnesses (Plane∩Cylinder Ellipse & Steinmetz Cyl∩Cyl) -/

public theorem wit_vkst_ellipse_tangent_ok :
    VkstSurfEvalQValid witVkstTiltPlane witVkstEllPt ∧
    VkstSurfEvalQValid witVkstCylZ5 witVkstEllPt ∧
    (vkstSsiTangentEval witVkstTiltPlane witVkstCylZ5 witVkstEllPt).1 = vkstOk ∧
    (vkstSsiTangentEval witVkstTiltPlane witVkstCylZ5 witVkstEllPt).2.status = vkstTanTransverse ∧
    (vkstSsiTangentEval witVkstTiltPlane witVkstCylZ5 witVkstEllPt).2.tx = 0 ∧
    (vkstSsiTangentEval witVkstTiltPlane witVkstCylZ5 witVkstEllPt).2.ty = 40 ∧
    (vkstSsiTangentEval witVkstTiltPlane witVkstCylZ5 witVkstEllPt).2.tz = -30 := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · unfold VkstSurfEvalQValid VkabSurfValid vkabInCoord vkabInFrame vkstInScaledQ
      witVkstTiltPlane witVkstEllPt
    decide
  · unfold VkstSurfEvalQValid VkabSurfValid vkabInCoord vkabInFrame vkstInScaledQ
      witVkstCylZ5 witVkstEllPt
    decide

#assert_std3 wit_vkst_ellipse_tangent_ok

public theorem wit_vkst_steinmetz_march_ok :
    VkstMarchCfgValid witVkstCylX10 witVkstCylZ10 witVkstSteinmetzCfg ∧
    VkstMarchStartOk witVkstCylX10 witVkstCylZ10 witVkstSteinmetzCfg ∧
    (vkstMarchSsiEval witVkstCylX10 witVkstCylZ10 witVkstSteinmetzCfg).1 = vkstOk ∧
    (vkstMarchSsiEval witVkstCylX10 witVkstCylZ10 witVkstSteinmetzCfg).2.2.nPts = 5 ∧
    (vkstMarchSsiEval witVkstCylX10 witVkstCylZ10 witVkstSteinmetzCfg).2.2.stopReason =
      vkstStopMaxSteps := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · simp [VkstMarchCfgValid, VkabSurfValid, vkabInCoord, vkabInFrame,
      witVkstCylX10, witVkstCylZ10, witVkstSteinmetzCfg,
      vkstInCoord, vkstCoordBound, vkstMaxH, vkstMaxSteps, vkstMaxStepSq, vkstMaxTol,
      vkstMaxNewtonIters, vkstMaxQ, vkstMaxQS, vkabCoordBound, vkabFrameScaleMax,
      vkabFrameScaleMaxI]
    decide
  · unfold VkstMarchStartOk witVkstCylX10 witVkstCylZ10 witVkstSteinmetzCfg
    decide

#assert_std3 wit_vkst_steinmetz_march_ok

end LeanQbe.T.Examples.BRep.Proofs
