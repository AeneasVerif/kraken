/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
public import LeanQbe.T.Examples.Clipper2.Proofs.EngineArithMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.EngineMath: Machine-checked core Engine proofs and
  scanbeam-clamping proofs for `LeanQbe.T.Examples.Clipper2.Ref.Engine` (complemented by
  `EngineWindingMath` for sweep-wide cumulative winding invariants):
  1. `isValidAelOrderExact_complete` & `issue28_and_cx1_order_exact`: unconditional exact-X AEL
     ordering (zero `hzero`/`hs_ne` assumptions; resolves PolyClipping `#28` and CX-1).
  2. `NoAdjacentUnjoinedHotCollinear`, `deleteAndCheckJoin_preserves_noAdjacentHotCollinear`,
     and `swapAndCheckJoins_preserves_noAdjacentHotCollinear` (fixing CX-2, CX-3, CX-4, `#1085`).
  3. `areaTriangle2_eq_area2Spec`, `doSplitOpSign_exact` (fixing CX-7 2× scale bug), and
     `doSplitOp_z_prepopulate_matches_setZ` (`1c34056`).
  4. `OwnerAcyclic`, `getRealNodeAux_unfueled_of_acyclic`, `checkSplitOwnerComputable_sound`,
     and `issue1084_computable_cyclic_and_skipOwner` (`#1084`).
  5. `addNewIntersectNode_y_clamped` (unconditional scanbeam Y-clamping and reversal invariance).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

public section

/-! ## 1. Unconditional Exact-X `IsValidAelOrder` Completeness (`#28` & CX-1) -/

private theorem rat_add_sub_cancel_l (a b : Rat) : a + b - a = b := by
  rw [Rat.sub_eq_add_neg, Rat.add_comm a b, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem rat_sub_add_cancel_r (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem rat_add_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  rat_lt_trans hb ((Rat.lt_iff_sub_pos b (a + b)).mpr (by
    rw [Rat.add_comm a b, rat_add_sub_cancel_l]; exact ha))

private theorem rat_sub_sub_add (a b c : Rat) : (a - c) + (c - b) = a - b := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.add_assoc (-c) c (-b),
      Rat.neg_add_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]

private theorem rat_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem rat_mul_sub_l (c a b : Rat) : c * (a - b) = c * a - c * b := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_sub_mul_r (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.mul_comm, rat_mul_sub_l, Rat.mul_comm c a, Rat.mul_comm c b]

private theorem rat_eq_div_of_mul_eq {a b d : Rat} (hd : d ≠ 0) (h : a * d = b) : a = b / d := by
  rw [← h, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel d hd, Rat.mul_one]

private theorem rat_eq_of_sub_eq_zero {a b : Rat} (h : a - b = 0) : a = b := by
  rw [← rat_sub_add_cancel_r a b, h, Rat.zero_add]

private theorem rat_pos_of_sub_pos {a b : Rat} (ha : 0 < a) (hb : b < 0) : 0 < a - b := by
  have hnb : 0 < -b := by
    have h := (Rat.lt_iff_sub_pos b 0).mp hb
    rwa [Rat.sub_eq_add_neg, Rat.zero_add] at h
  rw [Rat.sub_eq_add_neg]; exact rat_add_pos ha hnb

private theorem rat_neg_pos_iff {x : Rat} : 0 < -x ↔ x < 0 := by
  rw [Rat.lt_iff_sub_pos x 0, Rat.sub_eq_add_neg, Rat.zero_add]

private theorem int_cancel_helper (p q r : Int) : (p + q) - (q - r) = r + p := by
  rw [Int.sub_eq_add_neg, Int.neg_sub, Int.sub_eq_add_neg, Int.add_comm r (-q),
      ← Int.add_assoc (p + q) (-q) r, Int.add_assoc p q (-q),
      Int.add_right_neg, Int.add_zero, Int.add_comm p r]

private theorem exactX_sub_from_cross2 (e : ActiveEdge) (pt : Point64)
    (hnh : e.top.y < e.bot.y) :
    (pt.x : Rat) - exactX e pt.y =
      (cross2 e.bot e.top pt : Rat) / ((e.bot.y - e.top.y : Int) : Rat) := by
  have hdy : (0 : Rat) < ((e.bot.y - e.top.y : Int) : Rat) :=
    Rat.intCast_pos.mpr (Int.sub_pos.mpr hnh)
  have hne := rat_ne_zero_of_pos hdy
  apply rat_eq_div_of_mul_eq hne
  unfold exactX; dsimp only
  rw [rat_sub_mul_r, Rat.add_mul, Rat.div_mul_cancel hne,
      ← Rat.intCast_mul e.bot.x, ← Rat.intCast_mul pt.x, ← Rat.intCast_add, ← Rat.intCast_sub]
  apply congrArg (Int.cast : Int → Rat)
  unfold cross2
  have hx : pt.x - e.bot.x = (pt.x - e.top.x) + (e.top.x - e.bot.x) :=
    (i_sub_add_sub pt.x e.bot.x e.top.x).symm
  have hy : e.bot.y - pt.y = (e.bot.y - e.top.y) - (pt.y - e.top.y) :=
    (i_sub_sub_cancel e.bot.y pt.y e.top.y).symm
  have hny : e.bot.y - e.top.y = -(e.top.y - e.bot.y) := (Int.neg_sub e.top.y e.bot.y).symm
  rw [← Int.sub_sub, ← Int.sub_mul pt.x e.bot.x, hx, hy, Int.add_mul,
      Int.mul_sub (e.top.x - e.bot.x) (e.bot.y - e.top.y), int_cancel_helper, hny,
      Int.mul_neg, Int.mul_comm (pt.x - e.top.x), ← Int.sub_eq_add_neg]

private theorem exactXQ_eq_exactX (e : ActiveEdge) (y : Int) :
    exactXQ e (y : Rat) = exactX e y := by
  unfold exactXQ exactX; dsimp only
  rw [Rat.intCast_mul, Rat.intCast_sub e.top.x e.bot.x, Rat.intCast_sub e.bot.y y]

private def edgeSlopeQ (e : ActiveEdge) : Rat :=
  ((e.top.x - e.bot.x : Int) : Rat) / ((e.bot.y - e.top.y : Int) : Rat)

private theorem exactXQ_at_bot (e : ActiveEdge) : exactXQ e (e.bot.y : Rat) = (e.bot.x : Rat) := by
  unfold exactXQ; dsimp only
  rw [Rat.sub_self, Rat.mul_zero, Rat.div_def, Rat.zero_mul, Rat.add_zero]

private theorem exactXQ_linear (e : ActiveEdge) (y0 y' : Rat) :
    exactXQ e y' = exactXQ e y0 + edgeSlopeQ e * (y0 - y') := by
  unfold exactXQ edgeSlopeQ; dsimp only
  have hy : (e.bot.y : Rat) - y' = ((e.bot.y : Rat) - y0) + (y0 - y') :=
    (rat_sub_sub_add (e.bot.y : Rat) y' y0).symm
  rw [Rat.div_def, Rat.div_def, Rat.div_def, hy, Rat.mul_add, Rat.add_mul, Rat.add_assoc]
  congr 1; congr 1
  rw [Rat.mul_assoc ((e.top.x - e.bot.x : Int) : Rat) (y0 - y'), Rat.mul_comm (y0 - y'),
      ← Rat.mul_assoc]

private theorem exactXQ_diff_linear (res newc : ActiveEdge) (y' : Rat) :
    exactXQ newc y' - exactXQ res y' =
      ((newc.bot.x : Rat) - exactX res newc.bot.y) +
      (edgeSlopeQ newc - edgeSlopeQ res) * ((newc.bot.y : Rat) - y') := by
  rw [exactXQ_linear newc (newc.bot.y : Rat) y', exactXQ_linear res (newc.bot.y : Rat) y',
      exactXQ_at_bot, exactXQ_eq_exactX, rat_sub_mul_r]
  let a := (newc.bot.x : Rat)
  let b := edgeSlopeQ newc * ((newc.bot.y : Rat) - y')
  let c := exactX res newc.bot.y
  let d := edgeSlopeQ res * ((newc.bot.y : Rat) - y')
  change (a + b) - (c + d) = (a - c) + (b - d)
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc a b, ← Rat.add_assoc b (-c) (-d),
      Rat.add_comm b (-c), Rat.add_assoc (-c) b (-d), ← Rat.add_assoc a (-c),
      ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]

private theorem rat_frac_sub {a b d1 d2 : Rat} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    a / d1 - b / d2 = (a * d2 - b * d1) / (d1 * d2) := by
  have h12 : d1 * d2 ≠ 0 := fun h => by
    have hm := congrArg (· * d2⁻¹) h
    rw [Rat.zero_mul, Rat.mul_assoc, Rat.mul_inv_cancel d2 hd2, Rat.mul_one] at hm
    exact hd1 hm
  apply rat_eq_div_of_mul_eq h12
  rw [rat_sub_mul_r, ← Rat.mul_assoc (a / d1) d1 d2, Rat.div_mul_cancel hd1,
      Rat.mul_comm d1 d2, ← Rat.mul_assoc (b / d2) d2 d1, Rat.div_mul_cancel hd2]

private theorem exactXQ_diff_at_shared_pt (res newc : ActiveEdge)
    (hr_dy : res.top.y < res.bot.y) (hr_top : res.top.y < newc.bot.y)
    (hn_dy : newc.top.y < newc.bot.y)
    (hcol : cross2 res.bot res.top newc.bot = 0) (y' : Rat) :
    exactXQ newc y' - exactXQ res y' =
      (((newc.bot.y : Rat) - y') * (-(cross2 res.top newc.bot newc.top : Rat))) /
      (((newc.bot.y - res.top.y : Int) : Rat) * ((newc.bot.y - newc.top.y : Int) : Rat)) := by
  have hdyR : ((res.bot.y - res.top.y : Int) : Rat) ≠ 0 :=
    rat_ne_zero_of_pos (Rat.intCast_pos.mpr (Int.sub_pos.mpr hr_dy))
  have hdyN : ((newc.bot.y - newc.top.y : Int) : Rat) ≠ 0 :=
    rat_ne_zero_of_pos (Rat.intCast_pos.mpr (Int.sub_pos.mpr hn_dy))
  have hdyRN : ((newc.bot.y - res.top.y : Int) : Rat) ≠ 0 :=
    rat_ne_zero_of_pos (Rat.intCast_pos.mpr (Int.sub_pos.mpr hr_top))
  have hx0 : (newc.bot.x : Rat) - exactX res newc.bot.y = 0 := by
    rw [exactX_sub_from_cross2 res newc.bot hr_dy, hcol, Rat.intCast_zero,
        Rat.div_def, Rat.zero_mul]
  have hslR : edgeSlopeQ res =
      ((res.top.x - newc.bot.x : Int) : Rat) / ((newc.bot.y - res.top.y : Int) : Rat) := by
    unfold edgeSlopeQ
    apply rat_eq_div_of_mul_eq hdyRN
    rw [Rat.div_def, Rat.mul_comm _ ((res.bot.y - res.top.y : Int) : Rat)⁻¹,
        Rat.mul_assoc, ← Rat.intCast_mul, Rat.mul_comm (_⁻¹), ← Rat.div_def]
    symm; apply rat_eq_div_of_mul_eq hdyR
    rw [← Rat.intCast_mul]; apply congrArg (Int.cast : Int → Rat)
    have h0 := hcol; unfold cross2 at h0
    have hny : res.bot.y - res.top.y = -(res.top.y - res.bot.y) :=
      (Int.neg_sub res.top.y res.bot.y).symm
    have hnx : res.top.x - newc.bot.x = -(newc.bot.x - res.top.x) :=
      (Int.neg_sub newc.bot.x res.top.x).symm
    rw [hnx, hny, Int.neg_mul_neg, Int.mul_comm (newc.bot.x - res.top.x)]
    exact (Int.eq_of_sub_eq_zero h0).symm
  rw [exactXQ_diff_linear, hx0, Rat.zero_add, hslR]
  unfold edgeSlopeQ
  rw [rat_frac_sub hdyN hdyRN,
      Rat.mul_comm ((newc.bot.y - newc.top.y : Int) : Rat) ((newc.bot.y - res.top.y : Int) : Rat),
      Rat.div_def, Rat.div_def, Rat.mul_comm _ ((newc.bot.y : Rat) - y'), Rat.mul_assoc]
  congr 1; congr 1
  rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_sub, ← Rat.intCast_neg]
  apply congrArg (Int.cast : Int → Rat)
  unfold cross2
  have h1 : res.top.x - newc.bot.x = -(newc.bot.x - res.top.x) :=
    (Int.neg_sub newc.bot.x res.top.x).symm
  have h2 : newc.bot.y - newc.top.y = -(newc.top.y - newc.bot.y) :=
    (Int.neg_sub newc.top.y newc.bot.y).symm
  rw [h1, h2, Int.neg_mul, Int.mul_neg, Int.neg_sub, Int.sub_neg,
      ← Int.sub_eq_add_neg, Int.mul_comm (newc.top.x - newc.bot.x)]

private theorem rat_two_eq : (2 : Rat) = 1 + 1 := Rat.intCast_add 1 1

private theorem rat_half_lt {d : Rat} (hd : 0 < d) : d / 2 < d := by
  rw [Rat.lt_iff_sub_pos]
  have hid : d - d / 2 = d / 2 := by
    apply rat_eq_div_of_mul_eq (by decide : (2 : Rat) ≠ 0)
    rw [rat_sub_mul_r, Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0),
        rat_two_eq, Rat.mul_add, Rat.mul_one, rat_add_sub_cancel_l]
  rw [hid, Rat.div_def]; exact Rat.mul_pos hd (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2))

private theorem rat_affine_limit_nonneg {c m yTop y : Rat} (hy : yTop < y)
    (hall : ∀ y' : Rat, yTop < y' → y' < y → 0 < c + m * (y - y')) : 0 ≤ c := by
  by_cases hle : 0 ≤ c
  · exact hle
  · exfalso
    have hc_neg : c < 0 := Rat.not_le.mp hle
    let c0 : Rat := -c
    have hc0_pos : 0 < c0 := rat_neg_pos_iff.mpr hc_neg
    let M : Rat := ratAbs m + 1
    have hM_pos : 0 < M :=
      rat_lt_of_le_of_lt (ratAbs_nonneg m)
        (by rw [Rat.lt_iff_sub_pos, rat_add_sub_cancel_l]; decide)
    have hM_ne := rat_ne_zero_of_pos hM_pos
    let d1 : Rat := (y - yTop) / 2
    let d2 : Rat := c0 / (2 * M)
    let δ : Rat := if d1 ≤ d2 then d1 else d2
    have hdy_pos : 0 < y - yTop := (Rat.lt_iff_sub_pos yTop y).mp hy
    have hd1_pos : 0 < d1 := by
      dsimp only [d1]; rw [Rat.div_def]
      exact Rat.mul_pos hdy_pos (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2))
    have hd2_pos : 0 < d2 := by
      dsimp only [d2]; rw [Rat.div_def]
      exact Rat.mul_pos hc0_pos (Rat.inv_pos.mpr (Rat.mul_pos (by decide : (0 : Rat) < 2) hM_pos))
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; by_cases h : d1 ≤ d2
      · rw [ite_eq_left h]; exact hd1_pos
      · rw [ite_eq_right h]; exact hd2_pos
    have hδ_le1 : δ ≤ d1 := by
      dsimp only [δ]; by_cases h : d1 ≤ d2
      · rw [ite_eq_left h]; exact Rat.le_refl
      · rw [ite_eq_right h]; exact Rat.le_of_lt (Rat.not_le.mp h)
    have hδ_le2 : δ ≤ d2 := by
      dsimp only [δ]; by_cases h : d1 ≤ d2
      · rw [ite_eq_left h]; exact h
      · rw [ite_eq_right h]; exact Rat.le_refl
    let y' : Rat := y - δ
    have hsub_δ : y - y' = δ := by
      dsimp only [y']; rw [Rat.sub_eq_add_neg y, rat_neg_sub, Rat.add_comm, rat_sub_add_cancel_r]
    have hy'_gt : yTop < y' := by
      have h1 : δ < y - yTop := rat_lt_of_le_of_lt hδ_le1 (rat_half_lt hdy_pos)
      rw [Rat.lt_iff_sub_pos] at h1 ⊢
      have heq : y' - yTop = (y - yTop) - δ := by
        dsimp only [y']
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            Rat.add_assoc, Rat.add_comm (-δ) (-yTop), ← Rat.add_assoc,
            ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]
      rwa [heq]
    have hy'_lt : y' < y := by
      rw [Rat.lt_iff_sub_pos, hsub_δ]; exact hδ_pos
    have hpos_at := hall y' hy'_gt hy'_lt
    rw [hsub_δ] at hpos_at
    have hm_le_M : m ≤ M := by
      have ha : m ≤ ratAbs m := (ratAbs_le_iff.mp (Rat.le_refl (a := ratAbs m))).2
      have ha1 : ratAbs m ≤ M := by
        dsimp only [M]; rw [Rat.le_iff_sub_nonneg, rat_add_sub_cancel_l]; decide
      exact Rat.le_trans ha ha1
    have hmul1 := rat_mul_le_mul_of_nonneg_right hm_le_M (Rat.le_of_lt hδ_pos)
    have hmul2 := rat_mul_le_mul_of_nonneg_left hδ_le2 (Rat.le_of_lt hM_pos)
    have hMd2 : M * d2 = c0 / 2 := by
      dsimp only [d2]
      have h2M_ne : (2 : Rat) * M ≠ 0 :=
        rat_ne_zero_of_pos (Rat.mul_pos (by decide : (0 : Rat) < 2) hM_pos)
      apply rat_eq_div_of_mul_eq (by decide : (2 : Rat) ≠ 0)
      calc M * (c0 / (2 * M)) * 2 = (c0 / (2 * M)) * (2 * M) := by
            rw [Rat.mul_comm M, Rat.mul_assoc, Rat.mul_comm M 2]
        _ = c0 := Rat.div_mul_cancel h2M_ne
    rw [hMd2] at hmul2
    have hmul_lt : m * δ < c0 :=
      rat_lt_of_le_of_lt (Rat.le_trans hmul1 hmul2) (rat_half_lt hc0_pos)
    have hsum_neg : c + m * δ < 0 := by
      have h := (Rat.lt_iff_sub_pos (m * δ) c0).mp hmul_lt
      dsimp only [c0] at h
      have heq : -c - m * δ = -(c + m * δ) := by rw [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [heq] at h
      exact rat_neg_pos_iff.mp h
    exact Rat.lt_irrefl (rat_lt_trans hpos_at hsum_neg)

private theorem exactXQ_affine_limit_le (res newc : ActiveEdge) (yTop : Rat)
    (hy_lo : yTop < (newc.bot.y : Rat))
    (hall : ∀ y' : Rat, yTop < y' → y' < (newc.bot.y : Rat) →
      exactXQ res y' < exactXQ newc y') :
    exactX res newc.bot.y ≤ (newc.bot.x : Rat) := by
  rw [Rat.le_iff_sub_nonneg]
  exact rat_affine_limit_nonneg hy_lo fun y' h1 h2 => by
    have h := (Rat.lt_iff_sub_pos _ _).mp (hall y' h1 h2)
    rwa [exactXQ_diff_linear] at h

private theorem exactXQ_affine_limit_ge (res newc : ActiveEdge) (yTop : Rat)
    (hy_lo : yTop < (newc.bot.y : Rat))
    (hall : ∀ y' : Rat, yTop < y' → y' < (newc.bot.y : Rat) →
      exactXQ newc y' < exactXQ res y') :
    (newc.bot.x : Rat) ≤ exactX res newc.bot.y := by
  rw [Rat.le_iff_sub_nonneg]
  apply rat_affine_limit_nonneg (m := edgeSlopeQ res - edgeSlopeQ newc) hy_lo
  intro y' h1 h2
  have h := (Rat.lt_iff_sub_pos _ _).mp (hall y' h1 h2)
  have hnd : exactXQ res y' - exactXQ newc y' =
      (exactX res newc.bot.y - (newc.bot.x : Rat)) +
      (edgeSlopeQ res - edgeSlopeQ newc) * ((newc.bot.y : Rat) - y') := by
    rw [← rat_neg_sub (exactXQ newc y'), exactXQ_diff_linear, Rat.neg_add, rat_neg_sub]
    congr 1
    rw [← Rat.neg_mul, rat_neg_sub]
  rwa [hnd] at h

private theorem rat_mid_bounds {a b : Rat} (h : a < b) :
    a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  have hd : 0 < b - a := (Rat.lt_iff_sub_pos a b).mp h
  have hd2 : 0 < (b - a) / 2 := by
    rw [Rat.div_def]; exact Rat.mul_pos hd (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2))
  have h2 := rat_two_eq
  have hl : (a + b) / 2 - a = (b - a) / 2 := by
    apply rat_eq_div_of_mul_eq (by decide : (2 : Rat) ≠ 0)
    rw [rat_sub_mul_r, Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0), h2, Rat.mul_add,
        Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc (a + b) (-a) (-a),
        Rat.add_comm a b, Rat.add_assoc b a (-a), Rat.add_neg_cancel, Rat.add_zero,
        ← Rat.sub_eq_add_neg]
  have hr : b - (a + b) / 2 = (b - a) / 2 := by
    apply rat_eq_div_of_mul_eq (by decide : (2 : Rat) ≠ 0)
    rw [rat_sub_mul_r, Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0), h2, Rat.mul_add,
        Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_comm (-a) (-b),
        Rat.add_assoc b b (-b + -a), ← Rat.add_assoc b (-b) (-a), Rat.add_neg_cancel,
        Rat.zero_add, ← Rat.sub_eq_add_neg]
  exact ⟨(Rat.lt_iff_sub_pos _ _).mpr (hl ▸ hd2), (Rat.lt_iff_sub_pos _ _).mpr (hr ▸ hd2)⟩

/--
  HEADLINE TRACK-A THEOREM 1 (`isValidAelOrderExact_complete`):
  Unconditional exact-X AEL ordering theorem with ZERO `hzero` and ZERO `hs_ne` assumptions
  (resolving PolyClipping `#28` AND CX-1 `test_p28_bypass`).
-/
theorem isValidAelOrderExact_complete
    (resident newcomer : ActiveFull)
    (hr_span : resident.top.y < newcomer.bot.y ∧ newcomer.bot.y ≤ resident.bot.y)
    (hn_nh : newcomer.top.y < newcomer.bot.y) :
    let y := newcomer.bot.y
    let yTop : Rat := (max resident.top.y newcomer.top.y : Int)
    (exactX resident.toEdge y < (newcomer.bot.x : Rat) →
      isValidAelOrderExact resident newcomer = true) ∧
    ((newcomer.bot.x : Rat) < exactX resident.toEdge y →
      isValidAelOrderExact resident newcomer = false) ∧
    (exactX resident.toEdge y = (newcomer.bot.x : Rat) →
      cross2 resident.top newcomer.bot newcomer.top ≠ 0 →
      (isValidAelOrderExact resident newcomer = true ↔
        ∀ y' : Rat, yTop ≤ y' → y' < (y : Rat) →
          exactXQ resident.toEdge y' < exactXQ newcomer.toEdge y')) ∧
    ((∀ y' : Rat, yTop < y' → y' < (y : Rat) →
        exactXQ resident.toEdge y' < exactXQ newcomer.toEdge y') →
      isValidAelOrderExact resident newcomer = true) ∧
    ((∀ y' : Rat, yTop < y' → y' < (y : Rat) →
        exactXQ newcomer.toEdge y' < exactXQ resident.toEdge y') →
      isValidAelOrderExact resident newcomer = false) := by
  dsimp only
  have hr_dy : resident.top.y < resident.bot.y := Int.lt_of_lt_of_le hr_span.1 hr_span.2
  have hnhR : resident.isHorizontal = false :=
    beq_false_of_ne (Int.ne_of_lt hr_dy)
  have hdyQ_pos : (0 : Rat) < ((resident.bot.y - resident.top.y : Int) : Rat) :=
    Rat.intCast_pos.mpr (Int.sub_pos.mpr hr_dy)
  have hdyQ_ne := rat_ne_zero_of_pos hdyQ_pos
  have hsub : (newcomer.bot.x : Rat) - exactX resident.toEdge newcomer.bot.y =
      (cross2 resident.bot resident.top newcomer.bot : Rat) /
      ((resident.bot.y - resident.top.y : Int) : Rat) :=
    exactX_sub_from_cross2 resident.toEdge newcomer.bot hr_dy
  have hs_pos_iff :
      exactX resident.toEdge newcomer.bot.y < (newcomer.bot.x : Rat) ↔
      cross2 resident.bot resident.top newcomer.bot > 0 := by
    rw [Rat.lt_iff_sub_pos, hsub]
    constructor
    · intro hpos
      have hm := Rat.mul_pos hpos hdyQ_pos
      rw [Rat.div_mul_cancel hdyQ_ne] at hm; exact Rat.intCast_pos.mp hm
    · intro hgt
      rw [Rat.div_def]; exact Rat.mul_pos (Rat.intCast_pos.mpr hgt) (Rat.inv_pos.mpr hdyQ_pos)
  have hs_neg_iff :
      (newcomer.bot.x : Rat) < exactX resident.toEdge newcomer.bot.y ↔
      cross2 resident.bot resident.top newcomer.bot < 0 := by
    rw [Rat.lt_iff_sub_pos]
    have heq : exactX resident.toEdge newcomer.bot.y - (newcomer.bot.x : Rat) =
        ((-cross2 resident.bot resident.top newcomer.bot : Int) : Rat) /
        ((resident.bot.y - resident.top.y : Int) : Rat) := by
      rw [← rat_neg_sub, hsub, Rat.intCast_neg, Rat.div_def, Rat.div_def, Rat.neg_mul]
    rw [heq]
    constructor
    · intro hpos
      have hm := Rat.mul_pos hpos hdyQ_pos
      rw [Rat.div_mul_cancel hdyQ_ne] at hm
      have hi := Int.neg_neg_of_pos (Rat.intCast_pos.mp hm)
      rwa [Int.neg_neg] at hi
    · intro hlt
      rw [Rat.div_def]
      exact Rat.mul_pos (Rat.intCast_pos.mpr (Int.neg_pos_of_neg hlt)) (Rat.inv_pos.mpr hdyQ_pos)
  have hs_zero_iff :
      exactX resident.toEdge newcomer.bot.y = (newcomer.bot.x : Rat) ↔
      cross2 resident.bot resident.top newcomer.bot = 0 := by
    constructor
    · intro heq
      have h0 : (cross2 resident.bot resident.top newcomer.bot : Rat) /
          ((resident.bot.y - resident.top.y : Int) : Rat) = 0 := by
        rw [← hsub, heq, Rat.sub_self]
      have hm := congrArg (· * ((resident.bot.y - resident.top.y : Int) : Rat)) h0
      rw [Rat.div_mul_cancel hdyQ_ne, Rat.zero_mul] at hm
      exact Rat.intCast_inj.mp hm
    · intro hz
      have h0 : (newcomer.bot.x : Rat) - exactX resident.toEdge newcomer.bot.y = 0 := by
        rw [hsub, hz, Rat.intCast_zero, Rat.div_def, Rat.zero_mul]
      exact (rat_eq_of_sub_eq_zero h0).symm
  have partA1 : exactX resident.toEdge newcomer.bot.y < (newcomer.bot.x : Rat) →
      isValidAelOrderExact resident newcomer = true := by
    intro hlt
    have hs := hs_pos_iff.mp hlt
    unfold isValidAelOrderExact; simp only [hnhR, Bool.not_false, ↓reduceIte]
    rw [crossProductSign64_exact]
    have hts : triSign (cross2 resident.bot resident.top newcomer.bot) = 1 := by
      unfold triSign; exact ite_eq_left hs
    rw [hts]; rfl
  have partA2 : (newcomer.bot.x : Rat) < exactX resident.toEdge newcomer.bot.y →
      isValidAelOrderExact resident newcomer = false := by
    intro hlt
    have hs := hs_neg_iff.mp hlt
    unfold isValidAelOrderExact; simp only [hnhR, Bool.not_false, ↓reduceIte]
    rw [crossProductSign64_exact]
    have hts : triSign (cross2 resident.bot resident.top newcomer.bot) = -1 := by
      unfold triSign
      rw [ite_eq_right (Int.not_lt.mpr (Int.le_of_lt hs)), ite_eq_left hs]
    rw [hts]; rfl
  have hslope_iff :
      exactX resident.toEdge newcomer.bot.y = (newcomer.bot.x : Rat) →
      ∀ y' : Rat, y' < (newcomer.bot.y : Rat) →
        (exactXQ resident.toEdge y' < exactXQ newcomer.toEdge y' ↔
          cross2 resident.top newcomer.bot newcomer.top < 0) := by
    intro heq y' hy'
    have hcol := hs_zero_iff.mp heq
    have hdiff : exactXQ newcomer.toEdge y' - exactXQ resident.toEdge y' =
        (((newcomer.bot.y : Rat) - y') * (-(cross2 resident.top newcomer.bot newcomer.top : Rat))) /
        (((newcomer.bot.y - resident.top.y : Int) : Rat) *
         ((newcomer.bot.y - newcomer.top.y : Int) : Rat)) :=
      exactXQ_diff_at_shared_pt resident.toEdge newcomer.toEdge hr_dy hr_span.1 hn_nh hcol y'
    have hd_pos : (0 : Rat) < ((newcomer.bot.y - resident.top.y : Int) : Rat) *
        ((newcomer.bot.y - newcomer.top.y : Int) : Rat) :=
      Rat.mul_pos (Rat.intCast_pos.mpr (Int.sub_pos.mpr hr_span.1))
                  (Rat.intCast_pos.mpr (Int.sub_pos.mpr hn_nh))
    have hd_ne := rat_ne_zero_of_pos hd_pos
    have hdy'_pos : 0 < (newcomer.bot.y : Rat) - y' := (Rat.lt_iff_sub_pos _ _).mp hy'
    rw [Rat.lt_iff_sub_pos, hdiff]
    constructor
    · intro hpos
      have hm := Rat.mul_pos hpos hd_pos
      rw [Rat.div_mul_cancel hd_ne] at hm
      by_cases hi : cross2 resident.top newcomer.bot newcomer.top < 0
      · exact hi
      · have hnn : (0 : Rat) ≤ (cross2 resident.top newcomer.bot newcomer.top : Rat) :=
          Rat.intCast_nonneg.mpr (Int.not_lt.mp hi)
        have hprod_nn : (0 : Rat) ≤ ((newcomer.bot.y : Rat) - y') *
            (cross2 resident.top newcomer.bot newcomer.top : Rat) :=
          Rat.mul_nonneg (Rat.le_of_lt hdy'_pos) hnn
        rw [Rat.mul_neg] at hm
        exact absurd (rat_neg_pos_iff.mp hm) (Rat.not_lt.mpr hprod_nn)
    · intro hlt
      rw [Rat.div_def, ← Rat.intCast_neg]
      exact Rat.mul_pos
        (Rat.mul_pos hdy'_pos (Rat.intCast_pos.mpr (Int.neg_pos_of_neg hlt)))
        (Rat.inv_pos.mpr hd_pos)
  have hyTop_lt : ((max resident.top.y newcomer.top.y : Int) : Rat) < (newcomer.bot.y : Rat) := by
    apply rat_intCast_lt
    exact Classical.byContradiction fun h =>
      i_not_le_max hr_span.1 hn_nh (Int.not_lt.mp h)
  have partB :
      exactX resident.toEdge newcomer.bot.y = (newcomer.bot.x : Rat) →
      cross2 resident.top newcomer.bot newcomer.top ≠ 0 →
      (isValidAelOrderExact resident newcomer = true ↔
        ∀ y' : Rat, ((max resident.top.y newcomer.top.y : Int) : Rat) ≤ y' →
          y' < (newcomer.bot.y : Rat) →
          exactXQ resident.toEdge y' < exactXQ newcomer.toEdge y') := by
    intro heq hi_ne
    have hcol := hs_zero_iff.mp heq
    have hval : isValidAelOrderExact resident newcomer =
        decide (cross2 resident.top newcomer.bot newcomer.top < 0) := by
      unfold isValidAelOrderExact; simp only [hnhR, Bool.not_false, ↓reduceIte]
      rw [crossProductSign64_exact, crossProductSign64_exact, hcol]
      have ht0 : (triSign 0 != 0) = false := rfl
      rw [ht0, ite_eq_right (d_false rfl)]
      by_cases hneg : cross2 resident.top newcomer.bot newcomer.top < 0
      · have hti : triSign (cross2 resident.top newcomer.bot newcomer.top) = -1 := by
          unfold triSign
          rw [ite_eq_right (Int.not_lt.mpr (Int.le_of_lt hneg)), ite_eq_left hneg]
        rw [hti, decide_eq_true hneg]; rfl
      · have hpos : cross2 resident.top newcomer.bot newcomer.top > 0 :=
          i_lt_of_le_ne (Int.not_lt.mp hneg) hi_ne.symm
        have hti : triSign (cross2 resident.top newcomer.bot newcomer.top) = 1 := by
          unfold triSign; exact ite_eq_left hpos
        rw [hti, decide_eq_false hneg]; rfl
    rw [hval, decide_eq_true_eq]
    exact ⟨fun hlt y' _ hy' => (hslope_iff heq y' hy').mpr hlt,
      fun hall => (hslope_iff heq _ hyTop_lt).mp (hall _ Rat.le_refl hyTop_lt)⟩
  have ⟨hmid_lo, hmid_hi⟩ := rat_mid_bounds hyTop_lt
  refine ⟨partA1, partA2, partB, ?_, ?_⟩
  · intro hall
    have hle := exactXQ_affine_limit_le resident.toEdge newcomer.toEdge _ hyTop_lt hall
    by_cases hlt : exactX resident.toEdge newcomer.bot.y < (newcomer.bot.x : Rat)
    · exact partA1 hlt
    · have heq : exactX resident.toEdge newcomer.bot.y = (newcomer.bot.x : Rat) :=
        Rat.le_antisymm hle (Rat.not_lt.mp hlt)
      have hi_lt : cross2 resident.top newcomer.bot newcomer.top < 0 :=
        (hslope_iff heq _ hmid_hi).mp (hall _ hmid_lo hmid_hi)
      exact (partB heq (Int.ne_of_lt hi_lt)).mpr fun y' _ hy' =>
        (hslope_iff heq y' hy').mpr hi_lt
  · intro hall
    have hge := exactXQ_affine_limit_ge resident.toEdge newcomer.toEdge _ hyTop_lt hall
    by_cases hlt : (newcomer.bot.x : Rat) < exactX resident.toEdge newcomer.bot.y
    · exact partA2 hlt
    · have heq : exactX resident.toEdge newcomer.bot.y = (newcomer.bot.x : Rat) :=
        Rat.le_antisymm (Rat.not_lt.mp hlt) hge
      have hgt := hall _ hmid_lo hmid_hi
      have hnot : ¬(exactXQ resident.toEdge _ < exactXQ newcomer.toEdge _) :=
        Rat.not_lt.mpr (Rat.le_of_lt hgt)
      have hi_ne : cross2 resident.top newcomer.bot newcomer.top ≠ 0 := fun hz => by
        let ym := (((max resident.top.y newcomer.top.y : Int) : Rat) + (newcomer.bot.y : Rat)) / 2
        have hdiff : exactXQ newcomer.toEdge ym - exactXQ resident.toEdge ym =
            (((newcomer.bot.y : Rat) - ym) *
              (-(cross2 resident.top newcomer.bot newcomer.top : Rat))) /
            (((newcomer.bot.y - resident.top.y : Int) : Rat) *
             ((newcomer.bot.y - newcomer.top.y : Int) : Rat)) :=
          exactXQ_diff_at_shared_pt resident.toEdge newcomer.toEdge
            hr_dy hr_span.1 hn_nh (hs_zero_iff.mp heq) ym
        rw [hz, Rat.intCast_zero, Rat.neg_zero, Rat.mul_zero, Rat.div_def, Rat.zero_mul] at hdiff
        exact absurd (rat_eq_of_sub_eq_zero hdiff) (Rat.ne_of_lt hgt)
      rw [Bool.eq_false_iff]; intro ht
      exact hnot ((partB heq hi_ne).mp ht _ (Rat.le_of_lt hmid_lo) hmid_hi)

/-- Concrete verification of PolyClipping `#28` and Carbon's CX-1 (`test_p28_bypass`). -/
theorem issue28_and_cx1_order_exact :
    let mkE (b t : Point64) : ActiveFull :=
      { bot := b, top := t, currX := b.x, windDx := 1, windCnt := 0, windCnt2 := 0,
        polytype := .subject, isOpen := false, isLeftBound := true, joinWith := .noJoin,
        outrec := none, isMaximaTop := false, localMinY := b.y, nextPt := t, prevPrevPt := b }
    let r28 := mkE ⟨6, 8, 0⟩ ⟨9, 1, 0⟩
    let n28 := mkE ⟨7, 5, 0⟩ ⟨8, 3, 0⟩
    let rCx1 := mkE ⟨0, 25, 0⟩ ⟨11, 0, 0⟩
    let nCx1 := mkE ⟨0, 24, 0⟩ ⟨1, 22, 0⟩
    crossProductSign64 r28.top n28.bot n28.top = 0 ∧
    isValidAelOrderExact r28 n28 = false ∧
    crossProductSign64 rCx1.top nCx1.bot nCx1.top = -1 ∧
    crossProductSign64 rCx1.bot rCx1.top nCx1.bot = -1 ∧
    isValidAelOrderExact rCx1 nCx1 = false := by
  decide

/-! ## 2. Universal Post-Delete & Post-Swap Join Preservation (CX-2, CX-3, CX-4, `#1085`) -/

/-- No two adjacent edges in `ael` are an unjoined hot closed collinear pair. -/
def NoAdjacentUnjoinedHotCollinear (ael : List ActiveFull) : Prop :=
  ∀ (k : Nat) (hk : k + 1 < ael.length),
    isUnjoinedHotCollinearPair ael[k] ael[k + 1] = false

private def adjClear : List ActiveFull → Prop
  | [] | [_] => True
  | a :: b :: rest => isUnjoinedHotCollinearPair a b = false ∧ adjClear (b :: rest)

private theorem noAdj_iff_adjClear (l : List ActiveFull) :
    NoAdjacentUnjoinedHotCollinear l ↔ adjClear l := by
  match l with
  | [] => exact ⟨fun _ => trivial, fun _ _ hk => nomatch hk⟩
  | [_] =>
    exact ⟨fun _ => trivial,
      fun _ k hk => absurd (Nat.lt_of_succ_lt_succ hk) (Nat.not_lt_zero k)⟩
  | a :: b :: rest =>
    dsimp only [adjClear]
    rw [← noAdj_iff_adjClear (b :: rest)]
    unfold NoAdjacentUnjoinedHotCollinear
    constructor
    · intro h
      refine ⟨h 0 (Nat.succ_lt_succ (Nat.zero_lt_succ rest.length)), fun k hk => ?_⟩
      exact h (k + 1) (Nat.succ_lt_succ hk)
    · rintro ⟨h0, htail⟩ k hk
      cases k with
      | zero => exact h0
      | succ k' => exact htail k' (Nat.lt_of_succ_lt_succ hk)

private theorem adjClear_split (L : List ActiveFull) (a : ActiveFull) (R : List ActiveFull) :
    adjClear (L ++ a :: R) ↔ adjClear (L ++ [a]) ∧ adjClear (a :: R) := by
  match L with
  | [] => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | [x] =>
    dsimp only [List.cons_append, List.nil_append, adjClear]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, trivial⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  | x :: y :: xs =>
    have ih := adjClear_split (y :: xs) a R
    dsimp only [List.cons_append, adjClear] at ih ⊢
    rw [ih]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

private theorem unjoined_false_of_not_hot_r (a b : ActiveFull) (h : ¬(b.isHot = true)) :
    isUnjoinedHotCollinearPair a b = false := by
  unfold isUnjoinedHotCollinearPair
  rw [Bool.eq_false_iff.mpr h, Bool.and_false]; simp

private theorem unjoined_false_of_not_hot_l (a b : ActiveFull) (h : ¬(a.isHot = true)) :
    isUnjoinedHotCollinearPair a b = false := by
  unfold isUnjoinedHotCollinearPair
  rw [Bool.eq_false_iff.mpr h]; simp

private theorem adjClear_replace_last (L : List ActiveFull) {l l' : ActiveFull}
    (h : l'.isHot = true → l' = l) (hL : adjClear (L ++ [l])) : adjClear (L ++ [l']) := by
  match L with
  | [] => trivial
  | [x] =>
    dsimp only [List.cons_append, List.nil_append, adjClear] at hL ⊢
    refine ⟨?_, trivial⟩
    by_cases hh : l'.isHot = true
    · rw [h hh]; exact hL.1
    · exact unjoined_false_of_not_hot_r x l' hh
  | x :: y :: xs =>
    dsimp only [List.cons_append, adjClear] at hL ⊢
    exact ⟨hL.1, adjClear_replace_last (y :: xs) h hL.2⟩

private theorem adjClear_replace_head (R : List ActiveFull) {r r' : ActiveFull}
    (h : r'.isHot = true → r' = r) (hR : adjClear (r :: R)) : adjClear (r' :: R) := by
  cases R with
  | nil => trivial
  | cons y ys =>
    dsimp only [adjClear] at hR ⊢
    refine ⟨?_, hR.2⟩
    by_cases hh : r'.isHot = true
    · rw [h hh]; exact hR.1
    · exact unjoined_false_of_not_hot_l r' y hh

private theorem joinAdjacentPair_clears (a b : ActiveFull) :
    let (a', b') := joinAdjacentPair a b
    isUnjoinedHotCollinearPair a' b' = false ∧
    (a'.isHot = true → a' = a) ∧ (b'.isHot = true → b' = b) := by
  unfold joinAdjacentPair
  by_cases h : isUnjoinedHotCollinearPair a b = true
  · simp only [h, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · unfold isUnjoinedHotCollinearPair ActiveFull.isHot; rfl
    · intro hh; unfold ActiveFull.isHot at hh; exact absurd hh (d_false rfl)
    · intro hh; unfold ActiveFull.isHot at hh; exact absurd hh (d_false rfl)
  · rw [ite_eq_right h]; exact ⟨Bool.eq_false_iff.mpr h, fun _ => rfl, fun _ => rfl⟩

/--
  Post-delete join preservation (`DoMaxima` & `DoHorizontal`, CX-2 & CX-3):
  Whenever `pre` and `post` individually satisfy `NoAdjacentUnjoinedHotCollinear`,
  `deleteAndCheckJoin pre post` satisfies `NoAdjacentUnjoinedHotCollinear` unconditionally!
-/
theorem deleteAndCheckJoin_preserves_noAdjacentHotCollinear
    (pre post : List ActiveFull)
    (hpre : NoAdjacentUnjoinedHotCollinear pre)
    (hpost : NoAdjacentUnjoinedHotCollinear post) :
    NoAdjacentUnjoinedHotCollinear (deleteAndCheckJoin pre post) := by
  unfold deleteAndCheckJoin
  cases hpr : pre.reverse with
  | nil => exact hpost
  | cons l revInit =>
    cases post with
    | nil => exact hpre
    | cons r rRest =>
      dsimp only
      have hpre_eq : pre = revInit.reverse ++ [l] := by
        rw [← List.reverse_reverse pre, hpr, List.reverse_cons]
      have hj := joinAdjacentPair_clears l r
      generalize joinAdjacentPair l r = pr at hj ⊢
      rcases pr with ⟨l', r'⟩
      rw [noAdj_iff_adjClear, adjClear_split]
      have hpre_c := hpre_eq ▸ (noAdj_iff_adjClear pre).mp hpre
      have hpost_c := (noAdj_iff_adjClear (r :: rRest)).mp hpost
      exact ⟨adjClear_replace_last revInit.reverse hj.2.1 hpre_c,
             hj.1, adjClear_replace_head rRest hj.2.2 hpost_c⟩

/--
  Post-swap join preservation (`UpdateEdgeIntoAEL` & `ProcessIntersectList`, CX-4):
  Whenever `pre` and `post` satisfy `NoAdjacentUnjoinedHotCollinear`,
  `swapAndCheckJoins pre e1 e2 post` satisfies `NoAdjacentUnjoinedHotCollinear` unconditionally!
-/
theorem swapAndCheckJoins_preserves_noAdjacentHotCollinear
    (pre post : List ActiveFull) (e1 e2 : ActiveFull)
    (hpre : NoAdjacentUnjoinedHotCollinear pre)
    (hpost : NoAdjacentUnjoinedHotCollinear post) :
    NoAdjacentUnjoinedHotCollinear (swapAndCheckJoins pre e1 e2 post) := by
  unfold swapAndCheckJoins
  have hmid := joinAdjacentPair_clears e2 e1
  generalize joinAdjacentPair e2 e1 = pm at hmid ⊢
  rcases pm with ⟨e2a, e1a⟩
  let resL := match pre.reverse with
    | [] => ([], e2a)
    | l :: revInit =>
      let x := joinAdjacentPair l e2a
      (revInit.reverse ++ [x.1], x.2)
  let resR := match post with
    | [] => (e1a, [])
    | r :: rRest =>
      let x := joinAdjacentPair e1a r
      (x.1, x.2 :: rRest)
  have hL : adjClear (resL.1 ++ [resL.2]) ∧ (resL.2.isHot = true → resL.2 = e2a) := by
    dsimp only [resL]
    cases hpr : pre.reverse with
    | nil => exact ⟨trivial, fun _ => rfl⟩
    | cons l revInit =>
      dsimp only
      have hpre_eq : pre = revInit.reverse ++ [l] := by
        rw [← List.reverse_reverse pre, hpr, List.reverse_cons]
      have hj := joinAdjacentPair_clears l e2a
      generalize joinAdjacentPair l e2a = pl at hj ⊢
      rcases pl with ⟨l', e2'⟩
      have h1 : (revInit.reverse ++ [l']) ++ [e2'] = revInit.reverse ++ l' :: [e2'] :=
        List.append_assoc revInit.reverse [l'] [e2']
      dsimp only; rw [h1, adjClear_split]
      have hpre_c := hpre_eq ▸ (noAdj_iff_adjClear pre).mp hpre
      exact ⟨⟨adjClear_replace_last revInit.reverse hj.2.1 hpre_c, hj.1, trivial⟩, hj.2.2⟩
  have hR : adjClear (resR.1 :: resR.2) ∧ (resR.1.isHot = true → resR.1 = e1a) := by
    dsimp only [resR]
    cases post with
    | nil => exact ⟨trivial, fun _ => rfl⟩
    | cons r rRest =>
      dsimp only
      have hj := joinAdjacentPair_clears e1a r
      generalize joinAdjacentPair e1a r = pr at hj ⊢
      rcases pr with ⟨e1', r'⟩
      have hpost_c := (noAdj_iff_adjClear (r :: rRest)).mp hpost
      exact ⟨⟨hj.1, adjClear_replace_head rRest hj.2.2 hpost_c⟩, hj.2.1⟩
  have hjoin_mid : isUnjoinedHotCollinearPair resL.2 resR.1 = false := by
    by_cases h1 : resL.2.isHot = true
    · by_cases h2 : resR.1.isHot = true
      · rw [hL.2 h1, hR.2 h2]; exact hmid.1
      · exact unjoined_false_of_not_hot_r _ _ h2
    · exact unjoined_false_of_not_hot_l _ _ h1
  change NoAdjacentUnjoinedHotCollinear (resL.1 ++ resL.2 :: resR.1 :: resR.2)
  rw [noAdj_iff_adjClear, adjClear_split]
  exact ⟨hL.1, hjoin_mid, hR.1⟩

/-! ## 3. `DoSplitOp` Exact Sign Test (`037c463`, CX-7) & Z Pre-Population (`1c34056`) -/

/-- Exact factor-of-2 identity proving `areaTriangle2` is 2× signed area (`AreaTriangle`). -/
theorem areaTriangle2_eq_area2Spec (a b c : Point64) :
    areaTriangle2 a b c = area2Spec #[a, b, c] := by
  unfold areaTriangle2 area2Spec
  simp only [Array.size, List.length_cons, List.length_nil]
  change (c.y + a.y) * (c.x - a.x) + (a.y + b.y) * (a.x - b.x) + (b.y + c.y) * (b.x - c.x) =
         0 + (c.y + a.y) * (c.x - a.x) + (a.y + b.y) * (a.x - b.x) + (b.y + c.y) * (b.x - c.x)
  rw [Int.zero_add]

/--
  HEADLINE TRACK-A THEOREM 3a (`doSplitOpSign_exact`, commit `037c463` fixing CX-7):
  Exact orientation-reversal detection immune to the 2× `AreaTriangle` scale factor, plus
  concrete CX-7 witness (`areaRem = 10, areaTri = -4, area1 = 6, area2 = -8`).
-/
theorem doSplitOpSign_exact (areaRem areaTri : Rat)
    (h1ne : areaRem + areaTri ≠ 0) (htne : areaTri ≠ 0) :
    let area1 := areaRem + areaTri
    let area2 := 2 * areaTri
    (doSplitOpIsTwist area1 area2 = true ↔ (areaTri > 0 ↔ area1 < 0)) ∧
    (doSplitOpIsTwist area1 area2 = true →
      (area1 > 0 → areaRem > 0) ∧ (area1 < 0 → areaRem < 0) ∧
      ratAbs areaRem = ratAbs area1 + ratAbs areaTri ∧
      ratAbs areaTri < ratAbs areaRem) ∧
    (doSplitOpIsTwistBuggyOrig 6 (-8) = false ∧ doSplitOpIsTwist 6 (-8) = true) := by
  dsimp only
  have h2pos : 2 * areaTri > 0 ↔ areaTri > 0 := by
    constructor
    · intro h
      by_cases ht : areaTri > 0
      · exact ht
      · have h2le := rat_mul_le_mul_of_nonneg_left (Rat.not_lt.mp ht) (by decide : (0 : Rat) ≤ 2)
        rw [Rat.mul_zero] at h2le
        exact absurd h (Rat.not_lt.mpr h2le)
    · exact Rat.mul_pos (by decide : (0 : Rat) < 2)
  have h1tri : areaRem + areaTri > 0 ∨ areaRem + areaTri < 0 := by
    by_cases hp : areaRem + areaTri > 0
    · exact Or.inl hp
    · by_cases hn : areaRem + areaTri < 0
      · exact Or.inr hn
      · exact absurd (Rat.le_antisymm (Rat.not_lt.mp hp) (Rat.not_lt.mp hn)) h1ne
  have httri : areaTri > 0 ∨ areaTri < 0 := by
    by_cases hp : areaTri > 0
    · exact Or.inl hp
    · by_cases hn : areaTri < 0
      · exact Or.inr hn
      · exact absurd (Rat.le_antisymm (Rat.not_lt.mp hp) (Rat.not_lt.mp hn)) htne
  have hiff : doSplitOpIsTwist (areaRem + areaTri) (2 * areaTri) = true ↔
      (areaTri > 0 ↔ areaRem + areaTri < 0) := by
    unfold doSplitOpIsTwist
    rcases h1tri with h1p | h1n <;> rcases httri with htp | htn
    · simp [h1p, h2pos.mpr htp, htp, Rat.not_lt.mpr (Rat.le_of_lt h1p)]
    · have h2np : ¬(2 * areaTri > 0) := fun h => Rat.not_lt.mpr (Rat.le_of_lt htn) (h2pos.mp h)
      simp [h1p, h2np, Rat.not_lt.mpr (Rat.le_of_lt htn), Rat.not_lt.mpr (Rat.le_of_lt h1p)]
    · simp [Rat.not_lt.mpr (Rat.le_of_lt h1n), h2pos.mpr htp, htp, h1n]
    · have h2np : ¬(2 * areaTri > 0) := fun h => Rat.not_lt.mpr (Rat.le_of_lt htn) (h2pos.mp h)
      simp [Rat.not_lt.mpr (Rat.le_of_lt h1n), h2np, Rat.not_lt.mpr (Rat.le_of_lt htn), h1n]
  refine ⟨hiff, ?_, by decide⟩
  intro htw
  have hrev := hiff.mp htw
  have hrem_id : (areaRem + areaTri) - areaTri = areaRem := by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  rcases h1tri with h1p | h1n
  · have htn : areaTri < 0 :=
      httri.elim (fun htp => absurd (hrev.mp htp) (Rat.not_lt.mpr (Rat.le_of_lt h1p))) id
    have hrem_p : areaRem > 0 := hrem_id ▸ rat_pos_of_sub_pos h1p htn
    refine ⟨fun _ => hrem_p, fun h => absurd h (Rat.not_lt.mpr (Rat.le_of_lt h1p)), ?_, ?_⟩
    · rw [ratAbs_of_nonneg (Rat.le_of_lt hrem_p), ratAbs_of_nonneg (Rat.le_of_lt h1p),
          ratAbs_of_neg htn, ← Rat.sub_eq_add_neg, hrem_id]
    · rw [ratAbs_of_nonneg (Rat.le_of_lt hrem_p), ratAbs_of_neg htn, Rat.lt_iff_sub_pos,
          Rat.sub_eq_add_neg, Rat.neg_neg]; exact h1p
  · have htp : areaTri > 0 := hrev.mpr h1n
    have hn1_pos : 0 < -(areaRem + areaTri) := rat_neg_pos_iff.mpr h1n
    have hneg_rem : -areaRem = -(areaRem + areaTri) + areaTri := by
      have h1 : -((areaRem + areaTri) - areaTri) = -(areaRem + areaTri) + areaTri := by
        rw [rat_neg_sub, Rat.sub_eq_add_neg, Rat.add_comm]
      rwa [hrem_id] at h1
    have hrem_n : areaRem < 0 :=
      rat_neg_pos_iff.mp (hneg_rem ▸ rat_add_pos hn1_pos htp)
    refine ⟨fun h => absurd h (Rat.not_lt.mpr (Rat.le_of_lt h1n)), fun _ => hrem_n, ?_, ?_⟩
    · rw [ratAbs_of_neg hrem_n, ratAbs_of_neg h1n, ratAbs_of_nonneg (Rat.le_of_lt htp), hneg_rem]
    · rw [ratAbs_of_neg hrem_n, ratAbs_of_nonneg (Rat.le_of_lt htp), Rat.lt_iff_sub_pos,
          hneg_rem, Rat.add_comm, rat_add_sub_cancel_l]; exact hn1_pos

/--
  HEADLINE TRACK-A THEOREM 3b (`doSplitOp_z_prepopulate_matches_setZ`, commit `1c34056`):
  `doSplitOpPrepareZ` matches `setZPrepare` (Subject-first) identically on all 4 endpoints.
-/
theorem doSplitOp_z_prepopulate_matches_setZ
    (defaultZ : Int) (p1 p2 p3 p4 ipRaw : Point64)
    (cb : Point64 → Point64 → Point64 → Point64 → Point64 → Point64) :
    doSplitOpPrepareZ defaultZ p1 p2 p3 p4 ipRaw =
      setZPrepare defaultZ .subject p1 p2 p3 p4 ipRaw ∧
    (let (b1, t1, b2, t2, ipPre) := doSplitOpPrepareZ defaultZ p1 p2 p3 p4 ipRaw
     ipPre.x = ipRaw.x ∧ ipPre.y = ipRaw.y ∧
     (ipRaw.eq2D p1 = true → ipPre.z = p1.z) ∧
     (ipRaw.eq2D p1 = false → ipRaw.eq2D p2 = true → ipPre.z = p2.z) ∧
     (ipRaw.eq2D p1 = false → ipRaw.eq2D p2 = false → ipRaw.eq2D p3 = true → ipPre.z = p3.z) ∧
     (ipRaw.eq2D p1 = false → ipRaw.eq2D p2 = false → ipRaw.eq2D p3 = false →
       ipRaw.eq2D p4 = true → ipPre.z = p4.z) ∧
     (ipRaw.eq2D p1 = false → ipRaw.eq2D p2 = false → ipRaw.eq2D p3 = false →
       ipRaw.eq2D p4 = false → ipPre.z = defaultZ) ∧
     cb b1 t1 b2 t2 ipPre =
       (let (sb1, st1, sb2, st2, sip) := setZPrepare defaultZ .subject p1 p2 p3 p4 ipRaw
        cb sb1 st1 sb2 st2 sip)) ∧
    setZPrepare defaultZ .clip p3 p4 p1 p2 ipRaw =
      setZPrepare defaultZ .subject p1 p2 p3 p4 ipRaw := by
  refine ⟨rfl, ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩, rfl⟩
  · intro h1; simp [h1]
  · intro h1 h2; simp [h1, h2]
  · intro h1 h2 h3; simp [h1, h2, h3]
  · intro h1 h2 h3 h4; simp [h1, h2, h3, h4]
  · intro h1 h2 h3 h4; simp [h1, h2, h3, h4]

/-! ## 4. Computable `CheckSplitOwner` (`#1084`) & Acyclic `OutRec` Owner Forest -/

private theorem getRealNodeAux_sound (nodes : Array SplitNode) :
    ∀ steps idx r, getRealNodeAux nodes steps idx = some r →
      ∃ hlt : r < nodes.size, nodes[r].hasPts = true := by
  intro steps
  induction steps with
  | zero => intro _ _ h; nomatch h
  | succ k ih =>
    intro idx r h
    unfold getRealNodeAux at h
    split at h
    · next hlt =>
      split at h
      · next hpts => injection h with hr; subst hr; exact ⟨hlt, hpts⟩
      · cases ho : nodes[idx].owner with
        | none => rw [ho] at h; nomatch h
        | some o => rw [ho] at h; exact ih o r h
    · nomatch h

/-- Well-founded acyclicity invariant on `OutRec` `owner` links via strictly decreasing `rank`. -/
def OwnerAcyclic (nodes : Array SplitNode) : Prop :=
  ∃ rank : Nat → Nat, ∀ (i : Nat) (hi : i < nodes.size),
    match nodes[i].owner with
    | none => True
    | some o => rank o < rank i ∧ (o < nodes.size → rank o < nodes.size)

/-- Under `OwnerAcyclic` (bounded ranks `< nodes.size`), `getRealNodeAux` is fuel-independent. -/
theorem getRealNodeAux_unfueled_of_acyclic (nodes : Array SplitNode)
    (rank : Nat → Nat)
    (hdec : ∀ (i : Nat) (hi : i < nodes.size),
      match nodes[i].owner with | none => True | some o => rank o < rank i) :
    ∀ (steps : Nat) (idx : Nat), rank idx < steps →
      ∀ extra : Nat, getRealNodeAux nodes (steps + extra) idx = getRealNodeAux nodes steps idx := by
  intro steps
  induction steps with
  | zero => intro _ h; nomatch h
  | succ k ih =>
    intro idx hrank extra
    rw [Nat.succ_add]; unfold getRealNodeAux
    split
    · next hlt =>
      split
      · rfl
      · have hd := hdec idx hlt
        cases ho : nodes[idx].owner with
        | none => rfl
        | some o =>
          rw [ho] at hd
          exact ih o (Nat.lt_of_lt_of_le hd (Nat.le_of_lt_succ hrank)) extra
    · rfl

/--
  Soundness of computable iterative `CheckSplitOwner` (`clipper.engine.cpp:4025-4128`,
  including `skipOwner` / `isDisposed` filtering and visited-set cycle guard).
-/
theorem checkSplitOwnerComputable_sound (nodes : Array SplitNode) (target : Nat)
    (skipOwner : Option Nat) (contains : Nat → Nat → Bool) (worklist : List Nat) (found : Nat)
    (hres : checkSplitOwnerComputable nodes target skipOwner contains worklist = some found) :
    ∃ hlt : found < nodes.size,
      found ≠ target ∧
      !(nodes[found].isDisposed && skipOwner == some found) = true ∧
      nodes[found].hasPts = true ∧
      contains target found = true := by
  let FrameValid : SplitFrame → Prop
    | .scan _ => True
    | .checkReal _ => True
    | .checkContains r =>
      ∃ hlt : r < nodes.size,
        r ≠ target ∧
        !(nodes[r].isDisposed && skipOwner == some r) = true ∧
        nodes[r].hasPts = true
  have hloop : ∀ (fuel : Nat) (stack : List SplitFrame) (vis : Array Bool),
      (∀ f ∈ stack, FrameValid f) →
      checkSplitOwnerLoop nodes target skipOwner contains fuel stack vis = some found →
      ∃ hlt : found < nodes.size,
        found ≠ target ∧
        !(nodes[found].isDisposed && skipOwner == some found) = true ∧
        nodes[found].hasPts = true ∧
        contains target found = true := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ h; nomatch h
    | succ f ih =>
      intro stack vis hst h
      cases stack with
      | nil => nomatch h
      | cons fr rest =>
        have hrest : ∀ x ∈ rest, FrameValid x := fun x hx => hst x (List.mem_cons_of_mem _ hx)
        have hfr : FrameValid fr := hst fr (List.mem_cons_self ..)
        unfold checkSplitOwnerLoop at h
        cases fr with
        | scan wl =>
          cases wl with
          | nil => exact ih rest vis hrest h
          | cons s rs =>
            dsimp only at h
            split at h
            · split at h
              · exact ih (.scan rs :: rest) vis
                  (fun x hx => by cases hx with | head => trivial | tail _ hm => exact hrest _ hm) h
              · apply ih _ _ _ h
                intro x hx
                split at hx
                · cases hx with
                  | head => trivial
                  | tail _ h1 => cases h1 with
                    | head => trivial
                    | tail _ h2 => cases h2 with
                      | head => trivial
                      | tail _ h3 => exact hrest x h3
                · cases hx with
                  | head => trivial
                  | tail _ h1 => cases h1 with
                    | head => trivial
                    | tail _ h2 => exact hrest x h2
            · exact ih (.scan rs :: rest) vis
                (fun x hx => by cases hx with | head => trivial | tail _ hm => exact hrest _ hm) h
        | checkReal s =>
          dsimp only at h
          cases hreal : getRealNodeAux nodes nodes.size s with
          | none => rw [hreal] at h; exact ih rest vis hrest h
          | some realS =>
            rw [hreal] at h
            have ⟨hlt, hpts⟩ := getRealNodeAux_sound nodes nodes.size s realS hreal
            simp only [hlt, ↓reduceDIte] at h
            split at h
            · exact ih rest vis hrest h
            · next hok =>
              have hne : realS ≠ target := fun heq => hok (by simp [heq])
              have hnskip : !(nodes[realS].isDisposed && skipOwner == some realS) = true := by
                by_cases hs : (nodes[realS].isDisposed && skipOwner == some realS) = true
                · exact absurd (by simp [hs]) hok
                · rw [Bool.eq_false_iff.mpr hs]; rfl
              apply ih _ _ _ h
              intro x hx
              split at hx
              · cases hx with
                | head => trivial
                | tail _ h1 => cases h1 with
                  | head => exact ⟨hlt, hne, hnskip, hpts⟩
                  | tail _ h2 => exact hrest x h2
              · cases hx with
                | head => exact ⟨hlt, hne, hnskip, hpts⟩
                | tail _ h1 => exact hrest x h1
        | checkContains realS =>
          dsimp only at h
          split at h
          · next hc =>
            injection h with hf; subst hf
            rcases hfr with ⟨hlt, hne, hnskip, hpts⟩
            exact ⟨hlt, hne, hnskip, hpts, hc⟩
          · exact ih rest vis hrest h
  unfold checkSplitOwnerComputable at hres
  exact hloop _ [.scan worklist] _
    (fun f hf => by cases hf with | head => trivial | tail _ hm => nomatch hm) hres

/-- Concrete computable `#1084` cyclic `splits` + `skipOwner` check (0 axioms, kernel `decide`). -/
theorem issue1084_computable_cyclic_and_skipOwner :
    let nodes : Array SplitNode := #[
      ⟨false, false, none, [1]⟩,
      ⟨false, false, none, [0, 2, 3]⟩,
      ⟨true,  true,  none, []⟩,
      ⟨true,  false, none, []⟩,
      ⟨true,  false, none, []⟩
    ]
    checkSplitOwnerComputable nodes 4 (some 2) (fun _ s => s == 2 || s == 3) [0] = some 3 := by
  decide

/-! ## 5. Scanbeam Y-Clamping (`AddNewIntersectNode`) (Track B) -/

private theorem engClampInt_bounds (v lo hi : Int) (h : lo ≤ hi) :
    lo ≤ engClampInt v lo hi ∧ engClampInt v lo hi ≤ hi := by
  unfold engClampInt
  by_cases h1 : v < lo
  · rw [ite_eq_left h1]; exact ⟨Int.le_refl lo, h⟩
  · rw [ite_eq_right h1]
    by_cases h2 : v > hi
    · rw [ite_eq_left h2]; exact ⟨h, Int.le_refl hi⟩
    · rw [ite_eq_right h2]; exact ⟨Int.not_lt.mp h1, Int.not_lt.mp h2⟩

/--
  HEADLINE TRACK-B THEOREM 5 (`AddNewIntersectNode` Unconditional Scanbeam Y-Clamping):
  For ANY `rn`, ANY projection `closestPt`, ANY edges `e1, e2`, and ANY scanbeam `[topY, botY]`
  (`topY ≤ botY`), `addNewIntersectNode` produces `ip` satisfying `topY ≤ ip.y ∧ ip.y ≤ botY`
  unconditionally, AND `getLineIntersectPtExact` is invariant under simultaneous segment reversal.
-/
theorem addNewIntersectNode_y_clamped
    (rn : Rat → Rat) (closestPt : Point64 → Point64 → Point64 → Point64)
    (e1 e2 : ActiveEdge) (botY topY : Int) (hbeam : topY ≤ botY) :
    let ip := addNewIntersectNode rn closestPt e1 e2 botY topY
    topY ≤ ip.y ∧ ip.y ≤ botY ∧
    getLineIntersectPtExact e1.bot e1.top e2.bot e2.top =
      getLineIntersectPtExact e1.top e1.bot e2.top e2.bot := by
  have hy_bounds :
      topY ≤ (addNewIntersectNode rn closestPt e1 e2 botY topY).y ∧
      (addNewIntersectNode rn closestPt e1 e2 botY topY).y ≤ botY := by
    unfold addNewIntersectNode; dsimp only
    cases hget : getLineIntersectPtExact e1.bot e1.top e2.bot e2.top with
    | none =>
      dsimp only
      have hnc : (decide (topY > botY) || decide (topY < topY)) = false := by
        rw [decide_eq_false (Int.not_lt.mpr hbeam), decide_eq_false (Int.lt_irrefl topY)]; rfl
      rw [hnc]; exact ⟨Int.le_refl topY, hbeam⟩
    | some p =>
      dsimp only
      by_cases hc : (p.y > botY || p.y < topY) = true
      · rw [ite_eq_left hc]
        by_cases hd : (ratAbs (getDxIEEE rn e1.bot e1.top) > (100 : Rat) ||
            ratAbs (getDxIEEE rn e2.bot e2.top) > (100 : Rat)) = true
        · rw [ite_eq_left hd]; exact engClampInt_bounds _ topY botY hbeam
        · rw [ite_eq_right hd]; dsimp only
          by_cases hlt : p.y < topY
          · rw [ite_eq_left hlt]; exact ⟨Int.le_refl topY, hbeam⟩
          · rw [ite_eq_right hlt]; exact ⟨hbeam, Int.le_refl botY⟩
      · rw [ite_eq_right hc]
        have h1 : ¬(p.y > botY) := fun h => hc (by simp [h])
        have h2 : ¬(p.y < topY) := fun h => hc (by simp [h])
        exact ⟨Int.not_lt.mp h2, Int.not_lt.mp h1⟩
  refine ⟨hy_bounds.1, hy_bounds.2, ?_⟩
  unfold getLineIntersectPtExact
  have h1 := canonicalizeSeg_swap_2d e1.bot e1.top
  have h2 := canonicalizeSeg_swap_2d e2.bot e2.top
  generalize canonicalizeSeg e1.bot e1.top = c1 at h1 ⊢
  generalize canonicalizeSeg e1.top e1.bot = c1' at h1 ⊢
  generalize canonicalizeSeg e2.bot e2.top = c2 at h2 ⊢
  generalize canonicalizeSeg e2.top e2.bot = c2' at h2 ⊢
  rcases c1 with ⟨_, _⟩; rcases c1' with ⟨_, _⟩; rcases c2 with ⟨_, _⟩; rcases c2' with ⟨_, _⟩
  dsimp only at h1 h2 ⊢; rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]

end

end LeanQbe.T.Examples.Clipper2.Proofs
