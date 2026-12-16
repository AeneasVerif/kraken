/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMath
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.EngineMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.EngineHorzMath: Machine-checked exact-X and fixed-width
  `Int64` proofs for commits `8214b3f` and `313a6ad`:
  1. `cmpExactXInt_exact` & `cmpExactXIntI64_exact_no_overflow`.
  2. `insertLocalMinimaShouldSwap_exact`, `insertLocalMinimaShouldSwapI64_exact_no_overflow`,
     & `neon_2p58_trapezoid_swap_witness`.
  3. `exactRoundedXI64_spec`.
  4. `doHorizontalStepExact_sound`, `doHorizontalTieBreakExact_exact`,
     & `carbon_2p58_horz_band_witness`.
  5. `splitInsertPosWithFinger_eq_splitInsertPos`, `insertLeftFingerGuard_exactX_ordered_sound`,
     & `insertLeftFingerGuard_currX_drift_witness`.
  6. `hasVertexPinch_sound_of_len_ge4` & `hasVertexPinch_sound`.

  Pure Lean 4 (`Init` only), `0 omega`, `0 grind`, `0 sorry`, `0 native_decide`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Zero-`omega`, Zero-`grind` Private Micro-Helpers -/

private theorem r_add_neg (a : Rat) : a + -a = 0 := by rw [← Rat.sub_eq_add_neg, Rat.sub_self]
private theorem r_neg_add (a : Rat) : -a + a = 0 := by rw [Rat.add_comm, r_add_neg]
private theorem r_zero_sub (a : Rat) : 0 - a = -a := by rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem r_add_sub_cancel (a b : Rat) : b + (a - b) = a := by
  rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.add_comm b a, Rat.add_assoc, r_add_neg, Rat.add_zero]
private theorem r_sub_add_cancel (a b : Rat) : (a - b) + b = a := by
  rw [Rat.add_comm, r_add_sub_cancel]
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_add_sub_add_left (c a b : Rat) : (c + a) - (c + b) = a - b := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_comm c a,
      Rat.add_assoc a c (-c), r_add_neg, Rat.add_zero, ← Rat.sub_eq_add_neg]
private theorem r_zero_div (a : Rat) : (0 : Rat) / a = 0 := by rw [Rat.div_def, Rat.zero_mul]
private theorem r_neg_div (a b : Rat) : (-a) / b = -(a / b) := by
  rw [Rat.div_def, Rat.div_def, Rat.neg_mul]

private theorem r_neg_div_neg (a b : Rat) (hb : b ≠ 0) : (-a) / (-b) = a / b := by
  have hnb : -b ≠ 0 := fun h => hb (by rw [← Rat.neg_neg b, h]; rfl)
  have h : (a / b) * (-b) = -a := by rw [Rat.mul_neg, Rat.div_mul_cancel hb]
  rw [← h, Rat.mul_div_cancel hnb]

private theorem triSign_signs (z : Int) :
    (triSign z < 0 ↔ z < 0) ∧ (triSign z = 0 ↔ z = 0) ∧ (triSign z > 0 ↔ z > 0) := by
  unfold triSign
  by_cases hp : z > 0
  · rw [ite_eq_left hp]
    have hnn : ¬(z < 0) := Int.not_lt.mpr (Int.le_of_lt hp)
    have hnz : z ≠ 0 := Int.ne_of_gt hp
    exact ⟨⟨fun h => absurd h (by decide), fun h => absurd h hnn⟩,
           ⟨fun h => absurd h (by decide), fun h => absurd h hnz⟩,
           ⟨fun _ => hp, fun _ => by decide⟩⟩
  · rw [ite_eq_right hp]
    by_cases hn : z < 0
    · rw [ite_eq_left hn]
      have hnz : z ≠ 0 := Int.ne_of_lt hn
      exact ⟨⟨fun _ => hn, fun _ => by decide⟩,
             ⟨fun h => absurd h (by decide), fun h => absurd h hnz⟩,
             ⟨fun h => absurd h (by decide), fun h => absurd h hp⟩⟩
    · rw [ite_eq_right hn]
      have hz : z = 0 := Int.le_antisymm (Int.not_lt.mp hp) (Int.not_lt.mp hn)
      subst hz
      exact ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
             ⟨fun _ => rfl, fun _ => rfl⟩,
             ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩

private theorem validCoord_between {lo hi v : Int}
    (hloV : ValidCoord lo) (hhiV : ValidCoord hi) (hlo : lo ≤ v) (hhi : v ≤ hi) :
    ValidCoord v :=
  ⟨Int.le_trans hloV.1 hlo, Int.le_trans hhi hhiV.2⟩

/-! ## 1. `CmpExactXInt` Exact Rational Comparison (All `y : Int`, Including Lookahead) -/

private theorem cross2_num_ident (bx by_ tx ty x y : Int) :
    (bx - x) * (by_ - ty) + (tx - bx) * (by_ - y) =
      -((tx - bx) * (y - ty) - (ty - by_) * (x - tx)) := by
  have hx : tx - x = (tx - bx) + (bx - x) := (i_sub_add_sub tx x bx).symm
  have hy : y - ty = (by_ - ty) - (by_ - y) := by
    rw [Int.sub_eq_add_neg (a := by_ - ty), ← Int.neg_sub y by_,
        Int.neg_neg, Int.add_comm, i_sub_add_sub y ty by_]
  rw [Int.neg_sub, ← Int.neg_sub by_ ty, ← Int.neg_sub tx x, Int.neg_mul_neg,
      hx, hy, Int.mul_add (by_ - ty), Int.mul_sub (tx - bx) (by_ - ty) (by_ - y),
      Int.mul_comm (by_ - ty) (tx - bx), Int.mul_comm (by_ - ty) (bx - x)]
  let A := (tx - bx) * (by_ - ty); let B := (bx - x) * (by_ - ty); let C := (tx - bx) * (by_ - y)
  change B + C = (A + B) - (A - C)
  rw [Int.sub_eq_add_neg (a := A + B), Int.sub_eq_add_neg (a := A), Int.neg_add, Int.neg_neg,
      Int.add_comm A B, Int.add_assoc B A, ← Int.add_assoc A (-A) C,
      Int.add_right_neg, Int.zero_add]

private theorem r_add_div_sub (a b c d : Rat) (hd : d ≠ 0) :
    (a + b / d) - c = ((a - c) * d + b) / d := by
  rw [Rat.div_def ((a - c) * d + b), Rat.add_mul, Rat.mul_assoc (a - c),
      Rat.mul_inv_cancel d hd, Rat.mul_one, ← Rat.div_def,
      Rat.sub_eq_add_neg a c, Rat.add_assoc a (-c), Rat.add_comm (-c), ← Rat.add_assoc,
      ← Rat.sub_eq_add_neg]

private theorem exactX_sub_xRef_eq_neg_cross2 (e : ActiveEdge) (y xRef : Int)
    (hnh : e.top.y < e.bot.y) :
    exactX e y - (xRef : Rat) =
      (-((cross2 e.bot e.top { x := xRef, y := y, z := 0 } : Int) : Rat)) /
      ((e.bot.y - e.top.y : Int) : Rat) := by
  unfold exactX cross2; dsimp only
  have hne := rat_ne_zero_of_pos (Rat.intCast_pos.mpr (Int.sub_pos.mpr hnh))
  rw [r_add_div_sub _ _ _ _ hne]
  congr 1
  rw [← Rat.intCast_sub, ← Rat.intCast_mul, ← Rat.intCast_add, ← Rat.intCast_neg]
  exact congrArg (fun z : Int => (z : Rat))
    (cross2_num_ident e.bot.x e.bot.y e.top.x e.top.y xRef y)

private theorem exactX_at_bot (e : ActiveEdge) (hnh : e.top.y < e.bot.y) :
    exactX e e.bot.y = (e.bot.x : Rat) := by
  have _ := hnh; unfold exactX; dsimp only
  rw [Int.sub_self, Int.mul_zero, Rat.intCast_zero, r_zero_div, Rat.add_zero]

private theorem exactX_at_top (e : ActiveEdge) (hnh : e.top.y < e.bot.y) :
    exactX e e.top.y = (e.top.x : Rat) := by
  unfold exactX; dsimp only
  have hdy : ((e.bot.y - e.top.y : Int) : Rat) ≠ 0 :=
    rat_ne_zero_of_pos (Rat.intCast_pos.mpr (Int.sub_pos.mpr hnh))
  rw [Rat.intCast_mul, Rat.mul_div_cancel hdy, Rat.intCast_sub, r_add_sub_cancel]

private theorem rat_div_pos_sign_iff (n d : Int) (hd : 0 < d) :
    ((n : Rat) / (d : Rat) < 0 ↔ n < 0) ∧
    ((n : Rat) / (d : Rat) = 0 ↔ n = 0) ∧
    ((n : Rat) / (d : Rat) > 0 ↔ n > 0) := by
  have hdQ : (0 : Rat) < (d : Rat) := Rat.intCast_pos.mpr hd
  have hdInv : (0 : Rat) < (d : Rat)⁻¹ := Rat.inv_pos.mpr hdQ
  have hdNe : (d : Rat) ≠ 0 := rat_ne_zero_of_pos hdQ
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hlt
      by_cases hn : n < 0
      · exact hn
      · have hnn : (0 : Rat) ≤ (n : Rat) / (d : Rat) := by
          rw [Rat.div_def]
          exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.not_lt.mp hn)) (Rat.le_of_lt hdInv)
        exact False.elim (Rat.not_lt.mpr hnn hlt)
    · intro hn
      have hpos : (0 : Rat) < ((-n : Int) : Rat) / (d : Rat) := by
        rw [Rat.div_def]
        exact Rat.mul_pos (Rat.intCast_pos.mpr (Int.neg_pos_of_neg hn)) hdInv
      rw [Rat.intCast_neg, r_neg_div] at hpos
      rw [Rat.lt_iff_sub_pos, r_zero_sub]; exact hpos
  · constructor
    · intro heq
      have h1 := congrArg (· * (d : Rat)) heq
      rw [Rat.zero_mul, Rat.div_mul_cancel hdNe] at h1
      exact Rat.intCast_inj.mp (h1.trans Rat.intCast_zero.symm)
    · intro hn; subst hn; rw [Rat.intCast_zero, r_zero_div]
  · constructor
    · intro hgt
      by_cases hn : 0 < n
      · exact hn
      · have hnp : (0 : Rat) ≤ ((-n : Int) : Rat) / (d : Rat) := by
          rw [Rat.div_def]
          exact Rat.mul_nonneg
            (Rat.intCast_nonneg.mpr (Int.neg_nonneg_of_nonpos (Int.not_lt.mp hn)))
            (Rat.le_of_lt hdInv)
        rw [Rat.intCast_neg, r_neg_div, ← r_zero_sub, ← Rat.le_iff_sub_nonneg] at hnp
        exact False.elim (Rat.not_lt.mpr hnp hgt)
    · intro hn; rw [Rat.div_def]; exact Rat.mul_pos (Rat.intCast_pos.mpr hn) hdInv

private theorem int_cmp_sign_iff (a b : Int) :
    ((if a < b then (-1 : Int) else if a > b then 1 else 0) < 0 ↔ (a : Rat) < (b : Rat)) ∧
    ((if a < b then (-1 : Int) else if a > b then 1 else 0) = 0 ↔ (a : Rat) = (b : Rat)) ∧
    ((if a < b then (-1 : Int) else if a > b then 1 else 0) > 0 ↔ (a : Rat) > (b : Rat)) := by
  by_cases hlt : a < b
  · rw [ite_eq_left hlt]
    have hq : (a : Rat) < (b : Rat) := rat_intCast_lt hlt
    have hne : a ≠ b := Int.ne_of_lt hlt
    exact ⟨⟨fun _ => hq, fun _ => by decide⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd (Rat.intCast_inj.mp h) hne⟩,
      ⟨fun h => absurd h (by decide), fun h =>
        False.elim (Rat.lt_irrefl (rat_lt_of_lt_of_le hq (Rat.le_of_lt h)))⟩⟩
  · rw [ite_eq_right hlt]
    by_cases hgt : a > b
    · rw [ite_eq_left hgt]
      have hq : (b : Rat) < (a : Rat) := rat_intCast_lt hgt
      have hne : a ≠ b := Int.ne_of_gt hgt
      exact ⟨⟨fun h => absurd h (by decide), fun h =>
          False.elim (Rat.lt_irrefl (rat_lt_of_lt_of_le h (Rat.le_of_lt hq)))⟩,
        ⟨fun h => absurd h (by decide), fun h => absurd (Rat.intCast_inj.mp h) hne⟩,
        ⟨fun _ => hq, fun _ => by decide⟩⟩
    · rw [ite_eq_right hgt]
      have heq : a = b := Int.le_antisymm (Int.not_lt.mp hgt) (Int.not_lt.mp hlt)
      subst heq
      exact ⟨⟨fun h => absurd h (by decide), fun h => False.elim (Rat.lt_irrefl h)⟩,
        ⟨fun _ => rfl, fun _ => rfl⟩,
        ⟨fun h => absurd h (by decide), fun h => False.elim (Rat.lt_irrefl h)⟩⟩

/--
  `cmpExactXInt_exact`: For ANY non-horizontal active edge `e` (`e.top.y < e.bot.y`) and ANY
  integer scanline `y` and reference coordinate `xRef` (including `y < e.top.y` for
  `NextVertex(horz)` lookahead and `y > e.bot.y`), `cmpExactXInt e y xRef` matches exact
  rational comparison of `exactX e y` against `(xRef : Rat)`.
-/
public theorem cmpExactXInt_exact (e : ActiveEdge) (y xRef : Int)
    (hnh : e.top.y < e.bot.y) :
    (cmpExactXInt e y xRef < 0 ↔ exactX e y < (xRef : Rat)) ∧
    (cmpExactXInt e y xRef = 0 ↔ exactX e y = (xRef : Rat)) ∧
    (cmpExactXInt e y xRef > 0 ↔ exactX e y > (xRef : Rat)) := by
  unfold cmpExactXInt
  have hnotH : ¬(e.isHorizontal = true) := by
    unfold ActiveEdge.isHorizontal; rw [beq_false_of_ne (Int.ne_of_lt hnh)]; decide
  rw [ite_eq_right hnotH]
  by_cases hbot : y = e.bot.y
  · subst hbot
    rw [ite_eq_left (beq_self_eq_true _), exactX_at_bot e hnh]
    exact int_cmp_sign_iff e.bot.x xRef
  · rw [ite_eq_right (by rw [beq_false_of_ne hbot]; decide)]
    by_cases htop : y = e.top.y
    · subst htop
      rw [ite_eq_left (beq_self_eq_true _), exactX_at_top e hnh]
      exact int_cmp_sign_iff e.top.x xRef
    · rw [ite_eq_right (by rw [beq_false_of_ne htop]; decide), crossProductSign64_exact]
      let c := cross2 e.bot e.top { x := xRef, y := y, z := 0 }
      have hdiff : exactX e y - (xRef : Rat) = ((-c : Int) : Rat) /
          ((e.bot.y - e.top.y : Int) : Rat) := by
        rw [Rat.intCast_neg]; exact exactX_sub_xRef_eq_neg_cross2 e y xRef hnh
      have hsign := rat_div_pos_sign_iff (-c) (e.bot.y - e.top.y) (Int.sub_pos.mpr hnh)
      rw [← hdiff] at hsign
      have hts := triSign_signs (-c)
      rw [triSign_neg] at hts
      have hlt_sub : exactX e y < (xRef : Rat) ↔ exactX e y - (xRef : Rat) < 0 := by
        rw [Rat.lt_iff_sub_pos, Rat.lt_iff_sub_pos (exactX e y - (xRef : Rat)) 0,
            r_zero_sub, r_neg_sub]
      have heq_sub : exactX e y = (xRef : Rat) ↔ exactX e y - (xRef : Rat) = 0 :=
        ⟨fun h => by rw [h, Rat.sub_self],
         fun h => by
           have h1 := congrArg (· + (xRef : Rat)) h
           rwa [Rat.zero_add, r_sub_add_cancel] at h1⟩
      have hgt_sub : exactX e y > (xRef : Rat) ↔ exactX e y - (xRef : Rat) > 0 :=
        Rat.lt_iff_sub_pos (xRef : Rat) (exactX e y)
      exact ⟨hts.1.trans (hsign.1.symm.trans hlt_sub.symm),
             hts.2.1.trans (hsign.2.1.symm.trans heq_sub.symm),
             hts.2.2.trans (hsign.2.2.symm.trans hgt_sub.symm)⟩

private theorem i64_cmp_toInt (a b : Int64) :
    (if a < b then (-1 : Int) else if a > b then 1 else 0) =
    (if a.toInt < b.toInt then -1 else if a.toInt > b.toInt then 1 else 0) := by
  by_cases h1 : a.toInt < b.toInt
  · rw [ite_eq_left (Int64.lt_iff_toInt_lt.mpr h1), ite_eq_left h1]
  · rw [ite_eq_right (fun h => h1 (Int64.lt_iff_toInt_lt.mp h)), ite_eq_right h1]
    by_cases h2 : b.toInt < a.toInt
    · rw [ite_eq_left (Int64.lt_iff_toInt_lt.mpr h2), ite_eq_left h2]
    · rw [ite_eq_right (fun h => h2 (Int64.lt_iff_toInt_lt.mp h)), ite_eq_right h2]

/--
  Fixed-width `Int64` companion: `cmpExactXIntI64` has zero signed `Int64` subtraction overflow
  across `±MAX_COORD` and agrees identically with `cmpExactXInt` (and exact rational `exactX`).
-/
public theorem cmpExactXIntI64_exact_no_overflow (eBot eTop : PointI64) (currX y xRef : Int64)
    (hBot : ValidI64 eBot) (hTop : ValidI64 eTop)
    (hy : ValidCoord y.toInt) (hx : ValidCoord xRef.toInt)
    (hnh : eTop.y.toInt < eBot.y.toInt) :
    let pt : PointI64 := { x := xRef, y := y, z := 0 }
    let e : ActiveEdge := { bot := eBot.toPoint64, top := eTop.toPoint64, currX := currX.toInt }
    noInt64SubOverflow eTop.x eBot.x ∧ noInt64SubOverflow pt.y eTop.y ∧
    noInt64SubOverflow eTop.y eBot.y ∧ noInt64SubOverflow pt.x eTop.x ∧
    cmpExactXIntI64 eBot eTop currX y xRef = cmpExactXInt e y.toInt xRef.toInt := by
  have hPt : ValidI64 { x := xRef, y := y, z := 0 } := ⟨hx, hy⟩
  rcases crossProductSignI64_exact_no_overflow eBot eTop
    { x := xRef, y := y, z := 0 } hBot hTop hPt with ⟨hs1, hs2, hs3, hs4, hcp⟩
  refine ⟨hs1, hs2, hs3, hs4, ?_⟩
  have h1 : ¬((eTop.y == eBot.y) = true) := by
    rw [beq_false_of_ne (fun h => Int.ne_of_lt hnh (congrArg Int64.toInt h))]; decide
  have h2 : ¬((eTop.y.toInt == eBot.y.toInt) = true) := by
    rw [beq_false_of_ne (Int.ne_of_lt hnh)]; decide
  unfold cmpExactXIntI64 cmpExactXInt ActiveEdge.isHorizontal PointI64.toPoint64; dsimp only
  refine Eq.trans (ite_eq_right h1) (Eq.trans ?_ (ite_eq_right h2).symm)
  by_cases hb : y = eBot.y
  · subst hb
    exact Eq.trans (ite_eq_left (beq_self_eq_true _))
      (Eq.trans (i64_cmp_toInt eBot.x xRef) (ite_eq_left (beq_self_eq_true _)).symm)
  · have hb1 : ¬((y == eBot.y) = true) := by rw [beq_false_of_ne hb]; decide
    have hb2 : ¬((y.toInt == eBot.y.toInt) = true) := by
      rw [beq_false_of_ne (fun h => hb (Int64.toInt_inj.mp h))]; decide
    refine Eq.trans (ite_eq_right hb1) (Eq.trans ?_ (ite_eq_right hb2).symm)
    by_cases ht : y = eTop.y
    · subst ht
      exact Eq.trans (ite_eq_left (beq_self_eq_true _))
        (Eq.trans (i64_cmp_toInt eTop.x xRef) (ite_eq_left (beq_self_eq_true _)).symm)
    · have ht1 : ¬((y == eTop.y) = true) := by rw [beq_false_of_ne ht]; decide
      have ht2 : ¬((y.toInt == eTop.y.toInt) = true) := by
        rw [beq_false_of_ne (fun h => ht (Int64.toInt_inj.mp h))]; decide
      refine Eq.trans (ite_eq_right ht1) (Eq.trans ?_ (ite_eq_right ht2).symm)
      rw [hcp, crossProductSign64_exact]; rfl

/-! ## 2. `InsertLocalMinimaIntoAEL` Exact Bound Ordering & Neon's `2^58` Trapezoid -/

private theorem exactXQ_diff_localMin (leftTop bot rightTop : Point64)
    (hL : leftTop.y < bot.y) (hR : rightTop.y < bot.y) (y : Rat) :
    exactXQ ⟨bot, leftTop, 0⟩ y - exactXQ ⟨bot, rightTop, 0⟩ y =
      ((bot.y : Rat) - y) * (cross2 leftTop bot rightTop : Rat) /
      (((bot.y - leftTop.y : Int) : Rat) * ((bot.y - rightTop.y : Int) : Rat)) := by
  unfold exactXQ cross2; dsimp only
  have hdyL : ((bot.y - leftTop.y : Int) : Rat) ≠ 0 :=
    rat_ne_zero_of_pos (Rat.intCast_pos.mpr (Int.sub_pos.mpr hL))
  have hdyR : ((bot.y - rightTop.y : Int) : Rat) ≠ 0 :=
    rat_ne_zero_of_pos (Rat.intCast_pos.mpr (Int.sub_pos.mpr hR))
  rw [r_add_sub_add_left,
      r_div_sub_div hdyL hdyR]
  congr 1
  rw [Rat.mul_assoc (((leftTop.x - bot.x : Int) : Rat)),
      Rat.mul_comm ((bot.y : Rat) - y) (((bot.y - rightTop.y : Int) : Rat)),
      ← Rat.mul_assoc (((leftTop.x - bot.x : Int) : Rat)),
      Rat.mul_comm (_ * _) ((bot.y : Rat) - y),
      Rat.mul_assoc (((rightTop.x - bot.x : Int) : Rat)),
      Rat.mul_comm ((bot.y : Rat) - y) (((bot.y - leftTop.y : Int) : Rat)),
      ← Rat.mul_assoc (((rightTop.x - bot.x : Int) : Rat)),
      Rat.mul_comm (_ * _) ((bot.y : Rat) - y),
      ← r_mul_sub]
  congr 1
  rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_sub]
  apply congrArg (fun z : Int => (z : Rat))
  rw [← Int.neg_sub leftTop.x bot.x, ← Int.neg_sub bot.y rightTop.y, Int.neg_mul_neg,
      Int.mul_comm (rightTop.x - bot.x) (bot.y - leftTop.y)]

/--
  `insertLocalMinimaShouldSwap_exact`: For ANY two non-horizontal local-minimum bounds sharing
  bottom vertex `bot` (`leftTop.y < bot.y` and `rightTop.y < bot.y`),
  `insertLocalMinimaShouldSwap leftTop bot rightTop = true` iff the right bound lies strictly
  left of the left bound at EVERY rational scanline `y < bot.y`.
-/
public theorem insertLocalMinimaShouldSwap_exact (leftTop bot rightTop : Point64)
    (hL : leftTop.y < bot.y) (hR : rightTop.y < bot.y) :
    insertLocalMinimaShouldSwap leftTop bot rightTop = true ↔
      ∀ y : Rat, y < (bot.y : Rat) →
        exactXQ ⟨bot, rightTop, 0⟩ y < exactXQ ⟨bot, leftTop, 0⟩ y := by
  unfold insertLocalMinimaShouldSwap
  rw [decide_eq_true_eq, crossProductSign64_exact, (triSign_signs _).2.2]
  have hdyL_pos := Int.sub_pos.mpr hL
  have hdyR_pos := Int.sub_pos.mpr hR
  have hdyInv : (0 : Rat) <
      (((bot.y - leftTop.y : Int) : Rat) * ((bot.y - rightTop.y : Int) : Rat))⁻¹ :=
    Rat.inv_pos.mpr (Rat.mul_pos (Rat.intCast_pos.mpr hdyL_pos) (Rat.intCast_pos.mpr hdyR_pos))
  constructor
  · intro hc y hy
    rw [Rat.lt_iff_sub_pos, exactXQ_diff_localMin leftTop bot rightTop hL hR y, Rat.div_def]
    exact Rat.mul_pos
      (Rat.mul_pos ((Rat.lt_iff_sub_pos _ _).mp hy) (Rat.intCast_pos.mpr hc)) hdyInv
  · intro hall
    let y0 : Rat := (bot.y : Rat) - 1
    have hsub1 : (bot.y : Rat) - y0 = 1 := by
      dsimp only [y0]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
          ← Rat.add_assoc, r_add_neg, Rat.zero_add]
    have hy0 : y0 < (bot.y : Rat) := by
      rw [Rat.lt_iff_sub_pos, hsub1]; decide
    have hpos := (Rat.lt_iff_sub_pos _ _).mp (hall y0 hy0)
    rw [exactXQ_diff_localMin leftTop bot rightTop hL hR y0, hsub1, Rat.one_mul,
        ← Rat.intCast_mul] at hpos
    exact (rat_div_pos_sign_iff (cross2 leftTop bot rightTop)
      ((bot.y - leftTop.y) * (bot.y - rightTop.y)) (Int.mul_pos hdyL_pos hdyR_pos)).2.2.mp hpos

/--
  Fixed-width `Int64` companion: `insertLocalMinimaShouldSwapI64` has zero `Int64` overflow across
  `±MAX_COORD` and equals `insertLocalMinimaShouldSwap`.
-/
public theorem insertLocalMinimaShouldSwapI64_exact_no_overflow (leftTop bot rightTop : PointI64)
    (hL : ValidI64 leftTop) (hB : ValidI64 bot) (hR : ValidI64 rightTop) :
    noInt64SubOverflow bot.x leftTop.x ∧ noInt64SubOverflow rightTop.y bot.y ∧
    noInt64SubOverflow bot.y leftTop.y ∧ noInt64SubOverflow rightTop.x bot.x ∧
    insertLocalMinimaShouldSwapI64 leftTop bot rightTop =
      insertLocalMinimaShouldSwap leftTop.toPoint64 bot.toPoint64 rightTop.toPoint64 := by
  rcases crossProductSignI64_exact_no_overflow leftTop bot rightTop hL hB hR with
    ⟨h1, h2, h3, h4, hcp⟩
  refine ⟨h1, h2, h3, h4, ?_⟩
  unfold insertLocalMinimaShouldSwapI64 insertLocalMinimaShouldSwap
  rw [hcp, crossProductSign64_exact]

private theorem not_isBinary64Val_2p58_add_32 :
    ¬ IsBinary64Val (((2^58 + 32 : Int) : Rat)) := by
  intro h; rcases h with ⟨m, e, hm, _, _, hv⟩
  by_cases he : e ≥ 0
  · rw [ite_eq_left he] at hv
    have heqInt : (2^58 + 32 : Int) = m * (2^e.toNat : Nat) := by
      have hcast : ((m * (2^e.toNat : Nat) : Int) : Rat) = ((2^58 + 32 : Int) : Rat) := by
        rw [Rat.intCast_mul, Rat.intCast_natCast]; exact hv.symm
      exact (Rat.intCast_inj.mp hcast).symm
    have hnat : 2^58 + 32 = m.natAbs * 2^e.toNat := by
      have h0 := congrArg Int.natAbs heqInt
      rw [Int.natAbs_mul, show ((2^58 + 32 : Int)).natAbs = 2^58 + 32 from by decide,
          Int.natAbs_natCast] at h0
      exact h0
    by_cases he5 : e.toNat ≤ 5
    · have hpow : 2^e.toNat ≤ 2^5 := Nat.pow_le_pow_right (by decide) he5
      have hprod : m.natAbs * 2^e.toNat ≤ (2^53 - 1) * 2^5 :=
        Nat.mul_le_mul (Nat.le_sub_one_of_lt hm) hpow
      rw [← hnat] at hprod
      exact absurd hprod (by decide)
    · have h6 : 6 ≤ e.toNat := Nat.succ_le_of_lt (Nat.lt_of_not_ge he5)
      have hdvd : 2^6 ∣ m.natAbs * 2^e.toNat :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 h6) (Nat.dvd_mul_left _ _)
      rw [← hnat] at hdvd
      have hmod0 : (2^58 + 32) % 2^6 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      exact absurd hmod0 (by decide)
  · rw [ite_eq_right he] at hv
    have hpowNe : ((2^(-e).toNat : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_pow2_pos _)
    have hmulQ : ((2^58 + 32 : Int) : Rat) * ((2^(-e).toNat : Nat) : Rat) = (m : Rat) := by
      have h1 := congrArg (· * ((2^(-e).toNat : Nat) : Rat)) hv
      rwa [Rat.div_mul_cancel hpowNe] at h1
    have hmulInt : (2^58 + 32 : Int) * (2^(-e).toNat : Nat) = m :=
      Rat.intCast_inj.mp (by rw [Rat.intCast_mul, Rat.intCast_natCast]; exact hmulQ)
    have hpowGe : 1 ≤ 2^(-e).toNat := Nat.one_le_pow _ _ (by decide)
    have habs := congrArg Int.natAbs hmulInt
    rw [Int.natAbs_mul, Int.natAbs_natCast,
        show ((2^58 + 32 : Int)).natAbs = 2^58 + 32 from by decide] at habs
    have hmGe : 2^58 + 32 ≤ m.natAbs := by
      have h1 := Nat.mul_le_mul_left (2^58 + 32) hpowGe
      rwa [Nat.mul_one, habs] at h1
    exact absurd (Nat.lt_of_le_of_lt hmGe hm) (by decide)

/--
  Concrete witness on Neon's `2^58` trapezoid `(0, 2^58), (2^58 + 32, 0), (2^58, 0)`.
-/
public theorem neon_2p58_trapezoid_swap_witness :
    let K : Int := 2^58
    let bot : Point64 := ⟨0, K, 0⟩
    let leftTop : Point64 := ⟨K + 32, 0, 0⟩
    let rightTop : Point64 := ⟨K, 0, 0⟩
    ValidPoint bot ∧ ValidPoint leftTop ∧ ValidPoint rightTop ∧
    ¬ IsBinary64Val ((K + 32 : Int) : Rat) ∧
    insertLocalMinimaShouldSwap leftTop bot rightTop = true ∧
    insertLocalMinimaShouldSwapI64 leftTop.toPointI64 bot.toPointI64 rightTop.toPointI64 = true ∧
    (∀ y : Rat, y < (K : Rat) →
      exactXQ ⟨bot, rightTop, 0⟩ y < exactXQ ⟨bot, leftTop, 0⟩ y) := by
  dsimp only
  have hswap : insertLocalMinimaShouldSwap ⟨2^58 + 32, 0, 0⟩ ⟨0, 2^58, 0⟩ ⟨2^58, 0, 0⟩ = true := by
    decide
  refine ⟨⟨by unfold ValidCoord MIN_COORD MAX_COORD; decide,
           by unfold ValidCoord MIN_COORD MAX_COORD; decide⟩,
          ⟨by unfold ValidCoord MIN_COORD MAX_COORD; decide,
           by unfold ValidCoord MIN_COORD MAX_COORD; decide⟩,
          ⟨by unfold ValidCoord MIN_COORD MAX_COORD; decide,
           by unfold ValidCoord MIN_COORD MAX_COORD; decide⟩,
          not_isBinary64Val_2p58_add_32, hswap, by decide, ?_⟩
  exact (insertLocalMinimaShouldSwap_exact ⟨2^58 + 32, 0, 0⟩ ⟨0, 2^58, 0⟩ ⟨2^58, 0, 0⟩
    (by decide) (by decide)).mp hswap

/-! ## 3. Fixed-Width 128-by-64 `ExactRoundedX` Specification -/

private theorem r_interp_between (bx tx u1 u2 : Int) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2)
    (hpos : 0 < u1 + u2) :
    let ex := (bx : Rat) + (((tx - bx) * u1 : Int) : Rat) / ((u1 + u2 : Int) : Rat)
    ((min bx tx : Int) : Rat) ≤ ex ∧ ex ≤ ((max bx tx : Int) : Rat) := by
  dsimp only
  let dx := tx - bx; let dy := u1 + u2
  let ex := (bx : Rat) + ((dx * u1 : Int) : Rat) / (dy : Rat)
  have hdyNe := rat_ne_zero_of_pos (Rat.intCast_pos.mpr hpos)
  have hsubB : ex - (bx : Rat) = ((dx * u1 : Int) : Rat) / (dy : Rat) := by
    dsimp only [ex]
    rw [Rat.add_comm (bx : Rat), Rat.sub_eq_add_neg, Rat.add_assoc, r_add_neg, Rat.add_zero]
  have hsubT : (tx : Rat) - ex = ((dx * u2 : Int) : Rat) / (dy : Rat) := by
    dsimp only [ex]
    rw [Rat.sub_eq_add_neg (tx : Rat), Rat.neg_add, ← Rat.add_assoc,
        ← Rat.sub_eq_add_neg (tx : Rat) (bx : Rat), ← Rat.sub_eq_add_neg]
    have h1 : (tx : Rat) - (bx : Rat) = ((dx * dy : Int) : Rat) / (dy : Rat) := by
      rw [Rat.intCast_mul, Rat.mul_div_cancel hdyNe, Rat.intCast_sub]
    rw [h1, Rat.div_def, Rat.div_def, ← r_sub_mul, ← Rat.intCast_sub, ← Rat.div_def]
    dsimp only [dy]; rw [Int.mul_add, Int.add_comm (dx * u1), Int.add_sub_cancel]
  by_cases hle : bx ≤ tx
  · have hdx : 0 ≤ dx := Int.sub_nonneg.mpr hle
    rw [show min bx tx = bx from ite_eq_left hle, show max bx tx = tx from ite_eq_left hle]
    exact ⟨(Rat.le_iff_sub_nonneg _ _).mpr
             (by rw [hsubB]; exact rat_div_nonneg (Int.mul_nonneg hdx hu1) hpos),
           (Rat.le_iff_sub_nonneg _ _).mpr
             (by rw [hsubT]; exact rat_div_nonneg (Int.mul_nonneg hdx hu2) hpos)⟩
  · have hndx : 0 ≤ -dx := Int.neg_nonneg_of_nonpos (Int.le_of_lt (i_sub_neg (Int.not_le.mp hle)))
    rw [show min bx tx = tx from ite_eq_right hle, show max bx tx = bx from ite_eq_right hle]
    have hB2 : (bx : Rat) - ex = (((-dx) * u1 : Int) : Rat) / (dy : Rat) := by
      rw [← r_neg_sub, hsubB, ← r_neg_div, ← Rat.intCast_neg, Int.neg_mul]
    have hT2 : ex - (tx : Rat) = (((-dx) * u2 : Int) : Rat) / (dy : Rat) := by
      rw [← r_neg_sub, hsubT, ← r_neg_div, ← Rat.intCast_neg, Int.neg_mul]
    exact ⟨(Rat.le_iff_sub_nonneg _ _).mpr
             (by rw [hT2]; exact rat_div_nonneg (Int.mul_nonneg hndx hu2) hpos),
           (Rat.le_iff_sub_nonneg _ _).mpr
             (by rw [hB2]; exact rat_div_nonneg (Int.mul_nonneg hndx hu1) hpos)⟩

private theorem exactX_between_endpoints (e : ActiveEdge) (y : Int)
    (hnh : e.top.y < e.bot.y) (hyLo : e.top.y ≤ y) (hyHi : y ≤ e.bot.y) :
    ((min e.bot.x e.top.x : Int) : Rat) ≤ exactX e y ∧
    exactX e y ≤ ((max e.bot.x e.top.x : Int) : Rat) := by
  have hsum : (e.bot.y - y) + (y - e.top.y) = e.bot.y - e.top.y :=
    i_sub_add_sub e.bot.y e.top.y y
  have h := r_interp_between e.bot.x e.top.x (e.bot.y - y) (y - e.top.y)
    (Int.sub_nonneg.mpr hyHi) (Int.sub_nonneg.mpr hyLo) (hsum ▸ Int.sub_pos.mpr hnh)
  dsimp only at h; unfold exactX; dsimp only; rwa [← hsum]

/--
  `exactRoundedXI64_spec`: Zero-overflow 128-by-64 `ExactRoundedX` matching `roundEvenRat`,
  staying within `≤ 1/2` of `exactX`, bounded in `[min bot.x top.x, max bot.x top.x]`, and
  preserving `ValidCoord` across all `±MAX_COORD`.
-/
public theorem exactRoundedXI64_spec (eBot eTop : PointI64) (y : Int64)
    (hBot : ValidI64 eBot) (hTop : ValidI64 eTop)
    (hnh : eTop.y.toInt < eBot.y.toInt)
    (hyLo : eTop.y.toInt ≤ y.toInt) (hyHi : y.toInt ≤ eBot.y.toInt) :
    let rx := exactRoundedXI64 eBot eTop y
    let ex := exactX ⟨eBot.toPoint64, eTop.toPoint64, 0⟩ y.toInt
    ValidCoord rx.toInt ∧
    rx.toInt = roundEvenRat ex ∧
    ratAbs ((rx.toInt : Rat) - ex) ≤ (1 : Rat) / 2 ∧
    min eBot.x.toInt eTop.x.toInt ≤ rx.toInt ∧
    rx.toInt ≤ max eBot.x.toInt eTop.x.toInt := by
  have hyValid : ValidCoord y.toInt := validCoord_between hTop.2 hBot.2 hyLo hyHi
  have hrx_eq : (exactRoundedXI64 eBot eTop y).toInt =
      roundEvenRat (exactX ⟨eBot.toPoint64, eTop.toPoint64, 0⟩ y.toInt) := by
    unfold exactRoundedXI64
    have hneH : (eTop.y == eBot.y) = false :=
      beq_false_of_ne (fun h => Int.ne_of_lt hnh (congrArg Int64.toInt h))
    rw [hneH, Bool.false_or]
    by_cases hbot : y = eBot.y
    · subst hbot
      rw [ite_eq_left (beq_self_eq_true _)]
      have hEq : exactX ⟨eBot.toPoint64, eTop.toPoint64, 0⟩ eBot.y.toInt = (eBot.x.toInt : Rat) :=
        exactX_at_bot ⟨eBot.toPoint64, eTop.toPoint64, 0⟩ hnh
      rw [hEq, roundEvenRat_int]
    · rw [ite_eq_right (by rw [beq_false_of_ne hbot]; decide)]
      by_cases htop : y = eTop.y
      · subst htop
        rw [ite_eq_left (beq_self_eq_true _)]
        have hEq : exactX ⟨eBot.toPoint64, eTop.toPoint64, 0⟩ eTop.y.toInt = (eTop.x.toInt : Rat) :=
          exactX_at_top ⟨eBot.toPoint64, eTop.toPoint64, 0⟩ hnh
        rw [hEq, roundEvenRat_int]
      · rw [ite_eq_right (by rw [beq_false_of_ne htop]; decide)]
        rcases validCoord_sub_exact hTop.1 hBot.1 with ⟨_, hdx⟩
        rcases validCoord_sub_exact hyValid hBot.2 with ⟨_, huy⟩
        rcases validCoord_sub_exact hTop.2 hBot.2 with ⟨_, hdy⟩
        have hdy_neg : eTop.y.toInt - eBot.y.toInt < 0 := i_sub_neg hnh
        have hcPos : 0 < (eTop.y - eBot.y).toInt.natAbs :=
          Int.natAbs_pos.mpr (by rw [hdy]; exact Int.ne_of_lt hdy_neg)
        have hbx := validCoord_bounds hBot.1
        have htx := validCoord_bounds hTop.1
        have hquot : ((eTop.x - eBot.x).toInt * (y - eBot.y).toInt).natAbs <
            2^62 * (eTop.y - eBot.y).toInt.natAbs := by
          rw [Int.natAbs_mul]
          have ha : (eTop.x - eBot.x).toInt.natAbs ≤ 2^62 - 2 := by
            rw [hdx, Int.sub_eq_add_neg]
            have hlo : -((2^62 - 2 : Nat) : Int) ≤ eTop.x.toInt + -eBot.x.toInt :=
              Int.le_trans (by decide) (Int.add_le_add htx.1 (Int.neg_le_neg hbx.2))
            have hhi : eTop.x.toInt + -eBot.x.toInt ≤ ((2^62 - 2 : Nat) : Int) :=
              Int.le_trans (Int.add_le_add htx.2 (Int.neg_le_neg hbx.1)) (by decide)
            by_cases hnn : 0 ≤ eTop.x.toInt + -eBot.x.toInt
            · exact Int.ofNat_le.mp (Int.natAbs_of_nonneg hnn ▸ hhi)
            · have hle0 := Int.le_of_lt (Int.not_le.mp hnn)
              have h1 := Int.neg_le_neg hlo; rw [Int.neg_neg] at h1
              exact Int.ofNat_le.mp (Int.ofNat_natAbs_of_nonpos hle0 ▸ h1)
          have hb : (y - eBot.y).toInt.natAbs ≤ (eTop.y - eBot.y).toInt.natAbs := by
            rw [huy, hdy]
            have huy_np : y.toInt - eBot.y.toInt ≤ 0 := i_sub_nonpos hyHi
            have hle_sub : eTop.y.toInt - eBot.y.toInt ≤ y.toInt - eBot.y.toInt :=
              Int.add_le_add_right hyLo (-eBot.y.toInt)
            have hneg_le := Int.neg_le_neg hle_sub
            rw [← Int.ofNat_natAbs_of_nonpos huy_np,
                ← Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hdy_neg)] at hneg_le
            exact Int.ofNat_le.mp hneg_le
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul ha hb)
            (Nat.mul_lt_mul_of_pos_right (by decide : 2^62 - 2 < 2^62) hcPos)
        rcases roundDivExact128By64_exact eBot.x
          (eTop.x - eBot.x) (y - eBot.y) (eTop.y - eBot.y) hcPos hquot with ⟨_, hnoAdd, hround⟩
        rcases hnoAdd hBot.1 with ⟨hlo, hhi⟩
        have haddEq : (eBot.x + roundDivExact128By64 eBot.x (eTop.x - eBot.x)
            (y - eBot.y) (eTop.y - eBot.y)).toInt =
            eBot.x.toInt + (roundDivExact128By64 eBot.x (eTop.x - eBot.x)
              (y - eBot.y) (eTop.y - eBot.y)).toInt := by
          rw [Int64.toInt_add]
          exact bmod_pow64_eq hlo hhi
        rw [haddEq, hround]
        congr 1
        unfold exactX PointI64.toPoint64; dsimp only
        rw [hdx, huy, hdy]
        have hdyNe : ((eBot.y.toInt - eTop.y.toInt : Int) : Rat) ≠ 0 :=
          rat_ne_zero_of_pos (Rat.intCast_pos.mpr (Int.sub_pos.mpr hnh))
        rw [← Int.neg_sub eBot.y.toInt y.toInt, ← Int.neg_sub eBot.y.toInt eTop.y.toInt,
            Int.mul_neg, Rat.intCast_neg, Rat.intCast_neg, r_neg_div_neg _ _ hdyNe]
  rcases exactX_between_endpoints ⟨eBot.toPoint64, eTop.toPoint64, 0⟩
    y.toInt hnh hyLo hyHi with ⟨hMinEx, hMaxEx⟩
  rcases roundEvenRat_mono_bounds hMinEx hMaxEx with ⟨hMinRx, hMaxRx⟩
  have hMinV : ValidCoord (min eBot.x.toInt eTop.x.toInt) := by
    change ValidCoord (if eBot.x.toInt ≤ eTop.x.toInt then eBot.x.toInt else eTop.x.toInt)
    by_cases h : eBot.x.toInt ≤ eTop.x.toInt
    · rw [ite_eq_left h]; exact hBot.1
    · rw [ite_eq_right h]; exact hTop.1
  have hMaxV : ValidCoord (max eBot.x.toInt eTop.x.toInt) := by
    change ValidCoord (if eBot.x.toInt ≤ eTop.x.toInt then eTop.x.toInt else eBot.x.toInt)
    by_cases h : eBot.x.toInt ≤ eTop.x.toInt
    · rw [ite_eq_left h]; exact hTop.1
    · rw [ite_eq_right h]; exact hBot.1
  have hValidRx : ValidCoord (exactRoundedXI64 eBot eTop y).toInt := by
    rw [hrx_eq]; exact validCoord_between hMinV hMaxV hMinRx hMaxRx
  refine ⟨hValidRx, hrx_eq, ?_, by rw [hrx_eq]; exact hMinRx, by rw [hrx_eq]; exact hMaxRx⟩
  rw [hrx_eq, ratAbs_le_iff]
  exact roundEvenRat_error_le_half _

/-! ## 4. Exact-X `DoHorizontal` Break, Tie-Break, Crossing Point, & Carbon's `2^58` Witness -/

/--
  `doHorizontalStepExact_sound`: Complete exact-X soundness of `ClipperBase::DoHorizontal`
  (`clipper.engine.cpp:4065-4097`, commit `8214b3f`) across ALL `±MAX_COORD`.
-/
public theorem doHorizontalStepExact_sound (eBot eTop : PointI64) (currX : Int)
    (horzY horzLeft horzRight : Int64) (isL2R : Bool)
    (hBot : ValidI64 eBot) (hTop : ValidI64 eTop)
    (hnh : eTop.y.toInt < eBot.y.toInt)
    (hyLo : eTop.y.toInt ≤ horzY.toInt) (hyHi : horzY.toInt ≤ eBot.y.toInt) :
    let e : ActiveEdge := { bot := eBot.toPoint64, top := eTop.toPoint64, currX := currX }
    let pt := doHorizontalCrossPtI64 eBot eTop horzY
    (doHorizontalBreakExact e horzY.toInt horzLeft.toInt horzRight.toInt true = true ↔
      (horzRight.toInt : Rat) < exactX e horzY.toInt) ∧
    (doHorizontalBreakExact e horzY.toInt horzLeft.toInt horzRight.toInt false = true ↔
      exactX e horzY.toInt < (horzLeft.toInt : Rat)) ∧
    ((horzLeft.toInt : Rat) ≤ exactX e horzY.toInt →
      exactX e horzY.toInt ≤ (horzRight.toInt : Rat) →
      doHorizontalBreakExact e horzY.toInt horzLeft.toInt horzRight.toInt isL2R = false ∧
      ValidI64 pt ∧
      pt.y = horzY ∧
      horzLeft.toInt ≤ pt.x.toInt ∧ pt.x.toInt ≤ horzRight.toInt ∧
      ratAbs ((pt.x.toInt : Rat) - exactX e horzY.toInt) ≤ (1 : Rat) / 2) := by
  dsimp only
  let e : ActiveEdge := { bot := eBot.toPoint64, top := eTop.toPoint64, currX := currX }
  have hCmpR := cmpExactXInt_exact e horzY.toInt horzRight.toInt hnh
  have hCmpL := cmpExactXInt_exact e horzY.toInt horzLeft.toInt hnh
  have hL2R : doHorizontalBreakExact e horzY.toInt horzLeft.toInt horzRight.toInt true = true ↔
      (horzRight.toInt : Rat) < exactX e horzY.toInt := by
    unfold doHorizontalBreakExact; dsimp only
    rw [ite_eq_left rfl, ite_eq_left rfl, decide_eq_true_eq]; exact hCmpR.2.2
  have hR2L : doHorizontalBreakExact e horzY.toInt horzLeft.toInt horzRight.toInt false = true ↔
      exactX e horzY.toInt < (horzLeft.toInt : Rat) := by
    have hf : ¬(false = true) := by decide
    unfold doHorizontalBreakExact; dsimp only
    rw [ite_eq_right hf, ite_eq_right hf, decide_eq_true_eq]; exact hCmpL.1
  refine ⟨hL2R, hR2L, fun hgeL hleR => ?_⟩
  have hNoBreak : doHorizontalBreakExact e horzY.toInt horzLeft.toInt horzRight.toInt isL2R =
      false := by
    cases isL2R
    · rw [Bool.eq_false_iff]; intro h; exact Rat.not_lt.mpr hgeL (hR2L.mp h)
    · rw [Bool.eq_false_iff]; intro h; exact Rat.not_lt.mpr hleR (hL2R.mp h)
  rcases exactRoundedXI64_spec eBot eTop horzY hBot hTop hnh hyLo hyHi with
    ⟨hValX, hEqR, hErr, _, _⟩
  have hExEq : exactX ⟨eBot.toPoint64, eTop.toPoint64, 0⟩ horzY.toInt = exactX e horzY.toInt := rfl
  rw [hExEq] at hEqR hErr
  rcases roundEvenRat_mono_bounds hgeL hleR with ⟨hLoBound, hHiBound⟩
  have hValY : ValidCoord horzY.toInt := validCoord_between hTop.2 hBot.2 hyLo hyHi
  exact ⟨hNoBreak, ⟨hValX, hValY⟩, rfl,
    by unfold doHorizontalCrossPtI64; dsimp only; rw [hEqR]; exact hLoBound,
    by unfold doHorizontalCrossPtI64; dsimp only; rw [hEqR]; exact hHiBound,
    hErr⟩

/--
  `doHorizontalTieBreakExact_exact`: Exact rational semantics of the `cmp_end == 0` lookahead
  tie-break in `DoHorizontal` (`clipper.engine.cpp:4070-4092`, commit `8214b3f`) for ANY
  `nextPt : Point64` (including `nextPt.y < e.top.y`).
-/
public theorem doHorizontalTieBreakExact_exact (e : ActiveEdge) (nextPt : Point64)
    (hnh : e.top.y < e.bot.y) :
    (doHorizontalTieBreakExact e nextPt true true = true ↔
      (nextPt.x : Rat) < exactX e nextPt.y) ∧
    (doHorizontalTieBreakExact e nextPt true false = true ↔
      (nextPt.x : Rat) ≤ exactX e nextPt.y) ∧
    (doHorizontalTieBreakExact e nextPt false true = true ↔
      exactX e nextPt.y < (nextPt.x : Rat)) ∧
    (doHorizontalTieBreakExact e nextPt false false = true ↔
      exactX e nextPt.y ≤ (nextPt.x : Rat)) := by
  rcases cmpExactXInt_exact e nextPt.y nextPt.x hnh with ⟨hLt, hEq, hGt⟩
  have hf : ¬(false = true) := by decide
  unfold doHorizontalTieBreakExact; dsimp only
  refine ⟨by rw [ite_eq_left rfl, ite_eq_left rfl, decide_eq_true_eq]; exact hGt,
          ?_,
          by rw [ite_eq_right hf, ite_eq_left rfl, decide_eq_true_eq]; exact hLt,
          ?_⟩
  · rw [ite_eq_left rfl, ite_eq_right hf, decide_eq_true_eq]
    constructor
    · intro hge
      rcases Int.lt_or_eq_of_le hge with hgt | h0
      · exact Rat.le_of_lt (hGt.mp hgt)
      · rw [hEq.mp h0.symm]; exact Rat.le_refl
    · intro hle
      by_cases hlt : cmpExactXInt e nextPt.y nextPt.x < 0
      · exact False.elim (Rat.not_lt.mpr hle (hLt.mp hlt))
      · exact Int.not_lt.mp hlt
  · rw [ite_eq_right hf, ite_eq_right hf, decide_eq_true_eq]
    constructor
    · intro hle
      rcases Int.lt_or_eq_of_le hle with hlt | h0
      · exact Rat.le_of_lt (hLt.mp hlt)
      · rw [hEq.mp h0]; exact Rat.le_refl
    · intro hle
      by_cases hgt : cmpExactXInt e nextPt.y nextPt.x > 0
      · exact False.elim (Rat.not_lt.mpr hle (hGt.mp hgt))
      · exact Int.not_lt.mp hgt

/--
  Concrete witness on Carbon's `2^58` horizontal-band edge (`TestIssueFixes.cpp`, exact overlap
  right triangle `19 * 19 / 2 = 180.5`).
-/
public theorem carbon_2p58_horz_band_witness :
    let K : Int := 2^58
    let eBot : PointI64 := { x := Int64.ofInt 0, y := Int64.ofInt (K + 1000), z := 0 }
    let eTop : PointI64 := { x := Int64.ofInt (K + 33), y := Int64.ofInt 969, z := 0 }
    let horzY1 : Int64 := Int64.ofInt (K / 2 + 101000)
    let horzY2 : Int64 := Int64.ofInt (K / 2 - 99000)
    let horzL : Int64 := Int64.ofInt (-1000)
    let horzR : Int64 := Int64.ofInt (K / 2 - 99980)
    let e : ActiveEdge :=
      { bot := eBot.toPoint64, top := eTop.toPoint64, currX := K / 2 - 99969 }
    ValidI64 eBot ∧ ValidI64 eTop ∧
    cmpExactXInt e horzY1.toInt horzR.toInt = -1 ∧
    doHorizontalBreakExact e horzY1.toInt horzL.toInt horzR.toInt true = false ∧
    cmpExactXInt e horzY2.toInt horzR.toInt = 1 ∧
    doHorizontalBreakExact e horzY2.toInt horzL.toInt horzR.toInt true = true ∧
    (doHorizontalCrossPtI64 eBot eTop horzY1).x.toInt = K / 2 - 99999 ∧
    horzL.toInt ≤ (doHorizontalCrossPtI64 eBot eTop horzY1).x.toInt ∧
    (doHorizontalCrossPtI64 eBot eTop horzY1).x.toInt ≤ horzR.toInt ∧
    ratAbs (((doHorizontalCrossPtI64 eBot eTop horzY1).x.toInt : Rat) -
      exactX e horzY1.toInt) ≤ (1 : Rat) / 2 := by
  dsimp only
  let K : Int := 2^58
  let eBot : PointI64 := { x := Int64.ofInt 0, y := Int64.ofInt (K + 1000), z := 0 }
  let eTop : PointI64 := { x := Int64.ofInt (K + 33), y := Int64.ofInt 969, z := 0 }
  let horzY1 : Int64 := Int64.ofInt (K / 2 + 101000)
  have hBot : ValidI64 eBot := ⟨by unfold ValidCoord MIN_COORD MAX_COORD; decide,
                                 by unfold ValidCoord MIN_COORD MAX_COORD; decide⟩
  have hTop : ValidI64 eTop := ⟨by unfold ValidCoord MIN_COORD MAX_COORD; decide,
                                 by unfold ValidCoord MIN_COORD MAX_COORD; decide⟩
  have hSpec := exactRoundedXI64_spec eBot eTop horzY1 hBot hTop
    (by decide) (by decide) (by decide)
  exact ⟨hBot, hTop, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    hSpec.2.2.1⟩

/-! ## 5. Exact `InsertLeftEdge` Finger Guard (`8214b3f`) -/

private theorem splitInsertPos_append_of_all_valid (pre post : List ActiveFull)
    (newcomer : ActiveFull)
    (hall : ∀ x ∈ pre, isValidAelOrderExact x newcomer = true) :
    splitInsertPos (pre ++ post) newcomer =
      (pre ++ (splitInsertPos post newcomer).1, (splitInsertPos post newcomer).2) := by
  induction pre with
  | nil => rfl
  | cons a rest ih =>
    have ha : isValidAelOrderExact a newcomer = true := hall a (List.Mem.head _)
    have hrest : ∀ x ∈ rest, isValidAelOrderExact x newcomer = true :=
      fun x hx => hall x (List.Mem.tail _ hx)
    rw [List.cons_append]
    change (if isValidAelOrderExact a newcomer then
        let r := splitInsertPos (rest ++ post) newcomer
        (a :: r.1, r.2)
      else ([], a :: (rest ++ post))) = _
    rw [ite_eq_left ha, ih hrest]; rfl

/--
  Abstract soundness of the `InsertLeftEdge` finger guard.
-/
public theorem splitInsertPosWithFinger_eq_splitInsertPos (pre : List ActiveFull)
    (finger : ActiveFull) (post : List ActiveFull) (newcomer : ActiveFull)
    (hmono : insertLeftFingerGuard pre finger newcomer = true →
      ∀ x ∈ pre, isValidAelOrderExact x newcomer = true) :
    splitInsertPosWithFinger pre finger post newcomer =
      splitInsertPos (pre ++ finger :: post) newcomer := by
  unfold splitInsertPosWithFinger
  by_cases hg : insertLeftFingerGuard pre finger newcomer = true
  · rw [ite_eq_left hg]
    have hallPre := hmono hg
    have hfin : isValidAelOrderExact finger newcomer = true := by
      unfold insertLeftFingerGuard at hg
      exact (Bool.and_eq_true _ _).mp hg |>.1
    rw [splitInsertPos_append_of_all_valid pre (finger :: post) newcomer hallPre]
    have hstep : splitInsertPos (finger :: post) newcomer =
        (finger :: (splitInsertPos post newcomer).1, (splitInsertPos post newcomer).2) := by
      change (if isValidAelOrderExact finger newcomer then
          let r := splitInsertPos post newcomer; (finger :: r.1, r.2)
        else ([], finger :: post)) = _
      rw [ite_eq_left hfin]
    rw [hstep]
  · rw [ite_eq_right hg]

private theorem exactXQ_sub_exactX (e : ActiveEdge) (y : Int) (y' : Rat) :
    exactXQ e y' - exactX e y =
      (((e.top.x - e.bot.x : Int) : Rat) / ((e.bot.y - e.top.y : Int) : Rat)) *
      ((y : Rat) - y') := by
  unfold exactXQ exactX; dsimp only
  rw [r_add_sub_add_left, Rat.intCast_mul, Rat.intCast_sub (e.bot.y) y,
      Rat.div_def, Rat.div_def, ← r_sub_mul, ← r_mul_sub,
      Rat.mul_assoc (((e.top.x - e.bot.x : Int) : Rat)),
      Rat.mul_comm ((e.bot.y : Rat) - y' - ((e.bot.y : Rat) - (y : Rat))),
      ← Rat.mul_assoc, ← Rat.div_def]
  congr 1
  rw [Rat.sub_eq_add_neg (e.bot.y : Rat) y', Rat.sub_eq_add_neg (e.bot.y : Rat) (y : Rat),
      r_add_sub_add_left, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem exactXQ_affine_eq_at_bot (a b : ActiveEdge) (y : Int)
    (heq : exactX a y = exactX b y) (y' : Rat) :
    exactXQ b y' - exactXQ a y' =
      (((b.top.x - b.bot.x : Int) : Rat) / ((b.bot.y - b.top.y : Int) : Rat) -
       ((a.top.x - a.bot.x : Int) : Rat) / ((a.bot.y - a.top.y : Int) : Rat)) *
      ((y : Rat) - y') := by
  have hsplit : exactXQ b y' - exactXQ a y' =
      (exactXQ b y' - exactX b y) - (exactXQ a y' - exactX a y) := by
    rw [← heq,
        Rat.sub_eq_add_neg (exactXQ b y') (exactX a y),
        Rat.sub_eq_add_neg (exactXQ a y') (exactX a y),
        Rat.sub_eq_add_neg (exactXQ b y' + -exactX a y),
        Rat.neg_add, Rat.neg_neg, Rat.add_assoc (exactXQ b y'),
        Rat.add_left_comm (-exactX a y) (-exactXQ a y') (exactX a y),
        r_neg_add, Rat.add_zero, ← Rat.sub_eq_add_neg]
  rw [hsplit, exactXQ_sub_exactX b y y', exactXQ_sub_exactX a y y', ← r_sub_mul]

private theorem exactXQ_lt_all_below_of_one (a b : ActiveEdge) (y : Int) (y0 : Rat)
    (heq : exactX a y = exactX b y) (hy0 : y0 < (y : Rat))
    (hlt0 : exactXQ a y0 < exactXQ b y0) :
    ∀ y' : Rat, y' < (y : Rat) → exactXQ a y' < exactXQ b y' := by
  intro y' hy'
  have hd0 := exactXQ_affine_eq_at_bot a b y heq y0
  have hd' := exactXQ_affine_eq_at_bot a b y heq y'
  let m := ((b.top.x - b.bot.x : Int) : Rat) / ((b.bot.y - b.top.y : Int) : Rat) -
           ((a.top.x - a.bot.x : Int) : Rat) / ((a.bot.y - a.top.y : Int) : Rat)
  have hpos0 : 0 < m * ((y : Rat) - y0) := by
    change 0 < _ * ((y : Rat) - y0)
    rw [← hd0]; exact (Rat.lt_iff_sub_pos _ _).mp hlt0
  have hdy0 : 0 < (y : Rat) - y0 := (Rat.lt_iff_sub_pos _ _).mp hy0
  have hmPos : 0 < m := by
    by_cases hlt : 0 < m
    · exact hlt
    · have hnp : 0 ≤ -m := by
        have h := (Rat.le_iff_sub_nonneg m 0).mp (Rat.not_lt.mp hlt)
        rwa [r_zero_sub] at h
      have hmul := Rat.mul_nonneg hnp (Rat.le_of_lt hdy0)
      rw [Rat.neg_mul, ← r_zero_sub, ← Rat.le_iff_sub_nonneg] at hmul
      exact False.elim (Rat.not_lt.mpr hmul hpos0)
  rw [Rat.lt_iff_sub_pos, hd']
  exact Rat.mul_pos hmPos ((Rat.lt_iff_sub_pos _ _).mp hy')

/--
  Geometric soundness of `InsertLeftEdge` finger guard (`clipper.engine.cpp:1605-1607`).
-/
public theorem insertLeftFingerGuard_exactX_ordered_sound (pre : List ActiveFull)
    (finger : ActiveFull) (post : List ActiveFull) (newcomer : ActiveFull)
    (hn_nh : newcomer.top.y < newcomer.bot.y)
    (hpreSpan : ∀ x ∈ pre, x.top.y < newcomer.bot.y ∧ newcomer.bot.y ≤ x.bot.y)
    (hpreOrdered : ∀ prev, pre.getLast? = some prev → ∀ x ∈ pre,
      x = prev ∨
      exactX x.toEdge newcomer.bot.y < exactX prev.toEdge newcomer.bot.y ∨
      (exactX x.toEdge newcomer.bot.y = exactX prev.toEdge newcomer.bot.y ∧
        ∀ y' : Rat, y' < (newcomer.bot.y : Rat) →
          exactXQ x.toEdge y' < exactXQ prev.toEdge y')) :
    splitInsertPosWithFinger pre finger post newcomer =
      splitInsertPos (pre ++ finger :: post) newcomer := by
  apply splitInsertPosWithFinger_eq_splitInsertPos
  intro hg x hx
  cases hlast : pre.getLast? with
  | none =>
    cases pre with
    | nil => cases hx
    | cons a as =>
      cases as with
      | nil => cases hlast
      | cons b bs =>
        change (b :: bs).getLast? = none at hlast
        exact False.elim (List.cons_ne_nil b bs (List.getLast?_eq_none_iff.mp hlast))
  | some prev =>
    have hprevMem : prev ∈ pre := List.mem_of_getLast? hlast
    have hprevValid : isValidAelOrderExact prev newcomer = true := by
      unfold insertLeftFingerGuard at hg
      rw [hlast] at hg
      exact (Bool.and_eq_true _ _).mp hg |>.2
    have hprevSpan := hpreSpan prev hprevMem
    have hxSpan := hpreSpan x hx
    have hPrevComp := isValidAelOrderExact_complete prev newcomer hprevSpan hn_nh
    have hXComp := isValidAelOrderExact_complete x newcomer hxSpan hn_nh
    have hprevLe : exactX prev.toEdge newcomer.bot.y ≤ (newcomer.bot.x : Rat) := by
      by_cases hle : exactX prev.toEdge newcomer.bot.y ≤ (newcomer.bot.x : Rat)
      · exact hle
      · have hfalse := hPrevComp.2.1 (Rat.not_le.mp hle)
        rw [hprevValid] at hfalse; cases hfalse
    rcases hpreOrdered prev hlast x hx with rfl | hlt | ⟨heqX, hslope⟩
    · exact hprevValid
    · exact hXComp.1 (rat_lt_of_lt_of_le hlt hprevLe)
    · by_cases hstrict : exactX prev.toEdge newcomer.bot.y < (newcomer.bot.x : Rat)
      · rw [← heqX] at hstrict; exact hXComp.1 hstrict
      · have hprevEq : exactX prev.toEdge newcomer.bot.y = (newcomer.bot.x : Rat) :=
          Rat.le_antisymm hprevLe (Rat.not_lt.mp hstrict)
        have hnewcAt : exactX newcomer.toEdge newcomer.bot.y = (newcomer.bot.x : Rat) :=
          exactX_at_bot newcomer.toEdge hn_nh
        have hprevLeSlope : ∀ y' : Rat, y' < (newcomer.bot.y : Rat) →
            exactXQ prev.toEdge y' ≤ exactXQ newcomer.toEdge y' := by
          intro y' hy'
          by_cases hle : exactXQ prev.toEdge y' ≤ exactXQ newcomer.toEdge y'
          · exact hle
          · have hall := exactXQ_lt_all_below_of_one newcomer.toEdge prev.toEdge newcomer.bot.y y'
              (hnewcAt.trans hprevEq.symm) hy' (Rat.not_le.mp hle)
            have hfalse := hPrevComp.2.2.2.2 (fun z _ hz => hall z hz)
            rw [hprevValid] at hfalse; cases hfalse
        exact hXComp.2.2.2.1 (fun z _ hz =>
          rat_lt_of_lt_of_le (hslope z hz) (hprevLeSlope z hz))

/--
  Concrete counterexample showing why commit `8214b3f` replaced `curr_x < e.curr_x` in
  `InsertLeftEdge`.
-/
public theorem insertLeftFingerGuard_currX_drift_witness :
    let K : Int := 2^58
    let y : Int := K / 2 + 101000
    let prev : ActiveFull :=
      { bot := ⟨0, K + 1000, 0⟩, top := ⟨K + 33, 969, 0⟩, currX := K / 2 - 100030,
        windDx := -1, windCnt := 0, windCnt2 := 0, polytype := .subject, isOpen := false,
        isLeftBound := true, joinWith := .noJoin, outrec := none, isMaximaTop := false,
        localMinY := K + 1000, nextPt := ⟨K + 33, 969, 0⟩, prevPrevPt := ⟨0, K + 1000, 0⟩ }
    let finger : ActiveFull :=
      { prev with bot := ⟨K / 2 - 100010, y, 0⟩, top := ⟨K / 2 - 100010, 0, 0⟩,
                  currX := K / 2 - 100010, localMinY := y }
    let newcomer : ActiveFull :=
      { prev with bot := ⟨K / 2 - 100005, y, 0⟩, top := ⟨K / 2 - 100005, 0, 0⟩,
                  currX := K / 2 - 100005, localMinY := y }
    prev.currX < newcomer.currX ∧
    finger.currX < newcomer.currX ∧
    isValidAelOrderExact prev newcomer = false ∧
    insertLeftFingerGuard [prev] finger newcomer = false := by
  decide

/-! ## 6. `HasVertexPinch` Soundness (`clipper.engine.h:827-841`, commit `313a6ad`) -/

private theorem pt2DLt_irrefl (a : Int × Int) : pt2DLt a a = false := by
  unfold pt2DLt; rw [decide_eq_false_iff_not]
  rintro (h | ⟨_, h⟩) <;> exact Int.lt_irrefl _ h

private theorem pt2DLt_trans {a b c : Int × Int}
    (h1 : pt2DLt a b = true) (h2 : pt2DLt b c = true) : pt2DLt a c = true := by
  unfold pt2DLt at *; simp only [decide_eq_true_eq] at *
  rcases h1 with hx1 | ⟨he1, hy1⟩ <;> rcases h2 with hx2 | ⟨he2, hy2⟩
  · exact Or.inl (Int.lt_trans hx1 hx2)
  · exact Or.inl (he2 ▸ hx1)
  · exact Or.inl (he1.symm ▸ hx2)
  · exact Or.inr ⟨he1.trans he2, Int.lt_trans hy1 hy2⟩

private theorem pt2DLt_total_le {a b : Int × Int} (h : pt2DLt a b = false) :
    b = a ∨ pt2DLt b a = true := by
  unfold pt2DLt at *
  rw [decide_eq_false_iff_not] at h
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by_⟩
  by_cases hbx : bx < ax
  · exact Or.inr (decide_eq_true (Or.inl hbx))
  · have hxeq : bx = ax :=
      Int.le_antisymm (Int.not_lt.mp fun hlt => h (Or.inl hlt)) (Int.not_lt.mp hbx)
    subst hxeq
    by_cases hby : by_ < ay
    · exact Or.inr (decide_eq_true (Or.inr ⟨rfl, hby⟩))
    · have hyeq : by_ = ay :=
        Int.le_antisymm
          (Int.not_lt.mp fun hay => h (Or.inr ⟨rfl, hay⟩))
          (Int.not_lt.mp hby)
      subst hyeq; exact Or.inl rfl

private theorem insertPt2D_perm (x : Int × Int) (l : List (Int × Int)) :
    (insertPt2D x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    change (if pt2DLt x y then x :: y :: ys else y :: insertPt2D x ys).Perm (x :: y :: ys)
    by_cases h : pt2DLt x y = true
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem sortPt2D_perm (l : List (Int × Int)) : (sortPt2D l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertPt2D_perm x (sortPt2D xs)).trans (List.Perm.cons x ih)

private theorem insertPt2D_sorted (x : Int × Int) {l : List (Int × Int)}
    (hs : List.Pairwise (fun a b => a = b ∨ pt2DLt a b = true) l) :
    List.Pairwise (fun a b => a = b ∨ pt2DLt a b = true) (insertPt2D x l) := by
  induction hs with
  | nil => exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | @cons y ys hy hys ih =>
    change List.Pairwise _ (if pt2DLt x y then x :: y :: ys else y :: insertPt2D x ys)
    by_cases h : pt2DLt x y = true
    · rw [ite_eq_left h]
      refine List.Pairwise.cons ?_ (List.Pairwise.cons hy hys)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact Or.inr h
      · exact (hy z hmem).elim (fun e => Or.inr (e ▸ h)) (fun hlt => Or.inr (pt2DLt_trans h hlt))
    · rw [ite_eq_right h]
      refine List.Pairwise.cons ?_ ih
      intro z hz
      rcases List.mem_cons.mp ((insertPt2D_perm x ys).subset hz) with rfl | hysMem
      · exact pt2DLt_total_le (Bool.eq_false_iff.mpr h)
      · exact hy z hysMem

private theorem sortPt2D_sorted (l : List (Int × Int)) :
    List.Pairwise (fun a b => a = b ∨ pt2DLt a b = true) (sortPt2D l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insertPt2D_sorted x ih

private theorem nodup_of_sorted_noAdjDup {s : List (Int × Int)}
    (hs : List.Pairwise (fun a b => a = b ∨ pt2DLt a b = true) s)
    (hno : hasAdjDupPt2D s = false) :
    s.Nodup := by
  induction s with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
    | cons b tail =>
      change ((a == b) || hasAdjDupPt2D (b :: tail)) = false at hno
      rcases Bool.or_eq_false_iff.mp hno with ⟨hneB, hnoTail⟩
      have habNe : a ≠ b := fun heq => by subst heq; rw [beq_self_eq_true] at hneB; cases hneB
      rcases List.pairwise_cons.mp hs with ⟨haAll, hbTail⟩
      have habLt : pt2DLt a b = true :=
        (haAll b (List.Mem.head _)).elim (fun h => absurd h habNe) id
      refine List.pairwise_cons.mpr ⟨?_, ih hbTail hnoTail⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact habNe
      · have hazLt : pt2DLt a z = true :=
          ((List.pairwise_cons.mp hbTail).1 z hzt).elim (fun h => h ▸ habLt) (pt2DLt_trans habLt)
        intro heq; subst heq; rw [pt2DLt_irrefl] at hazLt; cases hazLt

/-- Unconditional soundness when `total ≥ 4`: `hasVertexPinch = false` implies `Nodup`. -/
public theorem hasVertexPinch_sound_of_len_ge4 (paths : List (List Point64))
    (hlen : 4 ≤ (flattenPts2D paths).length)
    (hno : hasVertexPinch paths = false) :
    (flattenPts2D paths).Nodup := by
  unfold hasVertexPinch at hno; dsimp only at hno
  rw [ite_eq_right (Nat.not_lt.mpr hlen)] at hno
  exact (sortPt2D_perm (flattenPts2D paths)).nodup_iff.mp
    (nodup_of_sorted_noAdjDup (sortPt2D_sorted (flattenPts2D paths)) hno)

private theorem nodup_getElem_ne {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) :
    l[i] ≠ l[j] := by
  induction l generalizing i j with
  | nil => cases hi
  | cons a rest ih =>
    rcases List.pairwise_cons.mp hnd with ⟨haNotMem, hrestNd⟩
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact haNotMem _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact Ne.symm (haNotMem _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hrestNd (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (fun h => hne (congrArg Nat.succ h))

private theorem flatMap_eq_take_drop {α β : Type} (f : α → List β) (xs : List α)
    {c : Nat} (hc : c < xs.length) :
    xs.flatMap f = (xs.take c).flatMap f ++ f xs[c] ++ (xs.drop (c + 1)).flatMap f := by
  conv => lhs; rw [← List.take_append_drop c xs, List.drop_eq_getElem_cons hc]
  rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]

private theorem getElem_eq_of_eq {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) : xs[i]'hi = xs[j]'hj := by
  subst h; rfl

private theorem eq2D_false_to_ne {u v : Point64} (hf : u.eq2D v = false) :
    (u.x, u.y) ≠ (v.x, v.y) := by
  intro heq
  have hx : u.x = v.x := congrArg Prod.fst heq
  have hy : u.y = v.y := congrArg Prod.snd heq
  unfold Point64.eq2D at hf; rw [hx, hy, beq_self_eq_true, beq_self_eq_true] at hf; cases hf

private theorem ne_to_eq2D_false {u v : Point64} (hne : (u.x, u.y) ≠ (v.x, v.y)) :
    u.eq2D v = false := by
  unfold Point64.eq2D
  by_cases hx : u.x = v.x
  · by_cases hy : u.y = v.y
    · exact False.elim (hne (by rw [hx, hy]))
    · rw [beq_false_of_ne hy, Bool.and_false]
  · rw [beq_false_of_ne hx, Bool.false_and]

private theorem nodup_triple {α : Type} {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : [a, b, c].Nodup := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil))
  · intro z hz; rcases List.mem_cons.mp hz with rfl | hz2
    · exact hab
    · rcases List.mem_cons.mp hz2 with rfl | hz3
      · exact Ne.symm hca
      · cases hz3
  · intro z hz; rcases List.mem_cons.mp hz with rfl | hz2
    · exact hbc
    · cases hz2

private theorem nodup_map_len3 (p : List Point64) (hp3 : 3 ≤ p.length) (hn4 : ¬(4 ≤ p.length))
    (hcadj : ∀ (k : Nat) (hk : k < p.length),
      p[k].eq2D (p[(k + 1) % p.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k) hk))) =
        false) :
    (p.map (fun pt => (pt.x, pt.y))).Nodup := by
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, tail4⟩⟩⟩⟩
  · exact absurd hp3 (by decide)
  · exact absurd hp3 (by decide : ¬(3 ≤ 1))
  · exact absurd hp3 (by decide : ¬(3 ≤ 2))
  · have h2 : c.eq2D ([a, b, c][3 % 3]'(Nat.mod_lt 3 (by decide))) = false :=
      hcadj 2 (by decide : 2 < 3)
    rw [getElem_eq_of_eq [a, b, c] _ (Nat.zero_lt_succ 2) (Nat.mod_self 3)] at h2
    exact nodup_triple (eq2D_false_to_ne (hcadj 0 (by decide : 0 < 3)))
      (eq2D_false_to_ne (hcadj 1 (by decide : 1 < 3))) (eq2D_false_to_ne h2)
  · exact False.elim (hn4 (Nat.le_add_left 4 tail4.length))

private theorem nodup_flatMap_lt_ne (paths : List (List Point64))
    (hnd : (flattenPts2D paths).Nodup) {a b : Nat}
    (ha : a < paths.length) (hb : b < paths.length)
    {va vb : Nat} (hva : va < paths[a].length) (hvb : vb < paths[b].length) (hlt : a < b) :
    (paths[a][va].x, paths[a][va].y) ≠ (paths[b][vb].x, paths[b][vb].y) := by
  let f : List Point64 → List (Int × Int) := fun p => p.map (fun pt => (pt.x, pt.y))
  have hndCopy : (paths.flatMap f).Nodup := hnd
  rw [flatMap_eq_take_drop f paths ha] at hndCopy
  have hdisj := (List.nodup_append.mp hndCopy).2.2
  have hmemA : (paths[a][va].x, paths[a][va].y) ∈ (paths.take a).flatMap f ++ f paths[a] :=
    List.mem_append_right _ (List.mem_map.mpr ⟨paths[a][va], List.getElem_mem hva, rfl⟩)
  have ha1_le_b : a + 1 ≤ b := Nat.succ_le_of_lt hlt
  have hdropIdx : b - (a + 1) < (paths.drop (a + 1)).length := by
    rw [List.length_drop]; exact Nat.sub_lt_sub_right ha1_le_b hb
  have hmemB : (paths[b][vb].x, paths[b][vb].y) ∈ (paths.drop (a + 1)).flatMap f := by
    rw [List.mem_flatMap]
    refine ⟨(paths.drop (a + 1))[b - (a + 1)], List.getElem_mem hdropIdx, ?_⟩
    rw [(List.getElem_drop).trans (getElem_eq_of_eq paths _ hb (Nat.add_sub_of_le ha1_le_b))]
    exact List.mem_map.mpr ⟨paths[b][vb], List.getElem_mem hvb, rfl⟩
  exact hdisj _ hmemA _ hmemB

/--
  `hasVertexPinch_sound`: For any collection of valid closed contours (`p.length ≥ 3` and
  cyclically consecutive vertices are 2D-distinct), if `hasVertexPinch paths = false`, then
  all vertices across all contours are pairwise 2D-distinct.
-/
public theorem hasVertexPinch_sound (paths : List (List Point64))
    (hclosed : ∀ p ∈ paths, 3 ≤ p.length ∧
      ∀ (k : Nat) (hk : k < p.length),
        p[k].eq2D (p[(k + 1) % p.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k) hk))) =
          false)
    (hno : hasVertexPinch paths = false) :
    (flattenPts2D paths).Nodup ∧
    (∀ (i j : Nat) (hi : i < (flattenPts2D paths).length)
      (hj : j < (flattenPts2D paths).length), i ≠ j →
      (flattenPts2D paths)[i] ≠ (flattenPts2D paths)[j]) ∧
    (∀ (ci cj : Nat) (hci : ci < paths.length) (hcj : cj < paths.length)
      (vi vj : Nat) (hvi : vi < paths[ci].length) (hvj : vj < paths[cj].length),
      (ci, vi) ≠ (cj, vj) → paths[ci][vi].eq2D paths[cj][vj] = false) := by
  let f : List Point64 → List (Int × Int) := fun p => p.map (fun pt => (pt.x, pt.y))
  have hnd : (flattenPts2D paths).Nodup := by
    by_cases hlen : 4 ≤ (flattenPts2D paths).length
    · exact hasVertexPinch_sound_of_len_ge4 paths hlen hno
    · cases paths with
      | nil => exact List.Pairwise.nil
      | cons p1 rest =>
        cases rest with
        | nil =>
          rcases hclosed p1 (List.Mem.head _) with ⟨hp3, hcadj⟩
          have hfp : flattenPts2D [p1] = f p1 := List.append_nil _
          rw [hfp] at hlen ⊢; rw [List.length_map] at hlen
          exact nodup_map_len3 p1 hp3 hlen hcadj
        | cons p2 tail =>
          exfalso; apply hlen
          have h1 := (hclosed p1 (List.Mem.head _)).1
          have h2 := (hclosed p2 (List.Mem.tail _ (List.Mem.head _))).1
          change 4 ≤ (f p1 ++ (f p2 ++ tail.flatMap f)).length
          rw [List.length_append, List.length_append, List.length_map, List.length_map,
              ← Nat.add_assoc]
          exact Nat.le_trans (by decide : 4 ≤ 3 + 3)
            (Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_add_right _ _))
  refine ⟨hnd, fun i j hi hj hne => nodup_getElem_ne hnd hi hj hne, ?_⟩
  intro ci cj hci hcj vi vj hvi hvj hnePair
  apply ne_to_eq2D_false
  by_cases hceq : ci = cj
  · subst hceq
    have hviNe : vi ≠ vj := fun h => hnePair (by rw [h])
    have hndCopy : (paths.flatMap f).Nodup := hnd
    rw [flatMap_eq_take_drop f paths hci] at hndCopy
    have hmidNd : (f paths[ci]).Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp hndCopy).1).2.1
    have hne := nodup_getElem_ne hmidNd
      (by rw [List.length_map]; exact hvi) (by rw [List.length_map]; exact hvj) hviNe
    rwa [List.getElem_map, List.getElem_map] at hne
  · by_cases hlt : ci < cj
    · exact nodup_flatMap_lt_ne paths hnd hci hcj hvi hvj hlt
    · have hgt : cj < ci :=
        (Nat.lt_or_eq_of_le (Nat.not_lt.mp hlt)).elim id (fun e => absurd e.symm hceq)
      exact Ne.symm (nodup_flatMap_lt_ne paths hnd hcj hci hvj hvi hgt)

end LeanQbe.T.Examples.Clipper2.Proofs
