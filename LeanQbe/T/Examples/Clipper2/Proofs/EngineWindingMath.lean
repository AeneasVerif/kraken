/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
import LeanQbe.T.Examples.Clipper2.Proofs.EngineArithMath
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.EngineWindingMath: Sweep-wide exact-X AEL and cumulative
  winding invariant preservation proofs (`AelPairOrderedAt`, `AelSpanValid`, `AelWindingValid`,
  `AelInvariantAt`) across `SetWindCountForClosedPathEdge`, `IntersectEdges`,
  `InsertLocalMinPair`, `DeleteAdjacentPair`, `BuildIntersectList`, and `UpdateEdgeIntoAEL`,
  discharging `hw1`/`hw2` unconditionally for `IsContributingClosed`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

public section

/-! ## 1. Sweep-Wide Exact-X AEL & Cumulative Winding Invariant Definitions -/

/-- Exact pairwise AEL order at scanline `y` (exact X, breaking ties by slope above `y`). -/
def AelPairOrderedAt (y : Int) (e1 e2 : ActiveFull) : Prop :=
  !e1.isHorizontal → !e2.isHorizontal →
  exactX e1.toEdge y < exactX e2.toEdge y ∨
  (exactX e1.toEdge y = exactX e2.toEdge y ∧
    ∀ y' : Rat, ((max e1.top.y e2.top.y : Int) : Rat) ≤ y' → y' < (y : Rat) →
      exactXQ e1.toEdge y' ≤ exactXQ e2.toEdge y')

/-- Scanbeam Y-span & coordinate validity for every edge in `ael`. -/
def AelSpanValid (y : Int) (ael : List ActiveFull) : Prop :=
  ∀ e ∈ ael, ValidPoint e.bot ∧ ValidPoint e.top ∧
    (if e.isHorizontal then e.bot.y = y ∧ e.top.y = y
     else e.top.y ≤ y ∧ y ≤ e.bot.y ∧ e.top.y < e.bot.y)

/-- Inductive exact cumulative winding invariant across every closed edge of `ael`. -/
def AelWindingValid (fr : FillRule) (ael : List ActiveFull) : Prop :=
  (∀ e ∈ ael, !e.isOpen → e.windDx = 1 ∨ e.windDx = -1) ∧
  ∀ (k : Nat) (hk : k < ael.length), !ael[k].isOpen →
    let pre := ael.take k
    let wBefore := sumWindDx pre (fun x => x.polytype == ael[k].polytype)
    let wOther := sumWindDx pre (fun x => x.polytype != ael[k].polytype)
    match fr with
    | .evenOdd =>
      ael[k].windCnt.natAbs = 1 ∧
      (ael[k].windCnt2 = 0 ∨ ael[k].windCnt2 = 1) ∧
      (ael[k].windCnt2 != 0) = fillPred .evenOdd wOther
    | _ =>
      ael[k].windCnt = expectedWindCnt wBefore ael[k].windDx ∧
      ael[k].windCnt2 = wOther

/-- Combined AEL invariant at scanline `y`. -/
def AelInvariantAt (fr : FillRule) (y : Int) (ael : List ActiveFull) : Prop :=
  AelSpanValid y ael ∧ ael.Pairwise (AelPairOrderedAt y) ∧ AelWindingValid fr ael

/-- Base case: the empty AEL `[]` satisfies `AelInvariantAt fr y []` for every `fr` and `y`. -/
theorem aelInvariant_empty (fr : FillRule) (y : Int) : AelInvariantAt fr y [] :=
  ⟨(fun _ h => nomatch h), List.Pairwise.nil,
   ⟨(fun _ h => nomatch h), (fun _ hk => nomatch hk)⟩⟩

/-! ## 2. Zero-`omega` Parity and `expectedWindCnt` Algebra -/

private theorem isOpen_false_of_closed {b : Bool} (h : (!decide (b = true)) = true) :
    b = false := by cases b <;> first | rfl | exact absurd h (d_false rfl)
private theorem match_fr_ite {α : Type} (fr : FillRule) (a b : α) :
    (match fr with | .evenOdd => a | _ => b) = if fr == .evenOdd then a else b := by
  cases fr <;> rfl
private theorem bne_evenOdd_eq_not (fr : FillRule) : (fr != .evenOdd) = !(fr == .evenOdd) := by
  cases fr <;> rfl
private theorem emod_two_cases (a : Int) : a % 2 = 0 ∨ a % 2 = 1 := by
  have h0 : 0 ≤ a % 2 := Int.emod_nonneg a (d_true rfl)
  have h2 : a % 2 < 2 := Int.emod_lt_of_pos a (d_true rfl)
  cases hr : a % 2 with
  | ofNat k =>
    rw [hr] at h2
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      cases k with
      | zero => exact Or.inr rfl
      | succ k =>
        exact absurd h2 (Int.not_lt.mpr (Int.ofNat_le.mpr
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))))
  | negSucc k => rw [hr] at h0; exact absurd h0 (Int.not_le.mpr (Int.negSucc_lt_zero k))
private theorem fillPred_evenOdd_add (a b : Int) :
    fillPred .evenOdd (a + b) = (fillPred .evenOdd a != fillPred .evenOdd b) := by
  dsimp only [fillPred]; rw [Int.add_emod]
  rcases emod_two_cases a with ha | ha <;> rcases emod_two_cases b with hb | hb <;>
    rw [ha, hb] <;> rfl
private theorem fillPred_evenOdd_unit (d : Int) (hd : d = 1 ∨ d = -1) :
    fillPred .evenOdd d = true := by rcases hd with rfl | rfl <;> rfl
private theorem unit_neg {d : Int} (hd : d = 1 ∨ d = -1) : -d = 1 ∨ -d = -1 := by
  rcases hd with rfl | rfl <;> first | exact Or.inr rfl | exact Or.inl rfl
private theorem ofNat_succ_add_neg1 (n : Nat) :
    (Int.ofNat (n + 1) : Int) + (-1) = Int.ofNat n := by
  change Int.subNatNat (n + 1) 1 = Int.ofNat n
  rw [Int.subNatNat_of_le (Nat.le_add_left 1 n), Nat.add_sub_cancel]; rfl
private theorem negSucc_succ_add_pos1 (n : Nat) : Int.negSucc (n + 1) + 1 = Int.negSucc n := by
  change Int.subNatNat 1 (n + 2) = Int.negSucc n
  unfold Int.subNatNat; rw [Nat.add_sub_cancel (n + 1) 1]
private theorem exp_ofNat_pos (n : Nat) : expectedWindCnt (Int.ofNat n) 1 = Int.ofNat (n + 1) := by
  unfold expectedWindCnt
  have h : (Int.ofNat n : Int) + 1 = Int.ofNat (n + 1) := rfl
  rw [h]; dsimp only; exact ite_eq_left (Nat.lt_succ_self n)
private theorem exp_ofNat_succ_neg (n : Nat) :
    expectedWindCnt (Int.ofNat (n + 1)) (-1) = Int.ofNat (n + 1) := by
  unfold expectedWindCnt; rw [ofNat_succ_add_neg1]; dsimp only
  exact ite_eq_right (Nat.not_lt.mpr (Nat.le_succ n))
private theorem exp_negSucc_neg (n : Nat) :
    expectedWindCnt (Int.negSucc n) (-1) = Int.negSucc (n + 1) := by
  unfold expectedWindCnt
  have h : Int.negSucc n + (-1) = Int.negSucc (n + 1) := rfl
  rw [h]; dsimp only; exact ite_eq_left (Nat.lt_succ_self (n + 1))

private theorem exp_negSucc_succ_pos (n : Nat) :
    expectedWindCnt (Int.negSucc (n + 1)) 1 = Int.negSucc (n + 1) := by
  unfold expectedWindCnt; rw [negSucc_succ_add_pos1]; dsimp only
  exact ite_eq_right (Nat.not_lt.mpr (Nat.le_succ (n + 1)))

private theorem expectedWindCnt_neg (w d : Int) :
    expectedWindCnt (-w) (-d) = -expectedWindCnt w d := by
  unfold expectedWindCnt; dsimp only; rw [← Int.neg_add, Int.natAbs_neg, Int.natAbs_neg]
  by_cases h : (w + d).natAbs > w.natAbs
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem expectedWindCnt_opp (w d : Int) (hd : d = 1 ∨ d = -1) :
    expectedWindCnt (w + d) (-d) = expectedWindCnt w d := by
  have h1 : ∀ u : Int, expectedWindCnt (u + 1) (-1) = expectedWindCnt u 1 := by
    intro u; cases u with
    | ofNat n =>
      have h : (Int.ofNat n : Int) + 1 = Int.ofNat (n + 1) := rfl
      rw [h, exp_ofNat_pos, exp_ofNat_succ_neg]
    | negSucc n =>
      cases n with
      | zero => rfl
      | succ n => rw [negSucc_succ_add_pos1, exp_negSucc_neg, exp_negSucc_succ_pos]
  rcases hd with rfl | rfl
  · exact h1 w
  · have h2 := (h1 (w + -1)).symm
    rwa [Int.add_assoc, show (-1 : Int) + 1 = 0 from rfl, Int.add_zero] at h2

private theorem expectedWindCnt_step_pos (w2 d : Int) (hd : d = 1 ∨ d = -1) :
    let wc2 := expectedWindCnt w2 1
    (if wc2 * 1 < 0 then
       if wc2.natAbs > 1 then (if 1 * d < 0 then wc2 else wc2 + d) else d
     else if 1 * d < 0 then wc2 else wc2 + d) =
    expectedWindCnt (w2 + 1) d := by
  dsimp only; cases w2 with
  | ofNat n =>
    have h1 : (Int.ofNat n : Int) + 1 = Int.ofNat (n + 1) := rfl
    have hnn : ¬((Int.ofNat (n + 1) : Int) * 1 < 0) := by
      rw [Int.mul_one]; exact Int.not_lt.mpr (Int.natCast_nonneg _)
    rw [exp_ofNat_pos, h1, ite_eq_right hnn]
    rcases hd with rfl | rfl
    · rw [exp_ofNat_pos]; rfl
    · rw [exp_ofNat_succ_neg]; rfl
  | negSucc n =>
    cases n with
    | zero => rcases hd with rfl | rfl <;> rfl
    | succ n =>
      cases n with
      | zero => rcases hd with rfl | rfl <;> rfl
      | succ n =>
        have hgt1 : (Int.negSucc (n + 1 + 1)).natAbs > 1 :=
          Nat.succ_lt_succ (Nat.zero_lt_succ (n + 1))
        have hmn : Int.negSucc (n + 1 + 1) * 1 < 0 := by
          rw [Int.mul_one]; exact Int.negSucc_lt_zero _
        rw [exp_negSucc_succ_pos, negSucc_succ_add_pos1, ite_eq_left hmn, ite_eq_left hgt1]
        rcases hd with rfl | rfl
        · rw [exp_negSucc_succ_pos, ite_eq_right (d_false rfl)]; exact negSucc_succ_add_pos1 _
        · rw [exp_negSucc_neg]; rfl

private theorem expectedWindCnt_step (w2Before d2 d : Int)
    (hd2 : d2 = 1 ∨ d2 = -1) (hd : d = 1 ∨ d = -1) :
    let wc2 := expectedWindCnt w2Before d2
    (if wc2 * d2 < 0 then
       if wc2.natAbs > 1 then (if d2 * d < 0 then wc2 else wc2 + d) else d
     else if d2 * d < 0 then wc2 else wc2 + d) =
    expectedWindCnt (w2Before + d2) d := by
  dsimp only; rcases hd2 with rfl | rfl
  · exact expectedWindCnt_step_pos w2Before d hd
  · have hpos := expectedWindCnt_step_pos (-w2Before) (-d) (unit_neg hd)
    dsimp only at hpos; rw [Int.mul_one] at hpos
    have hwc2 : expectedWindCnt w2Before (-1) = -expectedWindCnt (-w2Before) 1 := by
      rw [← expectedWindCnt_neg (-w2Before) 1, Int.neg_neg]
    have hmul1 : (-expectedWindCnt (-w2Before) 1) * (-1) = expectedWindCnt (-w2Before) 1 := by
      change (-expectedWindCnt (-w2Before) 1) * -(1 : Int) = _
      rw [Int.neg_mul_neg, Int.mul_one]
    have hmul2 : (-1 : Int) * d = 1 * (-d) := by
      change -(1 : Int) * d = _; rw [Int.neg_mul, Int.one_mul, Int.one_mul]
    have hneg_add : -expectedWindCnt (-w2Before) 1 + d = -(expectedWindCnt (-w2Before) 1 + -d) := by
      rw [Int.neg_add, Int.neg_neg]
    have hexp_r : expectedWindCnt (w2Before + -1) d = -expectedWindCnt (-w2Before + 1) (-d) := by
      rw [← expectedWindCnt_neg, Int.neg_add, Int.neg_neg, Int.neg_neg]
    rw [hwc2, hmul1, Int.natAbs_neg, hmul2, hneg_add, hexp_r, ← hpos]
    by_cases h1 : expectedWindCnt (-w2Before) 1 < 0
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : (expectedWindCnt (-w2Before) 1).natAbs > 1
      · rw [ite_eq_left h2, ite_eq_left h2]
        by_cases h3 : 1 * (-d) < 0 <;> simp only [h3, ↓reduceIte]
      · rw [ite_eq_right h2, ite_eq_right h2, Int.neg_neg]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h3 : 1 * (-d) < 0 <;> simp only [h3, ↓reduceIte]

private theorem same_step_pos1 (w0 d2 : Int) (hd2 : d2 = 1 ∨ d2 = -1) :
    let wc2 := expectedWindCnt (w0 + 1) d2
    (if wc2 - 1 == 0 then -wc2 else wc2 - 1) = expectedWindCnt w0 d2 := by
  dsimp only
  have hsub1 : ∀ x : Int, x - 1 = x + (-1) := fun _ => rfl
  cases w0 with
  | ofNat n =>
    cases n with
    | zero => rcases hd2 with rfl | rfl <;> rfl
    | succ n =>
      have h1 : (Int.ofNat (n + 1) : Int) + 1 = Int.ofNat (n + 1 + 1) := rfl
      rcases hd2 with rfl | rfl
      · rw [h1, exp_ofNat_pos, exp_ofNat_pos, hsub1, ofNat_succ_add_neg1]; rfl
      · rw [h1, exp_ofNat_succ_neg, exp_ofNat_succ_neg, hsub1, ofNat_succ_add_neg1]; rfl
  | negSucc n =>
    cases n with
    | zero => rcases hd2 with rfl | rfl <;> rfl
    | succ n =>
      cases n with
      | zero => rcases hd2 with rfl | rfl <;> rfl
      | succ n =>
        have h0 : Int.negSucc (n + 1) + (-1) = Int.negSucc (n + 1 + 1) := rfl
        have h1 : Int.negSucc (n + 1 + 1) + (-1) = Int.negSucc (n + 1 + 1 + 1) := rfl
        rcases hd2 with rfl | rfl
        · rw [negSucc_succ_add_pos1, exp_negSucc_succ_pos, exp_negSucc_succ_pos, hsub1, h0]; rfl
        · rw [negSucc_succ_add_pos1, exp_negSucc_neg, exp_negSucc_neg, hsub1, h1]; rfl

private theorem same_step_left (w0 d1 d2 : Int)
    (hd1 : d1 = 1 ∨ d1 = -1) (hd2 : d2 = 1 ∨ d2 = -1) :
    let wc2 := expectedWindCnt (w0 + d1) d2
    (if wc2 - d1 == 0 then -wc2 else wc2 - d1) = expectedWindCnt w0 d2 := by
  dsimp only; rcases hd1 with rfl | rfl
  · exact same_step_pos1 w0 d2 hd2
  · have hp := same_step_pos1 (-w0) (-d2) (unit_neg hd2)
    dsimp only at hp
    have hw : -w0 + 1 = -(w0 + -1) := by rw [Int.neg_add]; rfl
    rw [hw, expectedWindCnt_neg, expectedWindCnt_neg] at hp
    let wc2 := expectedWindCnt (w0 + -1) d2
    change (if -wc2 - 1 == 0 then - -wc2 else -wc2 - 1) = -expectedWindCnt w0 d2 at hp
    have hsub : -wc2 - 1 = -(wc2 - -1) := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]; rfl
    have hbeq : ((-wc2 - 1) == 0) = ((wc2 - -1) == 0) := by
      rw [hsub]
      by_cases hz : wc2 - -1 = 0
      · rw [hz]; rfl
      · have hnz : -(wc2 - -1) ≠ 0 := fun h => hz (by rw [← Int.neg_neg (wc2 - -1), h]; rfl)
        rw [beq_false_of_ne hz, beq_false_of_ne hnz]
    rw [hbeq, hsub, Int.neg_neg] at hp
    have hneg := congrArg Neg.neg hp
    rw [Int.neg_neg] at hneg; rw [← hneg]; dsimp only [wc2]
    cases (expectedWindCnt (w0 + -1) d2 - -1 == 0)
    · exact (Int.neg_neg _).symm
    · rfl

private theorem intersectEdgesWinding_same_step (w0 d1 d2 : Int)
    (hd1 : d1 = 1 ∨ d1 = -1) (hd2 : d2 = 1 ∨ d2 = -1) :
    let wc1 := expectedWindCnt w0 d1
    let wc2 := expectedWindCnt (w0 + d1) d2
    (if wc2 - d1 == 0 then -wc2 else wc2 - d1) = expectedWindCnt w0 d2 ∧
    (if wc1 + d2 == 0 then -wc1 else wc1 + d2) = expectedWindCnt (w0 + d2) d1 := by
  dsimp only; refine ⟨same_step_left w0 d1 d2 hd1 hd2, ?_⟩
  have hr := same_step_left (w0 + d2) (-d2) d1 (unit_neg hd2) hd1
  dsimp only at hr
  have hcancel : (w0 + d2) + -d2 = w0 := by
    rw [Int.add_assoc, Int.add_comm d2 (-d2), i_neg_add_self, Int.add_zero]
  have hsub : ∀ x : Int, x - -d2 = x + d2 := fun x => by rw [Int.sub_eq_add_neg, Int.neg_neg]
  rw [hcancel, hsub] at hr; exact hr

private theorem expectedWindCnt_pos_iffs_d1 (w : Int) :
    ((expectedWindCnt w 1).natAbs == 1) = (fillPred .nonZero w != fillPred .nonZero (w + 1)) ∧
    (expectedWindCnt w 1 == 1) = (fillPred .positive w != fillPred .positive (w + 1)) := by
  have hge2 : ∀ k : Nat, ¬(k + 1 + 1 = 1) := fun k h => Nat.succ_ne_zero k (Nat.succ.inj h)
  cases w with
  | ofNat n =>
    cases n with
    | zero => exact ⟨rfl, rfl⟩
    | succ m =>
      have h1 : (Int.ofNat (m + 1) : Int) + 1 = Int.ofNat (m + 1 + 1) := rfl
      have hne1 : ¬((Int.ofNat (m + 1 + 1) : Int) = 1) := fun h => hge2 m (Int.ofNat.inj h)
      rw [exp_ofNat_pos, h1]; dsimp only [Int.natAbs]
      rw [beq_false_of_ne (hge2 m), beq_false_of_ne hne1,
          show fillPred .nonZero (Int.ofNat (m + 1)) = true from
            decide_eq_true (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero m)),
          show fillPred .nonZero (Int.ofNat (m + 1 + 1)) = true from
            decide_eq_true (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _)),
          show fillPred .positive (Int.ofNat (m + 1)) = true from
            decide_eq_true (Int.ofNat_lt.mpr (Nat.zero_lt_succ m)),
          show fillPred .positive (Int.ofNat (m + 1 + 1)) = true from
            decide_eq_true (Int.ofNat_lt.mpr (Nat.zero_lt_succ _))]
      exact ⟨rfl, rfl⟩
  | negSucc n =>
    cases n with
    | zero => exact ⟨rfl, rfl⟩
    | succ m =>
      have hne1 : ¬(Int.negSucc (m + 1) = 1) :=
        Int.ne_of_lt (Int.lt_trans (Int.negSucc_lt_zero _) (d_true rfl))
      rw [exp_negSucc_succ_pos, negSucc_succ_add_pos1]
      dsimp only [Int.natAbs]
      rw [beq_false_of_ne (hge2 m), beq_false_of_ne hne1,
          show fillPred .nonZero (Int.negSucc (m + 1)) = true from
            decide_eq_true (Int.negSucc_ne_zero _),
          show fillPred .nonZero (Int.negSucc m) = true from
            decide_eq_true (Int.negSucc_ne_zero _),
          show fillPred .positive (Int.negSucc (m + 1)) = false from
            decide_eq_false (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero _))),
          show fillPred .positive (Int.negSucc m) = false from
            decide_eq_false (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero _)))]
      exact ⟨rfl, rfl⟩
private theorem expectedWindCnt_pos_iffs (w d : Int) (hd : d = 1 ∨ d = -1) :
    ((expectedWindCnt w d).natAbs == 1) = (fillPred .nonZero w != fillPred .nonZero (w + d)) ∧
    (expectedWindCnt w d == 1) = (fillPred .positive w != fillPred .positive (w + d)) := by
  rcases hd with rfl | rfl
  · exact expectedWindCnt_pos_iffs_d1 w
  · have hu := expectedWindCnt_pos_iffs_d1 (w + -1)
    have hcancel : (w + -1) + 1 = w := by
      rw [Int.add_assoc, show (-1 : Int) + 1 = 0 from rfl, Int.add_zero]
    have hopp : expectedWindCnt w (-1) = expectedWindCnt (w + -1) 1 := by
      have h := expectedWindCnt_opp (w + -1) 1 (Or.inl rfl); rwa [hcancel] at h
    have bne_comm : ∀ a b : Bool, (a != b) = (b != a) := by intro a b; cases a <;> cases b <;> rfl
    rw [hcancel] at hu
    rw [hopp, bne_comm (fillPred .nonZero w), bne_comm (fillPred .positive w)]; exact hu

private theorem expectedWindCnt_fill_iffs (w d : Int) (hd : d = 1 ∨ d = -1) :
    ((expectedWindCnt w d).natAbs == 1) = (fillPred .nonZero w != fillPred .nonZero (w + d)) ∧
    (expectedWindCnt w d == 1) = (fillPred .positive w != fillPred .positive (w + d)) ∧
    (expectedWindCnt w d == -1) = (fillPred .negative w != fillPred .negative (w + d)) := by
  have hp := expectedWindCnt_pos_iffs w d hd
  refine ⟨hp.1, hp.2, ?_⟩
  have hn := (expectedWindCnt_pos_iffs (-w) (-d) (unit_neg hd)).2
  rw [expectedWindCnt_neg, ← Int.neg_add] at hn
  have hneg_eq : (-expectedWindCnt w d == 1) = (expectedWindCnt w d == -1) := by
    by_cases h1 : expectedWindCnt w d = -1
    · rw [h1]; rfl
    · have h2 : -expectedWindCnt w d ≠ 1 := fun h => h1 (by
        rw [← Int.neg_neg (expectedWindCnt w d), h])
      rw [beq_false_of_ne h1, beq_false_of_ne h2]
  have hfp_neg : ∀ z : Int, fillPred .positive (-z) = fillPred .negative z := by
    intro z; unfold fillPred
    by_cases hz : z < 0
    · rw [decide_eq_true hz, decide_eq_true (Int.neg_pos_of_neg hz)]
    · have hnn : ¬(-z > 0) := fun hp' => hz (by
        have h0 := Int.neg_neg_of_pos hp'; rwa [Int.neg_neg] at h0)
      rw [decide_eq_false hz, decide_eq_false hnn]
  rwa [hneg_eq, hfp_neg w, hfp_neg (w + d)] at hn

/-! ## 3. Cumulative Winding Sums and Recursive `windValidFrom` Decomposition -/

private theorem sumWindDx_nil (p : ActiveFull → Bool) : sumWindDx [] p = 0 := rfl
private theorem sumWindDx_cons (x : ActiveFull) (xs : List ActiveFull) (p : ActiveFull → Bool) :
    sumWindDx (x :: xs) p = (if !x.isOpen && p x then x.windDx else 0) + sumWindDx xs p := by
  unfold sumWindDx
  let stepFn := fun (acc : Int) (e : ActiveFull) =>
    if (!e.isOpen && p e) = true then acc + e.windDx else acc
  have hshift : ∀ (l : List ActiveFull) (init : Int),
      l.foldl stepFn init = init + l.foldl stepFn 0 := by
    intro l; induction l with
    | nil => intro init; rw [List.foldl_nil, List.foldl_nil, Int.add_zero]
    | cons y ys ih =>
      intro init; simp only [List.foldl_cons, stepFn]
      by_cases hy : (!y.isOpen && p y) = true
      · rw [ite_eq_left hy, ite_eq_left hy, ih (init + y.windDx), ih (0 + y.windDx),
            Int.zero_add, Int.add_assoc]
      · rw [ite_eq_right hy, ite_eq_right hy, ih init]
  simp only [List.foldl_cons]
  by_cases hx : (!x.isOpen && p x) = true
  · rw [ite_eq_left hx, ite_eq_left hx, hshift xs (0 + x.windDx), Int.zero_add]
  · rw [ite_eq_right hx, ite_eq_right hx, Int.zero_add]
private theorem sumWindDx_append (l1 l2 : List ActiveFull) (p : ActiveFull → Bool) :
    sumWindDx (l1 ++ l2) p = sumWindDx l1 p + sumWindDx l2 p := by
  induction l1 with
  | nil => rw [List.nil_append, sumWindDx_nil, Int.zero_add]
  | cons x xs ih => rw [List.cons_append, sumWindDx_cons, sumWindDx_cons, ih, Int.add_assoc]
private theorem sumWindDx_reverse (l : List ActiveFull) (p : ActiveFull → Bool) :
    sumWindDx l.reverse p = sumWindDx l p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, sumWindDx_append, ih, sumWindDx_cons, sumWindDx_nil, Int.add_zero,
        sumWindDx_cons, Int.add_comm]
private theorem sumWindDx_zero_of_all_false (l : List ActiveFull) (p : ActiveFull → Bool)
    (h : ∀ x ∈ l, !x.isOpen → p x = false) : sumWindDx l p = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [sumWindDx_cons, ih (fun y hy => h y (List.mem_cons_of_mem x hy)), Int.add_zero]
    by_cases ho : (!x.isOpen) = true
    · rw [ho, Bool.true_and, h x (List.mem_cons_self ..) ho]; rfl
    · rw [Bool.eq_false_iff.mpr ho, Bool.false_and]; rfl

private abbrev otherPt (pt : PathType) : PathType := if pt == .subject then .clip else .subject
private theorem polytype_bne_eq_other (a b : PathType) : (a != b) = (a == otherPt b) := by
  cases a <;> cases b <;> rfl
private theorem polytype_bne_fun_eq (pt : PathType) :
    (fun x : ActiveFull => x.polytype != pt) =
    (fun x : ActiveFull => x.polytype == otherPt pt) := by
  funext x; exact polytype_bne_eq_other x.polytype pt
private abbrev windPayload (fr : FillRule) (wS wO dx wc wc2 : Int) : Prop :=
  if fr == .evenOdd then
    wc.natAbs = 1 ∧ (wc2 = 0 ∨ wc2 = 1) ∧ (wc2 != 0) = fillPred .evenOdd wO
  else wc = expectedWindCnt wS dx ∧ wc2 = wO
private abbrev edgeWindOk (fr : FillRule) (w : PathType → Int) (e : ActiveFull) : Prop :=
  (!decide (e.isOpen = true)) = true →
    (e.windDx = 1 ∨ e.windDx = -1) ∧
    windPayload fr (w e.polytype) (w (otherPt e.polytype)) e.windDx e.windCnt e.windCnt2
private abbrev stepW (w : PathType → Int) (e : ActiveFull) (pt : PathType) : Int :=
  w pt + if !e.isOpen && e.polytype == pt then e.windDx else 0
private abbrev addListW (w : PathType → Int) (l : List ActiveFull) (pt : PathType) : Int :=
  w pt + sumWindDx l (fun x => x.polytype == pt)
private theorem addListW_nil (w : PathType → Int) : addListW w [] = w :=
  funext fun pt => Int.add_zero (w pt)
private theorem addListW_cons (w : PathType → Int) (e : ActiveFull) (l : List ActiveFull) :
    addListW w (e :: l) = addListW (stepW w e) l :=
  funext fun pt => by
    unfold addListW stepW; rw [sumWindDx_cons, Int.add_assoc]
private def windValidFrom (fr : FillRule) (w : PathType → Int) : List ActiveFull → Prop
  | [] => True
  | e :: rest => edgeWindOk fr w e ∧ windValidFrom fr (stepW w e) rest

private theorem windValidFrom_append (fr : FillRule) (w : PathType → Int)
    (l1 l2 : List ActiveFull) :
    windValidFrom fr w (l1 ++ l2) ↔
      windValidFrom fr w l1 ∧ windValidFrom fr (addListW w l1) l2 := by
  induction l1 generalizing w with
  | nil => rw [List.nil_append, addListW_nil]; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons e rest ih =>
    dsimp only [List.cons_append, windValidFrom]; rw [addListW_cons, ih (stepW w e)]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

private theorem windValidFrom_iff_indexed (fr : FillRule) (w : PathType → Int)
    (l : List ActiveFull) :
    windValidFrom fr w l ↔
      (∀ e ∈ l, (!decide (e.isOpen = true)) = true → e.windDx = 1 ∨ e.windDx = -1) ∧
      ∀ (k : Nat) (hk : k < l.length),
        edgeWindOk fr (addListW w (l.take k)) (l[k]'hk) := by
  induction l generalizing w with
  | nil => exact ⟨fun _ => ⟨(fun _ h => nomatch h), (fun _ hk => nomatch hk)⟩, fun _ => trivial⟩
  | cons e rest ih =>
    dsimp only [windValidFrom]; rw [ih (stepW w e)]
    constructor
    · intro h; refine ⟨fun x hx hxo => ?_, fun k hk => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hm
        · exact (h.1 hxo).1
        · exact h.2.1 x hm hxo
      · cases k with
        | zero => change edgeWindOk fr (addListW w []) e; rw [addListW_nil]; exact h.1
        | succ k' =>
          have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
          change edgeWindOk fr (addListW w (e :: rest.take k')) (rest[k']'hk')
          rw [addListW_cons]; exact h.2.2 k' hk'
    · intro h
      have he0 := h.2 0 (Nat.zero_lt_succ rest.length)
      change edgeWindOk fr (addListW w []) e at he0; rw [addListW_nil] at he0
      refine ⟨he0, fun x hx => h.1 x (List.mem_cons_of_mem e hx), fun k' hk' => ?_⟩
      have hs := h.2 (k' + 1) (Nat.succ_lt_succ hk')
      change edgeWindOk fr (addListW w (e :: rest.take k')) (rest[k']'hk') at hs
      rwa [addListW_cons] at hs

private theorem aelWindingValid_iff (fr : FillRule) (ael : List ActiveFull) :
    AelWindingValid fr ael ↔ windValidFrom fr (fun _ => 0) ael := by
  have hclosed_eq : ∀ b : Bool, ((!b) = true) = ((!decide (b = true)) = true) := by
    intro b; cases b <;> rfl
  rw [windValidFrom_iff_indexed]; unfold AelWindingValid
  have hw0 : ∀ (l : List ActiveFull) (pt : PathType),
      addListW (fun _ => 0) l pt = sumWindDx l (fun x => x.polytype == pt) ∧
      addListW (fun _ => 0) l (otherPt pt) = sumWindDx l (fun x => x.polytype != pt) := by
    intro l pt; unfold addListW
    rw [Int.zero_add, Int.zero_add, polytype_bne_fun_eq pt]; exact ⟨rfl, rfl⟩
  constructor
  · intro h; refine ⟨fun e he ho => h.1 e he ((hclosed_eq e.isOpen).mp ho), fun k hk hko => ?_⟩
    have hko' := (hclosed_eq (ael[k]'hk).isOpen).mp hko
    refine ⟨h.1 (ael[k]'hk) (List.getElem_mem hk) hko', ?_⟩
    have hk_res := h.2 k hk hko; dsimp only at hk_res; rw [match_fr_ite] at hk_res
    have hw := hw0 (ael.take k) (ael[k]'hk).polytype
    unfold windPayload; rw [hw.1, hw.2]; exact hk_res
  · intro h; refine ⟨fun e he ho => h.1 e he ((hclosed_eq e.isOpen).mpr ho), fun k hk hko => ?_⟩
    have hk_res := (h.2 k hk ((hclosed_eq (ael[k]'hk).isOpen).mp hko)).2
    have hw := hw0 (ael.take k) (ael[k]'hk).polytype
    unfold windPayload at hk_res; rw [hw.1, hw.2] at hk_res
    dsimp only; rw [match_fr_ite]; exact hk_res

/-! ## 4. `SetWindCountForClosedPathEdge` Exactness -/

private theorem foldl_evenOdd_parity (l : List ActiveFull) (pt : PathType) (init : Int)
    (hinit : init = 0 ∨ init = 1)
    (hdx : ∀ x ∈ l, !x.isOpen → x.windDx = 1 ∨ x.windDx = -1) :
    let res := l.foldl (fun acc x =>
      if !x.isOpen && x.polytype != pt then (if acc == 0 then 1 else 0) else acc) init
    (res = 0 ∨ res = 1) ∧
    (res != 0) = ((init != 0) != fillPred .evenOdd (sumWindDx l (fun x => x.polytype != pt))) := by
  induction l generalizing init with
  | nil =>
    dsimp only; rw [List.foldl_nil, sumWindDx_nil]
    refine ⟨hinit, ?_⟩; rcases hinit with rfl | rfl <;> rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, sumWindDx_cons]
    have hdx_xs : ∀ y ∈ xs, !y.isOpen → y.windDx = 1 ∨ y.windDx = -1 :=
      fun y hy => hdx y (List.mem_cons_of_mem x hy)
    by_cases h : (!x.isOpen && (x.polytype != pt)) = true
    · rw [ite_eq_left h, ite_eq_left h]
      have hstep : (if init == 0 then (1 : Int) else 0) = 0 ∨
          (if init == 0 then (1 : Int) else 0) = 1 := by
        rcases hinit with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      have hrec := ih (if init == 0 then 1 else 0) hstep hdx_xs
      refine ⟨hrec.1, ?_⟩
      rw [hrec.2, fillPred_evenOdd_add,
          fillPred_evenOdd_unit x.windDx (hdx x (List.mem_cons_self ..)
            ((Bool.and_eq_true _ _).mp h).1)]
      rcases hinit with rfl | rfl <;>
        cases fillPred .evenOdd (sumWindDx xs (fun y => y.polytype != pt)) <;> rfl
    · rw [ite_eq_right h, ite_eq_right h, Int.zero_add]; exact ih init hinit hdx_xs

private theorem foldl_nonEvenOdd_sum (l : List ActiveFull) (pt : PathType) (init : Int) :
    l.foldl (fun acc x => if !x.isOpen && x.polytype != pt then acc + x.windDx else acc) init =
      init + sumWindDx l (fun x => x.polytype != pt) := by
  induction l generalizing init with
  | nil => rw [List.foldl_nil, sumWindDx_nil, Int.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, sumWindDx_cons]
    by_cases h : (!x.isOpen && (x.polytype != pt)) = true
    · rw [ite_eq_left h, ite_eq_left h, ih (init + x.windDx), Int.add_assoc]
    · rw [ite_eq_right h, ite_eq_right h, ih init, Int.zero_add]

private theorem splitAtLastSame_exact (pre : List ActiveFull) (e : ActiveFull) :
    match setWindCountForClosedPathEdge.splitAtLastSame e pre with
    | none => ∀ x ∈ pre, !x.isOpen → (x.polytype == e.polytype) = false
    | some (e2, after) =>
      ∃ before, pre = before ++ e2 :: after ∧
        (!e2.isOpen) = true ∧ e2.polytype = e.polytype ∧
        ∀ x ∈ after, !x.isOpen → (x.polytype == e.polytype) = false := by
  induction pre with
  | nil => intro _ hx; nomatch hx
  | cons x xs ih =>
    dsimp only [setWindCountForClosedPathEdge.splitAtLastSame]
    cases h : setWindCountForClosedPathEdge.splitAtLastSame e xs with
    | some pair =>
      rw [h] at ih; rcases pair with ⟨e2, after⟩
      rcases ih with ⟨before, hpre, ho, hpt, hall⟩
      exact ⟨x :: before, by rw [hpre, List.cons_append], ho, hpt, hall⟩
    | none =>
      rw [h] at ih
      by_cases hm : (!x.isOpen && x.polytype == e.polytype) = true
      · rw [ite_eq_left hm]
        have h1 := (Bool.and_eq_true _ _).mp hm
        exact ⟨[], rfl, h1.1, beq_iff_eq.mp h1.2, ih⟩
      · rw [ite_eq_right hm]; intro y hy hyo
        rcases List.mem_cons.mp hy with rfl | hmem
        · by_cases hpt : (y.polytype == e.polytype) = true
          · exact absurd ((Bool.and_eq_true _ _).mpr ⟨hyo, hpt⟩) hm
          · exact Bool.eq_false_iff.mpr hpt
        · exact ih y hmem hyo

/-- `SetWindCountForClosedPathEdge` exactness theorem on any valid prefix `pre`. -/
theorem setWindCountForClosedPathEdge_exact (fr : FillRule) (pre : List ActiveFull) (e : ActiveFull)
    (hpre : AelWindingValid fr pre) (hclosed : !e.isOpen = true)
    (hdx : e.windDx = 1 ∨ e.windDx = -1) :
    let e' := setWindCountForClosedPathEdge fr pre e
    let wBefore := sumWindDx pre (fun x => x.polytype == e.polytype)
    let wOther := sumWindDx pre (fun x => x.polytype != e.polytype)
    e'.isOpen = e.isOpen ∧ e'.polytype = e.polytype ∧ e'.windDx = e.windDx ∧
    e'.bot = e.bot ∧ e'.top = e.top ∧
    match fr with
    | .evenOdd =>
      e'.windCnt.natAbs = 1 ∧
      (e'.windCnt2 = 0 ∨ e'.windCnt2 = 1) ∧
      (e'.windCnt2 != 0) = fillPred .evenOdd wOther
    | _ =>
      e'.windCnt = expectedWindCnt wBefore e.windDx ∧
      e'.windCnt2 = wOther := by
  have hsp := splitAtLastSame_exact pre e
  have hdx_abs : e.windDx.natAbs = 1 := by rcases hdx with h1 | h1 <;> rw [h1] <;> rfl
  let swc2 (init : Int) (l : List ActiveFull) : Int :=
    if fr == .evenOdd then
      l.foldl (fun acc x =>
        if !x.isOpen && x.polytype != e.polytype then (if acc == 0 then 1 else 0) else acc) init
    else
      l.foldl (fun acc x =>
        if !x.isOpen && x.polytype != e.polytype then acc + x.windDx else acc) init
  have hbody : windPayload fr
      (sumWindDx pre (fun x => x.polytype == e.polytype))
      (sumWindDx pre (fun x => x.polytype != e.polytype))
      e.windDx
      (setWindCountForClosedPathEdge fr pre e).windCnt
      (setWindCountForClosedPathEdge fr pre e).windCnt2 := by
    unfold windPayload
    cases h : setWindCountForClosedPathEdge.splitAtLastSame e pre with
    | none =>
      rw [h] at hsp
      have hwc : (setWindCountForClosedPathEdge fr pre e).windCnt = e.windDx := by
        unfold setWindCountForClosedPathEdge; rw [h]
      have hwc2 : (setWindCountForClosedPathEdge fr pre e).windCnt2 = swc2 0 pre := by
        unfold setWindCountForClosedPathEdge; rw [h]
      rw [hwc, hwc2]; dsimp only [swc2]
      by_cases hfr : (fr == .evenOdd) = true
      · rw [ite_eq_left hfr, ite_eq_left hfr]
        have hp := foldl_evenOdd_parity pre e.polytype 0 (Or.inl rfl) hpre.1
        rw [hp.2]; refine ⟨hdx_abs, hp.1, ?_⟩
        cases fillPred .evenOdd (sumWindDx pre (fun x => x.polytype != e.polytype)) <;> rfl
      · rw [ite_eq_right hfr, ite_eq_right hfr, sumWindDx_zero_of_all_false pre _ hsp,
            foldl_nonEvenOdd_sum, Int.zero_add]
        refine ⟨?_, rfl⟩; rcases hdx with h1 | h1 <;> rw [h1] <;> rfl
    | some pair =>
      rw [h] at hsp; rcases pair with ⟨e2, after⟩
      rcases hsp with ⟨before, hpre_eq, he2o, he2pt, hafter⟩
      have he2_ok := ((windValidFrom_append fr (fun _ => 0) before (e2 :: after)).mp
        (hpre_eq ▸ (aelWindingValid_iff fr pre).mp hpre)).2.1
      have he2o' : (!decide (e2.isOpen = true)) = true := by
        cases h' : e2.isOpen <;> rw [h'] at he2o <;> exact he2o
      have he2_res := he2_ok he2o'
      have he2_dx := he2_res.1; have he2_inv := he2_res.2
      unfold windPayload addListW at he2_inv
      rw [Int.zero_add, Int.zero_add, ← polytype_bne_fun_eq] at he2_inv
      have hwO : sumWindDx pre (fun x => x.polytype != e.polytype) =
          sumWindDx before (fun x => x.polytype != e2.polytype) +
          sumWindDx after (fun x => x.polytype != e.polytype) := by
        rw [hpre_eq, sumWindDx_append, sumWindDx_cons, he2pt, bne_self_eq_false, Bool.and_false]
        change _ + (0 + _) = _; rw [Int.zero_add]
      by_cases hfr : (fr == .evenOdd) = true
      · rw [ite_eq_left hfr] at he2_inv
        have hwc : (setWindCountForClosedPathEdge fr pre e).windCnt = e.windDx := by
          unfold setWindCountForClosedPathEdge; rw [h]; dsimp only; rw [ite_eq_left hfr]
        have hwc2 : (setWindCountForClosedPathEdge fr pre e).windCnt2 =
            swc2 e2.windCnt2 after := by
          unfold setWindCountForClosedPathEdge; rw [h]; dsimp only
          rw [ite_eq_left hfr, ite_eq_left hfr]; dsimp only [swc2]
          rw [ite_eq_left hfr]
        rw [hwc, hwc2]; dsimp only [swc2]; rw [ite_eq_left hfr, ite_eq_left hfr]
        have hafter_dx : ∀ y ∈ after, !y.isOpen → y.windDx = 1 ∨ y.windDx = -1 := fun y hy =>
          hpre.1 y (hpre_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hy))
        have hp := foldl_evenOdd_parity after e.polytype e2.windCnt2 he2_inv.2.1 hafter_dx
        rw [hp.2, he2_inv.2.2, hwO, fillPred_evenOdd_add]; exact ⟨hdx_abs, hp.1, rfl⟩
      · rw [ite_eq_right hfr] at he2_inv
        have hwc2 : (setWindCountForClosedPathEdge fr pre e).windCnt2 =
            swc2 e2.windCnt2 after := by
          unfold setWindCountForClosedPathEdge; rw [h]; dsimp only
          rw [ite_eq_right hfr, ite_eq_right hfr]; dsimp only [swc2]; rw [ite_eq_right hfr]
        have hwc : (setWindCountForClosedPathEdge fr pre e).windCnt =
            expectedWindCnt (sumWindDx pre (fun x => x.polytype == e.polytype)) e.windDx := by
          unfold setWindCountForClosedPathEdge; rw [h]; dsimp only
          rw [ite_eq_right hfr, isOpen_false_of_closed hclosed]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [he2_inv.1, hpre_eq, sumWindDx_append, sumWindDx_cons,
              sumWindDx_zero_of_all_false after _ hafter, Int.add_zero, he2pt, he2o,
              beq_self_eq_true, Bool.and_true, ite_eq_left rfl]
          exact expectedWindCnt_step _ e2.windDx e.windDx he2_dx hdx
        rw [ite_eq_right hfr, hwc, hwc2]; dsimp only [swc2]; rw [ite_eq_right hfr,
            foldl_nonEvenOdd_sum, he2_inv.2, hwO]; exact ⟨rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases fr <;> exact hbody

/-! ## 5. Preservation Across Swap, LocalMin Insert, Maxima Delete, Sort, and Update -/

private abbrev SameEdgeMeta (a b : ActiveFull) : Prop :=
  a.bot = b.bot ∧ a.top = b.top ∧ a.isOpen = b.isOpen ∧
  a.polytype = b.polytype ∧ a.windDx = b.windDx

private theorem toggle01_valid {v : Int} (hv : v = 0 ∨ v = 1) {b : Bool} :
    ((if v == 0 then (1 : Int) else 0) = 0 ∨ (if v == 0 then (1 : Int) else 0) = 1) ∧
    ((v != 0) = (b != true) → ((if v == 0 then (1 : Int) else 0) != 0) = b) ∧
    ((v != 0) = b → ((if v == 0 then (1 : Int) else 0) != 0) = (b != true)) := by
  rcases hv with rfl | rfl <;> cases b
  · exact ⟨Or.inr rfl, fun h => absurd h (d_false rfl), fun _ => rfl⟩
  · exact ⟨Or.inr rfl, fun _ => rfl, fun h => absurd h (d_false rfl)⟩
  · exact ⟨Or.inl rfl, fun _ => rfl, fun h => absurd h (d_false rfl)⟩
  · exact ⟨Or.inl rfl, fun h => absurd h (d_false rfl), fun _ => rfl⟩
private theorem iew_meta (fr : FillRule) (a b : ActiveFull) :
    SameEdgeMeta (intersectEdgesWinding fr a b).1 b ∧
    SameEdgeMeta (intersectEdgesWinding fr a b).2 a := by
  unfold intersectEdgesWinding SameEdgeMeta
  by_cases h1 : (a.polytype == b.polytype) = true
  · rw [ite_eq_left h1]
    by_cases h2 : (fr == .evenOdd) = true
    · rw [ite_eq_left h2]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · rw [ite_eq_right h2]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [ite_eq_right h1]
    by_cases h2 : (fr != .evenOdd) = true
    · rw [ite_eq_left h2]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · rw [ite_eq_right h2]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
private theorem iew_wc_same {fr : FillRule} {a b : ActiveFull}
    (h : (a.polytype == b.polytype) = true) :
    (intersectEdgesWinding fr a b).1.windCnt =
      (if fr == .evenOdd then a.windCnt
       else if b.windCnt - a.windDx == 0 then -b.windCnt else b.windCnt - a.windDx) ∧
    (intersectEdgesWinding fr a b).1.windCnt2 = b.windCnt2 ∧
    (intersectEdgesWinding fr a b).2.windCnt =
      (if fr == .evenOdd then b.windCnt
       else if a.windCnt + b.windDx == 0 then -a.windCnt else a.windCnt + b.windDx) ∧
    (intersectEdgesWinding fr a b).2.windCnt2 = a.windCnt2 := by
  unfold intersectEdgesWinding; rw [ite_eq_left h]
  by_cases h2 : (fr == .evenOdd) = true
  · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left h2]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h2]; exact ⟨rfl, rfl, rfl, rfl⟩
private theorem iew_wc_diff {fr : FillRule} {a b : ActiveFull}
    (h : ¬((a.polytype == b.polytype) = true)) :
    (intersectEdgesWinding fr a b).1.windCnt = b.windCnt ∧
    (intersectEdgesWinding fr a b).1.windCnt2 =
      (if fr != .evenOdd then b.windCnt2 - a.windDx else if b.windCnt2 == 0 then 1 else 0) ∧
    (intersectEdgesWinding fr a b).2.windCnt = a.windCnt ∧
    (intersectEdgesWinding fr a b).2.windCnt2 =
      (if fr != .evenOdd then a.windCnt2 + b.windDx else if a.windCnt2 == 0 then 1 else 0) := by
  unfold intersectEdgesWinding; rw [ite_eq_right h]
  by_cases h2 : (fr != .evenOdd) = true
  · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left h2]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h2]; exact ⟨rfl, rfl, rfl, rfl⟩
private theorem iew_scalar_same (fr : FillRule) (wS wO d1 wc1 wc1_2 d2 wc2 wc2_2 : Int)
    (hd1 : d1 = 1 ∨ d1 = -1) (hd2 : d2 = 1 ∨ d2 = -1)
    (h1 : windPayload fr wS wO d1 wc1 wc1_2)
    (h2 : windPayload fr (wS + d1) wO d2 wc2 wc2_2) :
    windPayload fr wS wO d2
      (if fr == .evenOdd then wc1 else if wc2 - d1 == 0 then -wc2 else wc2 - d1) wc2_2 ∧
    windPayload fr (wS + d2) wO d1
      (if fr == .evenOdd then wc2 else if wc1 + d2 == 0 then -wc1 else wc1 + d2) wc1_2 := by
  unfold windPayload at h1 h2 ⊢
  by_cases hfr : (fr == .evenOdd) = true
  · rw [ite_eq_left hfr] at h1 h2 ⊢
    rw [ite_eq_left hfr, ite_eq_left hfr, ite_eq_left hfr]
    exact ⟨⟨h1.1, h2.2.1, h2.2.2⟩, ⟨h2.1, h1.2.1, h1.2.2⟩⟩
  · rw [ite_eq_right hfr] at h1 h2 ⊢
    rw [ite_eq_right hfr, ite_eq_right hfr, ite_eq_right hfr]
    have hs := intersectEdgesWinding_same_step wS d1 d2 hd1 hd2
    rw [h1.1, h2.1]; exact ⟨⟨hs.1, h2.2⟩, ⟨hs.2, h1.2⟩⟩

private theorem iew_scalar_diff (fr : FillRule) (w1 w2 d1 wc1 wc1_2 d2 wc2 wc2_2 : Int)
    (hd1 : d1 = 1 ∨ d1 = -1) (hd2 : d2 = 1 ∨ d2 = -1)
    (h1 : windPayload fr w1 w2 d1 wc1 wc1_2)
    (h2 : windPayload fr w2 (w1 + d1) d2 wc2 wc2_2) :
    windPayload fr w2 w1 d2 wc2
      (if fr != .evenOdd then wc2_2 - d1 else if wc2_2 == 0 then 1 else 0) ∧
    windPayload fr w1 (w2 + d2) d1 wc1
      (if fr != .evenOdd then wc1_2 + d2 else if wc1_2 == 0 then 1 else 0) := by
  unfold windPayload at h1 h2 ⊢; rw [bne_evenOdd_eq_not]
  by_cases hfr : (fr == .evenOdd) = true
  · rw [ite_eq_left hfr] at h1 h2 ⊢
    rw [hfr]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [fillPred_evenOdd_add, fillPred_evenOdd_unit d1 hd1] at h2
    rw [fillPred_evenOdd_add, fillPred_evenOdd_unit d2 hd2]
    have ht2 := toggle01_valid h2.2.1 (b := fillPred .evenOdd w1)
    have ht1 := toggle01_valid h1.2.1 (b := fillPred .evenOdd w2)
    exact ⟨⟨h2.1, ht2.1, ht2.2.1 h2.2.2⟩, ⟨h1.1, ht1.1, ht1.2.2 h1.2.2⟩⟩
  · rw [ite_eq_right hfr] at h1 h2 ⊢
    rw [Bool.eq_false_iff.mpr hfr]; simp only [Bool.not_false, ↓reduceIte]
    rw [h2.2, Int.add_sub_cancel, h1.2]; exact ⟨⟨h2.1, rfl⟩, ⟨h1.1, rfl⟩⟩

private theorem stepW_closed (w : PathType → Int) (e : ActiveFull) (ho : e.isOpen = false)
    (pt : PathType) :
    stepW w e pt = if e.polytype == pt then w pt + e.windDx else w pt := by
  unfold stepW; rw [ho, Bool.not_false, Bool.true_and]
  cases (e.polytype == pt)
  · rw [ite_eq_right (d_false rfl), ite_eq_right (d_false rfl), Int.add_zero]
  · rfl

private theorem iew_pair_ok (fr : FillRule) (w : PathType → Int) (e1 e2 : ActiveFull)
    (h1c : (!decide (e1.isOpen = true)) = true) (h2c : (!decide (e2.isOpen = true)) = true)
    (he1_ok : edgeWindOk fr w e1) (he2_ok : edgeWindOk fr (stepW w e1) e2) :
    let p := intersectEdgesWinding fr e1 e2
    edgeWindOk fr w p.1 ∧ edgeWindOk fr (stepW w p.1) p.2 ∧
    stepW (stepW w p.1) p.2 = stepW (stepW w e1) e2 := by
  dsimp only
  have h1o := isOpen_false_of_closed h1c; have h2o := isOpen_false_of_closed h2c
  have hm := iew_meta fr e1 e2
  have he2o := hm.1.2.2.1; have he2pt := hm.1.2.2.2.1; have he2dx := hm.1.2.2.2.2
  have he1o := hm.2.2.2.1; have he1pt := hm.2.2.2.2.1; have he1dx := hm.2.2.2.2.2
  have h1_res := he1_ok h1c; have h2_res := he2_ok h2c
  have hd1 := h1_res.1; have h1_inv := h1_res.2
  have hd2 := h2_res.1; have h2_inv := h2_res.2
  have hcomm : stepW (stepW w (intersectEdgesWinding fr e1 e2).1)
      (intersectEdgesWinding fr e1 e2).2 = stepW (stepW w e1) e2 := by
    funext pt; unfold stepW
    rw [he2o, he2pt, he2dx, he1o, he1pt, he1dx, Int.add_assoc, Int.add_assoc,
        Int.add_comm (if (!e2.isOpen && e2.polytype == pt) = true then e2.windDx else 0)]
  have hp1o : (intersectEdgesWinding fr e1 e2).1.isOpen = false := he2o.trans h2o
  by_cases hpt : e1.polytype = e2.polytype
  · have hptB : (e1.polytype == e2.polytype) = true := beq_iff_eq.mpr hpt
    have hnot_oth : (e2.polytype == otherPt e2.polytype) = false := by cases e2.polytype <;> rfl
    have hsw1 : stepW w e1 e2.polytype = w e2.polytype + e1.windDx := by
      rw [stepW_closed w e1 h1o, ite_eq_left hptB]
    have hsw2 : stepW w e1 (otherPt e2.polytype) = w (otherPt e2.polytype) := by
      rw [stepW_closed w e1 h1o, hpt, hnot_oth]; rfl
    have hsw3 : stepW w (intersectEdgesWinding fr e1 e2).1 e1.polytype =
        w e2.polytype + e2.windDx := by
      rw [stepW_closed _ _ hp1o, he2pt, he2dx, ← hpt, beq_self_eq_true]; rfl
    have hsw4 : stepW w (intersectEdgesWinding fr e1 e2).1 (otherPt e1.polytype) =
        w (otherPt e2.polytype) := by
      rw [stepW_closed _ _ hp1o, he2pt, hpt, hnot_oth]; rfl
    rw [hsw1, hsw2] at h2_inv; rw [hpt] at h1_inv
    have hs := iew_scalar_same fr (w e2.polytype) (w (otherPt e2.polytype))
      e1.windDx e1.windCnt e1.windCnt2 e2.windDx e2.windCnt e2.windCnt2 hd1 hd2 h1_inv h2_inv
    have hwc := iew_wc_same (fr := fr) hptB
    refine ⟨fun _ => ?_, fun _ => ?_, hcomm⟩
    · rw [he2pt, he2dx, hwc.1, hwc.2.1]; exact ⟨hd2, hs.1⟩
    · rw [he1pt, he1dx, hsw3, hsw4, hwc.2.2.1, hwc.2.2.2]; exact ⟨hd1, hs.2⟩
  · have hptN : ¬((e1.polytype == e2.polytype) = true) := fun h => hpt (beq_iff_eq.mp h)
    have hoth : otherPt e2.polytype = e1.polytype := by
      cases h1p : e1.polytype <;> cases h2p : e2.polytype <;>
        first | rfl | exact absurd (h1p.trans h2p.symm) hpt
    have hoth1 : otherPt e1.polytype = e2.polytype := by rw [← hoth]; cases e2.polytype <;> rfl
    have hsw1 : stepW w e1 e2.polytype = w e2.polytype := by
      rw [stepW_closed w e1 h1o, ite_eq_right hptN]
    have hsw2 : stepW w e1 (otherPt e2.polytype) = w e1.polytype + e1.windDx := by
      rw [stepW_closed w e1 h1o, hoth, beq_self_eq_true]; rfl
    have hsw3 : stepW w (intersectEdgesWinding fr e1 e2).1 e1.polytype = w e1.polytype := by
      rw [stepW_closed _ _ hp1o, he2pt, beq_false_of_ne (Ne.symm hpt)]; rfl
    have hsw4 : stepW w (intersectEdgesWinding fr e1 e2).1 (otherPt e1.polytype) =
        w e2.polytype + e2.windDx := by
      rw [stepW_closed _ _ hp1o, he2pt, he2dx, hoth1, beq_self_eq_true]; rfl
    rw [hsw1, hsw2] at h2_inv; rw [hoth1] at h1_inv
    have hs := iew_scalar_diff fr (w e1.polytype) (w e2.polytype)
      e1.windDx e1.windCnt e1.windCnt2 e2.windDx e2.windCnt e2.windCnt2 hd1 hd2 h1_inv h2_inv
    have hwc := iew_wc_diff (fr := fr) hptN
    refine ⟨fun _ => ?_, fun _ => ?_, hcomm⟩
    · rw [he2pt, he2dx, hoth, hwc.1, hwc.2.1]; exact ⟨hd2, hs.1⟩
    · rw [he1pt, he1dx, hsw3, hsw4, hwc.2.2.1, hwc.2.2.2]; exact ⟨hd1, hs.2⟩

/-- Swapping adjacent closed edges via `intersectEdgesWinding` preserves `AelWindingValid`. -/
theorem intersectEdgesWinding_preserves_aelWinding (fr : FillRule)
    (pre post : List ActiveFull) (e1 e2 : ActiveFull)
    (hvalid : AelWindingValid fr (pre ++ e1 :: e2 :: post))
    (h1c : !e1.isOpen = true) (h2c : !e2.isOpen = true) :
    let (e2', e1') := intersectEdgesWinding fr e1 e2
    AelWindingValid fr (pre ++ e2' :: e1' :: post) := by
  dsimp only
  have hv := (windValidFrom_append fr (fun _ => 0) pre (e1 :: e2 :: post)).mp
    ((aelWindingValid_iff fr _).mp hvalid)
  have hp := iew_pair_ok fr (addListW (fun _ => 0) pre) e1 e2 h1c h2c hv.2.1 hv.2.2.1
  have ho1 := hp.1; have ho2 := hp.2.1; have hcomm := hp.2.2; have hpost := hv.2.2.2
  generalize intersectEdgesWinding fr e1 e2 = p at ho1 ho2 hcomm ⊢
  rcases p with ⟨e2', e1'⟩
  rw [aelWindingValid_iff, windValidFrom_append]; exact ⟨hv.1, ho1, ho2, hcomm ▸ hpost⟩

private theorem stepW_cancel_pair (w : PathType → Int) (a b : ActiveFull)
    (hac : (!decide (a.isOpen = true)) = true) (hbc : (!decide (b.isOpen = true)) = true)
    (hpt : a.polytype = b.polytype) (hsum0 : a.windDx + b.windDx = 0) :
    stepW (stepW w a) b = w := by
  funext pt
  rw [stepW_closed _ b (isOpen_false_of_closed hbc),
      stepW_closed _ a (isOpen_false_of_closed hac), hpt]
  cases (b.polytype == pt)
  · rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl, Int.add_assoc, hsum0, Int.add_zero]

/-- Inserting a closed local-minimum pair `(lb, rb)` preserves `AelWindingValid`. -/
theorem insertLocalMinPair_preserves_aelWinding (fr : FillRule) (ael : List ActiveFull)
    (lb rb : ActiveFull) (hvalid : AelWindingValid fr ael)
    (hlb_c : !lb.isOpen = true) (hrb_c : !rb.isOpen = true)
    (hpt : lb.polytype = rb.polytype)
    (hlb_dx : lb.windDx = 1 ∨ lb.windDx = -1) (hsum0 : lb.windDx + rb.windDx = 0) :
    AelWindingValid fr (insertLocalMinPair fr ael lb rb) := by
  have hsplit_eq : ∀ l, l = (splitInsertPos l lb).1 ++ (splitInsertPos l lb).2 := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      dsimp only [splitInsertPos]
      by_cases h : isValidAelOrderExact x lb = true
      · rw [ite_eq_left h]; exact congrArg (x :: ·) ih
      · rw [ite_eq_right h]; rfl
  unfold insertLocalMinPair
  let pre := (splitInsertPos ael lb).1; let post := (splitInsertPos ael lb).2
  have hwv := (windValidFrom_append fr (fun _ => 0) pre post).mp
    ((hsplit_eq ael) ▸ (aelWindingValid_iff fr ael).mp hvalid)
  have hlb' := setWindCountForClosedPathEdge_exact fr pre lb
    ((aelWindingValid_iff fr pre).mpr hwv.1) hlb_c hlb_dx
  let lb' := setWindCountForClosedPathEdge fr pre lb
  let rb' := { rb with windCnt := lb'.windCnt, windCnt2 := lb'.windCnt2 }
  have hrb_neg : rb.windDx = -lb.windDx := by
    have h1 : -lb.windDx + (lb.windDx + rb.windDx) = -lb.windDx + 0 :=
      congrArg (fun z => -lb.windDx + z) hsum0
    rwa [← Int.add_assoc, i_neg_add_self, Int.zero_add, Int.add_zero] at h1
  have hinv : windPayload fr
      (sumWindDx pre (fun x => x.polytype == lb.polytype))
      (sumWindDx pre (fun x => x.polytype != lb.polytype))
      lb.windDx lb'.windCnt lb'.windCnt2 := by
    unfold windPayload; cases fr <;> exact hlb'.2.2.2.2.2
  change AelWindingValid fr (pre ++ lb' :: rb' :: post)
  rw [aelWindingValid_iff, windValidFrom_append]
  refine ⟨hwv.1, fun _ => ?_, fun _ => ?_, ?_⟩
  · rw [hlb'.2.2.1]; refine ⟨hlb_dx, ?_⟩
    have hw1 : addListW (fun _ => 0) pre lb'.polytype =
        sumWindDx pre (fun x => x.polytype == lb.polytype) := by
      unfold addListW; rw [Int.zero_add, hlb'.2.1]
    have hw2 : addListW (fun _ => 0) pre (otherPt lb'.polytype) =
        sumWindDx pre (fun x => x.polytype != lb.polytype) := by
      unfold addListW; rw [Int.zero_add, hlb'.2.1, polytype_bne_fun_eq]
    rw [hw1, hw2]; exact hinv
  · have hlb'o : lb'.isOpen = false := hlb'.1.trans (isOpen_false_of_closed hlb_c)
    have hsw1 : stepW (addListW (fun _ => 0) pre) lb' rb'.polytype =
        sumWindDx pre (fun x => x.polytype == lb.polytype) + lb.windDx := by
      rw [stepW_closed _ lb' hlb'o, hlb'.2.1, hlb'.2.2.1]
      change (if (lb.polytype == rb.polytype) = true then
        0 + sumWindDx pre (fun x => x.polytype == rb.polytype) + lb.windDx else _) = _
      rw [← hpt, beq_self_eq_true, Int.zero_add]; rfl
    have hsw2 : stepW (addListW (fun _ => 0) pre) lb' (otherPt rb'.polytype) =
        sumWindDx pre (fun x => x.polytype != lb.polytype) := by
      rw [stepW_closed _ lb' hlb'o, hlb'.2.1]
      change (if (lb.polytype == otherPt rb.polytype) = true then _ else
        0 + sumWindDx pre (fun x => x.polytype == otherPt rb.polytype)) = _
      rw [← hpt, Int.zero_add, ← polytype_bne_fun_eq]
      have hf : (lb.polytype == otherPt lb.polytype) = false := by cases lb.polytype <;> rfl
      rw [hf]; rfl
    refine ⟨hrb_neg ▸ unit_neg hlb_dx, ?_⟩
    rw [hsw1, hsw2]; unfold windPayload at hinv ⊢
    change if fr == .evenOdd then _ else lb'.windCnt = expectedWindCnt _ rb.windDx ∧ _
    rw [hrb_neg, expectedWindCnt_opp _ _ hlb_dx]; exact hinv
  · have hlb'c : (!decide (lb'.isOpen = true)) = true := by rw [hlb'.1]; exact hlb_c
    have hpt' : lb'.polytype = rb'.polytype := hlb'.2.1.trans hpt
    have hsum' : lb'.windDx + rb'.windDx = 0 := by dsimp only [rb']; rw [hlb'.2.2.1]; exact hsum0
    rw [stepW_cancel_pair _ lb' rb' hlb'c hrb_c hpt' hsum']; exact hwv.2

/-- Deleting an adjacent closed maxima pair `(e1, e2)` preserves `AelWindingValid`. -/
theorem deleteAdjacentPair_preserves_aelWinding (fr : FillRule)
    (pre post : List ActiveFull) (e1 e2 : ActiveFull)
    (hvalid : AelWindingValid fr (pre ++ e1 :: e2 :: post))
    (h1c : !e1.isOpen = true) (h2c : !e2.isOpen = true)
    (hpt : e1.polytype = e2.polytype) (hsum0 : e1.windDx + e2.windDx = 0) :
    AelWindingValid fr (deleteAdjacentPair pre post) := by
  unfold deleteAdjacentPair
  rw [aelWindingValid_iff, windValidFrom_append] at hvalid ⊢
  have hpost := hvalid.2.2.2
  rw [stepW_cancel_pair _ e1 e2 h1c h2c hpt hsum0] at hpost
  exact ⟨hvalid.1, hpost⟩

private theorem bubbleLeftExactXRev_sumWindDx (fr : FillRule) (topY : Int)
    (l : List ActiveFull) (z : ActiveFull) (p : PathType → Bool) :
    sumWindDx (bubbleLeftExactXRev fr topY l z) (fun x => p x.polytype) =
      sumWindDx (z :: l) (fun x => p x.polytype) := by
  induction l generalizing z with
  | nil => rfl
  | cons a as iha =>
    dsimp only [bubbleLeftExactXRev]
    by_cases hlt : exactXLess128 z.toEdge a.toEdge topY = true
    · rw [ite_eq_left hlt]
      have hm := iew_meta fr a z
      rw [sumWindDx_cons, iha (intersectEdgesWinding fr a z).1,
          sumWindDx_cons, sumWindDx_cons, sumWindDx_cons,
          hm.1.2.2.1, hm.1.2.2.2.1, hm.1.2.2.2.2, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2,
          ← Int.add_assoc,
          Int.add_comm (if (!a.isOpen && p a.polytype) = true then a.windDx else 0), Int.add_assoc]
    · rw [ite_eq_right hlt]

private theorem bubbleLeftExactXRev_all_meta (fr : FillRule) (topY : Int)
    (P : ActiveFull → Prop) (hcongr : ∀ a b, SameEdgeMeta a b → P b → P a)
    (l : List ActiveFull) (z : ActiveFull) (hl : ∀ x ∈ l, P x) (hz : P z) :
    ∀ x ∈ bubbleLeftExactXRev fr topY l z, P x := by
  induction l generalizing z with
  | nil => intro x hx; exact List.mem_singleton.mp hx ▸ hz
  | cons a as iha =>
    intro x hx; dsimp only [bubbleLeftExactXRev] at hx
    by_cases hlt : exactXLess128 z.toEdge a.toEdge topY = true
    · rw [ite_eq_left hlt] at hx
      have hm := iew_meta fr a z
      rcases List.mem_cons.mp hx with rfl | htail
      · exact hcongr _ a hm.2 (hl a (List.mem_cons_self ..))
      · exact iha _ (fun y hy => hl y (List.mem_cons_of_mem a hy)) (hcongr _ z hm.1 hz) x htail
    · rw [ite_eq_right hlt] at hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact hz
      · exact hl x htail

private theorem append_singleton_meta {P : ActiveFull → Prop} {init : List ActiveFull}
    {last e e' : ActiveFull}
    (hcongr : SameEdgeMeta e' e → P e → P e')
    (hall : ∀ x ∈ (last :: init).reverse ++ [e], P x) (hm : SameEdgeMeta e' e) :
    ∀ x ∈ init.reverse ++ [e'], P x := by
  intro x hx
  rcases List.mem_append.mp hx with h0 | h1
  · apply hall; rw [List.reverse_cons, List.append_assoc]; exact List.mem_append_left _ h0
  · rw [List.mem_singleton.mp h1]
    exact hcongr hm (hall e (List.mem_append_right _ (List.mem_cons_self ..)))

private theorem bubbleLeftExactXRev_preserves
    (fr : FillRule) (topY : Int) (revPre : List ActiveFull) (e : ActiveFull)
    (hclosed : ∀ x ∈ revPre.reverse ++ [e], !x.isOpen = true)
    (hspan : AelSpanValid topY (revPre.reverse ++ [e]))
    (hnh : ∀ x ∈ revPre.reverse ++ [e], x.isHorizontal = false)
    (hsorted : revPre.reverse.Pairwise (fun a b => exactX a.toEdge topY ≤ exactX b.toEdge topY))
    (hwind : AelWindingValid fr (revPre.reverse ++ [e])) :
    let out := (bubbleLeftExactXRev fr topY revPre e).reverse
    out.Pairwise (fun a b => exactX a.toEdge topY ≤ exactX b.toEdge topY) ∧
    AelWindingValid fr out := by
  induction revPre generalizing e with
  | nil => exact ⟨List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil, hwind⟩
  | cons last revInit ih =>
    dsimp only [bubbleLeftExactXRev]
    have hrev_eq : (last :: revInit).reverse ++ [e] = revInit.reverse ++ last :: [e] := by
      rw [List.reverse_cons, List.append_assoc]; rfl
    have hlast_mem : last ∈ (last :: revInit).reverse ++ [e] :=
      hrev_eq ▸ List.mem_append_right _ (List.mem_cons_self ..)
    have he_mem : e ∈ (last :: revInit).reverse ++ [e] :=
      List.mem_append_right _ (List.mem_cons_self ..)
    have hlast_sp := hspan last hlast_mem; have he_sp := hspan e he_mem
    rw [hnh last hlast_mem] at hlast_sp; rw [hnh e he_mem] at he_sp
    have h128 := (exactXLess128_exact_no_overflow e.toEdge last.toEdge topY
      ⟨he_sp.1, he_sp.2.1, he_sp.2.2⟩ ⟨hlast_sp.1, hlast_sp.2.1, hlast_sp.2.2⟩).2.2
    by_cases hlt : exactXLess128 e.toEdge last.toEdge topY = true
    · rw [ite_eq_left hlt]
      have hswap_w := intersectEdgesWinding_preserves_aelWinding fr revInit.reverse [] last e
        (hrev_eq ▸ hwind) (hclosed last hlast_mem) (hclosed e he_mem)
      have hm := iew_meta fr last e
      let e' := (intersectEdgesWinding fr last e).1
      let last' := (intersectEdgesWinding fr last e).2
      change AelWindingValid fr (revInit.reverse ++ e' :: last' :: []) at hswap_w
      have hpre_c := append_singleton_meta (P := fun x => !x.isOpen = true)
        (fun m h => by rw [m.2.2.1]; exact h) hclosed hm.1
      have hpre_sp : AelSpanValid topY (revInit.reverse ++ [e']) :=
        append_singleton_meta (fun m h => by
          unfold ActiveFull.isHorizontal at h ⊢; rwa [m.1, m.2.1]) hspan hm.1
      have hpre_nh := append_singleton_meta (P := fun x => x.isHorizontal = false)
        (fun m h => by unfold ActiveFull.isHorizontal at h ⊢; rwa [m.1, m.2.1]) hnh hm.1
      rw [List.reverse_cons] at hsorted
      have hps := List.pairwise_append.mp hsorted
      have hswap_split : revInit.reverse ++ e' :: last' :: [] =
          (revInit.reverse ++ [e']) ++ [last'] := (List.append_assoc _ [e'] [last']).symm
      have hswap_wv := (windValidFrom_append fr (fun _ => 0) (revInit.reverse ++ [e']) [last']).mp
        (hswap_split ▸ (aelWindingValid_iff fr _).mp hswap_w)
      have hrec := ih e' hpre_c hpre_sp hpre_nh hps.1 ((aelWindingValid_iff fr _).mpr hswap_wv.1)
      have hadd_eq : addListW (fun _ => 0) (bubbleLeftExactXRev fr topY revInit e').reverse =
          addListW (fun _ => 0) (revInit.reverse ++ [e']) := by
        funext pt; unfold addListW; congr 1
        rw [sumWindDx_reverse, bubbleLeftExactXRev_sumWindDx fr topY revInit e' (fun q => q == pt),
            sumWindDx_cons, sumWindDx_append, sumWindDx_reverse, sumWindDx_cons, sumWindDx_nil,
            Int.add_zero, Int.add_comm]
      have hout_w : AelWindingValid fr
          ((bubbleLeftExactXRev fr topY revInit e').reverse ++ [last']) := by
        rw [aelWindingValid_iff, windValidFrom_append, hadd_eq]
        exact ⟨(aelWindingValid_iff fr _).mp hrec.2, hswap_wv.2⟩
      have hex_l' : exactX last'.toEdge topY = exactX last.toEdge topY := by
        unfold exactX ActiveFull.toEdge; rw [hm.2.1, hm.2.2.1]
      have hex_e' : exactX e'.toEdge topY = exactX e.toEdge topY := by
        unfold exactX ActiveFull.toEdge; rw [hm.1.1, hm.1.2.1]
      have hrec_le := bubbleLeftExactXRev_all_meta fr topY
        (fun x => exactX x.toEdge topY ≤ exactX last'.toEdge topY)
        (fun _ _ m hb => by unfold exactX ActiveFull.toEdge at hb ⊢; rwa [m.1, m.2.1])
        revInit e'
        (fun y hy => hex_l' ▸ hps.2.2 y (List.mem_reverse.mpr hy) last (List.mem_cons_self ..))
        (by rw [hex_e', hex_l']; exact Rat.le_of_lt (h128.mp hlt))
      rw [List.reverse_cons]
      exact ⟨List.pairwise_append.mpr ⟨hrec.1,
        List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil,
        fun a ha b hb => List.mem_singleton.mp hb ▸ hrec_le a (List.mem_reverse.mp ha)⟩, hout_w⟩
    · rw [ite_eq_right hlt]
      have hlast_le_e : exactX last.toEdge topY ≤ exactX e.toEdge topY :=
        Rat.not_lt.mp (fun h => hlt (h128.mpr h))
      have hpre_le_e :
          ∀ x ∈ (last :: revInit).reverse, exactX x.toEdge topY ≤ exactX e.toEdge topY := by
        intro x hx; rw [List.reverse_cons] at hsorted hx
        rcases List.mem_append.mp hx with hm | h1
        · exact Rat.le_trans
            ((List.pairwise_append.mp hsorted).2.2 x hm last (List.mem_cons_self ..)) hlast_le_e
        · rw [List.mem_singleton.mp h1]; exact hlast_le_e
      rw [List.reverse_cons]
      exact ⟨List.pairwise_append.mpr ⟨hsorted,
        List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil,
        fun a ha b hb => List.mem_singleton.mp hb ▸ hpre_le_e a ha⟩, hwind⟩

/-- `BuildIntersectList` exact-X sort preserves `AelWindingValid` and sorts exact X at `topY`. -/
theorem buildIntersectSortExactX_preserves_aelInvariant (fr : FillRule) (topY : Int)
    (ael : List ActiveFull)
    (hclosed : ∀ x ∈ ael, !x.isOpen = true)
    (hspan : AelSpanValid topY ael)
    (hnh : ∀ x ∈ ael, x.isHorizontal = false)
    (hwind : AelWindingValid fr ael) :
    let sorted := buildIntersectSortExactX fr topY ael
    AelSpanValid topY sorted ∧
    sorted.Pairwise (fun a b => exactX a.toEdge topY ≤ exactX b.toEdge topY) ∧
    AelWindingValid fr sorted := by
  have hfold : ∀ (rest acc : List ActiveFull),
      (∀ x ∈ acc ++ rest, !x.isOpen = true) →
      AelSpanValid topY (acc ++ rest) →
      (∀ x ∈ acc ++ rest, x.isHorizontal = false) →
      acc.Pairwise (fun a b => exactX a.toEdge topY ≤ exactX b.toEdge topY) →
      AelWindingValid fr (acc ++ rest) →
      let out := rest.foldl (fun s e => bubbleLeftExactX fr topY s e) acc
      AelSpanValid topY out ∧
      out.Pairwise (fun a b => exactX a.toEdge topY ≤ exactX b.toEdge topY) ∧
      AelWindingValid fr out := by
    intro rest; induction rest with
    | nil =>
      intro acc _ hsp _ hs hw; simp only [List.append_nil] at hsp hw; exact ⟨hsp, hs, hw⟩
    | cons e es ih =>
      intro acc hc hsp hnh' hs hw; simp only [List.foldl_cons]
      have hassoc : acc ++ e :: es = (acc ++ [e]) ++ es := (List.append_assoc acc [e] es).symm
      have hw_wv := (windValidFrom_append fr (fun _ => 0) (acc ++ [e]) es).mp
        (hassoc ▸ (aelWindingValid_iff fr _).mp hw)
      have hsub : ∀ x ∈ acc ++ [e], x ∈ acc ++ e :: es := fun _ hx =>
        hassoc ▸ List.mem_append_left es hx
      have he_in : e ∈ acc ++ e :: es := List.mem_append_right acc (List.mem_cons_self ..)
      have hacc_in : ∀ {x}, x ∈ acc.reverse → x ∈ acc ++ e :: es :=
        fun hx => List.mem_append_left _ (List.mem_reverse.mp hx)
      have htail_in : ∀ {x}, x ∈ es → x ∈ acc ++ e :: es :=
        fun hm => List.mem_append_right acc (List.mem_cons_of_mem e hm)
      have hbub := bubbleLeftExactXRev_preserves fr topY acc.reverse e
        (by rw [List.reverse_reverse]; exact fun x hx => hc x (hsub x hx))
        (by rw [List.reverse_reverse]; exact fun x hx => hsp x (hsub x hx))
        (by rw [List.reverse_reverse]; exact fun x hx => hnh' x (hsub x hx))
        (by rw [List.reverse_reverse]; exact hs)
        (by rw [List.reverse_reverse]; exact (aelWindingValid_iff fr _).mpr hw_wv.1)
      let acc' := bubbleLeftExactX fr topY acc e
      have hacc'_c : ∀ x ∈ acc', !x.isOpen = true := fun x hx =>
        bubbleLeftExactXRev_all_meta fr topY (fun y => !y.isOpen = true)
          (fun _ _ m hb => by rw [m.2.2.1]; exact hb) acc.reverse e
          (fun y hy => hc y (hacc_in hy)) (hc e he_in) x (List.mem_reverse.mp hx)
      have hacc'_sp : AelSpanValid topY acc' := fun x hx =>
        bubbleLeftExactXRev_all_meta fr topY
          (fun y => ValidPoint y.bot ∧ ValidPoint y.top ∧
            if y.isHorizontal then y.bot.y = topY ∧ y.top.y = topY
            else y.top.y ≤ topY ∧ topY ≤ y.bot.y ∧ y.top.y < y.bot.y)
          (fun _ _ m hb => by unfold ActiveFull.isHorizontal at hb ⊢; rwa [m.1, m.2.1])
          acc.reverse e (fun y hy => hsp y (hacc_in hy)) (hsp e he_in) x (List.mem_reverse.mp hx)
      have hacc'_nh : ∀ x ∈ acc', x.isHorizontal = false := fun x hx =>
        bubbleLeftExactXRev_all_meta fr topY (fun y => y.isHorizontal = false)
          (fun _ _ m hb => by unfold ActiveFull.isHorizontal at hb ⊢; rwa [m.1, m.2.1])
          acc.reverse e (fun y hy => hnh' y (hacc_in hy)) (hnh' e he_in) x (List.mem_reverse.mp hx)
      have hadd_eq : addListW (fun _ => 0) acc' = addListW (fun _ => 0) (acc ++ [e]) := by
        funext pt; unfold addListW acc' bubbleLeftExactX; congr 1
        rw [sumWindDx_reverse,
            bubbleLeftExactXRev_sumWindDx fr topY acc.reverse e (fun q => q == pt),
            sumWindDx_cons, sumWindDx_reverse, sumWindDx_append, sumWindDx_cons, sumWindDx_nil,
            Int.add_zero, Int.add_comm]
      have hw_next : AelWindingValid fr (acc' ++ es) := by
        rw [aelWindingValid_iff, windValidFrom_append, hadd_eq]
        exact ⟨(aelWindingValid_iff fr _).mp hbub.2, hw_wv.2⟩
      exact ih acc'
        (fun x hx => (List.mem_append.mp hx).elim (hacc'_c x) (fun hm => hc x (htail_in hm)))
        (fun x hx => (List.mem_append.mp hx).elim (hacc'_sp x) (fun hm => hsp x (htail_in hm)))
        (fun x hx => (List.mem_append.mp hx).elim (hacc'_nh x) (fun hm => hnh' x (htail_in hm)))
        hbub.1 hw_next
  unfold buildIntersectSortExactX
  exact hfold ael [] hclosed hspan hnh List.Pairwise.nil hwind

private theorem swap_closed_mem {pre post : List ActiveFull} {a b b' a' : ActiveFull}
    (hc : ∀ x ∈ pre ++ a :: b :: post, !x.isOpen = true)
    (hbo : b'.isOpen = b.isOpen) (hao : a'.isOpen = a.isOpen) :
    ∀ x ∈ pre ++ b' :: a' :: post, !x.isOpen = true := by
  intro x hx
  rcases List.mem_append.mp hx with h0 | h1
  · exact hc x (List.mem_append_left _ h0)
  · rcases List.mem_cons.mp h1 with rfl | h2
    · rw [hbo]
      exact hc b (List.mem_append_right _ (List.mem_cons_of_mem a (List.mem_cons_self ..)))
    · rcases List.mem_cons.mp h2 with rfl | h3
      · rw [hao]; exact hc a (List.mem_append_right _ (List.mem_cons_self ..))
      · exact hc x (List.mem_append_right _ (List.mem_cons_of_mem a (List.mem_cons_of_mem b h3)))

private theorem updateBubbleLeftRev_preserves_winding (fr : FillRule)
    (revPre : List ActiveFull) (e : ActiveFull) (post : List ActiveFull)
    (hc : ∀ x ∈ revPre.reverse ++ e :: post, !x.isOpen = true)
    (hw : AelWindingValid fr (revPre.reverse ++ e :: post)) :
    let (revLeft, eFin, passedRight) := updateBubbleLeftRev fr revPre e
    (∀ x ∈ revLeft.reverse ++ eFin :: (passedRight ++ post), !x.isOpen = true) ∧
    AelWindingValid fr (revLeft.reverse ++ eFin :: (passedRight ++ post)) := by
  induction revPre generalizing e post with
  | nil => exact ⟨hc, hw⟩
  | cons prev revInit ih =>
    dsimp only [updateBubbleLeftRev]
    by_cases hsw : needsSlopeSwapLeft prev e = true
    · rw [ite_eq_left hsw]
      have hrev : (prev :: revInit).reverse ++ e :: post =
          revInit.reverse ++ prev :: e :: post := by
        rw [List.reverse_cons, List.append_assoc]; rfl
      have hc0 : ∀ x ∈ revInit.reverse ++ prev :: e :: post, !x.isOpen = true := hrev ▸ hc
      have hw1 := intersectEdgesWinding_preserves_aelWinding fr revInit.reverse post prev e
        (hrev ▸ hw)
        (hc0 prev (List.mem_append_right _ (List.mem_cons_self ..)))
        (hc0 e (List.mem_append_right _ (List.mem_cons_of_mem prev (List.mem_cons_self ..))))
      have hm := iew_meta fr prev e
      have he'o := hm.1.2.2.1; have hp'o := hm.2.2.2.1; dsimp only at hw1
      generalize intersectEdgesWinding fr prev e = p at hw1 he'o hp'o ⊢
      rcases p with ⟨e', prev'⟩
      have hrec := ih e' (prev' :: post) (swap_closed_mem hc0 he'o hp'o) hw1
      generalize updateBubbleLeftRev fr revInit e' = r at hrec ⊢
      rcases r with ⟨revLeft, eFin, passedRight⟩
      dsimp only at hrec ⊢; rwa [List.append_assoc passedRight [prev'] post]
    · rw [ite_eq_right hsw]; dsimp only [List.nil_append]; exact ⟨hc, hw⟩

private theorem updateBubbleRight_preserves_winding (fr : FillRule)
    (pre : List ActiveFull) (e : ActiveFull) (post : List ActiveFull)
    (hc : ∀ x ∈ pre ++ e :: post, !x.isOpen = true)
    (hw : AelWindingValid fr (pre ++ e :: post)) :
    let (passedLeft, eFin, postRight) := updateBubbleRight fr e post
    (∀ x ∈ pre ++ passedLeft ++ eFin :: postRight, !x.isOpen = true) ∧
    AelWindingValid fr (pre ++ passedLeft ++ eFin :: postRight) := by
  induction post generalizing pre e with
  | nil => dsimp only [updateBubbleRight]; rw [List.append_nil]; exact ⟨hc, hw⟩
  | cons next rest ih =>
    dsimp only [updateBubbleRight]
    by_cases hsw : needsSlopeSwapRight e next = true
    · rw [ite_eq_left hsw]
      have hw1 := intersectEdgesWinding_preserves_aelWinding fr pre rest e next
        hw
        (hc e (List.mem_append_right _ (List.mem_cons_self ..)))
        (hc next (List.mem_append_right _ (List.mem_cons_of_mem e (List.mem_cons_self ..))))
      have hm := iew_meta fr e next
      have hn'o := hm.1.2.2.1; have he'o := hm.2.2.2.1; dsimp only at hw1
      generalize intersectEdgesWinding fr e next = p at hw1 hn'o he'o ⊢
      rcases p with ⟨next', e'⟩
      have hassoc1 : pre ++ next' :: e' :: rest = (pre ++ [next']) ++ e' :: rest :=
        (List.append_assoc pre [next'] (e' :: rest)).symm
      have hrec := ih (pre ++ [next']) e' (hassoc1 ▸ swap_closed_mem hc hn'o he'o) (hassoc1 ▸ hw1)
      generalize updateBubbleRight fr e' rest = r at hrec ⊢
      rcases r with ⟨passedLeft, eFin, postRight⟩
      have hassoc2 : pre ++ (next' :: passedLeft) ++ eFin :: postRight =
          (pre ++ [next']) ++ passedLeft ++ eFin :: postRight := by
        rw [List.append_assoc pre [next'] passedLeft]; rfl
      dsimp only at hrec ⊢; rwa [hassoc2]
    · rw [ite_eq_right hsw]; dsimp only; rw [List.append_nil]; exact ⟨hc, hw⟩

/-- `UpdateEdgeIntoAEL` (`updateEdgeIntoAELExact`) preserves `AelWindingValid` (fixing CX-5). -/
theorem updateEdgeIntoAEL_preserves_aelWinding (fr : FillRule)
    (pre post : List ActiveFull) (old eNew : ActiveFull)
    (hc : ∀ x ∈ pre ++ old :: post, !x.isOpen = true)
    (hw : AelWindingValid fr (pre ++ old :: post))
    (hsame : eNew.isOpen = old.isOpen ∧ eNew.polytype = old.polytype ∧
      eNew.windDx = old.windDx ∧ eNew.windCnt = old.windCnt ∧ eNew.windCnt2 = old.windCnt2) :
    AelWindingValid fr (updateEdgeIntoAELExact fr pre eNew post) := by
  have hrep_c : ∀ x ∈ pre.reverse.reverse ++ eNew :: post, !x.isOpen = true := by
    rw [List.reverse_reverse]; intro x hx
    rcases List.mem_append.mp hx with hm | h1
    · exact hc x (List.mem_append_left _ hm)
    · rcases List.mem_cons.mp h1 with rfl | hm
      · rw [hsame.1]; exact hc old (List.mem_append_right _ (List.mem_cons_self ..))
      · exact hc x (List.mem_append_right _ (List.mem_cons_of_mem old hm))
  have hrep_w : AelWindingValid fr (pre.reverse.reverse ++ eNew :: post) := by
    rw [List.reverse_reverse, aelWindingValid_iff, windValidFrom_append]
    have hw0 := (windValidFrom_append fr (fun _ => 0) pre (old :: post)).mp
      ((aelWindingValid_iff fr _).mp hw)
    have hold_ok := hw0.2.1
    have heNew_ok : edgeWindOk fr (addListW (fun _ => 0) pre) eNew := by
      unfold edgeWindOk at hold_ok ⊢
      rw [hsame.1, hsame.2.1, hsame.2.2.1, hsame.2.2.2.1, hsame.2.2.2.2]; exact hold_ok
    have hstep_eq : stepW (addListW (fun _ => 0) pre) eNew =
        stepW (addListW (fun _ => 0) pre) old := by
      funext pt; unfold stepW; rw [hsame.1, hsame.2.1, hsame.2.2.1]
    exact ⟨hw0.1, heNew_ok, hstep_eq ▸ hw0.2.2⟩
  unfold updateEdgeIntoAELExact
  have hl := updateBubbleLeftRev_preserves_winding fr pre.reverse eNew post hrep_c hrep_w
  generalize updateBubbleLeftRev fr pre.reverse eNew = lres at hl ⊢
  rcases lres with ⟨revLeft, e1, passedRight⟩; dsimp only at hl ⊢
  have hr :=
    updateBubbleRight_preserves_winding fr revLeft.reverse e1 (passedRight ++ post) hl.1 hl.2
  generalize updateBubbleRight fr e1 (passedRight ++ post) = rres at hr ⊢
  rcases rres with ⟨passedLeft, e2, postRight⟩; exact hr.2

/-! ## 6. Headline Track-A Theorem 2: Winding Discharged for `IsContributingClosed` -/

private theorem isContributing_bool_schema (ct : ClipType) (pt : PathType) (a b c : Bool) :
    (if !(a != b) then false else
      match ct with
      | .noClip => false
      | .intersection => c
      | .union => !c
      | .difference => if pt == .subject then !c else !!c
      | .xor => true) =
    (match pt with
     | .subject => boolOp ct a c != boolOp ct b c
     | .clip    => boolOp ct c a != boolOp ct c b) := by
  by_cases hab : a = b
  · subst hab; rw [bne_self_eq_false]; cases pt <;> exact (bne_self_eq_false _).symm
  · cases a <;> cases b <;> first
      | exact absurd rfl hab
      | (cases ct <;> cases pt <;> try (cases c) <;> rfl)
private theorem isContributingClosed_from_inv
    (ct : ClipType) (fr : FillRule) (pt : PathType) (wc wc2 wB d wO : Int)
    (hdx : d = 1 ∨ d = -1)
    (hinv : match fr with
      | .evenOdd => wc.natAbs = 1 ∧ (wc2 = 0 ∨ wc2 = 1) ∧ (wc2 != 0) = fillPred .evenOdd wO
      | _ => wc = expectedWindCnt wB d ∧ wc2 = wO) :
    isContributingClosed ct fr pt wc wc2 =
      match pt with
      | .subject => boolOp ct (fillPred fr wB) (fillPred fr wO) !=
                    boolOp ct (fillPred fr (wB + d)) (fillPred fr wO)
      | .clip    => boolOp ct (fillPred fr wO) (fillPred fr wB) !=
                    boolOp ct (fillPred fr wO) (fillPred fr (wB + d)) := by
  unfold isContributingClosed
  have hiff := expectedWindCnt_fill_iffs wB d hdx
  have hbne_not : ∀ z : Int, (z == 0) = !(z != 0) := by
    intro z; by_cases hz : z = 0
    · subst hz; rfl
    · rw [beq_false_of_ne hz, bne_iff_ne.mpr hz]; rfl
  cases fr <;> dsimp only
  · have hev : (fillPred .evenOdd wB != fillPred .evenOdd (wB + d)) = true := by
      rw [fillPred_evenOdd_add, fillPred_evenOdd_unit d hdx]
      cases fillPred .evenOdd wB <;> rfl
    have hsc := isContributing_bool_schema ct pt
      (fillPred .evenOdd wB) (fillPred .evenOdd (wB + d)) (fillPred .evenOdd wO)
    rw [hev] at hsc; rw [hbne_not, hinv.2.2]; exact hsc
  · rw [hinv.1, hiff.1, hinv.2, hbne_not]
    have hc : (wO != 0) = fillPred .nonZero wO := by
      unfold fillPred; by_cases hz : wO = 0
      · subst hz; rfl
      · rw [bne_iff_ne.mpr hz, decide_eq_true hz]
    rw [hc]; exact isContributing_bool_schema ct pt _ _ _
  · rw [hinv.1, hiff.2.1, hinv.2]
    have hc : decide (wO > 0) = fillPred .positive wO := rfl
    have hnot : decide (wO ≤ 0) = !(fillPred .positive wO) := by
      unfold fillPred; by_cases hp : wO > 0
      · rw [decide_eq_true hp, decide_eq_false (Int.not_le.mpr hp)]; rfl
      · rw [decide_eq_false hp, decide_eq_true (Int.not_lt.mp hp)]; rfl
    rw [hnot, hc]; exact isContributing_bool_schema ct pt _ _ _
  · rw [hinv.1, hiff.2.2, hinv.2]
    have hc : decide (wO < 0) = fillPred .negative wO := rfl
    have hnot : decide (wO ≥ 0) = !(fillPred .negative wO) := by
      unfold fillPred; by_cases hn : wO < 0
      · rw [decide_eq_true hn, decide_eq_false (Int.not_le.mpr hn)]; rfl
      · rw [decide_eq_false hn, decide_eq_true (Int.not_lt.mp hn)]; rfl
    rw [hnot, hc]; exact isContributing_bool_schema ct pt _ _ _

/-- Discharges `hw1`/`hw2` from `AelInvariantAt`, proving `IsContributingClosed` exactness. -/
theorem aelInvariant_preserved_and_winding_discharged
    (ct : ClipType) (fr : FillRule) (y : Int) (ael : List ActiveFull)
    (hinv : AelInvariantAt fr y ael)
    (k : Nat) (hk : k < ael.length) (hclosed : !ael[k].isOpen = true) :
    let e := ael[k]
    let pre := ael.take k
    let wBefore := sumWindDx pre (fun x => x.polytype == e.polytype)
    let wAfter := wBefore + e.windDx
    let wOther := sumWindDx pre (fun x => x.polytype != e.polytype)
    isContributingClosed ct fr e.polytype e.windCnt e.windCnt2 =
      match e.polytype with
      | .subject => boolOp ct (fillPred fr wBefore) (fillPred fr wOther) !=
                    boolOp ct (fillPred fr wAfter)  (fillPred fr wOther)
      | .clip    => boolOp ct (fillPred fr wOther)  (fillPred fr wBefore) !=
                    boolOp ct (fillPred fr wOther)  (fillPred fr wAfter) :=
  isContributingClosed_from_inv ct fr ael[k].polytype ael[k].windCnt ael[k].windCnt2
    (sumWindDx (ael.take k) (fun x => x.polytype == ael[k].polytype))
    ael[k].windDx
    (sumWindDx (ael.take k) (fun x => x.polytype != ael[k].polytype))
    (hinv.2.2.1 ael[k] (List.getElem_mem hk) hclosed)
    (hinv.2.2.2 k hk hclosed)

end

end LeanQbe.T.Examples.Clipper2.Proofs
