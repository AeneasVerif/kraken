/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.HalfCoordConj
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Interval.Iv64Norm
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0.PwqChecker.Core`: WP Proofs for Functions 1–7 + `iv64` Wrappers (`<= std3`)

Verifies the first 7 functions of `bwen_pwq_l0_checker.h` plus the 3 strengthened `iv64` wrappers:
1. `pwq1_prob_bytes_size_wp`
2. `pwq1_work_bytes_wp`
3. `pwq1_parse_prob_bytes_wp`
4. `pwq1_validate_prob_wp` (`O(n + p)` PWQ channel, penalty, box, `lam0`, & `comp_id` validation)
5. `pwq1_point_f_hi_wp` (outward-rounded PWQ loss via `iv64_pwq_half_{quad,lin}_hi_sound`)
6. `pwq1_half_conj_hi_wp` (`c0_kernel_rfl` reuse of `bwen_half_conj_hi_wp`)
7. `pwq1_coord_conj_hi_wp` (with `MIN_EFFECT` threshold `dmin` and `-Inf` infeasibility return)
8. `f64_mul_lo_wp_noPInf`, `f64_mul_hi_wp_noNInf`, `iv_dot_norm_f64_wp_fin_pwq`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Core

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (bv64_toNat_maxDim bv64_toNat_maxM
  bv64_toNat_maxP nat_le_pow64_of_pow60 nat_lt_pow64_of_pow60)

/-! ## 1. Pure Arithmetic, Sizing, BitVec, & IEEE-754 Helpers -/

private local instance : Std.Associative (α := Nat) (· + ·) := ⟨Nat.add_assoc⟩
private local instance : Std.Commutative (α := Nat) (· + ·) := ⟨Nat.add_comm⟩
private local instance : Std.Associative (α := Nat) (· * ·) := ⟨Nat.mul_assoc⟩
private local instance : Std.Commutative (α := Nat) (· * ·) := ⟨Nat.mul_comm⟩
private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩

private theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

private theorem bv_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)
private theorem n_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem n_sub_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  rw [Nat.sub_succ']; exact Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one
private theorem bv_inc (x : BitVec 64) {b B : Nat} (hlt : x.toNat < b) (hb : b ≤ B)
    (hB : decide (B < 2 ^ 64) = true) : (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt hlt (Nat.lt_of_le_of_lt hb (of_decide_eq_true hB)))

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact r_tr (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr (Rat.neg_le_neg h2))
private theorem r_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_neg_lt_zero {a : Rat} (h : 0 < a) : -a < 0 :=
  Rat.not_le.mp fun h0 => Rat.not_le.mpr h (by
    have h1 := Rat.neg_le_neg h0; rwa [Rat.neg_neg, Rat.neg_zero] at h1)
private theorem r_pos_of_neg_lt {a : Rat} (h : a < 0) : 0 < -a :=
  Rat.not_le.mp fun h0 => Rat.not_le.mpr h (by
    have h1 := Rat.neg_le_neg h0; rwa [Rat.neg_neg, Rat.neg_zero] at h1)
private theorem r_abs_pos {z : Rat} (h : 0 ≤ z) : z.abs = z := by
  rw [rat_abs_eq, ite_eq_left h]
private theorem r_abs_neg {z : Rat} (h : z ≤ 0) : z.abs = -z := by
  rw [rat_abs_eq]
  by_cases h0 : 0 ≤ z
  · rw [ite_eq_left h0, Rat.le_antisymm h h0, Rat.neg_zero]
  · rw [ite_eq_right h0]

private theorem and7_left_of_or (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    a &&& 7#64 = 0#64 := by
  ext i hi; have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
  cases ha : a[i] <;> cases h7 : (7#64 : BitVec 64)[i] <;> simp_all
private theorem and7_right_of_or (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b &&& 7#64 = 0#64 := by
  ext i hi; have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
  cases hb : b[i] <;> cases h7 : (7#64 : BitVec 64)[i] <;> simp_all
private theorem mod8_of_or_and7_left (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    a.toNat % 8 = 0 := toNat_mod8_of_and7 a (and7_left_of_or a b h)
private theorem mod8_of_or_and7_right (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b.toNat % 8 = 0 := toNat_mod8_of_and7 b (and7_right_of_or a b h)
private theorem list_take8_eq (ws : List (BitVec 64)) (h : 8 ≤ ws.length) :
    ws.take 8 = [ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
                 ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | ⟨w6, _ | ⟨w7, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

private theorem pwq1ProbBytesSize_eq_of_valid {n p : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ pwq1MaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ pwq1MaxP) :
    pwq1ProbBytesSize n p = pwq1ProbHdrBytes + n * p * 8 + n * 40 + p * 40 := by
  unfold pwq1ProbBytesSize pwq1MaxDim pwq1MaxP at *
  have hf : (n == 0 || p == 0 || n > 1048576 || p > 16384) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨⟨⟨Nat.ne_of_gt hn1, Nat.ne_of_gt hp1⟩, Nat.not_lt_of_le hnM⟩, Nat.not_lt_of_le hpM⟩
  simp only [hf, Bool.false_eq_true, ↓reduceIte]

private theorem pwq1ProbBytesSize_eq_zero_of_bad {n p : Nat}
    (h : n = 0 ∨ p = 0 ∨ pwq1MaxDim < n ∨ pwq1MaxP < p) :
    pwq1ProbBytesSize n p = 0 := by
  unfold pwq1ProbBytesSize
  have hcond : (n == 0 || p == 0 || n > pwq1MaxDim || p > pwq1MaxP) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inl (Or.inr h3)
    · exact Or.inr h4
  simp [hcond]

private theorem valid_dims_of_pwq1ProbBytesSize_ne_zero {n p : Nat}
    (h : pwq1ProbBytesSize n p ≠ 0) :
    1 ≤ n ∧ n ≤ pwq1MaxDim ∧ 1 ≤ p ∧ p ≤ pwq1MaxP := by
  unfold pwq1ProbBytesSize at h
  split at h
  · exact absurd rfl h
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, Nat.not_lt] at hnot
    exact ⟨Nat.pos_of_ne_zero hnot.1.1.1, hnot.1.2, Nat.pos_of_ne_zero hnot.1.1.2, hnot.2⟩

private theorem pwq1ProbBytesSize_lt_2_60 (n p : Nat) : pwq1ProbBytesSize n p < 2 ^ 60 := by
  unfold pwq1ProbBytesSize pwq1MaxDim pwq1MaxP pwq1ProbHdrBytes
  split
  · decide
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, Nat.not_lt] at hnot
    have hnp : n * p * 8 ≤ (1048576 * 16384) * 8 :=
      Nat.mul_le_mul_right 8 (Nat.mul_le_mul hnot.1.2 hnot.2)
    have hn40 : n * 40 ≤ 1048576 * 40 := Nat.mul_le_mul_right 40 hnot.1.2
    have hp40 : p * 40 ≤ 16384 * 40 := Nat.mul_le_mul_right 40 hnot.2
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hnp 64) hn40) hp40) (by decide)

private theorem pwq1WorkBytes_eq_of_valid {n p M maxD : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ pwq1MaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ pwq1MaxP)
    (hM1 : 1 ≤ M) (hMM : M ≤ pwq1MaxM) (hd1 : 1 ≤ maxD) (hdM : maxD ≤ p + 2) :
    pwq1WorkBytes n p M maxD =
      let stride := bwenAlign8 p
      pwq1OutHdrBytes + M * 8 + M * p * 8 + bwenAlign8 104 + bwenAlign8 304 +
      2 * n * 8 + p * 8 + stride + maxD * stride + maxD * 8 +
      p * 8 + 64 * 8 + 64 * 8 + 4 * p * 8 := by
  unfold pwq1WorkBytes pwq1MaxDim pwq1MaxP pwq1MaxM at *
  have hf : (n == 0 || p == 0 || M == 0 || maxD == 0 ||
      n > 1048576 || p > 16384 || M > 64 || maxD > p + 2) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨⟨⟨Nat.ne_of_gt hn1, Nat.ne_of_gt hp1⟩, Nat.ne_of_gt hM1⟩, Nat.ne_of_gt hd1⟩,
      Nat.not_lt_of_le hnM⟩, Nat.not_lt_of_le hpM⟩, Nat.not_lt_of_le hMM⟩, Nat.not_lt_of_le hdM⟩
  simp only [hf, Bool.false_eq_true, ↓reduceIte]

private theorem pwq1WorkBytes_eq_zero_of_bad {n p M maxD : Nat}
    (h : n = 0 ∨ p = 0 ∨ M = 0 ∨ maxD = 0 ∨ pwq1MaxDim < n ∨ pwq1MaxP < p ∨
      pwq1MaxM < M ∨ p + 2 < maxD) :
    pwq1WorkBytes n p M maxD = 0 := by
  unfold pwq1WorkBytes
  have hcond : (n == 0 || p == 0 || M == 0 || maxD == 0 ||
      n > pwq1MaxDim || p > pwq1MaxP || M > pwq1MaxM || maxD > p + 2) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h4))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h5)))
    · exact Or.inl (Or.inl (Or.inr h6))
    · exact Or.inl (Or.inr h7)
    · exact Or.inr h8
  simp [hcond]

private theorem pwq1_probBuf_split {bufPtr probOutPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {R : Mem 64 → Prop}
    (hlay : ParsedPwqProbLayout bufPtr pws ps pb) :
    ∃ Rtail : Mem 64 → Prop,
      (∀ m0, (bytes bufPtr (bytes64 pws) ⋆ BwenPwqProbMem probOutPtr ps ⋆ R) m0 →
        (PwqProbMem probOutPtr ps pb ⋆ Rtail) m0) ∧
      (∀ m0, (PwqProbMem probOutPtr ps pb ⋆ Rtail) m0 →
        (bytes bufPtr (bytes64 pws) ⋆ BwenPwqProbMem probOutPtr ps ⋆ R) m0) := by
  rcases hlay with ⟨_, _, _, _, _, _, _, _, hn1, hnM, hp1, hpM, hsz, _,
    hpX, hpY, hpWp, hpWn, hpDl, hpDh, hpLp, hpLn, hpRho, hpLo, hpHi,
    hxW, hyW, hwpW, hwnW, hdlW, hdhW, hlpW, hlnW, hrhoW, hloW, hhiW⟩
  let n := ps.n.toNat; let p := ps.p.toNat
  have hlenEq : pws.length = 8 + n * p + 5 * n + 5 * p := by
    have hsz' := hsz
    rw [pwq1ProbBytesSize_eq_of_valid hn1 hnM hp1 hpM] at hsz'
    dsimp only [pwq1ProbHdrBytes] at hsz'
    have hmul : pws.length * 8 = (8 + n * p + 5 * n + 5 * p) * 8 := by
      have h64 : ∀ a b c : Nat, 64 + a * 8 + b * 40 + c * 40 = (8 + a + 5 * b + 5 * c) * 8 :=
        fun a b c => by
          rw [show b * 40 = 5 * b * 8 by ac_rfl, show c * 40 = 5 * c * 8 by ac_rfl,
            show (64 : Nat) = 8 * 8 by decide, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      dsimp only [n, p]; rw [Nat.mul_comm pws.length 8, hsz', h64]
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) hmul
  have hlenLt : 8 * pws.length < 2 ^ 64 := by
    have h1 := pwq1ProbBytesSize_lt_2_60 n p
    dsimp only [n, p] at h1 ⊢; rw [hsz]; exact Nat.lt_trans h1 (by decide)
  have hBytesEq : bytes bufPtr (bytes64 pws) = array64 bufPtr pws :=
    (array64_eq_bytes bufPtr pws (Nat.le_of_lt hlenLt)).symm
  have h2x : ∀ a x : Nat, a + x + x = a + 2 * x := fun a x => by rw [Nat.add_assoc, ← Nat.two_mul]
  have h3x : ∀ a x : Nat, a + 2 * x + x = a + 3 * x := fun a x => by
    rw [Nat.add_assoc, (Nat.succ_mul 2 x).symm]
  have h4x : ∀ a x : Nat, a + 3 * x + x = a + 4 * x := fun a x => by
    rw [Nat.add_assoc, (Nat.succ_mul 3 x).symm]
  have h5x : ∀ a x : Nat, a + 4 * x + x = a + 5 * x := fun a x => by
    rw [Nat.add_assoc, (Nat.succ_mul 4 x).symm]
  have hsp : array64 bufPtr pws =
      (array64 bufPtr (pws.take 8) ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
        array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs) := by
    have hle_drop : ∀ k m : Nat, k + m ≤ pws.length → m ≤ (pws.drop k).length := fun k m h => by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le' h
    have h0 := array64_split_at bufPtr pws 8 (by
      rw [hlenEq]; exact Nat.le_trans (Nat.le_add_right 8 _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    have h1 := array64_split_at ps.pX (pws.drop 8) (n * p) (hle_drop _ _ (by
      rw [hlenEq]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    have h2 := array64_split_at ps.pY (pws.drop (8 + n * p)) n (hle_drop _ _ (by
      rw [hlenEq]; exact Nat.le_trans (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_eq (Nat.one_mul n).symm) (Nat.mul_le_mul_right n (by decide))) _)
        (Nat.le_add_right _ _)))
    have h3 := array64_split_at ps.pWPos (pws.drop (8 + n * p + n)) n (hle_drop _ _ (by
      rw [hlenEq, h2x]; exact Nat.le_trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right n (by decide)) _) (Nat.le_add_right _ _)))
    have h4 := array64_split_at ps.pWNeg (pws.drop (8 + n * p + 2 * n)) n (hle_drop _ _ (by
      rw [hlenEq, h3x]; exact Nat.le_trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right n (by decide)) _) (Nat.le_add_right _ _)))
    have h5 := array64_split_at ps.pDLo (pws.drop (8 + n * p + 3 * n)) n (hle_drop _ _ (by
      rw [hlenEq, h4x]; exact Nat.le_trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right n (by decide)) _) (Nat.le_add_right _ _)))
    have h6 := array64_split_at ps.pDHi (pws.drop (8 + n * p + 4 * n)) n (hle_drop _ _ (by
      rw [hlenEq, h5x]; exact Nat.le_add_right _ _))
    have h7 := array64_split_at ps.pLamPos (pws.drop (8 + n * p + 5 * n)) p (hle_drop _ _ (by
      rw [hlenEq]; exact Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_eq (Nat.one_mul p).symm) (Nat.mul_le_mul_right p (by decide))) _))
    have h8 := array64_split_at ps.pLamNeg (pws.drop (8 + n * p + 5 * n + p)) p (hle_drop _ _ (by
      rw [hlenEq, h2x]; exact Nat.add_le_add_left (Nat.mul_le_mul_right p (by decide)) _))
    have h9 := array64_split_at ps.pRho (pws.drop (8 + n * p + 5 * n + 2 * p)) p (hle_drop _ _ (by
      rw [hlenEq, h3x]; exact Nat.add_le_add_left (Nat.mul_le_mul_right p (by decide)) _))
    have h10 := array64_split_at ps.pLo (pws.drop (8 + n * p + 5 * n + 3 * p)) p (hle_drop _ _ (by
      rw [hlenEq, h4x]; exact Nat.add_le_add_left (Nat.mul_le_mul_right p (by decide)) _))
    have h11 : (pws.drop (8 + n * p + 5 * n + 4 * p)).take p =
        pws.drop (8 + n * p + 5 * n + 4 * p) :=
      List.take_of_length_le (by
        rw [List.length_drop, hlenEq, ← h5x, Nat.add_sub_cancel_left]; exact Nat.le_refl p)
    have h8_64 : BitVec.ofNat 64 (8 * 8) = 64#64 := rfl
    rw [h0, h8_64, ← hpX, h1, List.drop_drop, ← hpY, h2, List.drop_drop, ← hpWp,
      h3, List.drop_drop, ← hpWn, h2x, h4, List.drop_drop, ← hpDl, h3x,
      h5, List.drop_drop, ← hpDh, h4x, h6, List.drop_drop, ← hpLp, h5x,
      h7, List.drop_drop, ← hpLn, h8, List.drop_drop, ← hpRho, h2x,
      h9, List.drop_drop, ← hpLo, h3x, h10, List.drop_drop, ← hpHi, h4x,
      ← h11, ← hxW, ← hyW, ← hwpW, ← hwnW, ← hdlW, ← hdhW, ← hlpW, ← hlnW, ← hrhoW, ← hloW, ← hhiW]
    ac_rfl
  refine ⟨array64 bufPtr (pws.take 8) ⋆ R, ?_, ?_⟩
  · intro m0 hm0
    rw [hBytesEq, hsp] at hm0; unfold PwqProbMem; fperm hm0
  · intro m0 hm0
    rw [hBytesEq, hsp]; unfold PwqProbMem at hm0; fperm hm0

private theorem f64_not_nan_cases (b : BitVec 64)
    (hnn : b.toNat % 9223372036854775808 ≤ 9218868437227405312) :
    f64IsFinite b = true ∨ b = ivPInfBits ∨ b = ivNInfBits := by
  have hexpLt := f64Exp_lt b; have hmanLt := f64Mant_lt b
  by_cases hfin : f64Exp b < 2047
  · exact Or.inl ((f64IsFinite_iff_exp_lt b).mpr hfin)
  · right
    have he2047 : f64Exp b = 2047 :=
      Nat.le_antisymm (Nat.le_sub_one_of_lt hexpLt) (Nat.le_of_not_lt hfin)
    have hdec := f64_toNat_decomp b
    have hlt63 : f64Exp b * 2 ^ 52 + f64Mant b < 9223372036854775808 := by
      have h1 := Nat.mul_le_mul_right (2 ^ 52) hexpLt; rw [Nat.succ_mul] at h1
      have h63 : 2048 * 2 ^ 52 = 9223372036854775808 := by
        change 2 ^ 11 * 2 ^ 52 = 2 ^ 63; rw [← Nat.pow_add]
      rw [h63] at h1; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmanLt _) h1
    have hmod : b.toNat % 9223372036854775808 = f64Exp b * 2 ^ 52 + f64Mant b := by
      rw [hdec, Nat.add_assoc, show (2 ^ 63 : Nat) = 9223372036854775808 from rfl]
      cases f64Sign b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact Nat.mod_eq_of_lt hlt63
      · simp only [↓reduceIte, Nat.add_mod_left]; exact Nat.mod_eq_of_lt hlt63
    have hm0 : f64Mant b = 0 := by
      rw [hmod, he2047, show 2047 * 2 ^ 52 = 9218868437227405312 from rfl] at hnn
      exact Nat.eq_zero_of_le_zero
        (Nat.le_of_add_le_add_left (b := f64Mant b) (c := 0) (by rw [Nat.add_zero]; exact hnn))
    rw [he2047, hm0, Nat.add_zero] at hdec
    cases hs : f64Sign b
    · left; apply BitVec.eq_of_toNat_eq
      rw [hdec, hs]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl
    · right; apply BitVec.eq_of_toNat_eq
      rw [hdec, hs]; simp only [↓reduceIte]; rfl

private theorem lo_hi_zero_decoded_of_checks {lj hj : BitVec 64}
    (hnl : lj.toNat % 9223372036854775808 ≤ 9218868437227405312)
    (hnh : hj.toNat % 9223372036854775808 ≤ 9218868437227405312)
    (hl0 : fcmpLeaf .le .d lj 0#64 = true)
    (hh0 : fcmpLeaf .le .d 0#64 hj = true) :
    ∃ loO hiO, decodeLoBound lj = some loO ∧ decodeHiBound hj = some hiO ∧
      loSat loO 0 ∧ hiSat hiO 0 ∧ optBoundLe loO hiO = true := by
  have hlCases : f64IsFinite lj = true ∨ lj = ivNInfBits := by
    rcases f64_not_nan_cases lj hnl with hf | rfl | rfl
    · exact Or.inl hf
    · exfalso
      exact Bool.false_ne_true
        ((by decide : fcmpLeaf .le .d ivPInfBits 0#64 = false).symm.trans hl0)
    · exact Or.inr rfl
  have hhCases : f64IsFinite hj = true ∨ hj = ivPInfBits := by
    rcases f64_not_nan_cases hj hnh with hf | rfl | rfl
    · exact Or.inl hf
    · exact Or.inr rfl
    · exfalso
      exact Bool.false_ne_true
        ((by decide : fcmpLeaf .le .d 0#64 ivNInfBits = false).symm.trans hh0)
  rcases hlCases with hlf | rfl
  · have hlv : f64ValRat lj ≤ 0 := (fcmpLeaf_le_zero_iff hlf).mp hl0
    have hdl : decodeLoBound lj = some (some (f64ValRat lj)) := by unfold decodeLoBound; simp [hlf]
    rcases hhCases with hhf | rfl
    · have hhv : 0 ≤ f64ValRat hj := by
        have h := (fcmpLeaf_eq_rat_le f64IsFinite_zero hhf).mp hh0
        rwa [f64ValRat_zero] at h
      have hdh : decodeHiBound hj = some (some (f64ValRat hj)) := by
        unfold decodeHiBound; simp [hhf]
      exact ⟨some (f64ValRat lj), some (f64ValRat hj), hdl, hdh, hlv, hhv,
        by unfold optBoundLe; simp; exact Rat.le_trans hlv hhv⟩
    · exact ⟨some (f64ValRat lj), none, hdl, by decide, hlv, trivial, rfl⟩
  · rcases hhCases with hhf | rfl
    · have hhv : 0 ≤ f64ValRat hj := by
        have h := (fcmpLeaf_eq_rat_le f64IsFinite_zero hhf).mp hh0
        rwa [f64ValRat_zero] at h
      have hdh : decodeHiBound hj = some (some (f64ValRat hj)) := by
        unfold decodeHiBound; simp [hhf]
      exact ⟨none, some (f64ValRat hj), by decide, hdh, trivial, hhv, rfl⟩
    · exact ⟨none, none, by decide, by decide, trivial, trivial, rfl⟩

private theorem decodeLoBound_cases {b : BitVec 64} {lo : Option Rat}
    (h : decodeLoBound b = some lo) :
    (f64IsFinite b = true ∧ lo = some (f64ValRat b)) ∨ (b = ivNInfBits ∧ lo = none) := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite b = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨hf, h.symm⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i heq; simp only [Option.some.injEq] at h
      exact Or.inr ⟨beq_iff_eq.mp heq, h.symm⟩
    · cases h

private theorem decodeHiBound_cases {b : BitVec 64} {hi : Option Rat}
    (h : decodeHiBound b = some hi) :
    (f64IsFinite b = true ∧ hi = some (f64ValRat b)) ∨ (b = ivPInfBits ∧ hi = none) := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite b = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨hf, h.symm⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i heq; simp only [Option.some.injEq] at h
      exact Or.inr ⟨beq_iff_eq.mp heq, h.symm⟩
    · cases h

private theorem decodeHiBound_neg_lo {b : BitVec 64} {lo : Option Rat}
    (h : decodeLoBound b = some lo) :
    decodeHiBound (b ^^^ 0x8000000000000000#64) = some (lo.map (fun l => -l)) := by
  rcases decodeLoBound_cases h with ⟨hf, rfl⟩ | ⟨rfl, rfl⟩
  · unfold decodeHiBound
    have hnf : f64IsFinite (b ^^^ 0x8000000000000000#64) = true := by rwa [f64IsFinite_fneg]
    simp only [hnf, ↓reduceIte, f64ValRat_neg, Option.map_some]
  · decide

private theorem val_f64_nn {ws : List (BitVec 64)} {j : Nat} (hj : j < ws.length)
    (hexp : ws[j]'hj &&& 0x7FF0000000000000#64 ≠ 0x7FF0000000000000#64)
    (hge : fcmpLeaf .ge .d (ws[j]'hj) 0#64 = true) :
    f64IsFinite (ws.getD j 0#64) = true ∧ 0 ≤ f64ValRat (ws.getD j 0#64) := by
  have heq := getElem_eq_getD ws 0#64 hj rfl
  have hF : f64IsFinite (ws.getD j 0#64) = true := heq ▸ (f64IsFinite_iff_expMask _).mpr hexp
  exact ⟨hF, (fcmpLeaf_ge_zero_iff hF).mp (heq ▸ hge)⟩

private theorem ivNextDn_ne_pinf (b : BitVec 64) : ivNextDn b ≠ ivPInfBits := by
  unfold ivNextDn; dsimp only
  by_cases h1 : 0x7FF0000000000000#64 < b &&& 0x7FFFFFFFFFFFFFFF#64
  · rw [ite_eq_left h1]; decide
  · rw [ite_eq_right h1]
    by_cases h2 : (b == 0xFFF0000000000000#64) = true
    · rw [ite_eq_left h2, beq_iff_eq.mp h2]; decide
    · rw [ite_eq_right h2]
      by_cases h3 : ((b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = true
      · rw [ite_eq_left h3]; decide
      · rw [ite_eq_right h3]
        by_cases h4 : ((b &&& 0x8000000000000000#64) == 0#64) = true
        · rw [ite_eq_left h4]; intro heq
          have hbEq : b = 0x7FF0000000000001#64 := by
            rw [← BitVec.sub_add_cancel b 1#64, heq]; decide
          rw [hbEq] at h1; exact h1 (by decide)
        · rw [ite_eq_right h4]; intro heq
          have hbEq : b = 0x7FEFFFFFFFFFFFFF#64 := by
            have h := congrArg (· + (-1#64)) heq
            rw [BitVec.add_assoc] at h; simpa [ivPInfBits] using h
          rw [hbEq] at h4; exact h4 rfl

private theorem ivNextUp_ne_ninf (b : BitVec 64) : ivNextUp b ≠ ivNInfBits := by
  unfold ivNextUp; dsimp only
  by_cases h1 : 0x7FF0000000000000#64 < b &&& 0x7FFFFFFFFFFFFFFF#64
  · rw [ite_eq_left h1]; decide
  · rw [ite_eq_right h1]
    by_cases h2 : (b == 0x7FF0000000000000#64) = true
    · rw [ite_eq_left h2, beq_iff_eq.mp h2]; decide
    · rw [ite_eq_right h2]
      by_cases h3 : ((b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = true
      · rw [ite_eq_left h3]; decide
      · rw [ite_eq_right h3]
        by_cases h4 : ((b &&& 0x8000000000000000#64) != 0#64) = true
        · rw [ite_eq_left h4]
          by_cases h5 : (b - 1#64 == 0x8000000000000000#64) = true
          · rw [ite_eq_left h5]; decide
          · rw [ite_eq_right h5]; intro heq
            have hbEq : b = 0xFFF0000000000001#64 := by
              rw [← BitVec.sub_add_cancel b 1#64, heq]; decide
            rw [hbEq] at h1; exact h1 (by decide)
        · rw [ite_eq_right h4]; intro heq
          have hbEq : b = 0xFFEFFFFFFFFFFFFF#64 := by
            have h := congrArg (· + (-1#64)) heq
            rw [BitVec.add_assoc] at h; simpa [ivNInfBits] using h
          rw [hbEq] at h4; exact h4 (by decide)

private theorem f64_finite_of_ge_fin_ne_pinf {r d : BitVec 64}
    (hrNeP : r ≠ ivPInfBits) (hdF : f64IsFinite d = true) (hge : fcmpLeaf .ge .d r d = true) :
    f64IsFinite r = true ∧ f64ValRat d ≤ f64ValRat r := by
  have hdf : (unpackFloat .d d).isFinite = true := (f64IsFinite_iff_isFinite d).symm.trans hdF
  have hrF : f64IsFinite r = true := by
    rw [f64IsFinite_iff_isFinite]
    cases hu : unpackFloat .d r with
    | notANumber =>
      unfold fcmpLeaf at hge; rw [hu] at hge; cases hge
    | infinity s =>
      cases s with
      | positive =>
        have hpi : fcmpLeaf .eq .d r ivPInfBits = true := by
          unfold fcmpLeaf; rw [hu, show unpackFloat .d ivPInfBits = .infinity .positive from rfl]
          rfl
        exact False.elim (hrNeP ((fcmpLeaf_eq_pinf_iff r).mp hpi))
      | negative =>
        unfold fcmpLeaf at hge; rw [hu] at hge
        cases hd : unpackFloat .d d <;> rw [hd] at hdf hge <;> cases hdf <;> cases hge
    | zero _ | finite _ _ _ _ => rfl
  exact ⟨hrF, (fcmpLeaf_eq_rat_ge hrF hdF).mp hge⟩

/-! ## 2. `pwq1_prob_bytes_size_wp` & `pwq1_work_bytes_wp` -/

public section

theorem pwq1_prob_bytes_size_wp (Γ : Env) :
    ∀ xs m Q X, pwq1ProbBytesSizeSpec xs m Q X →
      Func.wp Γ pwq1_prob_bytes_size_body xs m Q X := by
  rintro ⟨n, p, ⟨⟩⟩ mem Q X hQ
  dsimp only [pwq1ProbBytesSizeSpec] at hQ
  have hMd := bv64_toNat_maxDim; have hMp := bv64_toNat_maxP
  sym =>
    fsteps
    · tactic =>
        rw [pwq1ProbBytesSize_eq_zero_of_bad (Or.inl (by rw [(by assumption : n = 0)]; rfl))] at hQ
        exact hQ
    · tactic =>
        rw [pwq1ProbBytesSize_eq_zero_of_bad
          (Or.inr (Or.inl (by rw [(by assumption : p = 0)]; rfl)))] at hQ; exact hQ
    · tactic =>
        rw [pwq1ProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inl
          (by unfold pwq1MaxDim; rw [← hMd]; assumption))))] at hQ; exact hQ
    · tactic =>
        rw [pwq1ProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inr
          (by unfold pwq1MaxP; rw [← hMp]; assumption))))] at hQ; exact hQ
    · tactic =>
        have hn1 := bv_pos_of_ne0 (by assumption : n ≠ 0)
        have hp1 := bv_pos_of_ne0 (by assumption : p ≠ 0)
        have hnM : n.toNat ≤ pwq1MaxDim :=
          Nat.le_of_not_lt (by unfold pwq1MaxDim; rw [← hMd]; assumption)
        have hpM : p.toNat ≤ pwq1MaxP :=
          Nat.le_of_not_lt (by unfold pwq1MaxP; rw [← hMp]; assumption)
        rw [pwq1ProbBytesSize_eq_of_valid hn1 hnM hp1 hpM] at hQ
        have heq : (64 + n * p * 8 + n * 40 + p * 40) =
            BitVec.ofNat 64 (pwq1ProbHdrBytes + n.toNat * p.toNat * 8 + n.toNat * 40 +
              p.toNat * 40) := by
          apply BitVec.eq_of_toNat_eq; unfold pwq1ProbHdrBytes
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_mul_mod,
            show (64 : BitVec 64).toNat = 64 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
            show (40 : BitVec 64).toNat = 40 from rfl]
        rwa [heq]

theorem pwq1_work_bytes_wp (Γ : Env) :
    ∀ xs m Q X, pwq1WorkBytesSpec xs m Q X →
      Func.wp Γ pwq1_work_bytes_body xs m Q X := by
  rintro ⟨n, p, M, maxD, ⟨⟩⟩ mem Q X hQ
  dsimp only [pwq1WorkBytesSpec] at hQ
  have hMd := bv64_toNat_maxDim; have hMp := bv64_toNat_maxP
  sym =>
    fsteps
    · tactic =>
        rw [pwq1WorkBytes_eq_zero_of_bad (Or.inl (by rw [(by assumption : n = 0)]; rfl))] at hQ
        exact hQ
    · tactic =>
        rw [pwq1WorkBytes_eq_zero_of_bad (Or.inr (Or.inl (by rw [(by assumption : p = 0)]; rfl)))]
          at hQ; exact hQ
    · tactic =>
        rw [pwq1WorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inl
          (by rw [(by assumption : M = 0)]; rfl))))] at hQ; exact hQ
    · tactic =>
        rw [pwq1WorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inl
          (by rw [(by assumption : maxD = 0)]; rfl)))))] at hQ; exact hQ
    · tactic =>
        rw [pwq1WorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by unfold pwq1MaxDim; rw [← hMd]; assumption))))))] at hQ; exact hQ
    · tactic =>
        rw [pwq1WorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by unfold pwq1MaxP; rw [← hMp]; assumption)))))))] at hQ; exact hQ
    · tactic =>
        rw [pwq1WorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by assumption : (64 : BitVec 64).toNat < M.toNat))))))))] at hQ; exact hQ
    · tactic =>
        rw [pwq1WorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (by assumption : p.toNat + 2 < maxD.toNat))))))))] at hQ; exact hQ
    · tactic =>
        have hn1 := bv_pos_of_ne0 (by assumption : n ≠ 0)
        have hp1 := bv_pos_of_ne0 (by assumption : p ≠ 0)
        have hM1 := bv_pos_of_ne0 (by assumption : M ≠ 0)
        have hd1 := bv_pos_of_ne0 (by assumption : maxD ≠ 0)
        have hnM : n.toNat ≤ pwq1MaxDim :=
          Nat.le_of_not_lt (by unfold pwq1MaxDim; rw [← hMd]; assumption)
        have hpM : p.toNat ≤ pwq1MaxP :=
          Nat.le_of_not_lt (by unfold pwq1MaxP; rw [← hMp]; assumption)
        have hMM : M.toNat ≤ pwq1MaxM :=
          Nat.le_of_not_lt (by assumption : ¬((64 : BitVec 64).toNat < M.toNat))
        have hdM : maxD.toNat ≤ p.toNat + 2 := by assumption
        rw [pwq1WorkBytes_eq_of_valid hn1 hnM hp1 hpM hM1 hMM hd1 hdM] at hQ
        have hp7Lt : p.toNat + 7 < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_right hpM 7) (by decide)
        have hAlLt : bwenAlign8 p.toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.div_mul_le_self (p.toNat + 7) 8) hp7Lt
        have hstr : ((p + 7) &&& ~~~7) = BitVec.ofNat 64 (bwenAlign8 p.toNat) := by
          apply BitVec.eq_of_toNat_eq
          change ((p + 7#64) &&& ~~~7#64).toNat = (BitVec.ofNat 64 (bwenAlign8 p.toNat)).toNat
          rw [bwenAlign8_bv_eq p hp7Lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlLt]
        have h104 : (((104 : BitVec 64) + 7) &&& ~~~7) = BitVec.ofNat 64 (bwenAlign8 104) := by
          decide
        have h304 : (((304 : BitVec 64) + 7) &&& ~~~7) = BitVec.ofNat 64 (bwenAlign8 304) := by
          decide
        rw [hstr, h104, h304]
        have heq :
            (64 + M * 8 + M * p * 8 + BitVec.ofNat 64 (bwenAlign8 104) +
              BitVec.ofNat 64 (bwenAlign8 304) + 2 * n * 8 + p * 8 +
              BitVec.ofNat 64 (bwenAlign8 p.toNat) + maxD * BitVec.ofNat 64 (bwenAlign8 p.toNat) +
              maxD * 8 + p * 8 + 64 * 8 + 64 * 8 + 4 * p * 8) =
            BitVec.ofNat 64 (pwq1OutHdrBytes + M.toNat * 8 + M.toNat * p.toNat * 8 +
              bwenAlign8 104 + bwenAlign8 304 + 2 * n.toNat * 8 + p.toNat * 8 +
              bwenAlign8 p.toNat + maxD.toNat * bwenAlign8 p.toNat + maxD.toNat * 8 +
              p.toNat * 8 + 64 * 8 + 64 * 8 + 4 * p.toNat * 8) := by
          apply BitVec.eq_of_toNat_eq; unfold pwq1OutHdrBytes
          have hA : bwenAlign8 p.toNat % 2 ^ 64 = bwenAlign8 p.toNat := Nat.mod_eq_of_lt hAlLt
          have h104m : bwenAlign8 104 % 2 ^ 64 = bwenAlign8 104 := by decide
          have h304m : bwenAlign8 304 % 2 ^ 64 = bwenAlign8 304 := by decide
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_mul_mod, hA, h104m, h304m,
            show (64 : BitVec 64).toNat = 64 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
            show (2 : BitVec 64).toNat = 2 from rfl, show (4 : BitVec 64).toNat = 4 from rfl]
        rw [heq]; exact hQ

/-! ## 3. `pwq1_parse_prob_bytes_wp` -/

theorem pwq1_parse_prob_bytes_wp (Γ : Env)
    (hSize : Γ.Has "pwq1_prob_bytes_size" pwq1ProbBytesSizeSpec) :
    ∀ xs m Q X, pwq1ParseProbBytesSpec xs m Q X →
      Func.wp Γ pwq1_parse_prob_bytes_body xs m Q X := by
  rintro ⟨bufPtr, blen, probOutPtr, ⟨⟩⟩ mem Q X ⟨pBs, ps0, R, hm, hblen, hpBs60, hQ⟩
  have hFalse : Q (false, ()) mem := hQ false ps0 mem hm (fun h => nomatch h)
  have h64 := bv64_toNat_maxM
  by_cases hBuf0 : bufPtr = 0#64
  · subst hBuf0; sym => fsteps; tactic => exact hFalse
  by_cases hProb0 : probOutPtr = 0#64
  · subst hProb0; sym => fsteps; tactic => exact hFalse
  by_cases hLt64 : blen.toNat < 64
  · sym => fsteps; tactic => exact hFalse
  by_cases hAlign : ((bufPtr ||| blen) &&& 7#64) = 0#64
  · have hBufMod : bufPtr.toNat % 8 = 0 := mod8_of_or_and7_left bufPtr blen hAlign
    have hLenMod : pBs.length % 8 = 0 := hblen ▸ mod8_of_or_and7_right bufPtr blen hAlign
    have h8div : pBs.length = 8 * (pBs.length / 8) :=
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hLenMod)).symm
    obtain ⟨pws, hpwsL, hpwsB⟩ :=
      GrindCheckers.Common.exists_words64 (pBs.length / 8) pBs h8div
    have h8pwsEq : 8 * pws.length = pBs.length := by rw [hpwsL, ← h8div]
    have h8le : 8 ≤ pws.length :=
      Nat.le_of_mul_le_mul_left (c := 8) (h8pwsEq.symm ▸ hblen ▸ Nat.le_of_not_lt hLt64) (by decide)
    have h8pws : 8 * pws.length ≤ 2 ^ 64 := h8pwsEq.symm ▸ nat_le_pow64_of_pow60 hpBs60
    have hSplit8 : array64 bufPtr pws =
        (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64, pws.getD 3 0#64,
            pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
          array64 (bufPtr + 64#64) (pws.drop 8)) := by
      rw [array64_split_at bufPtr pws 8 h8le, list_take8_eq pws h8le]
    have hmS : (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64,
          pws.getD 3 0#64, pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64,
          pws.getD 7 0#64] ⋆
        array64 probOutPtr ps0.toWords ⋆
        Shield (array64 (bufPtr + 64#64) (pws.drop 8) ⋆ R)) mem := by
      have hm1 : (array64 bufPtr pws ⋆ BwenPwqProbMem probOutPtr ps0 ⋆ R) mem := by
        rwa [array64_eq_bytes bufPtr pws h8pws, hpwsB]
      rw [hSplit8] at hm1; unfold BwenPwqProbMem at hm1; unfold Shield; fperm hm1
    have hBack : ∀ (ps' : BwenPwqProbStruct) (m' : Mem 64),
        (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64, pws.getD 3 0#64,
            pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
          BwenPwqProbMem probOutPtr ps' ⋆
          Shield (array64 (bufPtr + 64#64) (pws.drop 8) ⋆ R)) m' →
        (bytes bufPtr pBs ⋆ BwenPwqProbMem probOutPtr ps' ⋆ R) m' := by
      intro ps' m' hm'
      rw [← hpwsB, ← array64_eq_bytes bufPtr pws h8pws, hSplit8]
      unfold Shield at hm'; fperm hm'
    unfold BwenPwqProbStruct.toWords at hmS
    clear hm
    sym =>
      fsteps
      all_goals ftactic => try exact hFalse
      ftactic =>
        let nW := pws.getD 2 0#64
        let pW := pws.getD 3 0#64
        have hmag : pws.getD 0 0#64 = pwq1Magic := by assumption
        have hver : pws.getD 1 0#64 = pwq1Version := by assumption
        have hng0 : pws.getD 4 0#64 = 0#64 := by assumption
        have hfl0 : pws.getD 5 0#64 = 0#64 := by assumption
        have hrv0 : pws.getD 6 0#64 = 0#64 := by assumption
        refine head_wp_call (vs := (nW, pW, ())) rfl
          (hSize (nW, pW, ()) mem _ X ?_)
        dsimp only [pwq1ProbBytesSizeSpec]
        let expNat := pwq1ProbBytesSize nW.toNat pW.toNat
        let expBv := BitVec.ofNat 64 expNat
        have hexpLt := pwq1ProbBytesSize_lt_2_60 nW.toNat pW.toNat
        have hexpBv : expBv.toNat = expNat := by
          dsimp only [expBv]; rw [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (nat_lt_pow64_of_pow60 hexpLt)
        sym =>
          fsteps
          all_goals ftactic => try exact hFalse
          tactic =>
            have hszNe0 : expNat ≠ 0 := by
              have hne : expBv ≠ 0#64 := by assumption
              intro h0; exact hne (BitVec.eq_of_toNat_eq (hexpBv.trans h0))
            have ⟨hn1, hnM, hp1, hpM⟩ := valid_dims_of_pwq1ProbBytesSize_ne_zero hszNe0
            have hblenEq : 8 * pws.length = pwq1ProbBytesSize nW.toNat pW.toNat := by
              have hb : blen = expBv := by assumption
              have hbn := congrArg BitVec.toNat hb; rw [hexpBv] at hbn
              rw [h8pwsEq, ← hblen, hbn]
            have htotEq : pws.getD 7 0#64 = BitVec.ofNat 64 (8 * pws.length) := by
              have ht : pws.getD 7 0#64 = expBv := by assumption
              apply BitVec.eq_of_toNat_eq
              rw [ht, hexpBv, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (h8pwsEq ▸ nat_lt_pow64_of_pow60 hpBs60)]
              exact hblenEq.symm
            let n := nW.toNat; let p := pW.toNat
            let pX' := bufPtr + 64#64; let pY' := pX' + BitVec.ofNat 64 (8 * (n * p))
            let pWp' := pY' + BitVec.ofNat 64 (8 * n); let pWn' := pWp' + BitVec.ofNat 64 (8 * n)
            let pDl' := pWn' + BitVec.ofNat 64 (8 * n); let pDh' := pDl' + BitVec.ofNat 64 (8 * n)
            let pLp' := pDh' + BitVec.ofNat 64 (8 * n); let pLn' := pLp' + BitVec.ofNat 64 (8 * p)
            let pRho' := pLn' + BitVec.ofNat 64 (8 * p); let pLo' := pRho' + BitVec.ofNat 64 (8 * p)
            let pHi' := pLo' + BitVec.ofNat 64 (8 * p)
            let pb : PwqProbBufs :=
              ⟨(pws.drop 8).take (n * p), (pws.drop (8 + n * p)).take n,
               (pws.drop (8 + n * p + n)).take n, (pws.drop (8 + n * p + 2 * n)).take n,
               (pws.drop (8 + n * p + 3 * n)).take n, (pws.drop (8 + n * p + 4 * n)).take n,
               (pws.drop (8 + n * p + 5 * n)).take p, (pws.drop (8 + n * p + 5 * n + p)).take p,
               (pws.drop (8 + n * p + 5 * n + 2 * p)).take p,
               (pws.drop (8 + n * p + 5 * n + 3 * p)).take p,
               (pws.drop (8 + n * p + 5 * n + 4 * p)).take p⟩
            let ps' : BwenPwqProbStruct :=
              ⟨nW, pW, pX', pY', pWp', pWn', pDl', pDh', pLp', pLn', pRho', pLo', pHi'⟩
            have hLay : ParsedPwqProbLayout bufPtr pws ps' pb :=
              ⟨hBufMod, hmag, hver, rfl, rfl, hng0, hfl0, hrv0,
                hn1, hnM, hp1, hpM, hblenEq, htotEq,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨Rtail, hTo, hFrom⟩ :=
              pwq1_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
            have hnp8 : nW * pW * 8#64 = BitVec.ofNat 64 (8 * (n * p)) := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mod_mul_mod,
                n, p]
              rw [Nat.mul_comm (nW.toNat * pW.toNat) 8]
            refine hQ true ps' _ ?_ fun _ =>
              ⟨hBuf0, hProb0, pws, pb, Rtail, hpwsB, hLay,
                fun m0 hm0 => hTo m0 (by rwa [hpwsB]),
                fun m0 hm0 => by have := hFrom m0 hm0; rwa [hpwsB] at this⟩
            apply hBack
            unfold BwenPwqProbMem BwenPwqProbStruct.toWords
            dsimp only [ps', pHi', pLo', pRho', pLn', pLp', pDh', pDl', pWn', pWp', pY', pX']
            simp only [← hnp8]
            framecalc
  · sym => fsteps; tactic => exact hFalse

end

/-! ## 4. `pwq1_validate_prob_wp` -/

private def ValRowOk (pb : PwqProbBufs) (i : Nat) : Prop :=
  f64IsFinite (pb.yWs.getD i 0#64) = true ∧
  f64IsFinite (pb.wPosWs.getD i 0#64) = true ∧ 0 ≤ f64ValRat (pb.wPosWs.getD i 0#64) ∧
  f64IsFinite (pb.wNegWs.getD i 0#64) = true ∧ 0 ≤ f64ValRat (pb.wNegWs.getD i 0#64) ∧
  ∃ dlO dhO, decodeLoBound (pb.dLoWs.getD i 0#64) = some dlO ∧
    decodeHiBound (pb.dHiWs.getD i 0#64) = some dhO ∧
    PwqChannelValid (f64ValRat (pb.wPosWs.getD i 0#64))
      (f64ValRat (pb.wNegWs.getD i 0#64)) dlO dhO

private def ValColOk (pb : PwqProbBufs) (lam0Ws compWs : List (BitVec 64))
    (nComps flags : BitVec 64) (k : Nat) : Prop :=
  f64IsFinite (pb.lpWs.getD k 0#64) = true ∧ 0 ≤ f64ValRat (pb.lpWs.getD k 0#64) ∧
  f64IsFinite (pb.lnWs.getD k 0#64) = true ∧ 0 ≤ f64ValRat (pb.lnWs.getD k 0#64) ∧
  f64IsFinite (pb.rhoWs.getD k 0#64) = true ∧ 0 ≤ f64ValRat (pb.rhoWs.getD k 0#64) ∧
  (∃ loO hiO, decodeLoBound (pb.loWs.getD k 0#64) = some loO ∧
    decodeHiBound (pb.hiWs.getD k 0#64) = some hiO ∧
    loSat loO 0 ∧ hiSat hiO 0 ∧ optBoundLe loO hiO = true) ∧
  f64IsFinite (lam0Ws.getD k 0#64) = true ∧ 0 ≤ f64ValRat (lam0Ws.getD k 0#64) ∧
  (pwq1HasCompDist flags = true → (compWs.getD k 0#64).toNat < nComps.toNat)

private theorem f64ValRat_zero_of_ne_false {x : BitVec 64} (hf : f64IsFinite x = true)
    (hne : fcmpLeaf .ne .d x 0#64 = false) : f64ValRat x = 0 := by
  by_cases h0 : f64ValRat x = 0
  · exact h0
  · exfalso
    have heqF : fcmpLeaf .eq .d x 0#64 = false := by
      cases h : fcmpLeaf .eq .d x 0#64
      · rfl
      · exact absurd ((fcmpLeaf_eq_zero_iff hf).mp h) h0
    unfold fcmpLeaf at heqF hne; dsimp only at heqF hne
    cases hc : UnpackedFloat.compare (unpackFloat .d x) (unpackFloat .d 0#64) with
    | none => rw [hc] at hne; exact absurd hne (by decide)
    | some o =>
      cases o with
      | lt => rw [hc] at hne; exact absurd hne (by decide)
      | gt => rw [hc] at hne; exact absurd hne (by decide)
      | eq => rw [hc] at heqF; exact absurd heqF (by decide)

private theorem bv32_ne0_of_cmp {x : BitVec 32}
    (h : liftCmp (fun {_} => CmpOp.ne.evalBits) CmpOp.ne.evalBool (Ty.bits 32) x 0 = true) :
    x ≠ 0#32 := by change (x != 0#32) = true at h; exact bne_iff_ne.mp h

private theorem bv32_eq0_of_cmp {x : BitVec 32}
    (h : liftCmp (fun {_} => CmpOp.ne.evalBits) CmpOp.ne.evalBool (Ty.bits 32) x 0 = false) :
    x = 0#32 := by change (x != 0#32) = false at h; exact bne_eq_false_iff_eq.mp h

private theorem pwq_chan_decoded_of_checks {wp wn dl dh : BitVec 64}
    (hwpF : f64IsFinite wp = true) (hwpNN : 0 ≤ f64ValRat wp)
    (hwnF : f64IsFinite wn = true) (hwnNN : 0 ≤ f64ValRat wn)
    (hndl : dl.toNat % 9223372036854775808 ≤ 9218868437227405312)
    (hndh : dh.toNat % 9223372036854775808 ≤ 9218868437227405312)
    (hdl0 : fcmpLeaf .le .d dl 0#64 = true)
    (hdh0 : fcmpLeaf .ge .d dh 0#64 = true)
    (hzp : fcmpLeaf .eq .d wp 0#64 = true → fcmpLeaf .ne .d dh 0#64 = false)
    (hzn : fcmpLeaf .eq .d wn 0#64 = true → fcmpLeaf .ne .d dl 0#64 = false) :
    ∃ dlO dhO, decodeLoBound dl = some dlO ∧ decodeHiBound dh = some dhO ∧
      PwqChannelValid (f64ValRat wp) (f64ValRat wn) dlO dhO := by
  have hdh0' : fcmpLeaf .le .d 0#64 dh = true := by
    rcases f64_not_nan_cases dh hndh with hf | rfl | rfl
    · have h := (fcmpLeaf_ge_zero_iff hf).mp hdh0
      exact (fcmpLeaf_eq_rat_le f64IsFinite_zero hf).mpr (by rwa [f64ValRat_zero])
    · decide
    · exfalso
      exact Bool.false_ne_true
        ((by decide : fcmpLeaf .ge .d ivNInfBits 0#64 = false).symm.trans hdh0)
  obtain ⟨dlO, dhO, hdlDec, hdhDec, hdlSat, hdhSat, _⟩ :=
    lo_hi_zero_decoded_of_checks hndl hndh hdl0 hdh0'
  refine ⟨dlO, dhO, hdlDec, hdhDec, hwpNN, hwnNN, ?_, ?_, ?_, ?_⟩
  · cases dlO with
    | none => trivial
    | some l => exact hdlSat
  · cases dhO with
    | none => trivial
    | some h => exact hdhSat
  · intro hwp0
    have hdhNeF := hzp ((fcmpLeaf_eq_zero_iff hwpF).mpr hwp0)
    rcases decodeHiBound_cases hdhDec with ⟨hf, rfl⟩ | ⟨rfl, _⟩
    · rw [f64ValRat_zero_of_ne_false hf hdhNeF]
    · exact absurd hdhNeF (by decide)
  · intro hwn0
    have hdlNeF := hzn ((fcmpLeaf_eq_zero_iff hwnF).mpr hwn0)
    rcases decodeLoBound_cases hdlDec with ⟨hf, rfl⟩ | ⟨rfl, _⟩
    · rw [f64ValRat_zero_of_ne_false hf hdlNeF]
    · exact absurd hdlNeF (by decide)

private theorem mkValidatedPwqProb {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    {lam0Ws compWs : List (BitVec 64)} {nComps flags : BitVec 64}
    (hn1 : 1 ≤ ps.n.toNat) (hnM : ps.n.toNat ≤ pwq1MaxDim)
    (hp1 : 1 ≤ ps.p.toNat) (hpM : ps.p.toNat ≤ pwq1MaxP)
    (hxL : pb.xWs.length = ps.n.toNat * ps.p.toNat) (hyL : pb.yWs.length = ps.n.toNat)
    (hwpL : pb.wPosWs.length = ps.n.toNat) (hwnL : pb.wNegWs.length = ps.n.toNat)
    (hdlL : pb.dLoWs.length = ps.n.toNat) (hdhL : pb.dHiWs.length = ps.n.toNat)
    (hlpL : pb.lpWs.length = ps.p.toNat) (hlnL : pb.lnWs.length = ps.p.toNat)
    (hrhoL : pb.rhoWs.length = ps.p.toNat) (hloL : pb.loWs.length = ps.p.toNat)
    (hhiL : pb.hiWs.length = ps.p.toNat)
    (hcdOk : if pwq1HasCompDist flags then 1 ≤ nComps.toNat ∧ nComps.toNat ≤ ps.p.toNat
      else nComps.toNat = 0)
    (hRows : ∀ i : Fin ps.n.toNat, ValRowOk pb i.val)
    (hCols : ∀ k : Fin ps.p.toNat, ValColOk pb lam0Ws compWs nComps flags k.val) :
    ∃ (P : UnifiedProb) (ch : PwqChannels P.n),
      ValidatedPwqProb ps pb P ch ∧
      let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if pwq1HasCompDist flags then (compWs.getD j.val 0#64).toNat else 0
      PwqValidProb P ch lam0 flags nComps.toNat compId ∧
      (∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true) := by
  let loFn : Fin ps.p.toNat → Option Rat := fun k =>
    (decodeLoBound (pb.loWs.getD k.val 0#64)).getD none
  let hiFn : Fin ps.p.toNat → Option Rat := fun k =>
    (decodeHiBound (pb.hiWs.getD k.val 0#64)).getD none
  let dlFn : Fin ps.n.toNat → Option Rat := fun i =>
    (decodeLoBound (pb.dLoWs.getD i.val 0#64)).getD none
  let dhFn : Fin ps.n.toNat → Option Rat := fun i =>
    (decodeHiBound (pb.dHiWs.getD i.val 0#64)).getD none
  have hdlDec : ∀ i : Fin ps.n.toNat, decodeLoBound (pb.dLoWs.getD i.val 0#64) = some (dlFn i) := by
    intro i; obtain ⟨dlO, _, hdl, _⟩ := (hRows i).2.2.2.2.2; dsimp only [dlFn]; rw [hdl]; rfl
  have hdhDec : ∀ i : Fin ps.n.toNat, decodeHiBound (pb.dHiWs.getD i.val 0#64) = some (dhFn i) := by
    intro i; obtain ⟨_, dhO, _, hdh, _⟩ := (hRows i).2.2.2.2.2; dsimp only [dhFn]; rw [hdh]; rfl
  have hChVal : PwqValidChannels (n := ps.n.toNat)
      { wPos := fun i => f64ValRat (pb.wPosWs.getD i.val 0#64)
        wNeg := fun i => f64ValRat (pb.wNegWs.getD i.val 0#64)
        dLo := dlFn, dHi := dhFn } := by
    intro i; obtain ⟨dlO, dhO, hdl, hdh, hv⟩ := (hRows i).2.2.2.2.2
    dsimp only [dlFn, dhFn]; rw [hdl, hdh]; exact hv
  have hloDec : ∀ k : Fin ps.p.toNat, decodeLoBound (pb.loWs.getD k.val 0#64) = some (loFn k) := by
    intro k; obtain ⟨loO, _, hdl, _⟩ := (hCols k).2.2.2.2.2.2.1; dsimp only [loFn]; rw [hdl]; rfl
  have hhiDec : ∀ k : Fin ps.p.toNat, decodeHiBound (pb.hiWs.getD k.val 0#64) = some (hiFn k) := by
    intro k; obtain ⟨_, hiO, _, hdh, _⟩ := (hCols k).2.2.2.2.2.2.1; dsimp only [hiFn]; rw [hdh]; rfl
  have hbox : ∀ k : Fin ps.p.toNat, optBoundLe (loFn k) (hiFn k) = true := by
    intro k; obtain ⟨_, _, hdl, hdh, _, _, hopt⟩ := (hCols k).2.2.2.2.2.2.1
    dsimp only [loFn, hiFn]; rw [hdl, hdh]; exact hopt
  have hzero : ∀ k : Fin ps.p.toNat, loSat (loFn k) 0 ∧ hiSat (hiFn k) 0 := by
    intro k; obtain ⟨_, _, hdl, hdh, hl0, hh0, _⟩ := (hCols k).2.2.2.2.2.2.1
    dsimp only [loFn, hiFn]; rw [hdl, hdh]; exact ⟨hl0, hh0⟩
  let P : UnifiedProb := {
    n := ps.n.toNat, p := ps.p.toNat, ng := 0
    hn := ⟨hn1, hnM⟩, hp := ⟨hp1, Nat.le_trans hpM (by decide)⟩, hng := Nat.zero_le _
    X := fun i j =>
      if f64IsFinite (pb.xWs.getD (j.val * ps.n.toNat + i.val) 0#64)
      then f64ValRat (pb.xWs.getD (j.val * ps.n.toNat + i.val) 0#64) else 0
    y := fun i => f64ValRat (pb.yWs.getD i.val 0#64)
    lamPos := fun j => f64ValRat (pb.lpWs.getD j.val 0#64)
    lamNeg := fun j => f64ValRat (pb.lnWs.getD j.val 0#64)
    rho := fun j => f64ValRat (pb.rhoWs.getD j.val 0#64)
    lo := loFn, hi := hiFn
    hlamPos := fun j => (hCols j).2.1, hlamNeg := fun j => (hCols j).2.2.2.1
    hrho := fun j => (hCols j).2.2.2.2.2.1, hbox := hbox
    gPtr := fun k => if k.val = 0 then 0 else ps.p.toNat
    gKind := fun _ => .bwen, gWeight := fun _ => 0
    hgPtr0 := rfl, hgPtrLast := pwq_gPtr_last_one ps.p.toNat
    hgPtrMono := pwq_gPtr_mono_one ps.p.toNat hp1, hgWeight := fun _ => Rat.le_refl }
  let ch : PwqChannels P.n := {
    wPos := fun i => f64ValRat (pb.wPosWs.getD i.val 0#64)
    wNeg := fun i => f64ValRat (pb.wNegWs.getD i.val 0#64)
    dLo := dlFn, dHi := dhFn }
  refine ⟨P, ch, ?_, ?_, fun j => (hCols j).2.2.2.2.2.2.2.1⟩
  · exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, hn1, hnM, hp1, hpM,
      hxL, hyL, hwpL, hwnL, hdlL, hdhL, hlpL, hlnL, hrhoL, hloL, hhiL,
      fun i j hf => by dsimp only [P]; rw [ite_eq_left hf],
      fun i => ⟨(hRows i).1, rfl⟩,
      fun i => ⟨(hRows i).2.1, rfl, (hRows i).2.2.1⟩,
      fun i => ⟨(hRows i).2.2.2.1, rfl, (hRows i).2.2.2.2.1⟩,
      hdlDec, hdhDec, hChVal,
      fun j => ⟨(hCols j).1, rfl, (hCols j).2.1⟩,
      fun j => ⟨(hCols j).2.2.1, rfl, (hCols j).2.2.2.1⟩,
      fun j => ⟨(hCols j).2.2.2.2.1, rfl, (hCols j).2.2.2.2.2.1⟩,
      hloDec, hhiDec, hzero⟩
  · refine ⟨rfl, fun _ => rfl, hpM, hChVal,
      fun j => ⟨(hzero j).1, (hzero j).2, (hCols j).2.2.2.2.2.2.2.2.1⟩, ?_⟩
    by_cases hcd : pwq1HasCompDist flags = true
    · rw [ite_eq_left hcd] at hcdOk ⊢
      exact ⟨hcdOk.1, hcdOk.2, fun j => by
        dsimp only; rw [ite_eq_left hcd]; exact (hCols j).2.2.2.2.2.2.2.2.2 hcd⟩
    · rw [ite_eq_right hcd] at hcdOk ⊢; exact hcdOk

private c0_subexpr! pwqValidateLoop2Sub from pwq1_validate_prob_body at [to_loop 2]

private theorem pwq_validate_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr compPtr nComps flags : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {lam0Ws compWs : List (BitVec 64)}
    {Rsh : Mem 64 → Prop} {mem : Mem 64}
    (hn1 : 1 ≤ ps.n.toNat) (hnM : ps.n.toNat ≤ pwq1MaxDim)
    (hp1 : 1 ≤ ps.p.toNat) (hpM : ps.p.toNat ≤ pwq1MaxP)
    (hxL : pb.xWs.length = ps.n.toNat * ps.p.toNat) (hyL : pb.yWs.length = ps.n.toNat)
    (hwpL : pb.wPosWs.length = ps.n.toNat) (hwnL : pb.wNegWs.length = ps.n.toNat)
    (hdlL : pb.dLoWs.length = ps.n.toNat) (hdhL : pb.dHiWs.length = ps.n.toNat)
    (hlpL : pb.lpWs.length = ps.p.toNat) (hlnL : pb.lnWs.length = ps.p.toNat)
    (hrhoL : pb.rhoWs.length = ps.p.toNat) (hloL : pb.loWs.length = ps.p.toNat)
    (hhiL : pb.hiWs.length = ps.p.toNat) (hlam0L : lam0Ws.length = ps.p.toNat)
    (hCompPre : pwq1HasCompDist flags = true → compWs.length = ps.p.toNat)
    (hcdOk : if pwq1HasCompDist flags then 1 ≤ nComps.toNat ∧ nComps.toNat ≤ ps.p.toNat
      else nComps.toNat = 0)
    (hRows : ∀ i : Fin ps.n.toNat, ValRowOk pb i.val)
    (hmU : (array64 probPtr [ps.n, ps.p, ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo, ps.pDHi,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pY pb.yWs ⋆ array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
      array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      array64 lam0Ptr lam0Ws ⋆
      (if pwq1HasCompDist flags then array64 compPtr compWs else emp) ⋆ Rsh) mem)
    (hQ : ∀ ok : Bool,
      (ok = true → ∃ (P : UnifiedProb) (ch : PwqChannels P.n),
        ValidatedPwqProb ps pb P ch ∧
        let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
        let compId : Fin P.p → Nat := fun j =>
          if pwq1HasCompDist flags then (compWs.getD j.val 0#64).toNat else 0
        PwqValidProb P ch lam0 flags nComps.toNat compId ∧
        (∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)) →
      Q (ok, ()) mem) :
    wp Γ Q X (pwqValidateLoop2Sub probPtr lam0Ptr compPtr nComps ps.p
      (decide ((flags &&& 2#64) != 0#64))) mem := by
  unfold pwqValidateLoop2Sub
  have hFalse : Q (false, ()) mem := hQ false (fun h => nomatch h)
  by_cases hcd : pwq1HasCompDist flags = true
  · rw [ite_eq_left hcd] at hmU
    have hcompL : compWs.length = ps.p.toNat := hCompPre hcd
    have hcdEq : decide ((flags &&& 2#64) != 0#64) = true := hcd
    rw [hcdEq]
    have hmU2 : (array64 probPtr [ps.n, ps.p, ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo, ps.pDHi,
          ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 lam0Ptr lam0Ws ⋆ array64 compPtr compWs ⋆
        Shield (array64 ps.pY pb.yWs ⋆ array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
          array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆ Rsh)) mem := by
      unfold Shield; fperm hmU
    clear hmU
    refine wp_loop_inv_same (ts := [i64])
      (fun (j, ()) => j.toNat ≤ ps.p.toNat ∧
        ∀ k : Fin ps.p.toNat, k.val < j.toNat → ValColOk pb lam0Ws compWs nComps flags k.val)
      (fun (j, ()) => ps.p.toNat - j.toNat)
      (fun J hJ => by sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ hk => by simp at hk⟩)
      (fun J (j, ()) ⟨hjLe, hjInv⟩ ih => ?_)
    sym =>
      fstep; fstep
      · fsteps
        all_goals ftactic => try exact hFalse
        · tactic =>
            have hjLt : j.toNat < ps.p.toNat := by
              first | assumption | exact Nat.lt_of_not_ge (by assumption)
            rw [bv_inc j hjLt hpM rfl]; exact n_sub_lt hjLt
        · tactic =>
            have hjLt : j.toNat < ps.p.toNat := by
              first | assumption | exact Nat.lt_of_not_ge (by assumption)
            have hj1 := bv_inc j hjLt hpM rfl
            have ⟨hlpF, hlpNN⟩ := val_f64_nn (hlpL ▸ hjLt) (by assumption) (by assumption)
            have ⟨hlnF, hlnNN⟩ := val_f64_nn (hlnL ▸ hjLt) (by assumption) (by assumption)
            have ⟨hrhoF, hrhoNN⟩ := val_f64_nn (hrhoL ▸ hjLt) (by assumption) (by assumption)
            have ⟨hl0F, hl0NN⟩ := val_f64_nn (hlam0L ▸ hjLt) (by assumption) (by assumption)
            have hloE := getElem_eq_getD pb.loWs 0#64 (hloL ▸ hjLt) rfl
            have hhiE := getElem_eq_getD pb.hiWs 0#64 (hhiL ▸ hjLt) rfl
            have hbd := lo_hi_zero_decoded_of_checks
              (lj := pb.loWs.getD j.toNat 0#64) (hj := pb.hiWs.getD j.toNat 0#64)
              (by change _ % 2 ^ 63 ≤ _; rw [← hloE]; assumption)
              (by change _ % 2 ^ 63 ≤ _; rw [← hhiE]; assumption)
              (by rw [← hloE]; assumption) (by rw [← hhiE]; assumption)
            have hcidLt : (compWs.getD j.toNat 0#64).toNat < nComps.toNat := by
              rw [← getElem_eq_getD compWs 0#64 (hcompL ▸ hjLt) rfl]
              first | assumption | exact Nat.lt_of_not_ge (by assumption)
            refine ⟨hj1.symm ▸ hjLt, fun k hk => ?_⟩
            rw [hj1] at hk
            by_cases hkj : k.val = j.toNat
            · rw [hkj]; exact ⟨hlpF, hlpNN, hlnF, hlnNN, hrhoF, hrhoNN, hbd,
                hl0F, hl0NN, fun _ => hcidLt⟩
            · exact hjInv k (n_lt_succ_ne hk hkj)
      · fsteps_nogrp
        tactic =>
          have hjEq : j.toNat = ps.p.toNat := Nat.le_antisymm hjLe
            (by first | assumption | exact Nat.le_of_not_lt (by assumption))
          exact hQ true fun _ => mkValidatedPwqProb hn1 hnM hp1 hpM
            hxL hyL hwpL hwnL hdlL hdhL hlpL hlnL hrhoL hloL hhiL hcdOk hRows
            (fun k => hjInv k (hjEq.symm ▸ k.isLt))
  · have hcdF : pwq1HasCompDist flags = false := Bool.eq_false_iff.mpr hcd
    rw [ite_eq_right hcd] at hmU
    have hcdEq : decide ((flags &&& 2#64) != 0#64) = false := hcdF
    rw [hcdEq]
    have hmU2 : (array64 probPtr [ps.n, ps.p, ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo, ps.pDHi,
          ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 lam0Ptr lam0Ws ⋆
        Shield (array64 ps.pY pb.yWs ⋆ array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
          array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆ Rsh)) mem := by
      rw [sep_emp] at hmU; unfold Shield; fperm hmU
    clear hmU
    refine wp_loop_inv_same (ts := [i64])
      (fun (j, ()) => j.toNat ≤ ps.p.toNat ∧
        ∀ k : Fin ps.p.toNat, k.val < j.toNat → ValColOk pb lam0Ws compWs nComps flags k.val)
      (fun (j, ()) => ps.p.toNat - j.toNat)
      (fun J hJ => by sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ hk => by simp at hk⟩)
      (fun J (j, ()) ⟨hjLe, hjInv⟩ ih => ?_)
    sym =>
      fstep; fstep
      · fsteps
        all_goals ftactic => try exact hFalse
        · tactic =>
            have hjLt : j.toNat < ps.p.toNat := by
              first | assumption | exact Nat.lt_of_not_ge (by assumption)
            rw [bv_inc j hjLt hpM rfl]; exact n_sub_lt hjLt
        · tactic =>
            have hjLt : j.toNat < ps.p.toNat := by
              first | assumption | exact Nat.lt_of_not_ge (by assumption)
            have hj1 := bv_inc j hjLt hpM rfl
            have ⟨hlpF, hlpNN⟩ := val_f64_nn (hlpL ▸ hjLt) (by assumption) (by assumption)
            have ⟨hlnF, hlnNN⟩ := val_f64_nn (hlnL ▸ hjLt) (by assumption) (by assumption)
            have ⟨hrhoF, hrhoNN⟩ := val_f64_nn (hrhoL ▸ hjLt) (by assumption) (by assumption)
            have ⟨hl0F, hl0NN⟩ := val_f64_nn (hlam0L ▸ hjLt) (by assumption) (by assumption)
            have hloE := getElem_eq_getD pb.loWs 0#64 (hloL ▸ hjLt) rfl
            have hhiE := getElem_eq_getD pb.hiWs 0#64 (hhiL ▸ hjLt) rfl
            have hbd := lo_hi_zero_decoded_of_checks
              (lj := pb.loWs.getD j.toNat 0#64) (hj := pb.hiWs.getD j.toNat 0#64)
              (by change _ % 2 ^ 63 ≤ _; rw [← hloE]; assumption)
              (by change _ % 2 ^ 63 ≤ _; rw [← hhiE]; assumption)
              (by rw [← hloE]; assumption) (by rw [← hhiE]; assumption)
            refine ⟨hj1.symm ▸ hjLt, fun k hk => ?_⟩
            rw [hj1] at hk
            by_cases hkj : k.val = j.toNat
            · rw [hkj]; exact ⟨hlpF, hlpNN, hlnF, hlnNN, hrhoF, hrhoNN, hbd,
                hl0F, hl0NN, fun h => absurd h hcd⟩
            · exact hjInv k (n_lt_succ_ne hk hkj)
      · fsteps_nogrp
        tactic =>
          have hjEq : j.toNat = ps.p.toNat := Nat.le_antisymm hjLe
            (by first | assumption | exact Nat.le_of_not_lt (by assumption))
          exact hQ true fun _ => mkValidatedPwqProb hn1 hnM hp1 hpM
            hxL hyL hwpL hwnL hdlL hdhL hlpL hlnL hrhoL hloL hhiL hcdOk hRows
            (fun k => hjInv k (hjEq.symm ▸ k.isLt))

private c0_subexpr! pwqValidateLoop1Sub from pwq1_validate_prob_body at [to_loop 1]

private theorem pwq_validate_loop1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr compPtr nComps flags : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {lam0Ws compWs : List (BitVec 64)}
    {Rsh : Mem 64 → Prop} {mem : Mem 64}
    (hn1 : 1 ≤ ps.n.toNat) (hnM : ps.n.toNat ≤ pwq1MaxDim)
    (hp1 : 1 ≤ ps.p.toNat) (hpM : ps.p.toNat ≤ pwq1MaxP)
    (hxL : pb.xWs.length = ps.n.toNat * ps.p.toNat) (hyL : pb.yWs.length = ps.n.toNat)
    (hwpL : pb.wPosWs.length = ps.n.toNat) (hwnL : pb.wNegWs.length = ps.n.toNat)
    (hdlL : pb.dLoWs.length = ps.n.toNat) (hdhL : pb.dHiWs.length = ps.n.toNat)
    (hlpL : pb.lpWs.length = ps.p.toNat) (hlnL : pb.lnWs.length = ps.p.toNat)
    (hrhoL : pb.rhoWs.length = ps.p.toNat) (hloL : pb.loWs.length = ps.p.toNat)
    (hhiL : pb.hiWs.length = ps.p.toNat) (hlam0L : lam0Ws.length = ps.p.toNat)
    (hCompPre : pwq1HasCompDist flags = true → compWs.length = ps.p.toNat)
    (hcdOk : if pwq1HasCompDist flags then 1 ≤ nComps.toNat ∧ nComps.toNat ≤ ps.p.toNat
      else nComps.toNat = 0)
    (hmU : (array64 probPtr [ps.n, ps.p, ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo, ps.pDHi,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pY pb.yWs ⋆ array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
      array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      array64 lam0Ptr lam0Ws ⋆
      (if pwq1HasCompDist flags then array64 compPtr compWs else emp) ⋆ Rsh) mem)
    (hQ : ∀ ok : Bool,
      (ok = true → ∃ (P : UnifiedProb) (ch : PwqChannels P.n),
        ValidatedPwqProb ps pb P ch ∧
        let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
        let compId : Fin P.p → Nat := fun j =>
          if pwq1HasCompDist flags then (compWs.getD j.val 0#64).toNat else 0
        PwqValidProb P ch lam0 flags nComps.toNat compId ∧
        (∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)) →
      Q (ok, ()) mem) :
    wp Γ Q X (pwqValidateLoop1Sub probPtr lam0Ptr compPtr nComps ps.n ps.p
      (decide ((flags &&& 2#64) != 0#64))) mem := by
  unfold pwqValidateLoop1Sub
  have hFalse : Q (false, ()) mem := hQ false (fun h => nomatch h)
  have hmU1 : (array64 probPtr [ps.n, ps.p, ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo, ps.pDHi,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pY pb.yWs ⋆ array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
      array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
      Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 lam0Ptr lam0Ws ⋆
        (if pwq1HasCompDist flags then array64 compPtr compWs else emp) ⋆ Rsh)) mem := by
    unfold Shield; fperm hmU
  clear hmU
  refine wp_loop_inv_same (ts := [i64])
    (fun (i, ()) => i.toNat ≤ ps.n.toNat ∧
      ∀ k : Fin ps.n.toNat, k.val < i.toNat → ValRowOk pb k.val)
    (fun (i, ()) => ps.n.toNat - i.toNat)
    (fun J hJ => by
      sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ hk => by simp at hk⟩)
    (fun J (i, ()) ⟨hiLe, hRowInv⟩ ih => ?_)
  sym =>
    fstep; fstep
    · fsteps
      all_goals ftactic =>
        first
        | exact hFalse
        | (have hiLt : i.toNat < ps.n.toNat := by
             first | assumption | exact Nat.lt_of_not_ge (by assumption)
           rw [bv_inc i hiLt hnM rfl]; exact n_sub_lt hiLt)
        | (have hiLt : i.toNat < ps.n.toNat := by
             first | assumption | exact Nat.lt_of_not_ge (by assumption)
           have hi1 := bv_inc i hiLt hnM rfl
           have hyF : f64IsFinite (pb.yWs.getD i.toNat 0#64) = true := by
             rw [← getElem_eq_getD pb.yWs 0#64 (hyL ▸ hiLt) rfl]
             exact (f64IsFinite_iff_expMask _).mpr (by assumption)
           have ⟨hwpF, hwpNN⟩ := val_f64_nn (hwpL ▸ hiLt) (by assumption) (by assumption)
           have ⟨hwnF, hwnNN⟩ := val_f64_nn (hwnL ▸ hiLt) (by assumption) (by assumption)
           have hwpE := getElem_eq_getD pb.wPosWs 0#64 (hwpL ▸ hiLt) rfl
           have hwnE := getElem_eq_getD pb.wNegWs 0#64 (hwnL ▸ hiLt) rfl
           have hdlE := getElem_eq_getD pb.dLoWs 0#64 (hdlL ▸ hiLt) rfl
           have hdhE := getElem_eq_getD pb.dHiWs 0#64 (hdhL ▸ hiLt) rfl
           have hch := pwq_chan_decoded_of_checks hwpF hwpNN hwnF hwnNN
             (dl := pb.dLoWs.getD i.toNat 0#64) (dh := pb.dHiWs.getD i.toNat 0#64)
             (by change _ % 2 ^ 63 ≤ _; rw [← hdlE]; assumption)
             (by change _ % 2 ^ 63 ≤ _; rw [← hdhE]; assumption)
             (by rw [← hdlE]; assumption) (by rw [← hdhE]; assumption)
             (fun h0 => by
               rw [← hwpE] at h0; rw [← hdhE]
               first
               | assumption
               | (have hf := (by assumption :
                    fcmpLeaf .eq .d (pb.wPosWs[i.toNat]'(hwpL ▸ hiLt)) 0#64 = false)
                  rw [h0] at hf; cases hf))
             (fun h0 => by
               rw [← hwnE] at h0; rw [← hdlE]
               first
               | assumption
               | (have hf := (by assumption :
                    fcmpLeaf .eq .d (pb.wNegWs[i.toNat]'(hwnL ▸ hiLt)) 0#64 = false)
                  rw [h0] at hf; cases hf))
           refine ⟨hi1.symm ▸ hiLt, fun k hk => ?_⟩
           rw [hi1] at hk
           by_cases hki : k.val = i.toNat
           · rw [hki]; exact ⟨hyF, hwpF, hwpNN, hwnF, hwnNN, hch⟩
           · exact hRowInv k (n_lt_succ_ne hk hki))
    · fsteps_nogrp
      ftactic =>
        have hiEq : i.toNat = ps.n.toNat := Nat.le_antisymm hiLe
          (by first | assumption | exact Nat.le_of_not_lt (by assumption))
        exact pwq_validate_loop2_wp hn1 hnM hp1 hpM
          hxL hyL hwpL hwnL hdlL hdhL hlpL hlnL hrhoL hloL hhiL hlam0L
          hCompPre hcdOk (fun k => hRowInv k (hiEq.symm ▸ k.isLt))
          (by unfold Shield at hmU1; fperm hmU1) hQ

public theorem pwq1_validate_prob_wp (Γ : Env) :
    ∀ xs m Q X, pwq1ValidateProbSpec xs m Q X →
      Func.wp Γ pwq1_validate_prob_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, compPtr, nComps, flags, ⟨⟩⟩ mem Q X
    ⟨ps, pb, lam0Ws, compWs, R, hm, hCompPre,
     hxL, hyL, hwpL, hwnL, hdlL, hdhL, hlpL, hlnL, hrhoL, hloL, hhiL, hlam0L, hQ⟩
  have hFalse : Q (false, ()) mem := hQ false (fun h => nomatch h)
  have hMd := bv64_toNat_maxDim; have hMp := bv64_toNat_maxP
  unfold PwqProbMem BwenPwqProbMem BwenPwqProbStruct.toWords at hm
  obtain ⟨Rsh, hRshDef⟩ : ∃ Rsh : Mem 64 → Prop, Rsh = Shield (array64 ps.pX pb.xWs ⋆ R) := ⟨_, rfl⟩
  have hmU : (array64 probPtr [ps.n, ps.p, ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo, ps.pDHi,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pY pb.yWs ⋆ array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
      array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      array64 lam0Ptr lam0Ws ⋆
      (if pwq1HasCompDist flags then array64 compPtr compWs else emp) ⋆ Rsh) mem := by
    rw [hRshDef]; unfold Shield; fperm hm
  clear hRshDef hm
  sym =>
    fsteps
    all_goals ftactic => try exact hFalse
    all_goals ftactic =>
      have hn1 : 1 ≤ ps.n.toNat := bv_pos_of_ne0 (by assumption)
      have hp1 : 1 ≤ ps.p.toNat := bv_pos_of_ne0 (by assumption)
      have hnM : ps.n.toNat ≤ pwq1MaxDim :=
        Nat.le_of_not_lt (by unfold pwq1MaxDim; rw [← hMd]; assumption)
      have hpM : ps.p.toNat ≤ pwq1MaxP :=
        Nat.le_of_not_lt (by unfold pwq1MaxP; rw [← hMp]; assumption)
      have hcdOk : if pwq1HasCompDist flags then 1 ≤ nComps.toNat ∧ nComps.toNat ≤ ps.p.toNat
          else nComps.toNat = 0 := by
        by_cases hcd : pwq1HasCompDist flags = true
        · rw [ite_eq_left hcd]
          have hnc1 : 1 ≤ nComps.toNat := by
            first
            | (have h0 : (flags &&& 2) = 0 := by assumption
               exfalso; unfold pwq1HasCompDist pwq1FlagCompDist at hcd; simp at hcd; exact hcd h0)
            | exact bv_pos_of_ne0 (by assumption)
          have hncP : nComps.toNat ≤ ps.p.toNat := by
            first
            | (have h0 : (flags &&& 2) = 0 := by assumption
               exfalso; unfold pwq1HasCompDist pwq1FlagCompDist at hcd; simp at hcd; exact hcd h0)
            | assumption
            | exact Nat.le_of_not_lt (by assumption)
          exact ⟨hnc1, hncP⟩
        · rw [ite_eq_right hcd]
          first
          | (have hne : (flags &&& 2) ≠ 0 := by assumption
             exfalso; exact hcd (by
               unfold pwq1HasCompDist pwq1FlagCompDist; exact bne_iff_ne.mpr hne))
          | (have h0 : nComps = 0 := by assumption
             rw [h0]; rfl)
      exact pwq_validate_loop1_wp hn1 hnM hp1 hpM
        hxL hyL hwpL hwnL hdlL hdhL hlpL hlnL hrhoL hloL hhiL hlam0L
        hCompPre hcdOk hmU hQ

/-! ## 5. `pwq1_point_f_hi_wp` -/

private theorem pwq_half_quad_of_muls {w u q1 q2 qHi : BitVec 64} {cap : Option Rat}
    (hwNN : 0 ≤ f64ValRat w) (hqF : f64IsFinite qHi = true)
    (h1 : f64IsFinite q1 = true →
      f64IsFinite u = true ∧ f64IsFinite u = true ∧ f64ValRat u * f64ValRat u ≤ f64ValRat q1)
    (h2 : f64IsFinite q2 = true →
      f64IsFinite w = true ∧ f64IsFinite q1 = true ∧ f64ValRat w * f64ValRat q1 ≤ f64ValRat q2)
    (h3 : f64IsFinite qHi = true →
      f64IsFinite (4602678819172646912#64) = true ∧ f64IsFinite q2 = true ∧
      f64ValRat (4602678819172646912#64) * f64ValRat q2 ≤ f64ValRat qHi) :
    pwqHalfLoss (f64ValRat w) cap (f64ValRat u) ≤ f64ValRat qHi := by
  obtain ⟨_, hq2F, h3le⟩ := h3 hqF
  obtain ⟨_, hq1F, h2le⟩ := h2 hq2F
  obtain ⟨_, _, h1le⟩ := h1 hq1F
  rw [f64ValRat_half] at h3le
  exact iv64_pwq_half_quad_hi_sound cap hwNN h1le h2le h3le

private theorem pwq_half_lin_of_ops {w d u wuLo linHi denHi d2Lo subLo ellHi : BitVec 64}
    (hwPos : 0 < f64ValRat w) (hdNN : 0 ≤ f64ValRat d) (hdF : f64IsFinite d = true)
    (hwuNeP : wuLo ≠ ivPInfBits) (hwuGe : fcmpLeaf .ge .d wuLo d = true)
    (hwuLe : f64IsFinite wuLo = true →
      f64IsFinite w = true ∧ f64IsFinite u = true ∧ f64ValRat wuLo ≤ f64ValRat w * f64ValRat u)
    (hellF : f64IsFinite ellHi = true)
    (hlin : f64IsFinite linHi = true →
      f64IsFinite d = true ∧ f64IsFinite u = true ∧ f64ValRat d * f64ValRat u ≤ f64ValRat linHi)
    (hden : f64IsFinite denHi = true →
      f64IsFinite (4611686018427387904#64) = true ∧ f64IsFinite w = true ∧
      f64ValRat (4611686018427387904#64) * f64ValRat w ≤ f64ValRat denHi)
    (hd2 : f64IsFinite d2Lo = true →
      f64IsFinite d = true ∧ f64IsFinite d = true ∧ f64ValRat d2Lo ≤ f64ValRat d * f64ValRat d)
    (hsub : f64IsFinite subLo = true →
      f64IsFinite d2Lo = true ∧ f64IsFinite denHi = true ∧ f64ValRat denHi ≠ 0 ∧
      f64ValRat subLo ≤ f64ValRat d2Lo / f64ValRat denHi)
    (hell : f64IsFinite ellHi = true →
      f64IsFinite linHi = true ∧ f64IsFinite subLo = true ∧
      f64ValRat linHi - f64ValRat subLo ≤ f64ValRat ellHi) :
    pwqHalfLoss (f64ValRat w) (some (f64ValRat d)) (f64ValRat u) ≤ f64ValRat ellHi := by
  obtain ⟨hwuF, hdLeWu⟩ := f64_finite_of_ge_fin_ne_pinf hwuNeP hdF hwuGe
  have hge : f64ValRat d ≤ f64ValRat w * f64ValRat u := r_tr hdLeWu (hwuLe hwuF).2.2
  obtain ⟨hlinF, hsubF, hellLe⟩ := hell hellF
  obtain ⟨_, _, hlinLe⟩ := hlin hlinF
  obtain ⟨hd2F, hdenF, _, hsubLe⟩ := hsub hsubF
  obtain ⟨_, _, hd2Le⟩ := hd2 hd2F
  obtain ⟨_, _, hdenLe⟩ := hden hdenF
  rw [f64ValRat_two] at hdenLe
  exact iv64_pwq_half_lin_hi_sound hwPos hdNN hge hlinLe hd2Le hdenLe hsubLe hellLe

private theorem pwq_point_pos_eq {wp wn : Rat} {dLo dHi : Option Rat} {r : Rat} (hr : 0 ≤ r) :
    pwqPointLoss wp wn dLo dHi r = pwqHalfLoss wp dHi r := by
  unfold pwqPointLoss; rw [ite_eq_left hr]

private theorem pwq_point_neg_eq {wp wn : Rat} {dLo dHi : Option Rat} {r : Rat} (hr : r < 0) :
    pwqPointLoss wp wn dLo dHi r = pwqHalfLoss wn (dLo.map (- ·)) (-r) := by
  unfold pwqPointLoss; rw [ite_eq_right (Rat.not_le.mpr hr)]

private theorem pwqHalfLoss_zero_w (cap : Option Rat) (u : Rat) : pwqHalfLoss 0 cap u = 0 := by
  unfold pwqHalfLoss; simp

private theorem opt_map_neg_some {dlB : BitVec 64} {dLo : Option Rat}
    (hdec : decodeLoBound dlB = some dLo)
    (hf : f64IsFinite (dlB ^^^ 0x8000000000000000#64) = true) :
    dLo.map (- ·) = some (f64ValRat (dlB ^^^ 0x8000000000000000#64)) := by
  have hdlF : f64IsFinite dlB = true := by rwa [f64IsFinite_fneg] at hf
  rcases decodeLoBound_cases hdec with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · simp only [Option.map_some, f64ValRat_neg]
  · exact absurd hdlF (by decide)
private theorem r_neg_of_not_eq_not_gt {rB : BitVec 64} (hrF : f64IsFinite rB = true)
    (hne : fcmpLeaf .eq .d rB 0#64 = false) (hngt : fcmpLeaf .gt .d rB 0#64 = false) :
    f64ValRat rB < 0 := by
  have hne0 : f64ValRat rB ≠ 0 := fun h0 => by
    rw [(fcmpLeaf_eq_zero_iff hrF).mpr h0] at hne; cases hne
  have hle0 : f64ValRat rB ≤ 0 := Rat.not_lt.mp fun hgt => by
    rw [(fcmpLeaf_gt_zero_iff hrF).mpr hgt] at hngt; cases hngt
  exact Rat.not_le.mp fun hge => hne0 (Rat.le_antisymm hle0 hge)

public theorem pwq1_point_f_hi_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoNoPInfSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiNoNInfSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec) :
    ∀ xs m Q X, pwq1PointFHiSpec xs m Q X →
      Func.wp Γ pwq1_point_f_hi_body xs m Q X := by
  rintro ⟨rB, wpB, wnB, dlB, dhB, ⟨⟩⟩ mem Q X ⟨dLo, dHi, hwpF, hwnF, hdlDec, hdhDec, hValid, hQ⟩
  have hPinf : Q (ivPInfBits, ()) mem :=
    hQ ivPInfBits (by decide) (fun hf => by rw [f64IsFinite_pinf] at hf; cases hf)
  have hQnan : Q (ivQNaNBits, ()) mem :=
    hQ ivQNaNBits (by decide) (fun hf => by rw [f64IsFinite_qnan] at hf; cases hf)
  sym =>
    fsteps_nogrp
    · tactic =>
        have hrF : f64IsFinite rB = true := (f64IsFinite_iff_expMask rB).mpr (by assumption)
        have hr0 : f64ValRat rB = 0 := (fcmpLeaf_eq_zero_iff hrF).mp (by assumption)
        exact hQ 0#64 (by decide) (fun _ => ⟨hrF, by
          rw [hr0, pwqPointLoss_zero hValid, f64ValRat_zero]; exact Rat.le_refl⟩)
    · tactic =>
        have hrF : f64IsFinite rB = true := (f64IsFinite_iff_expMask rB).mpr (by assumption)
        have hrGt : 0 < f64ValRat rB := (fcmpLeaf_gt_zero_iff hrF).mp (by assumption)
        have hwp0 : f64ValRat wpB = 0 := (fcmpLeaf_eq_zero_iff hwpF).mp (by assumption)
        exact hQ 0#64 (by decide) (fun _ => ⟨hrF, by
          rw [pwq_point_pos_eq (Rat.le_of_lt hrGt), hwp0, pwqHalfLoss_zero_w, f64ValRat_zero]
          exact Rat.le_refl⟩)
    · -- `r > 0.0`, `wp != 0.0`
      fcall hMulHi; rename_i q1 hq1 _
      fcall hMulHi; rename_i q2 hq2 _
      fcall hMulHi; rename_i qHi hqHi hqHiNe
      fstep
      ftactic =>
        have hrF : f64IsFinite rB = true := (f64IsFinite_iff_expMask rB).mpr (by assumption)
        have hrGt : 0 < f64ValRat rB := (fcmpLeaf_gt_zero_iff hrF).mp (by assumption)
        have hwpNz : f64ValRat wpB ≠ 0 := fun h0 => by
          have h1 := (fcmpLeaf_eq_zero_iff hwpF).mpr h0
          have h2 : fcmpLeaf .eq .d wpB 0#64 = false := by assumption
          rw [h1] at h2; cases h2
        have hwpPos : 0 < f64ValRat wpB :=
          Rat.not_le.mp fun hle => hwpNz (Rat.le_antisymm hle hValid.1)
        have hRetQ : Q (qHi, ()) mem :=
          hQ qHi hqHiNe fun hqF => ⟨hrF, by
            rw [pwq_point_pos_eq (Rat.le_of_lt hrGt)]
            exact pwq_half_quad_of_muls hValid.1 hqF hq1 hq2 hqHi⟩
        have hJq : J () mem := by apply hJ () mem; sym => fsteps; tactic => exact hRetQ
        clear hJ
        sym =>
          fsteps_nogrp
          fcall hMulLo; rename_i wuLo hwuLo hwuLoNe
          fsteps_nogrp
          fcall hMulHi; rename_i linHi hlinHi _
          fcall hMulHi; rename_i denHi hdenHi _
          fcall hMulLo; rename_i d2Lo hd2Lo _
          fcall hDivLo; rename_i subLo hsubLo
          fcall hSubHi; rename_i ellHi hellHi
          fsteps
          · tactic => exact hQnan
          · tactic => exact hQnan
          · tactic => exact hRetQ
          · tactic =>
              have hdhF : f64IsFinite dhB = true :=
                (f64IsFinite_iff_expMask dhB).mpr (by assumption)
              have hellF : f64IsFinite ellHi = true :=
                (f64IsFinite_iff_expMask ellHi).mpr (by assumption)
              have hdhEq : dHi = some (f64ValRat dhB) := by
                rcases decodeHiBound_cases hdhDec with ⟨_, h⟩ | ⟨rfl, _⟩
                · exact h
                · exact absurd hdhF (by decide)
              have hdhNN : 0 ≤ f64ValRat dhB := by
                have h := hValid.2.2.2.1; rw [hdhEq] at h; exact h
              refine hQ ellHi (fun heq => by rw [heq] at hellF; exact absurd hellF (by decide))
                fun _ => ⟨hrF, ?_⟩
              rw [pwq_point_pos_eq (Rat.le_of_lt hrGt), hdhEq]
              exact pwq_half_lin_of_ops hwpPos hdhNN hdhF hwuLoNe (by assumption) hwuLo hellF
                hlinHi hdenHi hd2Lo hsubLo hellHi
    · tactic =>
        have hrF : f64IsFinite rB = true := (f64IsFinite_iff_expMask rB).mpr (by assumption)
        have hrNeg := r_neg_of_not_eq_not_gt hrF (by assumption) (by assumption)
        have hwn0 : f64ValRat wnB = 0 := (fcmpLeaf_eq_zero_iff hwnF).mp (by assumption)
        exact hQ 0#64 (by decide) (fun _ => ⟨hrF, by
          rw [pwq_point_neg_eq hrNeg, hwn0, pwqHalfLoss_zero_w, f64ValRat_zero]
          exact Rat.le_refl⟩)
    · -- `r < 0.0`, `wn != 0.0`
      fcall hMulHi; rename_i q1 hq1 _
      fcall hMulHi; rename_i q2 hq2 _
      fcall hMulHi; rename_i qHi hqHi hqHiNe
      fstep
      ftactic =>
        have hrF : f64IsFinite rB = true := (f64IsFinite_iff_expMask rB).mpr (by assumption)
        have hrNeg := r_neg_of_not_eq_not_gt hrF (by assumption) (by assumption)
        have hwnNz : f64ValRat wnB ≠ 0 := fun h0 => by
          have h1 := (fcmpLeaf_eq_zero_iff hwnF).mpr h0
          have h2 : fcmpLeaf .eq .d wnB 0#64 = false := by assumption
          rw [h1] at h2; cases h2
        have hwnPos : 0 < f64ValRat wnB :=
          Rat.not_le.mp fun hle => hwnNz (Rat.le_antisymm hle hValid.2.1)
        have hRetQ : Q (qHi, ()) mem :=
          hQ qHi hqHiNe fun hqF => ⟨hrF, by
            rw [pwq_point_neg_eq hrNeg, ← f64ValRat_neg rB]
            exact pwq_half_quad_of_muls hValid.2.1 hqF hq1 hq2 hqHi⟩
        have hJq : J () mem := by apply hJ () mem; sym => fsteps; tactic => exact hRetQ
        clear hJ
        sym =>
          fsteps_nogrp
          fcall hMulLo; rename_i wuLo hwuLo hwuLoNe
          fsteps_nogrp
          fcall hMulHi; rename_i linHi hlinHi _
          fcall hMulHi; rename_i denHi hdenHi _
          fcall hMulLo; rename_i d2Lo hd2Lo _
          fcall hDivLo; rename_i subLo hsubLo
          fcall hSubHi; rename_i ellHi hellHi
          fsteps
          · tactic => exact hQnan
          · tactic => exact hQnan
          · tactic => exact hRetQ
          · tactic =>
              have hdF : f64IsFinite (dlB ^^^ 0x8000000000000000#64) = true :=
                (f64IsFinite_iff_expMask _).mpr (by assumption)
              have hellF : f64IsFinite ellHi = true :=
                (f64IsFinite_iff_expMask ellHi).mpr (by assumption)
              have hdEq := opt_map_neg_some hdlDec hdF
              have hdNN : 0 ≤ f64ValRat (dlB ^^^ 0x8000000000000000#64) := by
                have hdlF : f64IsFinite dlB = true := by rwa [f64IsFinite_fneg] at hdF
                rcases decodeLoBound_cases hdlDec with ⟨_, hdlSome⟩ | ⟨rfl, _⟩
                · have h := hValid.2.2.1; rw [hdlSome] at h
                  rw [f64ValRat_neg]; exact r_neg_nn h
                · exact absurd hdlF (by decide)
              refine hQ ellHi (fun heq => by rw [heq] at hellF; exact absurd hellF (by decide))
                fun _ => ⟨hrF, ?_⟩
              rw [pwq_point_neg_eq hrNeg, hdEq, ← f64ValRat_neg rB]
              exact pwq_half_lin_of_ops hwnPos hdNN hdF hwuLoNe (by assumption) hwuLo hellF
                hlinHi hdenHi hd2Lo hsubLo hellHi
    · tactic => exact hPinf

/-! ## 6. `pwq1_half_conj_hi_wp` & `pwq1_coord_conj_hi_wp` -/

private theorem pwq1_half_conj_hi_body_eq :
    Src.L0.PwqChecker.pwq1_half_conj_hi_body = Src.Checker.bwen_half_conj_hi_body := by
  c0_kernel_rfl

public theorem pwq1_half_conj_hi_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoNoPInfSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiNoNInfSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec) :
    ∀ xs m Q X, pwq1HalfConjHiSpec xs m Q X →
      Func.wp Γ pwq1_half_conj_hi_body xs m Q X := by
  rw [pwq1_half_conj_hi_body_eq]
  exact Checker.HalfCoordConj.bwen_half_conj_hi_wp Γ hSubHi
    (has_f64MulLo_of_noPInf hMulLo) (has_f64MulHi_of_noNInf hMulHi) hDivHi

private theorem fcmpLeaf_gt_zero_false_of_lo0 {lj : BitVec 64} {loO : Option Rat}
    (hdec : decodeLoBound lj = some loO) (h0 : loSat loO 0) :
    fcmpLeaf .gt .d lj 0#64 = false := by
  rcases decodeLoBound_cases hdec with ⟨hf, rfl⟩ | ⟨rfl, _⟩
  · dsimp only [loSat] at h0; cases hgt : fcmpLeaf .gt .d lj 0#64
    · rfl
    · exfalso; exact Rat.not_le.mpr ((fcmpLeaf_gt_zero_iff hf).mp hgt) h0
  · decide
private theorem fcmpLeaf_lt_zero_false_of_hi0 {hj : BitVec 64} {hiO : Option Rat}
    (hdec : decodeHiBound hj = some hiO) (h0 : hiSat hiO 0) :
    fcmpLeaf .lt .d hj 0#64 = false := by
  rcases decodeHiBound_cases hdec with ⟨hf, rfl⟩ | ⟨rfl, _⟩
  · dsimp only [hiSat] at h0; cases hlt : fcmpLeaf .lt .d hj 0#64
    · rfl
    · exfalso; have h := (fcmpLeaf_eq_rat_lt hf f64IsFinite_zero).mp hlt
      rw [f64ValRat_zero] at h; exact Rat.not_le.mpr h h0
  · decide
private theorem fcmpLeaf_ge_zero_true_of_hi0 {hj : BitVec 64} {hiO : Option Rat}
    (hdec : decodeHiBound hj = some hiO) (h0 : hiSat hiO 0) :
    fcmpLeaf .ge .d hj 0#64 = true := by
  rcases decodeHiBound_cases hdec with ⟨hf, rfl⟩ | ⟨rfl, _⟩
  · exact (fcmpLeaf_ge_zero_iff hf).mpr h0
  · decide
private theorem fcmpLeaf_le_zero_true_of_lo0 {lj : BitVec 64} {loO : Option Rat}
    (hdec : decodeLoBound lj = some loO) (h0 : loSat loO 0) :
    fcmpLeaf .le .d lj 0#64 = true := by
  rcases decodeLoBound_cases hdec with ⟨hf, rfl⟩ | ⟨rfl, _⟩
  · exact (fcmpLeaf_le_zero_iff hf).mpr h0
  · decide

private theorem pwq_coord_split_dmin (P : UnifiedProb) (j : Fin P.p) (v dmin C : Rat)
    (hPos : ∀ z : Rat, 0 ≤ z → (dmin = 0 ∨ (z ≠ 0 ∧ dmin ≤ z)) →
      loSat (P.lo j) z → hiSat (P.hi j) z →
      (v - P.lamPos j) * z - (P.rho j / 2) * ratSq z ≤ C)
    (hNeg : ∀ y : Rat, 0 ≤ y → (dmin = 0 ∨ (y ≠ 0 ∧ dmin ≤ y)) →
      loSat (P.lo j) (-y) → hiSat (P.hi j) (-y) →
      (-v - P.lamNeg j) * y - (P.rho j / 2) * ratSq y ≤ C) :
    ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      (dmin = 0 ∨ (z ≠ 0 ∧ dmin ≤ z.abs)) →
      v * z ≤ P.penCoord j z + C := by
  intro z hlo hhi hdm
  by_cases hz : 0 ≤ z
  · have hdm' : dmin = 0 ∨ (z ≠ 0 ∧ dmin ≤ z) := by
      rcases hdm with h0 | ⟨hnz, ha⟩
      · exact Or.inl h0
      · rw [r_abs_pos hz] at ha; exact Or.inr ⟨hnz, ha⟩
    have h1 := hPos z hz hdm' hlo hhi
    have hpen : P.penCoord j z = P.lamPos j * z + (P.rho j / 2) * ratSq z := by
      unfold UnifiedProb.penCoord ratPosPart ratNegPart
      rw [ite_eq_left hz]
      by_cases hz0 : z ≤ 0
      · rw [ite_eq_left hz0, Rat.le_antisymm hz0 hz, Rat.neg_zero, Rat.mul_zero, Rat.mul_zero,
          Rat.add_zero]
      · rw [ite_eq_right hz0, Rat.mul_zero, Rat.add_zero]
    rw [hpen]
    have hre : (v - P.lamPos j) * z - (P.rho j / 2) * ratSq z =
        v * z - (P.lamPos j * z + (P.rho j / 2) * ratSq z) := by
      rw [Rat.sub_eq_add_neg v, Rat.add_mul, Rat.neg_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.neg_add, Rat.mul_comm (P.lamPos j) z]; ac_rfl
    rw [hre] at h1
    have h2 := Rat.add_le_add_right (c := P.lamPos j * z + (P.rho j / 2) * ratSq z).mpr h1
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.add_comm] at h2
    exact h2
  · have hzlt : z < 0 := Rat.not_le.mp hz
    have hy0 : 0 ≤ -z := r_neg_nn (Rat.le_of_lt hzlt)
    have hynz : -z ≠ 0 := fun h => Rat.not_le.mpr (r_pos_of_neg_lt hzlt) (h ▸ Rat.le_refl)
    have hdm' : dmin = 0 ∨ (-z ≠ 0 ∧ dmin ≤ -z) := by
      rcases hdm with h0 | ⟨_, ha⟩
      · exact Or.inl h0
      · rw [r_abs_neg (Rat.le_of_lt hzlt)] at ha; exact Or.inr ⟨hynz, ha⟩
    have h1 := hNeg (-z) hy0 hdm' (by rwa [Rat.neg_neg]) (by rwa [Rat.neg_neg])
    have hpen : P.penCoord j z = P.lamNeg j * (-z) + (P.rho j / 2) * ratSq (-z) := by
      unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq
      rw [ite_eq_right hz, ite_eq_left (Rat.le_of_lt hzlt), Rat.mul_zero, Rat.zero_add,
        Rat.neg_mul z (-z), Rat.mul_neg z z, Rat.neg_neg]
    rw [hpen]
    have hre : (-v - P.lamNeg j) * (-z) - (P.rho j / 2) * ratSq (-z) =
        v * z - (P.lamNeg j * (-z) + (P.rho j / 2) * ratSq (-z)) := by
      rw [Rat.sub_eq_add_neg (-v), Rat.add_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg,
        Rat.neg_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
        Rat.mul_comm (P.lamNeg j) (-z)]; ac_rfl
    rw [hre] at h1
    have h2 := Rat.add_le_add_right (c := P.lamNeg j * (-z) + (P.rho j / 2) * ratSq (-z)).mpr h1
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.add_comm] at h2
    exact h2

private theorem pwq_no_pos_of_dmin {hjW dminB : BitVec 64} {hiO : Option Rat}
    (hdec : decodeHiBound hjW = some hiO) (hdF : f64IsFinite dminB = true)
    (hdPos : 0 < f64ValRat dminB)
    (hfail : fcmpLeaf .ge .d hjW dminB = false ∨ fcmpLeaf .gt .d hjW 0#64 = false) :
    ∀ z : Rat, 0 ≤ z → z ≠ 0 → f64ValRat dminB ≤ z → hiSat hiO z → False := by
  intro z _ _ hdz hhi
  rcases decodeHiBound_cases hdec with ⟨hf, rfl⟩ | ⟨rfl, _⟩
  · dsimp only [hiSat] at hhi
    have hle : f64ValRat dminB ≤ f64ValRat hjW := r_tr hdz hhi
    have hgt : 0 < f64ValRat hjW := Rat.not_le.mp fun h0 =>
      Rat.not_le.mpr hdPos (r_tr hle h0)
    rcases hfail with h1 | h2
    · have := (fcmpLeaf_eq_rat_ge hf hdF).mpr hle; rw [h1] at this; cases this
    · have := (fcmpLeaf_gt_zero_iff hf).mpr hgt; rw [h2] at this; cases this
  · rcases hfail with h1 | h2
    · have hpi : fcmpLeaf .ge .d ivPInfBits dminB = true := by
        unfold fcmpLeaf
        have hf := (f64IsFinite_iff_isFinite dminB).symm.trans hdF
        rw [show unpackFloat .d ivPInfBits = .infinity .positive from rfl]
        cases hu : unpackFloat .d dminB <;> rw [hu] at hf <;> cases hf <;> rfl
      rw [h1] at hpi; cases hpi
    · exact Bool.false_ne_true (h2.symm.trans (by decide : fcmpLeaf .gt .d ivPInfBits 0#64 = true))

private theorem pwq_no_neg_of_dmin {ljW dminB : BitVec 64} {loO : Option Rat}
    (hdec : decodeLoBound ljW = some loO) (hdF : f64IsFinite dminB = true)
    (hdPos : 0 < f64ValRat dminB)
    (hfail : fcmpLeaf .ge .d (ljW ^^^ 0x8000000000000000#64) dminB = false ∨
             fcmpLeaf .lt .d ljW 0#64 = false) :
    ∀ y : Rat, 0 ≤ y → y ≠ 0 → f64ValRat dminB ≤ y → loSat loO (-y) → False := by
  intro y _ _ hdy hlo
  rcases decodeLoBound_cases hdec with ⟨hf, rfl⟩ | ⟨rfl, _⟩
  · dsimp only [loSat] at hlo
    have hnf : f64IsFinite (ljW ^^^ 0x8000000000000000#64) = true := by rwa [f64IsFinite_fneg]
    have hny : y ≤ -f64ValRat ljW := by
      have := Rat.neg_le_neg hlo; rwa [Rat.neg_neg] at this
    have hle : f64ValRat dminB ≤ f64ValRat (ljW ^^^ 0x8000000000000000#64) := by
      rw [f64ValRat_neg]; exact r_tr hdy hny
    have hlt : f64ValRat ljW < 0 :=
      r_tr (Rat.le_of_lt (r_neg_lt_zero (Rat.not_le.mp fun h0 =>
        Rat.not_le.mpr hdPos (r_tr hdy h0)))) (Rat.le_refl) |> fun _ =>
        Rat.not_le.mp fun h0 => Rat.not_le.mpr hdPos (r_tr (r_tr hdy hny) (by
          have := Rat.neg_le_neg h0; rwa [Rat.neg_zero] at this))
    rcases hfail with h1 | h2
    · have := (fcmpLeaf_eq_rat_ge hnf hdF).mpr hle; rw [h1] at this; cases this
    · have := (fcmpLeaf_eq_rat_lt hf f64IsFinite_zero).mpr (by rwa [f64ValRat_zero])
      rw [h2] at this; cases this
  · rcases hfail with h1 | h2
    · have hpi : fcmpLeaf .ge .d (ivNInfBits ^^^ 0x8000000000000000#64) dminB = true := by
        change fcmpLeaf .ge .d ivPInfBits dminB = true
        unfold fcmpLeaf
        have hf := (f64IsFinite_iff_isFinite dminB).symm.trans hdF
        rw [show unpackFloat .d ivPInfBits = .infinity .positive from rfl]
        cases hu : unpackFloat .d dminB <;> rw [hu] at hf <;> cases hf <;> rfl
      rw [h1] at hpi; cases hpi
    · exact Bool.false_ne_true (h2.symm.trans (by decide : fcmpLeaf .lt .d ivNInfBits 0#64 = true))

public theorem pwq1_coord_conj_hi_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hHalf : Γ.Has "pwq1_half_conj_hi" pwq1HalfConjHiSpec) :
    ∀ xs m Q X, pwq1CoordConjHiSpec xs m Q X →
      Func.wp Γ pwq1_coord_conj_hi_body xs m Q X := by
  rintro ⟨probPtr, j, vLo, vHi, dminB, ⟨⟩⟩ mem Q X ⟨ps, pb, P, ch, R, hj, hm, hVal, hdF, hdNN, hQ⟩
  let jF : Fin P.p := ⟨j.toNat, hj⟩
  have ⟨hlpF, hlpV, _⟩ := hVal.hlpFin jF
  have ⟨hlnF, hlnV, _⟩ := hVal.hlnFin jF
  have ⟨hrhoF, hrhoV, _⟩ := hVal.hrhoFin jF
  have hloDec := hVal.hloDec jF
  have hhiDec := hVal.hhiDec jF
  have hzero := hVal.hzero jF
  have hPinf : Q (ivPInfBits, ()) mem :=
    hQ ivPInfBits (fun hf => by rw [f64IsFinite_pinf] at hf; cases hf) (fun h => by cases h)
  have hQnan : Q (ivQNaNBits, ()) mem :=
    hQ ivQNaNBits (fun hf => by rw [f64IsFinite_qnan] at hf; cases hf) (fun h => by cases h)
  unfold PwqProbMem BwenPwqProbMem BwenPwqProbStruct.toWords at hm
  obtain ⟨Rsh, hRshDef⟩ : ∃ Rsh : Mem 64 → Prop, Rsh = Shield (
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
      array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆ R) := ⟨_, rfl⟩
  have hmU : (array64 probPtr [ps.n, ps.p, ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo, ps.pDHi,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ Rsh) mem := by
    rw [hRshDef]; unfold Shield; fperm hm
  clear hRshDef hm
  have hjLp : j.toNat < pb.lpWs.length := hVal.hlpL ▸ hj
  have hjLn : j.toNat < pb.lnWs.length := hVal.hlnL ▸ hj
  have hjRho : j.toNat < pb.rhoWs.length := hVal.hrhoL ▸ hj
  have hjLo : j.toNat < pb.loWs.length := hVal.hloL ▸ hj
  have hjHi : j.toNat < pb.hiWs.length := hVal.hhiL ▸ hj
  have hlpEq := getElem_eq_getD pb.lpWs 0#64 hjLp rfl
  have hlnEq := getElem_eq_getD pb.lnWs 0#64 hjLn rfl
  have hrhoEq := getElem_eq_getD pb.rhoWs 0#64 hjRho rfl
  have hloEq := getElem_eq_getD pb.loWs 0#64 hjLo rfl
  have hhiEq := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
  have hLjGt0 : fcmpLeaf .gt .d (pb.loWs[j.toNat]'hjLo) 0#64 = false := by
    rw [hloEq]; exact fcmpLeaf_gt_zero_false_of_lo0 hloDec hzero.1
  have hHjLt0 : fcmpLeaf .lt .d (pb.hiWs[j.toNat]'hjHi) 0#64 = false := by
    rw [hhiEq]; exact fcmpLeaf_lt_zero_false_of_hi0 hhiDec hzero.2
  have hDminNotNan : ¬((9218868437227405312 : BitVec 64).toNat <
      (dminB &&& 9223372036854775807#64).toNat) := fun h => by
    have h1 := (f64IsNaN_iff dminB).mpr h
    rw [isFloatNaN_of_f64IsFinite_true hdF] at h1; cases h1
  have h0GtDmin : fcmpLeaf .gt .d 0#64 dminB = false := by
    cases hgt : fcmpLeaf .gt .d 0#64 dminB
    · rfl
    · exfalso
      have h := (fcmpLeaf_eq_rat_gt f64IsFinite_zero hdF).mp hgt
      rw [f64ValRat_zero] at h; exact Rat.not_le.mpr h hdNN
  have hHjGe0 : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'hjHi) 0 = true := by
    rw [hhiEq]; exact fcmpLeaf_ge_zero_true_of_hi0 hhiDec hzero.2
  have hLjLe0 : fcmpLeaf .le .d (pb.loWs[j.toNat]'hjLo) 0 = true := by
    rw [hloEq]; exact fcmpLeaf_le_zero_true_of_lo0 hloDec hzero.1
  dsimp only [Func.wp, pwq1_coord_conj_hi_body]
  sym =>
    fstep
    ftactic =>
      have hJpinf : J () mem := by apply hJ () mem; sym => fsteps; tactic => exact hPinf
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          have hvloF : f64IsFinite vLo = true := (f64IsFinite_iff_expMask vLo).mpr (by assumption)
          have hvhiF : f64IsFinite vHi = true := (f64IsFinite_iff_expMask vHi).mpr (by assumption)
          clear hmU
          -- Join 1a/1b: `a_pos = iv_max((lj > 0.0) ? lj : 0.0, dmin) = dmin`
          refine wp_join_same_eb (ts := [f64]) (fun (t, ()) => t = 0#64)
            (fun _ _ => by
              sym => fsteps_nogrp; all_goals tactic =>
                first | rfl | (rw [hLjGt0] at *; contradiction))
            (fun _ (t, ()) ht0 => ?_)
          subst t
          refine wp_join_same_eb (ts := [f64]) (fun (aPos, ()) => aPos = dminB)
            (fun _ _ => by
              sym => fsteps; all_goals tactic =>
                first | rfl | exact hQnan | (rw [h0GtDmin] at *; contradiction)
                      | (exact absurd (by assumption) hDminNotNan))
            (fun _ (aPos, ()) haPosEq => ?_)
          subst aPos
          -- Join 2a/2b: `a_neg = iv_max((hj < 0.0) ? -hj : 0.0, dmin) = dmin`
          refine wp_join_same_eb (ts := [f64]) (fun (t, ()) => t = 0#64)
            (fun _ _ => by
              sym => fsteps_nogrp; all_goals tactic =>
                first | rfl | (rw [hHjLt0] at *; contradiction))
            (fun _ (t, ()) ht0 => ?_)
          subst t
          refine wp_join_same_eb (ts := [f64]) (fun (aNeg, ()) => aNeg = dminB)
            (fun _ _ => by
              sym => fsteps; all_goals tactic =>
                first | rfl | exact hQnan | (rw [h0GtDmin] at *; contradiction)
                      | (exact absurd (by assumption) hDminNotNan))
            (fun _ (aNeg, ()) haNegEq => ?_)
          subst aNeg
          -- Join 3: `has_pos` (i32 boolean from C ternary)
          refine wp_join_same_eb (ts := [i32])
            (fun (hasPos, ()) =>
              hasPos = 0#32 →
                0 < f64ValRat dminB ∧
                ∀ z : Rat, 0 ≤ z → z ≠ 0 → f64ValRat dminB ≤ z → hiSat (P.hi jF) z → False)
            (fun _ _ => by
              sym => fsteps; all_goals tactic =>
                first
                | (intro h; exact absurd h (by decide))
                | (intro h; rw [hHjGe0] at h; exact absurd h (by decide))
                | (intro _; have hdPos : 0 < f64ValRat dminB :=
                     (fcmpLeaf_gt_zero_iff hdF).mp (by assumption)
                   exact ⟨hdPos, pwq_no_pos_of_dmin hhiDec hdF hdPos
                     (Or.inr (by rw [← hhiEq]; assumption))⟩)
                | (intro _; have hdPos : 0 < f64ValRat dminB :=
                     (fcmpLeaf_gt_zero_iff hdF).mp (by assumption)
                   exact ⟨hdPos, pwq_no_pos_of_dmin hhiDec hdF hdPos
                     (Or.inl (by rw [← hhiEq]; assumption))⟩))
            (fun _ (hasPos, ()) hNoPos => ?_)
          -- Join 4: `has_neg` (i32 boolean from C ternary)
          refine wp_join_same_eb (ts := [i32])
            (fun (hasNeg, ()) =>
              hasNeg = 0#32 →
                0 < f64ValRat dminB ∧
                ∀ y : Rat, 0 ≤ y → y ≠ 0 → f64ValRat dminB ≤ y → loSat (P.lo jF) (-y) → False)
            (fun _ _ => by
              sym => fsteps; all_goals tactic =>
                first
                | (intro h; exact absurd h (by decide))
                | (intro h; rw [hLjLe0] at h; exact absurd h (by decide))
                | (intro _; have hdPos : 0 < f64ValRat dminB :=
                     (fcmpLeaf_gt_zero_iff hdF).mp (by assumption)
                   exact ⟨hdPos, pwq_no_neg_of_dmin hloDec hdF hdPos
                     (Or.inr (by rw [← hloEq]; assumption))⟩)
                | (intro _; have hdPos : 0 < f64ValRat dminB :=
                     (fcmpLeaf_gt_zero_iff hdF).mp (by assumption)
                   exact ⟨hdPos, pwq_no_neg_of_dmin hloDec hdF hdPos
                     (Or.inl (by rw [← hloEq]; assumption))⟩))
            (fun _ (hasNeg, ()) hNoNeg => ?_)
          -- Early exit: `if (!has_pos && !has_neg) return iv_ninf();`
          have hRetNinf : hasPos = 0#32 → hasNeg = 0#32 → Q (ivNInfBits, ()) mem :=
            fun hpf hnf => hQ ivNInfBits (fun hf => by rw [f64IsFinite_ninf] at hf; cases hf)
              fun _ z hlo hhi hnz hdm => by
                by_cases hz : 0 ≤ z
                · rw [r_abs_pos hz] at hdm; exact (hNoPos hpf).2 z hz hnz hdm hhi
                · have hzlt : z < 0 := Rat.not_le.mp hz
                  rw [r_abs_neg (Rat.le_of_lt hzlt)] at hdm
                  exact (hNoNeg hnf).2 (-z) (r_neg_nn (Rat.le_of_lt hzlt))
                    (fun h => hnz (by have := congrArg (- ·) h; simpa using this))
                    hdm (by rwa [Rat.neg_neg])
          refine wp_join_same_eb (ts := []) (fun () => hasPos ≠ 0#32 ∨ hasNeg ≠ 0#32)
            (fun _ _ => by
              sym =>
                fsteps_nogrp
                all_goals tactic =>
                  first
                  | exact hRetNinf (bv32_eq0_of_cmp (by assumption))
                      (bv32_eq0_of_cmp (by assumption))
                  | exact Or.inl (bv32_ne0_of_cmp (by assumption))
                  | exact Or.inr (bv32_ne0_of_cmp (by assumption)))
            (fun _ () hSome => ?_)
          sym =>
            fsteps_nogrp
            ftactic =>
              -- Join 5: `psi_pos`
              refine wp_join_same_eb (ts := [f64])
                (fun (psiPos, ()) =>
                  hasPos ≠ 0#32 →
                    f64IsFinite psiPos = true ∧
                    ∀ v z : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
                      0 ≤ z → (f64ValRat dminB = 0 ∨ (z ≠ 0 ∧ f64ValRat dminB ≤ z)) →
                      loSat (P.lo jF) z → hiSat (P.hi jF) z →
                      (v - P.lamPos jF) * z - (P.rho jF / 2) * ratSq z ≤ f64ValRat psiPos)
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · fcall hSubHi; rename_i barCp hBarCp
                      fsteps_nogrp
                      fcall hHalf; rename_i psiP hPsiP
                      fsteps_nogrp
                      · tactic =>
                          intro _
                          have hpsiF : f64IsFinite psiP = true :=
                            (f64IsFinite_iff_expMask psiP).mpr (by assumption)
                          obtain ⟨hbarF, _, _, _, _, bOpt, hbDec, hBound⟩ := hPsiP hpsiF
                          obtain ⟨_, _, hsubLe⟩ := hBarCp hbarF
                          refine ⟨hpsiF, fun v z _ hvh hz hdm _ hhiS => ?_⟩
                          have hbEq : bOpt = P.hi jF := by
                            rw [hhiEq, hhiDec] at hbDec; exact Option.some.inj hbDec.symm
                          have hcLe : v - P.lamPos jF ≤ f64ValRat barCp := by
                            rw [hlpEq, hlpV] at hsubLe
                            exact r_tr (r_sub_le hvh Rat.le_refl) hsubLe
                          have hax : f64ValRat dminB ≤ z := by
                            rcases hdm with h0 | ⟨_, hle⟩
                            · rw [h0]; exact hz
                            · exact hle
                          have hres := hBound (v - P.lamPos jF) z hcLe hax (hbEq ▸ hhiS)
                          rw [hrhoEq, hrhoV] at hres; exact hres
                      · tactic => exact hPinf
                    · tactic => intro h; exact absurd (bv32_eq0_of_cmp (by assumption)) h)
                (fun _ (psiPos, ()) hPosBd => ?_)
              -- Join 6: `psi_neg`
              refine wp_join_same_eb (ts := [f64])
                (fun (psiNeg, ()) =>
                  hasNeg ≠ 0#32 →
                    f64IsFinite psiNeg = true ∧
                    ∀ v y : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
                      0 ≤ y → (f64ValRat dminB = 0 ∨ (y ≠ 0 ∧ f64ValRat dminB ≤ y)) →
                      loSat (P.lo jF) (-y) → hiSat (P.hi jF) (-y) →
                      (-v - P.lamNeg jF) * y - (P.rho jF / 2) * ratSq y ≤ f64ValRat psiNeg)
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · fcall hSubHi; rename_i barCn hBarCn
                      fsteps_nogrp
                      fcall hHalf; rename_i psiN hPsiN
                      fsteps_nogrp
                      · tactic =>
                          intro _
                          have hpsiF : f64IsFinite psiN = true :=
                            (f64IsFinite_iff_expMask psiN).mpr (by assumption)
                          obtain ⟨hbarF, _, _, _, _, bOpt, hbDec, hBound⟩ := hPsiN hpsiF
                          obtain ⟨_, _, hsubLe⟩ := hBarCn hbarF
                          refine ⟨hpsiF, fun v y hvl _ hy hdm hloS _ => ?_⟩
                          have hbEq : bOpt = (P.lo jF).map (- ·) := by
                            rw [hloEq] at hbDec
                            have h1 := decodeHiBound_neg_lo hloDec
                            rw [h1] at hbDec; exact Option.some.inj hbDec.symm
                          have hhiNeg : hiSat bOpt y := by
                            rw [hbEq]
                            cases hopt : P.lo jF with
                            | none => trivial
                            | some l =>
                              rw [hopt] at hloS
                              dsimp only [loSat, hiSat, Option.map_some] at hloS ⊢
                              have h1 := Rat.neg_le_neg hloS; rwa [Rat.neg_neg] at h1
                          have hcLe : -v - P.lamNeg jF ≤ f64ValRat barCn := by
                            rw [hlnEq, hlnV, f64ValRat_neg] at hsubLe
                            exact r_tr (r_sub_le (Rat.neg_le_neg hvl) Rat.le_refl) hsubLe
                          have hax : f64ValRat dminB ≤ y := by
                            rcases hdm with h0 | ⟨_, hle⟩
                            · rw [h0]; exact hy
                            · exact hle
                          have hres := hBound (-v - P.lamNeg jF) y hcLe hax hhiNeg
                          rw [hrhoEq, hrhoV] at hres; exact hres
                      · tactic => exact hPinf
                    · tactic => intro h; exact absurd (bv32_eq0_of_cmp (by assumption)) h)
                (fun _ (psiNeg, ()) hNegBd => ?_)
              sym =>
                fsteps
                · tactic => exact hQnan
                · tactic => exact hQnan
                · tactic =>
                    obtain ⟨hpF, hpB⟩ := hPosBd (bv32_ne0_of_cmp (by assumption))
                    obtain ⟨hnF, hnB⟩ := hNegBd (bv32_ne0_of_cmp (by assumption))
                    have hleN : f64ValRat psiNeg ≤ f64ValRat psiPos :=
                      Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hpF hnF).mp (by assumption))
                    refine hQ psiPos (fun _ => ⟨hvloF, hvhiF, fun v z hvl hvh hlo hhi hdm =>
                      pwq_coord_split_dmin P jF v (f64ValRat dminB) (f64ValRat psiPos)
                        (fun z' hz' hdm' hlo' hhi' => hpB v z' hvl hvh hz' hdm' hlo' hhi')
                        (fun y' hy' hdm' hlo' hhi' =>
                          r_tr (hnB v y' hvl hvh hy' hdm' hlo' hhi') hleN) z hlo hhi hdm⟩)
                      (fun hni => by rw [hni] at hpF; exact absurd hpF (by decide))
                · tactic =>
                    obtain ⟨hpF, hpB⟩ := hPosBd (bv32_ne0_of_cmp (by assumption))
                    obtain ⟨hnF, hnB⟩ := hNegBd (bv32_ne0_of_cmp (by assumption))
                    have hleP : f64ValRat psiPos ≤ f64ValRat psiNeg :=
                      Rat.not_lt.mp fun hgt => by
                        have h1 := (fcmpLeaf_eq_rat_gt hpF hnF).mpr hgt
                        have h2 : fcmpLeaf .gt .d psiPos psiNeg = false := by assumption
                        rw [h1] at h2; cases h2
                    refine hQ psiNeg (fun _ => ⟨hvloF, hvhiF, fun v z hvl hvh hlo hhi hdm =>
                      pwq_coord_split_dmin P jF v (f64ValRat dminB) (f64ValRat psiNeg)
                        (fun z' hz' hdm' hlo' hhi' =>
                          r_tr (hpB v z' hvl hvh hz' hdm' hlo' hhi') hleP)
                        (fun y' hy' hdm' hlo' hhi' => hnB v y' hvl hvh hy' hdm' hlo' hhi')
                        z hlo hhi hdm⟩)
                      (fun hni => by rw [hni] at hnF; exact absurd hnF (by decide))
                · tactic =>
                    obtain ⟨hpF, hpB⟩ := hPosBd (bv32_ne0_of_cmp (by assumption))
                    obtain ⟨hdPos, hNoN⟩ := hNoNeg (bv32_eq0_of_cmp (by assumption))
                    refine hQ psiPos (fun _ => ⟨hvloF, hvhiF, fun v z hvl hvh hlo hhi hdm =>
                      pwq_coord_split_dmin P jF v (f64ValRat dminB) (f64ValRat psiPos)
                        (fun z' hz' hdm' hlo' hhi' => hpB v z' hvl hvh hz' hdm' hlo' hhi')
                        (fun y' hy' hdm' hlo' _ => False.elim (by
                          rcases hdm' with h0 | ⟨hynz, hle⟩
                          · exact Rat.not_le.mpr hdPos (h0 ▸ Rat.le_refl)
                          · exact hNoN y' hy' hynz hle hlo')) z hlo hhi hdm⟩)
                      (fun hni => by rw [hni] at hpF; exact absurd hpF (by decide))
                · tactic =>
                    have hpf : hasPos = 0#32 := bv32_eq0_of_cmp (by assumption)
                    have hnt : hasNeg ≠ 0#32 := hSome.resolve_left (fun h => h hpf)
                    obtain ⟨hnF, hnB⟩ := hNegBd hnt
                    obtain ⟨hdPos, hNoP⟩ := hNoPos hpf
                    refine hQ psiNeg (fun _ => ⟨hvloF, hvhiF, fun v z hvl hvh hlo hhi hdm =>
                      pwq_coord_split_dmin P jF v (f64ValRat dminB) (f64ValRat psiNeg)
                        (fun z' hz' hdm' _ hhi' => False.elim (by
                          rcases hdm' with h0 | ⟨hznz, hle⟩
                          · exact Rat.not_le.mpr hdPos (h0 ▸ Rat.le_refl)
                          · exact hNoP z' hz' hznz hle hhi'))
                        (fun y' hy' hdm' hlo' hhi' => hnB v y' hvl hvh hy' hdm' hlo' hhi')
                        z hlo hhi hdm⟩)
                      (fun hni => by rw [hni] at hnF; exact absurd hnF (by decide))

/-! ## 7. Strengthened `iv64` Wrapper WPs for `pwqIv64Specs` -/

public theorem f64_mul_lo_wp_noPInf (Γ : Env) (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64MulLoNoPInfSpec xs m Q X → Func.wp Γ Src.Checker.f64_mul_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ; unfold Func.wp Src.Checker.f64_mul_lo_body
  fsteps_straight; fguard => haF0 _
  · fsteps_straight; fguard => hbF0 _
    · have ha := (f64IsFinite_iff_expMask a).mpr haF0
      have hb := (f64IsFinite_iff_expMask b).mpr hbF0
      fsteps_straight; fguard => haZ _
      · fsteps_straight; have ha0 := (fcmpLeaf_eq_zero_iff ha).mp haZ
        exact hQ 0#64 ⟨fun _ => ⟨ha, hb, by rw [f64ValRat_zero, ha0, Rat.zero_mul]; rfl⟩,
          by decide⟩
      · fsteps_straight; fguard => hbZ _
        · fsteps_straight; have hb0 := (fcmpLeaf_eq_zero_iff hb).mp hbZ
          exact hQ 0#64 ⟨fun _ => ⟨ha, hb, by rw [f64ValRat_zero, hb0, Rat.mul_zero]; rfl⟩,
            by decide⟩
        · fsteps_straight; rename_i r hRel
          refine head_wp_call (vs := (r, ())) rfl (hDn (r, ()) mem _ X ?_)
          unfold f64NextDnSpec; fsteps_straight
          exact hQ (ivNextDn r) ⟨fun hrf => by
            obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
            have hpeq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
            exact ⟨ha, hb, hpeq ▸ ivNextDn_le_of_nearestOrOverflow hno (hpeq ▸ hrf)⟩,
            ivNextDn_ne_pinf r⟩
    · fsteps_straight; exact hQ ivQNaNBits ⟨fun hf => absurd hf (by decide), by decide⟩
  · fsteps_straight; exact hQ ivQNaNBits ⟨fun hf => absurd hf (by decide), by decide⟩
public theorem f64_mul_hi_wp_noNInf (Γ : Env) (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64MulHiNoNInfSpec xs m Q X → Func.wp Γ Src.Checker.f64_mul_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ; unfold Func.wp Src.Checker.f64_mul_hi_body
  fsteps_straight; fguard => haF0 _
  · fsteps_straight; fguard => hbF0 _
    · have ha := (f64IsFinite_iff_expMask a).mpr haF0
      have hb := (f64IsFinite_iff_expMask b).mpr hbF0
      fsteps_straight; fguard => haZ _
      · fsteps_straight; have ha0 := (fcmpLeaf_eq_zero_iff ha).mp haZ
        exact hQ 0#64 ⟨fun _ => ⟨ha, hb, by rw [f64ValRat_zero, ha0, Rat.zero_mul]; rfl⟩,
          by decide⟩
      · fsteps_straight; fguard => hbZ _
        · fsteps_straight; have hb0 := (fcmpLeaf_eq_zero_iff hb).mp hbZ
          exact hQ 0#64 ⟨fun _ => ⟨ha, hb, by rw [f64ValRat_zero, hb0, Rat.mul_zero]; rfl⟩,
            by decide⟩
        · fsteps_straight; rename_i r hRel
          refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
          unfold f64NextUpSpec; fsteps_straight
          exact hQ (ivNextUp r) ⟨fun hrf => by
            obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
            have hpeq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
            exact ⟨ha, hb, hpeq ▸ le_ivNextUp_of_nearestOrOverflow hno (hpeq ▸ hrf)⟩,
            ivNextUp_ne_ninf r⟩
    · fsteps_straight; exact hQ ivQNaNBits ⟨fun hf => absurd hf (by decide), by decide⟩
  · fsteps_straight; exact hQ ivQNaNBits ⟨fun hf => absurd hf (by decide), by decide⟩

public theorem iv_dot_norm_f64_wp_fin_pwq (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) :
    ∀ xs m Q X, pwqIvDotNormF64FinSpec xs m Q X →
      Func.wp Γ Src.Checker.iv_dot_norm_f64_body xs m Q X := by
  rintro ⟨aPtr, bPtr, n, errHi, loPtr, hiPtr, ⟨⟩⟩ mem Q X
    ⟨as, bs, lo0, hi0, R, hm, hAB, hasL, hbsL, hn58, hQ⟩
  by_cases hfin : f64IsFinite errHi = true
  · exact iv_dot_norm_f64_wp Γ hAddHi hSubLo _ mem Q X
      ⟨as, bs, lo0, hi0, R, hm, hAB, hasL, hbsL, hn58,
        fun ok lo' hi' m' hm' hok =>
          hQ ok lo' hi' m' hm' (fun h =>
            let r := hok h
            ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, fun _ => hfin⟩)⟩
  · have hExp : (errHi &&& 0x7FF0000000000000#64) = 0x7FF0000000000000#64 :=
      Classical.byContradiction fun hne => hfin ((f64IsFinite_iff_expMask errHi).mpr hne)
    sym =>
      fsteps_nogrp
      · tactic =>
          have hn0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
          exact hQ true 0#64 0#64 _ (by framecalc) fun _ =>
            ⟨f64IsFinite_zero, f64IsFinite_zero,
              fun i => absurd (Nat.lt_of_lt_of_eq i.isLt hn0) (Nat.not_lt_zero _),
              fun _ => ⟨f64ValRat_zero, f64ValRat_zero⟩,
              fun h1 => by rw [hn0] at h1; exact absurd h1 (Nat.lt_irrefl 0),
              fun h1 => by rw [hn0] at h1; exact absurd h1 (Nat.lt_irrefl 0)⟩
      · fstep
        ftactic =>
          have hJfail : J () mem := by
            apply hJ () mem
            sym => fsteps_nogrp; tactic =>
              exact hQ false ivNInfBits ivPInfBits _
                (by dsimp only [ivNInfBits, ivPInfBits]; framecalc) (fun h => nomatch h)
          clear hJ
          sym => fsteps_nogrp

#assert_std3 pwq1_prob_bytes_size_wp
#assert_std3 pwq1_work_bytes_wp
#assert_std3 pwq1_parse_prob_bytes_wp
#assert_std3 pwq1_validate_prob_wp
#assert_std3 pwq1_point_f_hi_wp
#assert_std3 pwq1_half_conj_hi_wp
#assert_std3 pwq1_coord_conj_hi_wp
#assert_std3 f64_mul_lo_wp_noPInf
#assert_std3 f64_mul_hi_wp_noNInf
#assert_std3 iv_dot_norm_f64_wp_fin_pwq

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Core
