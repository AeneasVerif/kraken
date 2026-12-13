/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.LeafDualMathComp`: Pure Helpers & Outward-Rounding Math (`<= std3`)

Shared pure separation-logic, decoding, counting, and outward-rounding arithmetic bounds for
`LeafPoolComp.lean` and `LeafDualComp.lean` (`<= std3`, zero `sorry`, zero `ac_rfl`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafDualMathComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerCompMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

public section

/-! ## 1. BitVec, List, Decoding, & Memory-Splitting Helpers -/

theorem bv8_zext32_eq_iff (b : BitVec 8) (k : Nat) (hk : k < 256) :
    b.zeroExtend 32 = BitVec.ofNat 32 k ↔ b = BitVec.ofNat 8 k := by
  constructor <;> intro h <;> bv_omega

theorem rangeSum_zero_eq {k : Nat} (f : Fin k → Rat) : rangeSum 0 0 f = 0 := by
  unfold rangeSum; rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]

theorem rangeSum_full_eq {k : Nat} (f : Fin k → Rat) : rangeSum 0 k f = finSum f := by
  unfold rangeSum; exact finSum_congr fun q => by simp [q.isLt]

theorem col_take_len {xWs : List (BitVec 64)} {n p j : Nat}
    (hlen : xWs.length = n * p) (hj : j < p) : ((xWs.drop (j * n)).take n).length = n := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : j * n + n = (j + 1) * n := (Nat.succ_mul j n).symm
  have h2 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.mul_comm n p]; omega

theorem val_zero_of_not_ne {w : BitVec 64}
    (hf : f64IsFinite w = true) (hne : fcmpLeaf .ne .d w 0#64 = false) : f64ValRat w = 0 := by
  have h1 := fcmpLeaf_eq_rat_ne hf f64IsFinite_zero; rw [f64ValRat_zero] at h1
  exact Classical.byContradiction fun h0 => Bool.noConfusion ((h1.mpr h0).symm.trans hne)

theorem fcmpLe_zero_of_loSat {loBit : BitVec 64} {loOpt : Option Rat}
    (hdec : decodeLoBound loBit = some loOpt) (hsat : loSat loOpt 0) :
    fcmpLeaf .le .d loBit 0#64 = true := by
  unfold decodeLoBound at hdec; by_cases hf : f64IsFinite loBit = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec; rw [← hdec] at hsat
    exact (fcmpLeaf_eq_rat_le hf f64IsFinite_zero).mpr (by rw [f64ValRat_zero]; exact hsat)
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    by_cases hni : (loBit == 0xFFF0000000000000#64) = true
    · rw [beq_iff_eq.mp hni]; decide
    · simp [hni] at hdec

theorem fcmpLe_zero_of_hiSat {hiBit : BitVec 64} {hiOpt : Option Rat}
    (hdec : decodeHiBound hiBit = some hiOpt) (hsat : hiSat hiOpt 0) :
    fcmpLeaf .le .d 0#64 hiBit = true := by
  unfold decodeHiBound at hdec; by_cases hf : f64IsFinite hiBit = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec; rw [← hdec] at hsat
    exact (fcmpLeaf_eq_rat_le f64IsFinite_zero hf).mpr (by rw [f64ValRat_zero]; exact hsat)
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    by_cases hpi : (hiBit == 0x7FF0000000000000#64) = true
    · rw [beq_iff_eq.mp hpi]; decide
    · simp [hpi] at hdec

theorem bwenCertOutMem_split_tmp (p : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem p s =
      (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
        (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
         array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords
  rw [array64_split_at p _ 4 (by simp), array64_split_add p _ 4 2 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
      ((cell64 (p + 32#64) s.tmp_lo ⋆ (cell64 (p + 32#64 + 8#64) s.tmp_hi ⋆ emp)) ⋆
       array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  rw [show p + 32#64 + 8#64 = p + 40#64 by bv_omega, sep_emp]; sep_perm

theorem cardStateMem_split_cert (stPtr : BitVec 64) (st : BwenL0CardStateStruct) :
    BwenL0CardStateMem stPtr st =
      (BwenCertOutMem stPtr st.cert ⋆
        array64 (stPtr + 72#64)
          [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
           st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK, st.poolM,
           st.poolLen, st.minDLo, st.nodesExplored]) := by
  unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutMem
  rw [array64_split_at stPtr _ 9 (by simp), List.take_left' (by rfl), List.drop_left' (by rfl)]

theorem dot_eq_prob_y {n : Nat} {yWs thetaWs : List (BitVec 64)} {y : RVec n}
    (hn : ∀ i : Fin n, f64ValRat (yWs.getD i.val 0#64) = y i) {n' : Nat} (heq : n' = n) :
    dot (fun i : Fin n' => f64ValRat (yWs.getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      dot y (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; unfold dot; exact finSum_congr fun i => by dsimp only; rw [hn i]

theorem normSq_congr_dim {n n' : Nat} (heq : n' = n) (thetaWs : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; rfl

theorem dot_col_eq_xtVec {P : UnifiedProb} {xWs thetaWs : List (BitVec 64)}
    {j : Fin P.p} {n' : Nat} (heq : n' = P.n)
    (hx : ∀ i : Fin P.n, f64ValRat (xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j) :
    dot (fun i : Fin n' => f64ValRat (((xWs.drop (j.val * P.n)).take P.n).getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
    P.xtVec (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) j := by
  subst heq; unfold dot UnifiedProb.xtVec UnifiedProb.col
  refine finSum_congr fun i => ?_; dsimp only
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, i.isLt, ↓reduceIte]
  rw [← List.getD_eq_getElem?_getD, hx i]

theorem finCount_range_step {p : Nat} (f : Fin p → Bool) {j : Nat} (hj : j < p) :
    finCount (fun k : Fin p => (decide (k.val < j + 1)) && f k) =
      finCount (fun k : Fin p => (decide (k.val < j)) && f k) + (if f ⟨j, hj⟩ then 1 else 0) := by
  have hdisj : ∀ k : Fin p, ((decide (k.val < j)) && f k) = true →
      ((decide (k.val = j)) && f k) = false := fun k hk => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; simp [show k.val ≠ j by omega]
  have hOr : finCount (fun k : Fin p => (decide (k.val < j + 1)) && f k) =
      finCount (fun k : Fin p => ((decide (k.val < j)) && f k) || ((decide (k.val = j)) && f k)) :=
    finCount_congr fun k => by
      by_cases h1 : k.val < j
      · simp [h1, show k.val < j + 1 by omega, show k.val ≠ j by omega]
      · by_cases h2 : k.val = j
        · simp [h2]
        · simp only [h1, h2, show ¬(k.val < j + 1) by omega, decide_false, Bool.false_and,
            Bool.false_or]
  have hSingle : finCount (fun k : Fin p => (decide (k.val = j)) && f k) =
      if f ⟨j, hj⟩ then 1 else 0 := by
    have hc : finCount (fun k : Fin p => (decide (k.val = j)) && f k) =
        finCount (fun k : Fin p => if k = ⟨j, hj⟩ then f ⟨j, hj⟩ else false) :=
      finCount_congr fun k => by
        by_cases hkj : k = ⟨j, hj⟩
        · subst hkj; simp
        · simp [hkj, show k.val ≠ j from fun h => hkj (Fin.ext h)]
    rw [hc]; have hu := finCount_update (fun (_ : Fin p) => false) ⟨j, hj⟩ (f ⟨j, hj⟩)
    rw [finCount_false] at hu; simp only [Bool.false_eq_true, ↓reduceIte] at hu; omega
  rw [hOr, finCount_add_disjoint _ _ hdisj, hSingle]

theorem finCount_range_zero {p : Nat} (f : Fin p → Bool) :
    finCount (fun k : Fin p => (decide (k.val < 0)) && f k) = 0 := by
  rw [finCount_congr (g := fun _ => false) (fun _ => by simp)]; exact finCount_false

theorem finCount_range_full {p : Nat} (f : Fin p → Bool) :
    finCount (fun k : Fin p => (decide (k.val < p)) && f k) = finCount f :=
  finCount_congr fun k => by simp [k.isLt]

/-! ## 2. Pure Outward-Rounding Arithmetic Bounds -/

theorem regime_δ_conj_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ R.δ_conj := by
  have hdvNN : 0 ≤ R.δ_dual_v := by
    unfold BwenBoxRegime.δ_dual_v
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 64) (Rat.natCast_nonneg (a := n)))
      (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos)) R.hMX) R.M_rHat_nonneg
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 128) (Rat.natCast_nonneg (a := n)))
      (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos))
      (by have hmx := R.hMX; have hmr := R.M_rHat_nonneg; grind : 0 ≤ R.M_X + R.M_rHat + 1))
      (Rat.le_of_lt (pow2Z_pos (-537)))
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 64)
      (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt eta64_pos)
    grind
  unfold BwenBoxRegime.δ_conj
  have h1 := Rat.mul_nonneg (by have hb := R.hMβ; grind : 0 ≤ 4 * R.M_β) hdvNN
  have h2 := Rat.mul_nonneg (by have hu := u64_pos; grind : 0 ≤ 128 * u64)
    (by have h1' := Rat.mul_nonneg R.hMβ
          (by have hd := R.M_dual_v_nonneg; have hl := R.hMlam; grind : 0 ≤ R.M_dual_v + R.M_lam)
        have h2' := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β)
        grind : 0 ≤ R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β)
  have h3 := Rat.mul_nonneg (by have hb := R.hMβ; have hr := R.hMρ; grind :
    0 ≤ 128 * (R.M_β + R.M_ρ + 1)) (Rat.le_of_lt eta64_pos)
  have h4 := Rat.mul_nonneg (by decide : (0 : Rat) ≤ 128) (Rat.le_of_lt (pow2Z_pos (-870)))
  grind

theorem bwen_obj_le_Mfit_Mreg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) : 0 ≤ B.obj β ∧ B.obj β ≤ R.M_fit + R.M_reg := by
  have hHalfNN : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
  have hfitNN : 0 ≤ (1 / 2 : Rat) * normSq (B.res β) := Rat.mul_nonneg hHalfNN (normSq_nonneg _)
  have hfitUb : normSq (B.res β) ≤ R.M_fit := by
    unfold normSq BwenBoxRegime.M_fit; rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq R.M_r, ite_eq_left R.M_r_nonneg]; exact (regime_res_abs_le_Mr R hβ i).2
  have hregNN : 0 ≤ finSum (fun j => B.penCoord j (β j)) :=
    finSum_nonneg fun j => by
      unfold BwenProblem.penCoord ratPosPart ratNegPart
      have hp : 0 ≤ B.lamPos j * (if 0 ≤ β j then β j else 0) :=
        Rat.mul_nonneg (R.hlamNN j).1 (by split; assumption; exact Rat.le_refl)
      have hn : 0 ≤ B.lamNeg j * (if β j ≤ 0 then -β j else 0) :=
        Rat.mul_nonneg (R.hlamNN j).2 (by split; grind; exact Rat.le_refl)
      have hrho0 : 0 ≤ B.rho j := Rat.le_trans R.hρMinNN (R.hrhoLo j)
      have h2 := Rat.mul_nonneg (rat_div_nonneg hrho0 (by decide : (0 : Rat) < 2))
        (ratSq_nonneg (β j))
      grind
  have hregUb : finSum (fun j => B.penCoord j (β j)) ≤ R.M_reg := by
    unfold BwenBoxRegime.M_reg; rw [← finSum_const (n := p)]
    refine finSum_le fun j => ?_
    unfold BwenProblem.penCoord ratPosPart ratNegPart
    have hβj : (β j).abs ≤ R.M_β := by
      have ⟨hloB, hhiB⟩ := R.hbox j; have ⟨hlo, hhi⟩ := hβ j
      rw [rat_abs_le_iff] at hloB hhiB ⊢; grind
    have h1 : B.lamPos j * (if 0 ≤ β j then β j else 0) +
        B.lamNeg j * (if β j ≤ 0 then -β j else 0) ≤ R.M_lam * R.M_β := by
      by_cases hpos : 0 ≤ β j
      · have hle : β j ≤ R.M_β := by rw [rat_abs_eq (β j), ite_eq_left hpos] at hβj; exact hβj
        have ha := rat_mul_le_mul (R.hlamNN j).1 hpos (R.hlam j).1 hle
        by_cases hle0 : β j ≤ 0
        · have hz : β j = 0 := by grind
          have hnn := Rat.mul_nonneg R.hMlam R.hMβ; simp [hz]; grind
        · simp [hpos, hle0]; grind
      · have hle0 : β j ≤ 0 := by grind
        have hle : -β j ≤ R.M_β := by rw [rat_abs_eq (β j), ite_eq_right hpos] at hβj; exact hβj
        have hb := rat_mul_le_mul (R.hlamNN j).2 (by grind) (R.hlam j).2 hle
        simp [hpos, hle0]; grind
    have h2 : (B.rho j / 2) * ratSq (β j) ≤ R.M_ρ * ratSq R.M_β := by
      have hrho0 : 0 ≤ B.rho j := Rat.le_trans R.hρMinNN (R.hrhoLo j)
      have hsq : ratSq (β j) ≤ ratSq R.M_β :=
        rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq R.M_β, ite_eq_left R.hMβ]; exact hβj)
      have hr := rat_mul_le_mul hrho0 (ratSq_nonneg _) (R.hrhoHi j) hsq
      have hnn := Rat.mul_nonneg hrho0 (ratSq_nonneg (β j))
      have hhalf : B.rho j / 2 * ratSq (β j) = (B.rho j * ratSq (β j)) / 2 := by grind
      rw [hhalf]; grind
    grind
  unfold BwenProblem.obj; have hns := normSq_nonneg (B.res β); grind

theorem regime_primal_pow2 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200) :
    let M_l0 := (p : Rat) * M_lam0
    let lam0Err := (p : Rat) * (8 * u64 * M_l0 + 8 * eta64)
    8 * (p : Rat) * u64 ≤ 1 / 4 ∧ M_l0 ≤ pow2Z 220 ∧ lam0Err ≤ pow2Z 220 ∧
    R.M_fit ≤ pow2Z 862 ∧ R.M_reg ≤ pow2Z 622 ∧ R.E_primal_hi ≤ pow2Z 864 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr R.hDims.2.1
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr R.hDims.2.2.2
  have h8pu : 8 * (p : Rat) * u64 ≤ 1 / 4 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by unfold u64; rw [← pow2Z_add]; rfl
    have h8 : 8 * pow2Z (-33) = pow2Z (-30) := by
      rw [show (-30 : Int) = ((3 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 3]; grind
    have hle := pow2Z_le_of_le (show (-30 : Int) ≤ -2 by omega)
    have h4 : pow2Z (-2) = (1 : Rat) / 4 := by
      rw [show (-2 : Int) = -(2 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 2]; grind
    have hm8 : 8 * (p : Rat) * u64 ≤ 8 * (pow2Z ((20 : Nat) : Int) * u64) := by grind
    grind
  have hMl0 : (p : Rat) * M_lam0 ≤ pow2Z 220 := by
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := p)) hMl0NN hp20 hMl0200
    rwa [← pow2Z_add] at hm
  have hlamE : (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤ pow2Z 220 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right h8pu
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hMl0NN)
    have h2 : 8 * (p : Rat) * eta64 ≤ pow2Z 219 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
        unfold eta64; rw [← pow2Z_add]; rfl
      have h8 : 8 * pow2Z (-1055) = pow2Z (-1052) := by
        rw [show (-1052 : Int) = ((3 : Nat) : Int) + (-1055) by omega, pow2Z_add, pow2Z_ofNat_eq 3]
        grind
      have hle := pow2Z_le_of_le (show (-1052 : Int) ≤ 219 by omega); grind
    have h220 : pow2Z 220 = 2 * pow2Z 219 := pow2Z_add_one 219
    have hp219 := pow2Z_pos 219; grind
  have hMr421 : R.M_r ≤ pow2Z 421 := by
    have hXB : R.M_X * R.M_β ≤ pow2Z 400 := by
      have hm := rat_mul_le_mul R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1
      rwa [← pow2Z_add] at hm
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg R.hMX R.hMβ) hp20 hXB
    rw [← pow2Z_add] at hm
    have h1 : pow2Z 200 ≤ pow2Z 420 := pow2Z_le_of_le (by omega)
    have h421 : pow2Z 421 = 2 * pow2Z 420 := pow2Z_add_one 420
    unfold BwenBoxRegime.M_r; have hmy := R.hNoOverflow.2.1; grind
  have hMfit : R.M_fit ≤ pow2Z 862 := by
    have hsq : ratSq R.M_r ≤ pow2Z 842 := by
      have hm := rat_mul_le_mul R.M_r_nonneg R.M_r_nonneg hMr421 hMr421; rwa [← pow2Z_add] at hm
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_r) hn20 hsq
    rwa [← pow2Z_add] at hm
  have hMreg : R.M_reg ≤ pow2Z 622 := by
    have h1 : R.M_lam * R.M_β ≤ pow2Z 400 := by
      have hm := rat_mul_le_mul R.hMlam R.hMβ R.hNoOverflow.2.2.2.1 R.hNoOverflow.2.2.1
      rwa [← pow2Z_add] at hm
    have h2 : R.M_ρ * ratSq R.M_β ≤ pow2Z 600 := by
      have hsq : ratSq R.M_β ≤ pow2Z 400 := by
        have hm := rat_mul_le_mul R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1
        rwa [← pow2Z_add] at hm
      have hm := rat_mul_le_mul R.hMρ (ratSq_nonneg R.M_β) R.hNoOverflow.2.2.2.2.1 hsq
      rwa [← pow2Z_add] at hm
    have h400 : pow2Z 400 ≤ pow2Z 600 := pow2Z_le_of_le (by omega)
    have h601 : pow2Z 601 = 2 * pow2Z 600 := pow2Z_add_one 600
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := p))
      (by have ha := Rat.mul_nonneg R.hMlam R.hMβ
          have hb := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β)
          grind : 0 ≤ R.M_lam * R.M_β + R.M_ρ * ratSq R.M_β)
      hp20 (by grind : R.M_lam * R.M_β + R.M_ρ * ratSq R.M_β ≤ pow2Z 601)
    rw [← pow2Z_add] at hm; exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
  have hEp : R.E_primal_hi ≤ pow2Z 864 := by
    have hnp : 512 * ((n : Rat) + (p : Rat) + 1) * u64 ≤ 1 := by
      have h1 : (n : Rat) + (p : Rat) + 1 ≤ pow2Z 22 := by
        have h20 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have h21 : pow2Z 21 = 2 * pow2Z 20 := pow2Z_add_one 20
        have h22 : pow2Z 22 = 2 * pow2Z 21 := pow2Z_add_one 21; grind
      have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos)
      have hpow : pow2Z 22 * u64 = pow2Z (-31) := by unfold u64; rw [← pow2Z_add]; rfl
      have h512 : 512 * pow2Z (-31) = pow2Z (-22) := by
        rw [show (-22 : Int) = ((9 : Nat) : Int) + (-31) by omega, pow2Z_add, pow2Z_ofNat_eq 9]
        grind
      have hle := pow2Z_le_of_le (show (-22 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
    have hterm1 := Rat.mul_le_mul_of_nonneg_right hnp (by
      have ha := R.M_fit_nonneg; have hb := R.M_reg_nonneg; grind : 0 ≤ R.M_fit + R.M_reg)
    have hterm2 : 512 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
        (R.M_r + R.M_ρ + 1) * eta64 ≤ pow2Z 862 := by
      have hnp2 : (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1 ≤ pow2Z 42 := by
        have hnp40 : (n : Rat) * (p : Rat) ≤ pow2Z 40 := by
          have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p))
            hn20 hp20
          rwa [← pow2Z_add] at hm
        have h20 : pow2Z 20 ≤ pow2Z 40 := pow2Z_le_of_le (by omega)
        have h1 : (1 : Rat) ≤ pow2Z 40 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have h41 : pow2Z 41 = 2 * pow2Z 40 := pow2Z_add_one 40
        have h42 : pow2Z 42 = 2 * pow2Z 41 := pow2Z_add_one 41; grind
      have hrr : R.M_r + R.M_ρ + 1 ≤ pow2Z 423 := by
        have h200 : pow2Z 200 ≤ pow2Z 421 := pow2Z_le_of_le (by omega)
        have h1 : (1 : Rat) ≤ pow2Z 421 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have h422 : pow2Z 422 = 2 * pow2Z 421 := pow2Z_add_one 421
        have h423 : pow2Z 423 = 2 * pow2Z 422 := pow2Z_add_one 422
        have hmr := R.hNoOverflow.2.2.2.2.1; grind
      have hnpNN : 0 ≤ (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1 := by
        have ha : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
        have hb : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
        have hc := Rat.mul_nonneg ha hb; grind
      have hrrNN : 0 ≤ R.M_r + R.M_ρ + 1 := by have ha := R.M_r_nonneg; have hb := R.hMρ; grind
      have hpr := rat_mul_le_mul hnpNN hrrNN hnp2 hrr
      rw [← pow2Z_add] at hpr
      have hm := Rat.mul_le_mul_of_nonneg_right hpr (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z 465 * eta64 = pow2Z (-610) := by unfold eta64; rw [← pow2Z_add]; rfl
      have h512 : 512 * pow2Z (-610) = pow2Z (-601) := by
        rw [show (-601 : Int) = ((9 : Nat) : Int) + (-610) by omega, pow2Z_add, pow2Z_ofNat_eq 9]
        grind
      have hle := pow2Z_le_of_le (show (-601 : Int) ≤ 862 by omega); grind
    have h622 : pow2Z 622 ≤ pow2Z 862 := pow2Z_le_of_le (by omega)
    have h863 : pow2Z 863 = 2 * pow2Z 862 := pow2Z_add_one 862
    have h864 : pow2Z 864 = 2 * pow2Z 863 := pow2Z_add_one 863
    unfold BwenBoxRegime.E_primal_hi; have hp862 := pow2Z_pos 862; grind
  exact ⟨h8pu, hMl0, hlamE, hMfit, hMreg, hEp⟩

theorem lam0_sum_hi_step {p j : Nat} {M_lam0 : Rat} {f : Fin p → Rat}
    {acc lW : BitVec 64} (hj : j < p) (h8pu : 8 * (p : Rat) * u64 ≤ 1 / 4)
    (hMl0NN : 0 ≤ M_lam0) (hMl0220 : (p : Rat) * M_lam0 ≤ pow2Z 220)
    (hfNN : ∀ k : Fin p, 0 ≤ f k ∧ f k ≤ M_lam0) (hlV : f64ValRat lW = f ⟨j, hj⟩)
    (hLo : rangeSum 0 j f ≤ f64ValRat acc)
    (hHi : f64ValRat acc ≤ rangeSum 0 j f +
      (j : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) :
    (f64ValRat acc + f64ValRat lW).abs ≤ pow2Z 950 ∧
    ∀ acc' : BitVec 64,
      f64ValRat acc + f64ValRat lW ≤ f64ValRat acc' →
      f64ValRat acc' ≤ f64ValRat acc + f64ValRat lW +
        4 * u64 * (f64ValRat acc + f64ValRat lW).abs + 4 * eta64 →
      rangeSum 0 (j + 1) f ≤ f64ValRat acc' ∧
      f64ValRat acc' ≤ rangeSum 0 (j + 1) f +
        ((j + 1 : Nat) : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) := by
  have hStep := rangeSum_step (p := p) (f := f) (Nat.zero_le j) hj
  have hSnn : 0 ≤ rangeSum 0 j f := by
    unfold rangeSum; exact finSum_nonneg fun k => by split; exact (hfNN k).1; exact Rat.le_refl
  have hS1Le : rangeSum 0 (j + 1) f ≤ (p : Rat) * M_lam0 := by
    rw [← finSum_const (n := p)]; unfold rangeSum
    exact finSum_le fun k => by split; exact (hfNN k).2; exact hMl0NN
  have hMl0pNN : 0 ≤ (p : Rat) * M_lam0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hMl0NN
  have hjLeP : (j : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hErrLe : (j : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤
      (p : Rat) * M_lam0 + 8 * (p : Rat) * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hjLeP
      (by have ha := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMl0pNN; have hb := eta64_pos; grind :
        0 ≤ 8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)
    have h2 := Rat.mul_le_mul_of_nonneg_right h8pu hMl0pNN; grind
  have hsumNN : 0 ≤ f64ValRat acc + f64ValRat lW := by have hf := (hfNN ⟨j, hj⟩).1; grind
  have hsumUb : f64ValRat acc + f64ValRat lW ≤
      2 * ((p : Rat) * M_lam0) + 8 * (p : Rat) * eta64 := by
    grind
  have h8pe : 8 * (p : Rat) * eta64 ≤ 1 := by
    have heu : eta64 ≤ u64 := by unfold eta64 u64; exact pow2Z_le_of_le (by omega)
    have hm := Rat.mul_le_mul_of_nonneg_left heu
      (by have hp : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg; grind : 0 ≤ 8 * (p : Rat))
    grind
  have h950 : (f64ValRat acc + f64ValRat lW).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left hsumNN]
    have h220 : pow2Z 220 ≤ pow2Z 948 := pow2Z_le_of_le (by omega)
    have h1 : (1 : Rat) ≤ pow2Z 948 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h949 : pow2Z 949 = 2 * pow2Z 948 := pow2Z_add_one 948
    have h950' : pow2Z 950 = 2 * pow2Z 949 := pow2Z_add_one 949
    have hp948 := pow2Z_pos 948; grind
  refine ⟨h950, fun acc' hGe hLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left hsumNN] at hLe
  have h4u := Rat.mul_le_mul_of_nonneg_left hsumUb (by have hu := u64_pos; grind : 0 ≤ 4 * u64)
  have h4u8 : 4 * u64 * (8 * (p : Rat) * eta64) ≤ 4 * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h8pu (by have he := eta64_pos; grind : 0 ≤ 4 * eta64)
    have heq : 4 * u64 * (8 * (p : Rat) * eta64) = (8 * (p : Rat) * u64) * (4 * eta64) := by grind
    have hq : (1 / 4 : Rat) * (4 * eta64) = eta64 := by grind
    have he := eta64_pos; grind
  have heq : 4 * u64 * (2 * ((p : Rat) * M_lam0)) = 8 * u64 * ((p : Rat) * M_lam0) := by grind
  rw [hStep, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind

theorem lam0_sum_lo_step {p j : Nat} {M_lam0 : Rat} {f : Fin p → Rat}
    {acc lW : BitVec 64} (hj : j < p) (h8pu : 8 * (p : Rat) * u64 ≤ 1 / 4)
    (hMl0NN : 0 ≤ M_lam0) (hMl0220 : (p : Rat) * M_lam0 ≤ pow2Z 220)
    (hfNN : ∀ k : Fin p, 0 ≤ f k ∧ f k ≤ M_lam0) (hlV : f64ValRat lW = f ⟨j, hj⟩)
    (hHi : f64ValRat acc ≤ rangeSum 0 j f)
    (hLo : rangeSum 0 j f - (j : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤
      f64ValRat acc) :
    (f64ValRat acc + f64ValRat lW).abs ≤ pow2Z 950 ∧
    ∀ acc' : BitVec 64,
      f64ValRat acc + f64ValRat lW - 4 * u64 * (f64ValRat acc + f64ValRat lW).abs - 4 * eta64 ≤
        f64ValRat acc' →
      f64ValRat acc' ≤ f64ValRat acc + f64ValRat lW →
      f64ValRat acc' ≤ rangeSum 0 (j + 1) f ∧
      rangeSum 0 (j + 1) f -
        ((j + 1 : Nat) : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat acc' := by
  have hStep := rangeSum_step (p := p) (f := f) (Nat.zero_le j) hj
  have hS1NN : 0 ≤ rangeSum 0 (j + 1) f := by
    unfold rangeSum; exact finSum_nonneg fun k => by split; exact (hfNN k).1; exact Rat.le_refl
  have hS1Le : rangeSum 0 (j + 1) f ≤ (p : Rat) * M_lam0 := by
    rw [← finSum_const (n := p)]; unfold rangeSum
    exact finSum_le fun k => by split; exact (hfNN k).2; exact hMl0NN
  have hMl0pNN : 0 ≤ (p : Rat) * M_lam0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hMl0NN
  have hjLeP : (j : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hErrLe : (j : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤
      (p : Rat) * M_lam0 + 8 * (p : Rat) * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hjLeP
      (by have ha := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMl0pNN; have hb := eta64_pos; grind :
        0 ≤ 8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)
    have h2 := Rat.mul_le_mul_of_nonneg_right h8pu hMl0pNN; grind
  have hAbsUb : (f64ValRat acc + f64ValRat lW).abs ≤
      2 * ((p : Rat) * M_lam0) + 8 * (p : Rat) * eta64 := by
    rw [rat_abs_le_iff]
    have hpe := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos); grind
  have h8pe : 8 * (p : Rat) * eta64 ≤ 1 := by
    have heu : eta64 ≤ u64 := by unfold eta64 u64; exact pow2Z_le_of_le (by omega)
    have hm := Rat.mul_le_mul_of_nonneg_left heu
      (by have hp : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg; grind : 0 ≤ 8 * (p : Rat))
    grind
  have h950 : (f64ValRat acc + f64ValRat lW).abs ≤ pow2Z 950 := by
    have h220 : pow2Z 220 ≤ pow2Z 948 := pow2Z_le_of_le (by omega)
    have h1 : (1 : Rat) ≤ pow2Z 948 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h949 : pow2Z 949 = 2 * pow2Z 948 := pow2Z_add_one 948
    have h950' : pow2Z 950 = 2 * pow2Z 949 := pow2Z_add_one 949
    have hp948 := pow2Z_pos 948; grind
  refine ⟨h950, fun acc' hGe hLe => ?_⟩
  have h4u := Rat.mul_le_mul_of_nonneg_left hAbsUb (by have hu := u64_pos; grind : 0 ≤ 4 * u64)
  have h4u8 : 4 * u64 * (8 * (p : Rat) * eta64) ≤ 4 * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h8pu (by have he := eta64_pos; grind : 0 ≤ 4 * eta64)
    have heq : 4 * u64 * (8 * (p : Rat) * eta64) = (8 * (p : Rat) * u64) * (4 * eta64) := by grind
    have hq : (1 / 4 : Rat) * (4 * eta64) = eta64 := by grind
    have he := eta64_pos; grind
  have heq : 4 * u64 * (2 * ((p : Rat) * M_lam0)) = 8 * u64 * ((p : Rat) * M_lam0) := by grind
  rw [hStep, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind

theorem leaf_conjCoord_eq {n p : Nat} (Pl0 : L0BwenProb n p) (a : Fin p → NodeState)
    (j : Fin p) (v : Rat) :
    (leafBwenProb Pl0 a).conjCoord j v =
      if a j = .fixed0 then 0 else Pl0.conjCoord j v := by
  by_cases hf0 : a j = .fixed0
  · simp only [hf0, ↓reduceIte]
    have hp0 : (leafBwenProb Pl0 a).penCoord j 0 = 0 := by
      unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq; dsimp only [leafBwenProb]
      simp; grind
    have hcl : ∀ x : Rat, ratClamp 0 0 x = 0 := fun x => by
      unfold ratClamp; by_cases h1 : x < 0
      · simp [h1]
      · by_cases h2 : 0 < x <;> simp [h1, h2]; grind
    unfold BwenProblem.conjCoord
    have hlo0 : (leafBwenProb Pl0 a).lo j = 0 := by dsimp only [leafBwenProb]; simp [hf0]
    have hhi0 : (leafBwenProb Pl0 a).hi j = 0 := by dsimp only [leafBwenProb]; simp [hf0]
    rw [hlo0, hhi0]; split
    · rw [hcl]; dsimp only; rw [hp0]; grind
    · rw [hp0]; simp; grind
  · simp only [hf0, ↓reduceIte]; unfold BwenProblem.conjCoord BwenProblem.penCoord
    dsimp only [leafBwenProb]; simp only [hf0, ↓reduceIte]

private theorem l0LeafHalfConjErr_nonneg' {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) : 0 ≤ l0LeafHalfConjErr R := by
  unfold l0LeafHalfConjErr; dsimp only
  have hnNN : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hMv : 0 ≤ (n : Rat) * R.M_X * l0LeafMrHat R :=
    Rat.mul_nonneg (Rat.mul_nonneg hnNN R.hMX) (l0LeafMrHat_nonneg R)
  have hδv : 0 ≤ l0LeafDualDotErr R := by
    unfold l0LeafDualDotErr
    exact Rat.mul_nonneg hnNN (by have ha := Rat.mul_nonneg (by grind : 0 ≤ 20 * u64) hMv; grind)
  have hδbar : 0 ≤ l0LeafDualDotErr R + 4 * u64 * ((n : Rat) * R.M_X * l0LeafMrHat R +
      l0LeafDualDotErr R + R.M_lam) + 4 * eta64 := by
    have ha := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64)
      (by have hl := R.hMlam; grind : 0 ≤ (n : Rat) * R.M_X * l0LeafMrHat R +
        l0LeafDualDotErr R + R.M_lam)
    grind
  have hMbar : 0 ≤ (n : Rat) * R.M_X * l0LeafMrHat R + l0LeafDualDotErr R + R.M_lam +
      (l0LeafDualDotErr R + 4 * u64 * ((n : Rat) * R.M_X * l0LeafMrHat R +
        l0LeafDualDotErr R + R.M_lam) + 4 * eta64) := by have hl := R.hMlam; grind
  have hbdy : 0 ≤ ratSq (4 * u64 * (R.M_ρ * R.M_β) + 4 * eta64) / (2 * R.ρMin) :=
    rat_div_nonneg (ratSq_nonneg _) (by grind)
  have hMlin : 0 ≤ ((n : Rat) * R.M_X * l0LeafMrHat R + l0LeafDualDotErr R + R.M_lam +
      (l0LeafDualDotErr R + 4 * u64 * ((n : Rat) * R.M_X * l0LeafMrHat R +
        l0LeafDualDotErr R + R.M_lam) + 4 * eta64)) * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β := by
    have ha := Rat.mul_nonneg hMbar R.hMβ
    have hhalf : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
    have hb := Rat.mul_nonneg (Rat.mul_nonneg hhalf R.hMρ) (ratSq_nonneg R.M_β)
    grind
  have hend : 0 ≤ 32 * u64 * (((n : Rat) * R.M_X * l0LeafMrHat R + l0LeafDualDotErr R + R.M_lam +
      (l0LeafDualDotErr R + 4 * u64 * ((n : Rat) * R.M_X * l0LeafMrHat R +
        l0LeafDualDotErr R + R.M_lam) + 4 * eta64)) * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β) +
      (32 + 4 * R.M_ρ) * eta64 := by
    have ha := Rat.mul_nonneg (by grind : 0 ≤ 32 * u64) hMlin
    have hb := Rat.mul_nonneg (by have hr := R.hMρ; grind : 0 ≤ 32 + 4 * R.M_ρ) heNN
    grind
  have hMint : 0 ≤ ratSq (R.M_ρ * R.M_β + 4 * u64 * (R.M_ρ * R.M_β) + 4 * eta64) / R.ρMin :=
    rat_div_nonneg (ratSq_nonneg _) hρPos
  have hint : 0 ≤ 32 * u64 * (ratSq (R.M_ρ * R.M_β + 4 * u64 * (R.M_ρ * R.M_β) + 4 * eta64) /
      R.ρMin) + (32 + 4 / R.ρMin) * eta64 := by
    have ha := Rat.mul_nonneg (by grind : 0 ≤ 32 * u64) hMint
    have hb := Rat.mul_nonneg
      (by have hd := rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρPos; grind : 0 ≤ 32 + 4 / R.ρMin)
      heNN
    grind
  have h1 := Rat.mul_nonneg R.hMβ hδbar
  grind

private theorem leaf_dual_fp_err_lam0_lb {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0) :
    let M_l0 := (p : Rat) * M_lam0
    let lam0Err := (p : Rat) * (8 * u64 * M_l0 + 8 * eta64)
    lam0Err + 4 * u64 * (M_l0 + lam0Err) ≤ l0LeafDualFpErr R M_lam0 := by
  unfold l0LeafDualFpErr; dsimp only
  let M_rh := l0LeafMrHat R
  let M_yt := (n : Rat) * R.M_y * M_rh
  let ytErr := (n : Rat) * (20 * u64 * M_yt + 20 * eta64)
  let M_tt := (n : Rat) * ratSq M_rh
  let ttErr := (n : Rat) * (20 * u64 * M_tt + 20 * eta64)
  let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
  let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
  let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
  let M_l0s := (p : Rat) * M_lam0
  let lam0Err := (p : Rat) * (8 * u64 * M_l0s + 8 * eta64)
  let M_v := (n : Rat) * R.M_X * M_rh
  let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
    ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin + l0LeafHalfConjErr R
  let conjErr := (p : Rat) * (l0LeafHalfConjErr R + 8 * u64 * ((p : Rat) * M_cj1) + 8 * eta64)
  let M_base := M_df + dualFitErr + M_l0s + lam0Err
  let baseErr := dualFitErr + lam0Err + 4 * u64 * M_base + 4 * eta64
  change lam0Err + 4 * u64 * (M_l0s + lam0Err) ≤
    baseErr + conjErr + 4 * u64 * (M_base + baseErr + (p : Rat) * M_cj1 + conjErr) + 4 * eta64
  have hnNN : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have hpNN : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hMrh : 0 ≤ M_rh := l0LeafMrHat_nonneg R
  have hMyt : 0 ≤ M_yt := Rat.mul_nonneg (Rat.mul_nonneg hnNN R.hMy) hMrh
  have hMtt : 0 ≤ M_tt := Rat.mul_nonneg hnNN (ratSq_nonneg _)
  have hytE : 0 ≤ ytErr :=
    Rat.mul_nonneg hnNN (by have ha := Rat.mul_nonneg (by grind : 0 ≤ 20 * u64) hMyt; grind)
  have httE : 0 ≤ ttErr :=
    Rat.mul_nonneg hnNN (by have ha := Rat.mul_nonneg (by grind : 0 ≤ 20 * u64) hMtt; grind)
  have hhtE : 0 ≤ halfTtErr := by
    have ha := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64) (by grind : 0 ≤ (1 / 2) * (M_tt + ttErr))
    grind
  have hMdf : 0 ≤ M_df := by grind
  have hdfE : 0 ≤ dualFitErr := by have ha := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64) hMdf; grind
  have hhc : 0 ≤ l0LeafHalfConjErr R := l0LeafHalfConjErr_nonneg' R hρPos
  have hMv : 0 ≤ M_v := Rat.mul_nonneg (Rat.mul_nonneg hnNN R.hMX) hMrh
  have hdotE : 0 ≤ l0LeafDualDotErr R := by
    unfold l0LeafDualDotErr; exact Rat.mul_nonneg hnNN
      (by have ha := Rat.mul_nonneg (by grind : 0 ≤ 20 * u64) hMv; grind)
  have hMcj1 : 0 ≤ M_cj1 := by
    have ha := Rat.mul_nonneg
      (by have hl := R.hMlam; grind : 0 ≤ M_v + l0LeafDualDotErr R + R.M_lam) R.hMβ
    have hb := rat_div_nonneg (ratSq_nonneg (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64))
      hρPos; grind
  have hconjE : 0 ≤ conjErr :=
    Rat.mul_nonneg hpNN
      (by have ha := Rat.mul_nonneg (by grind : 0 ≤ 8 * u64) (Rat.mul_nonneg hpNN hMcj1); grind)
  have hMl0s : 0 ≤ M_l0s := Rat.mul_nonneg hpNN hMl0NN
  have hlamE0 : 0 ≤ lam0Err :=
    Rat.mul_nonneg hpNN (by have ha := Rat.mul_nonneg (by grind : 0 ≤ 8 * u64) hMl0s; grind)
  have h4m := Rat.mul_le_mul_of_nonneg_left (show M_l0s + lam0Err ≤ M_base by grind)
    (by grind : 0 ≤ 4 * u64)
  have hbaseNN : 0 ≤ M_base := by grind
  have hbaseENN : 0 ≤ baseErr := by
    have ha := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64) hbaseNN; grind
  have hfin : 0 ≤ 4 * u64 * (M_base + baseErr + (p : Rat) * M_cj1 + conjErr) :=
    Rat.mul_nonneg (by grind : 0 ≤ 4 * u64)
      (by have ha := Rat.mul_nonneg hpNN hMcj1; grind)
  grind

private theorem leaf_dual_exit_regime_bounds {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) :
    (n : Rat) ≤ pow2Z ((20 : Nat) : Int) ∧ (p : Rat) ≤ pow2Z ((20 : Nat) : Int) ∧
    (1 : Rat) ≤ (p : Rat) ∧ R.M_rHat ≤ pow2Z 422 ∧
    R.M_dfit ≤ pow2Z 866 ∧ R.M_conj ≤ pow2Z 868 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr R.hDims.2.1
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr R.hDims.2.2.2
  have hp1R : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr R.hDims.2.2.1
  have hMrH := regime_M_rHat_le_422 R
  have hMdfit866 : R.M_dfit ≤ pow2Z 866 := by
    have h1 := rat_mul_le_mul R.hMy R.M_rHat_nonneg R.hNoOverflow.2.1 hMrH; rw [← pow2Z_add] at h1
    have h2 := rat_mul_le_mul R.M_rHat_nonneg R.M_rHat_nonneg hMrH hMrH; rw [← pow2Z_add] at h2
    have h622 : pow2Z 622 ≤ pow2Z 844 := pow2Z_le_of_le (by omega)
    have h845 : pow2Z 845 = 2 * pow2Z 844 := pow2Z_add_one 844
    have h3 := rat_mul_le_mul (Rat.natCast_nonneg (a := n))
      (by have ha := Rat.mul_nonneg R.hMy R.M_rHat_nonneg; have hb := ratSq_nonneg R.M_rHat; grind)
      hn20 (by unfold ratSq; grind : R.M_y * R.M_rHat + ratSq R.M_rHat ≤ pow2Z 845)
    rw [← pow2Z_add] at h3; exact Rat.le_trans h3 (pow2Z_le_of_le (by omega))
  have hMconj868 : R.M_conj ≤ pow2Z 868 := by
    have hMdv : R.M_dual_v ≤ pow2Z 642 := by
      have h1 := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) R.hMX hn20 R.hNoOverflow.1
      rw [← pow2Z_add] at h1
      have h2 := rat_mul_le_mul (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX)
        R.M_rHat_nonneg h1 hMrH
      rwa [← pow2Z_add] at h2
    have hlam : R.M_lam ≤ pow2Z 642 :=
      Rat.le_trans R.hNoOverflow.2.2.2.1 (pow2Z_le_of_le (by omega))
    have h643 : pow2Z 643 = 2 * pow2Z 642 := pow2Z_add_one 642
    have h1 := rat_mul_le_mul R.hMβ (by have hd := R.M_dual_v_nonneg; have hl := R.hMlam; grind)
      R.hNoOverflow.2.2.1 (by grind : R.M_dual_v + R.M_lam ≤ pow2Z 643)
    rw [← pow2Z_add] at h1
    have hB2 : ratSq R.M_β ≤ pow2Z 400 := by
      have hm := rat_mul_le_mul R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1
      rwa [← pow2Z_add] at hm
    have h2 := rat_mul_le_mul R.hMρ (ratSq_nonneg R.M_β) R.hNoOverflow.2.2.2.2.1 hB2
    rw [← pow2Z_add] at h2
    have h600 : pow2Z 600 ≤ pow2Z 843 := pow2Z_le_of_le (by omega)
    have h844 : pow2Z 844 = 2 * pow2Z 843 := pow2Z_add_one 843
    have h3 := rat_mul_le_mul (Rat.natCast_nonneg (a := p))
      (by have ha := Rat.mul_nonneg R.hMβ
            (by have hd := R.M_dual_v_nonneg; have hl := R.hMlam; grind : 0 ≤ R.M_dual_v + R.M_lam)
          have hb := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β)
          grind : 0 ≤ R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β)
      hp20 (by grind : R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β ≤ pow2Z 844)
    rw [← pow2Z_add] at h3; exact Rat.le_trans h3 (pow2Z_le_of_le (by omega))
  exact ⟨hn20, hp20, hp1R, hMrH, hMdfit866, hMconj868⟩

theorem leaf_dual_exit_bound {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {M_lam0 : Rat} (hρPos : 0 < R.ρMin) (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    {θ : RVec n} {dualFitLo flLo cjHi rMuHi : BitVec 64} {flSum cjSum : Rat}
    (_hdfUb : f64ValRat dualFitLo ≤ dot B.y θ - (1 / 2) * normSq θ)
    (hdfLo : dot B.y θ - (1 / 2) * normSq θ - 80 * ((n : Rat) + 1) * u64 * R.M_dfit -
      80 * ((n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo)
    (hdfAbs : (f64ValRat dualFitLo).abs ≤ 4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64)
    (hflNN : 0 ≤ flSum) (hflLeM : flSum ≤ (p : Rat) * M_lam0)
    (hflHi : f64ValRat flLo ≤ flSum)
    (hflLo : flSum - (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flLo)
    (hcjAbs : cjSum.abs ≤ R.M_conj) (hcjLo : cjSum ≤ f64ValRat cjHi)
    (hcjUb : f64ValRat cjHi ≤ cjSum +
      (p : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64))
    (hrmuLo : 0 ≤ f64ValRat rMuHi) (hrmuHi : f64ValRat rMuHi ≤ 4 * eta64) :
    (f64ValRat cjHi + f64ValRat rMuHi).abs ≤ pow2Z 950 ∧
    (f64ValRat dualFitLo + f64ValRat flLo).abs ≤ pow2Z 950 ∧
    ∀ subHi baseLo : BitVec 64,
      f64ValRat cjHi + f64ValRat rMuHi ≤ f64ValRat subHi →
      f64ValRat subHi ≤ f64ValRat cjHi + f64ValRat rMuHi +
        4 * u64 * (f64ValRat cjHi + f64ValRat rMuHi).abs + 4 * eta64 →
      f64ValRat dualFitLo + f64ValRat flLo -
        4 * u64 * (f64ValRat dualFitLo + f64ValRat flLo).abs - 4 * eta64 ≤ f64ValRat baseLo →
      f64ValRat baseLo ≤ f64ValRat dualFitLo + f64ValRat flLo →
      (f64ValRat baseLo - f64ValRat subHi).abs ≤ pow2Z 950 ∧
      ∀ dLo : BitVec 64,
        f64ValRat baseLo - f64ValRat subHi -
          4 * u64 * (f64ValRat baseLo - f64ValRat subHi).abs - 4 * eta64 ≤ f64ValRat dLo →
        f64ValRat dLo ≤ f64ValRat baseLo - f64ValRat subHi →
        (f64ValRat dLo).abs ≤ pow2Z 900 ∧
        (dot B.y θ - (1 / 2) * normSq θ + flSum - cjSum) - l0CardDualFpErr R M_lam0 ≤
          f64ValRat dLo := by
  obtain ⟨hn20, hp20, hp1R, hMrH, hMdfit866, hMconj868⟩ := leaf_dual_exit_regime_bounds R
  have hδcNN : 0 ≤ R.δ_conj := regime_δ_conj_nonneg R
  have hpδc868 : (p : Rat) * R.δ_conj ≤ pow2Z 868 := by
    have hdv620 : R.δ_dual_v ≤ pow2Z 620 := by
      have hn2 : (n : Rat) * (n : Rat) ≤ pow2Z 40 := by
        have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n))
          hn20 hn20
        rwa [← pow2Z_add] at hm
      have h1 : 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat ≤ pow2Z 618 := by
        have hu : 64 * (n : Rat) * (n : Rat) * u64 ≤ pow2Z (-7) := by
          have hm := Rat.mul_le_mul_of_nonneg_right hn2 (Rat.le_of_lt u64_pos)
          have hpow : pow2Z 40 * u64 = pow2Z (-13) := by unfold u64; rw [← pow2Z_add]; rfl
          have h64 : 64 * pow2Z (-13) = pow2Z (-7) := by
            rw [show (-7 : Int) = ((6 : Nat) : Int) + (-13) by omega, pow2Z_add, pow2Z_ofNat_eq 6]
            grind
          have hm64 : 64 * (n : Rat) * (n : Rat) * u64 ≤ 64 * (pow2Z 40 * u64) := by grind
          grind
        have hxr : R.M_X * R.M_rHat ≤ pow2Z 622 := by
          have hm := rat_mul_le_mul R.hMX R.M_rHat_nonneg R.hNoOverflow.1 hMrH
          rwa [← pow2Z_add] at hm
        have hm := rat_mul_le_mul
          (by have hn0 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
              exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hn0) hn0)
                (Rat.le_of_lt u64_pos)) (Rat.mul_nonneg R.hMX R.M_rHat_nonneg) hu hxr
        rw [← pow2Z_add] at hm
        have heq : 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat =
            64 * (n : Rat) * (n : Rat) * u64 * (R.M_X * R.M_rHat) := by grind
        rw [heq]; exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
      have h2 : 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) ≤
          pow2Z 618 := by
        have hsum : R.M_X + R.M_rHat + 1 ≤ pow2Z 424 := by
          have h200 : pow2Z 200 ≤ pow2Z 422 := pow2Z_le_of_le (by omega)
          have h1' : (1 : Rat) ≤ pow2Z 422 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
          have h423 : pow2Z 423 = 2 * pow2Z 422 := pow2Z_add_one 422
          have h424 : pow2Z 424 = 2 * pow2Z 423 := pow2Z_add_one 423
          have hmx := R.hNoOverflow.1; grind
        have hu : 128 * (n : Rat) * (n : Rat) * u64 ≤ pow2Z (-6) := by
          have hm := Rat.mul_le_mul_of_nonneg_right hn2 (Rat.le_of_lt u64_pos)
          have hpow : pow2Z 40 * u64 = pow2Z (-13) := by unfold u64; rw [← pow2Z_add]; rfl
          have h128 : 128 * pow2Z (-13) = pow2Z (-6) := by
            rw [show (-6 : Int) = ((7 : Nat) : Int) + (-13) by omega, pow2Z_add, pow2Z_ofNat_eq 7]
            grind
          have hm128 : 128 * (n : Rat) * (n : Rat) * u64 ≤ 128 * (pow2Z 40 * u64) := by grind
          grind
        have hm1 := rat_mul_le_mul
          (by have hn0 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
              exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hn0) hn0)
                (Rat.le_of_lt u64_pos))
          (by have hmx := R.hMX; have hmr := R.M_rHat_nonneg; grind) hu hsum
        rw [← pow2Z_add] at hm1
        have hm2 := Rat.mul_le_mul_of_nonneg_right hm1 (Rat.le_of_lt (pow2Z_pos (-537)))
        rw [← pow2Z_add] at hm2; exact Rat.le_trans hm2 (pow2Z_le_of_le (by omega))
      have h3 : 64 * (n : Rat) * eta64 ≤ pow2Z 618 := by
        have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
        have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
          unfold eta64; rw [← pow2Z_add]; rfl
        have h64 : 64 * pow2Z (-1055) = pow2Z (-1049) := by
          rw [show (-1049 : Int) = ((6 : Nat) : Int) + (-1055) by omega,
            pow2Z_add, pow2Z_ofNat_eq 6]
          grind
        have hle := pow2Z_le_of_le (show (-1049 : Int) ≤ 618 by omega); grind
      have h619 : pow2Z 619 = 2 * pow2Z 618 := pow2Z_add_one 618
      have h620 : pow2Z 620 = 2 * pow2Z 619 := pow2Z_add_one 619
      unfold BwenBoxRegime.δ_dual_v; have hp618 := pow2Z_pos 618; grind
    have hδ846 : R.δ_conj ≤ pow2Z 846 := by
      have h1 : 4 * R.M_β * R.δ_dual_v ≤ pow2Z 822 := by
        have h4b : 4 * R.M_β ≤ pow2Z 202 := by
          have h201 : pow2Z 201 = 2 * pow2Z 200 := pow2Z_add_one 200
          have h202 : pow2Z 202 = 2 * pow2Z 201 := pow2Z_add_one 201
          have hmb := R.hNoOverflow.2.2.1; grind
        have hdv0 : 0 ≤ R.δ_dual_v := by
          unfold BwenBoxRegime.δ_dual_v
          have ha := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
            (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 64) (Rat.natCast_nonneg (a := n)))
            (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos)) R.hMX) R.M_rHat_nonneg
          have hb := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
            (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 128) (Rat.natCast_nonneg (a := n)))
            (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos))
            (by have hmx := R.hMX; have hmr := R.M_rHat_nonneg; grind : 0 ≤ R.M_X + R.M_rHat + 1))
            (Rat.le_of_lt (pow2Z_pos (-537)))
          have hc := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 64)
            (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt eta64_pos)
          grind
        have hm := rat_mul_le_mul (by have hb := R.hMβ; grind) hdv0 h4b hdv620
        rwa [← pow2Z_add] at hm
      have h2 : 128 * u64 * (R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) ≤
          pow2Z 844 := by
        have hM1 : R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β ≤ R.M_conj := by
          unfold BwenBoxRegime.M_conj
          have hm := Rat.mul_le_mul_of_nonneg_right hp1R (by
            have ha := Rat.mul_nonneg R.hMβ
              (by have hd := R.M_dual_v_nonneg; have hl := R.hMlam
                  grind : 0 ≤ R.M_dual_v + R.M_lam)
            have hb := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β)
            grind : 0 ≤ R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β)
          grind
        have h128 : 128 * u64 = pow2Z (-46) := by
          unfold u64; rw [show (-46 : Int) = ((7 : Nat) : Int) + (-53) by omega,
            pow2Z_add, pow2Z_ofNat_eq 7]; grind
        have h24 : 128 * u64 * R.M_conj ≤ pow2Z 822 := by
          have hm' := Rat.mul_le_mul_of_nonneg_left hMconj868
            (by have hu := u64_pos; grind : 0 ≤ 128 * u64)
          rw [h128] at hm'; rw [← pow2Z_add] at hm'; rw [← h128] at hm'; exact hm'
        have hm2 := Rat.mul_le_mul_of_nonneg_left hM1 (by have hu := u64_pos; grind : 0 ≤ 128 * u64)
        exact Rat.le_trans hm2 (Rat.le_trans h24 (pow2Z_le_of_le (by omega)))
      have h3 : 128 * (R.M_β + R.M_ρ + 1) * eta64 + 128 * pow2Z (-870) ≤ pow2Z 844 := by
        have hbr : R.M_β + R.M_ρ + 1 ≤ pow2Z 202 := by
          have h1' : (1 : Rat) ≤ pow2Z 200 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
          have h201 : pow2Z 201 = 2 * pow2Z 200 := pow2Z_add_one 200
          have h202 : pow2Z 202 = 2 * pow2Z 201 := pow2Z_add_one 201
          have hmb := R.hNoOverflow.2.2.1; have hmr := R.hNoOverflow.2.2.2.2.1; grind
        have hm := Rat.mul_le_mul_of_nonneg_right hbr (Rat.le_of_lt eta64_pos)
        have hpow : pow2Z 202 * eta64 = pow2Z (-873) := by unfold eta64; rw [← pow2Z_add]; rfl
        have h128a : 128 * pow2Z (-873) = pow2Z (-866) := by
          rw [show (-866 : Int) = ((7 : Nat) : Int) + (-873) by omega, pow2Z_add, pow2Z_ofNat_eq 7]
          grind
        have h128b : 128 * pow2Z (-870) = pow2Z (-863) := by
          rw [show (-863 : Int) = ((7 : Nat) : Int) + (-870) by omega, pow2Z_add, pow2Z_ofNat_eq 7]
          grind
        have ha := pow2Z_le_of_le (show (-866 : Int) ≤ 843 by omega)
        have hb := pow2Z_le_of_le (show (-863 : Int) ≤ 843 by omega)
        have h844 : pow2Z 844 = 2 * pow2Z 843 := pow2Z_add_one 843; grind
      have h822 : pow2Z 822 ≤ pow2Z 844 := pow2Z_le_of_le (by omega)
      have h845 : pow2Z 845 = 2 * pow2Z 844 := pow2Z_add_one 844
      have h846 : pow2Z 846 = 2 * pow2Z 845 := pow2Z_add_one 845
      unfold BwenBoxRegime.δ_conj; have hp844 := pow2Z_pos 844; grind
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := p)) hδcNN hp20 hδ846
    rw [← pow2Z_add] at hm; exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
  have ⟨h8pu, hMl0220, hlamE220, _, _, _⟩ := regime_primal_pow2 R hMl0NN hMl0200
  have h16pu : 16 * (p : Rat) * u64 ≤ 1 / 2 := by grind
  have hu4 : 4 * u64 ≤ 1 / 8 := by have hq := u64_mul_32_le_quarter; have hu := u64_pos; grind
  have h80e : 80 * ((n : Rat) + (p : Rat) + 1) * eta64 ≤ pow2Z 866 := by
    have h1 : (n : Rat) + (p : Rat) + 1 ≤ pow2Z 22 := by
      have h20 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have h21 : pow2Z 21 = 2 * pow2Z 20 := pow2Z_add_one 20
      have h22 : pow2Z 22 = 2 * pow2Z 21 := pow2Z_add_one 21; grind
    have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt eta64_pos)
    have hpow : pow2Z 22 * eta64 = pow2Z (-1053) := by unfold eta64; rw [← pow2Z_add]; rfl
    have h128 : 128 * pow2Z (-1053) = pow2Z (-1046) := by
      rw [show (-1046 : Int) = ((7 : Nat) : Int) + (-1053) by omega, pow2Z_add, pow2Z_ofNat_eq 7]
      grind
    have hle := pow2Z_le_of_le (show (-1046 : Int) ≤ 866 by omega)
    have hp := pow2Z_pos (-1053); grind
  have hcjAbsUb : (f64ValRat cjHi + f64ValRat rMuHi).abs ≤
      2 * R.M_conj + (3 / 2) * ((p : Rat) * R.δ_conj) + 20 * (p : Rat) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h16pu R.M_conj_nonneg
    have h4e := Rat.mul_le_mul_of_nonneg_right hp1R (by have he := eta64_pos; grind : 0 ≤ 4 * eta64)
    have hdist : (p : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64) =
        (3 / 2) * ((p : Rat) * R.δ_conj) + (16 * (p : Rat) * u64) * R.M_conj +
          16 * (p : Rat) * eta64 := by grind
    have hpd := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hδcNN
    have hpe := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
    rw [rat_abs_le_iff] at hcjAbs ⊢; grind
  have hflAbsUb : (f64ValRat flLo).abs ≤ (p : Rat) * M_lam0 +
      (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) := by
    have hlamNN : 0 ≤ (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) :=
      Rat.mul_nonneg (Rat.natCast_nonneg (a := p))
        (by have ha := Rat.mul_nonneg (Rat.le_of_lt u64_pos)
              (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hMl0NN)
            have he := eta64_pos; grind)
    rw [rat_abs_le_iff]; grind
  have hbaseInAbs : (f64ValRat dualFitLo + f64ValRat flLo).abs ≤
      4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 + (p : Rat) * M_lam0 +
        (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) := by
    have htri := rat_abs_add_le (f64ValRat dualFitLo) (f64ValRat flLo); grind
  have hcj950 : (f64ValRat cjHi + f64ValRat rMuHi).abs ≤ pow2Z 950 := by
    have h866 : pow2Z 866 ≤ pow2Z 868 := pow2Z_le_of_le (by omega)
    have h871 : pow2Z 871 = 8 * pow2Z 868 := by
      rw [show (871 : Int) = ((3 : Nat) : Int) + 868 by omega, pow2Z_add, pow2Z_ofNat_eq 3]; grind
    have hle := pow2Z_le_of_le (show (871 : Int) ≤ 950 by omega)
    have h20 : 20 * (p : Rat) * eta64 ≤ pow2Z 866 := by
      have ha := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
      have hb := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
      have he := eta64_pos; grind
    have hp868 := pow2Z_pos 868; grind
  have hbase950 : (f64ValRat dualFitLo + f64ValRat flLo).abs ≤ pow2Z 950 := by
    have h220 : pow2Z 220 ≤ pow2Z 866 := pow2Z_le_of_le (by omega)
    have h870 : pow2Z 870 = 16 * pow2Z 866 := by
      rw [show (870 : Int) = ((4 : Nat) : Int) + 866 by omega, pow2Z_add, pow2Z_ofNat_eq 4]; grind
    have hle := pow2Z_le_of_le (show (870 : Int) ≤ 950 by omega)
    have h80n : 80 * ((n : Rat) + 1) * eta64 ≤ pow2Z 866 := by
      have hb := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos); grind
    have hp866 := pow2Z_pos 866; grind
  refine ⟨hcj950, hbase950, fun subHi baseLo hsubGe hsubLe hbaseGe hbaseLe => ?_⟩
  have hm4cj := Rat.mul_le_mul_of_nonneg_left hcjAbsUb (by have hu := u64_pos; grind : 0 ≤ 4 * u64)
  have h4uδ := Rat.mul_le_mul_of_nonneg_right hu4
    (by have hpd := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hδcNN; grind :
      0 ≤ (3 / 2) * ((p : Rat) * R.δ_conj))
  have h4ue := Rat.mul_le_mul_of_nonneg_right hu4
    (Rat.mul_nonneg (by have hp : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg; grind :
      0 ≤ 20 * (p : Rat)) (Rat.le_of_lt eta64_pos))
  have hsubUb : f64ValRat subHi ≤ cjSum + (14 / 8) * ((p : Rat) * R.δ_conj) +
      24 * ((p : Rat) + 1) * u64 * R.M_conj + 32 * ((p : Rat) + 1) * eta64 := by
    have ha := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.M_conj_nonneg
    have hb := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) ha
    have hc := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
    have he := eta64_pos; grind
  have hsubAbs : (f64ValRat subHi).abs ≤ 3 * R.M_conj + 2 * ((p : Rat) * R.δ_conj) +
      32 * ((p : Rat) + 1) * eta64 := by
    have h24pu : 24 * ((p : Rat) + 1) * u64 ≤ 1 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt u64_pos)
      have h1 : (1 : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
        rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hm1 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos)
      have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by
        unfold u64; rw [← pow2Z_add]; rfl
      have h64 : 64 * pow2Z (-33) = pow2Z (-27) := by
        rw [show (-27 : Int) = ((6 : Nat) : Int) + (-33) by omega,
          pow2Z_add, pow2Z_ofNat_eq 6]; grind
      have hle := pow2Z_le_of_le (show (-27 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
      have hp33 := pow2Z_pos (-33); grind
    have hm := Rat.mul_le_mul_of_nonneg_right h24pu R.M_conj_nonneg
    have hpd := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hδcNN
    have hpe := Rat.mul_nonneg (by have hp : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg; grind :
      0 ≤ (p : Rat) + 1) (Rat.le_of_lt eta64_pos)
    rw [rat_abs_le_iff] at hcjAbs ⊢; grind
  have hm4b := Rat.mul_le_mul_of_nonneg_left hbaseInAbs (by have hu := u64_pos; grind : 0 ≤ 4 * u64)
  have h4ueb := Rat.mul_le_mul_of_nonneg_right hu4
    (Rat.mul_nonneg (by have hn0 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg; grind :
      0 ≤ 80 * ((n : Rat) + 1)) (Rat.le_of_lt eta64_pos))
  have hbaseAbs : (f64ValRat baseLo).abs ≤ 5 * R.M_dfit + 94 * ((n : Rat) + 1) * eta64 +
      2 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hu4 R.M_dfit_nonneg
    have hmlNN : 0 ≤ (p : Rat) * M_lam0 +
        (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) := by
      have hm := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hMl0NN
      have hlamNN : 0 ≤ (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := p))
          (by have ha := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hm; have he := eta64_pos; grind)
      grind
    have h2 := Rat.mul_le_mul_of_nonneg_right hu4 hmlNN
    have h4e := Rat.mul_le_mul_of_nonneg_right
      (by have hn0 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg; grind : (1 : Rat) ≤ (n : Rat) + 1)
      (by have he := eta64_pos; grind : 0 ≤ 4 * eta64)
    have h4uMdf := Rat.mul_le_mul_of_nonneg_right hu4
      (by have hd := R.M_dfit_nonneg; grind : 0 ≤ 4 * R.M_dfit)
    have h4uE1 : (1 / 8 : Rat) * (80 * ((n : Rat) + 1) * eta64) = 10 * ((n : Rat) + 1) * eta64 := by
      grind
    have hMdNN := R.M_dfit_nonneg
    have hneNN := Rat.mul_nonneg (by have hn0 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg; grind :
      0 ≤ (n : Rat) + 1) (Rat.le_of_lt eta64_pos)
    have hdistB : 4 * u64 * (4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 + (p : Rat) * M_lam0 +
        (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) =
        4 * u64 * (4 * R.M_dfit) + 4 * u64 * (80 * ((n : Rat) + 1) * eta64) +
        4 * u64 * ((p : Rat) * M_lam0 +
          (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) := by
      grind
    rw [rat_abs_le_iff] at hbaseInAbs ⊢; grind
  have hDiffAbs : (f64ValRat baseLo - f64ValRat subHi).abs ≤
      5 * R.M_dfit + 3 * R.M_conj + 2 * ((p : Rat) * R.δ_conj) +
      2 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) +
      126 * ((n : Rat) + (p : Rat) + 1) * eta64 := by
    have htri := rat_abs_add_le (f64ValRat baseLo) (-f64ValRat subHi)
    rw [rat_abs_neg, show f64ValRat baseLo + -f64ValRat subHi = f64ValRat baseLo - f64ValRat subHi
      by grind] at htri
    have ha := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
    have hb := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
    have he := eta64_pos; grind
  have hDiff875 : (f64ValRat baseLo - f64ValRat subHi).abs ≤ pow2Z 875 := by
    have h220 : pow2Z 220 ≤ pow2Z 868 := pow2Z_le_of_le (by omega)
    have h866 : pow2Z 866 ≤ pow2Z 868 := pow2Z_le_of_le (by omega)
    have hnp1e : 0 ≤ ((n : Rat) + (p : Rat) + 1) * eta64 :=
      Rat.mul_nonneg (by have hn0 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
                         have hp0 : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg; grind)
        (Rat.le_of_lt eta64_pos)
    have h126 : 126 * ((n : Rat) + (p : Rat) + 1) * eta64 ≤ 2 * pow2Z 866 := by grind
    have h875 : pow2Z 875 = 128 * pow2Z 868 := by
      rw [show (875 : Int) = ((7 : Nat) : Int) + 868 by omega, pow2Z_add, pow2Z_ofNat_eq 7]; grind
    have hp868 := pow2Z_pos 868; grind
  have hDiff950 : (f64ValRat baseLo - f64ValRat subHi).abs ≤ pow2Z 950 :=
    Rat.le_trans hDiff875 (pow2Z_le_of_le (by omega))
  refine ⟨hDiff950, fun dLo hdGe hdLe => ?_⟩
  have hd900 : (f64ValRat dLo).abs ≤ pow2Z 900 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hDiff875 (by have hu := u64_pos; grind : 0 ≤ 4 * u64)
    have h1 := Rat.mul_le_mul_of_nonneg_right hu4 (Rat.le_of_lt (pow2Z_pos 875))
    have h4e : 4 * eta64 ≤ pow2Z 875 := by
      have h : 4 * eta64 = pow2Z (-1073) := by
        unfold eta64; rw [show (-1073 : Int) = ((2 : Nat) : Int) + (-1075) by omega,
          pow2Z_add, pow2Z_ofNat_eq 2]; grind
      rw [h]; exact pow2Z_le_of_le (by omega)
    have h877 : pow2Z 877 = 4 * pow2Z 875 := by
      rw [show (877 : Int) = ((2 : Nat) : Int) + 875 by omega, pow2Z_add, pow2Z_ofNat_eq 2]; grind
    have hle := pow2Z_le_of_le (show (877 : Int) ≤ 900 by omega)
    rw [rat_abs_le_iff] at hDiff875 ⊢; have hp875 := pow2Z_pos 875; grind
  have hm4d := Rat.mul_le_mul_of_nonneg_left hDiffAbs (by have hu := u64_pos; grind : 0 ≤ 4 * u64)
  have h4uδ2 := Rat.mul_le_mul_of_nonneg_right hu4
    (by have hpd := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hδcNN; grind :
      0 ≤ 2 * ((p : Rat) * R.δ_conj))
  have h4ue2 := Rat.mul_le_mul_of_nonneg_right hu4
    (Rat.mul_nonneg (by have hn0 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
                        have hp0 : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
                        grind : 0 ≤ 126 * ((n : Rat) + (p : Rat) + 1)) (Rat.le_of_lt eta64_pos))
  have hLdfGe := leaf_dual_fp_err_lam0_lb R hρPos hMl0NN
  have hnp1e : 0 ≤ ((n : Rat) + (p : Rat) + 1) * eta64 :=
    Rat.mul_nonneg (by have hn0 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
                       have hp0 : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg; grind)
      (Rat.le_of_lt eta64_pos)
  have h4eExtra : 4 * u64 * (80 * ((n : Rat) + 1) * eta64) ≤ 10 * ((n : Rat) + 1) * eta64 := by
    grind
  have h4eDiff : 4 * u64 * (126 * ((n : Rat) + (p : Rat) + 1) * eta64) ≤
      16 * ((n : Rat) + (p : Rat) + 1) * eta64 := by grind
  refine ⟨hd900, ?_⟩
  unfold l0CardDualFpErr; dsimp only
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr R.hDims.1
  have hn1e := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
  have hp1e := Rat.mul_le_mul_of_nonneg_right hp1R (Rat.le_of_lt eta64_pos)
  have h1 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.M_dfit_nonneg
  have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) h1
  have h3 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.M_conj_nonneg
  have h4 := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) h3
  have h5 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
  have h6 := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
  have h7 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.E_dual_lo_nonneg
  have h8 := eta64_pos
  have h9 := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hMl0NN
  have h10 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) h9
  have h11 := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) h10
  have h12 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) h11
  have hMdEq : 4 * u64 * (4 * R.M_dfit) + 4 * u64 * (5 * R.M_dfit) = 36 * u64 * R.M_dfit := by grind
  have hMcEq : 4 * u64 * (3 * R.M_conj) = 12 * u64 * R.M_conj := by grind
  have hMlEq : 4 * u64 * (2 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) +
      8 * eta64))) = 8 * u64 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) +
      8 * eta64)) := by grind
  have hp1Ml : 4 * u64 * ((p : Rat) * M_lam0) ≤ 4 * (p : Rat) * u64 * ((p : Rat) * M_lam0) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp1R
      (by have ha := Rat.mul_nonneg (Rat.le_of_lt u64_pos) h9; grind :
        0 ≤ 4 * u64 * ((p : Rat) * M_lam0))
    grind
  have hlamNN : 0 ≤ (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) :=
    Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (by grind)
  have h4uLam := Rat.mul_le_mul_of_nonneg_right hu4 hlamNN
  have h4uMlDist : 4 * u64 * ((p : Rat) * M_lam0 +
      (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) =
      4 * u64 * ((p : Rat) * M_lam0) +
      4 * u64 * ((p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) := by grind
  have hdistB1 : 4 * u64 * (4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 + (p : Rat) * M_lam0 +
      (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) =
      4 * u64 * (4 * R.M_dfit) + 4 * u64 * (80 * ((n : Rat) + 1) * eta64) +
      4 * u64 * ((p : Rat) * M_lam0 +
        (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) := by
    grind
  have hdistD1 : 4 * u64 * (5 * R.M_dfit + 3 * R.M_conj + 2 * ((p : Rat) * R.δ_conj) +
      2 * ((p : Rat) * M_lam0 + (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) +
      126 * ((n : Rat) + (p : Rat) + 1) * eta64) =
      4 * u64 * (5 * R.M_dfit) + 4 * u64 * (3 * R.M_conj) +
      4 * u64 * (2 * ((p : Rat) * R.δ_conj)) +
      4 * u64 * (2 * ((p : Rat) * M_lam0 +
        (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64))) +
      4 * u64 * (126 * ((n : Rat) + (p : Rat) + 1) * eta64) := by grind
  have hMbaseGe : 4 * u64 * ((p : Rat) * M_lam0 +
      (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) ≤
      4 * u64 * (R.M_dfit + R.E_dual_lo + (p : Rat) * M_lam0 +
        (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) :=
    Rat.mul_le_mul_of_nonneg_left
      (by have := R.M_dfit_nonneg; have := R.E_dual_lo_nonneg; grind)
      (by have hu := u64_pos; grind)
  have hlamDist : (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) =
      8 * (p : Rat) * u64 * ((p : Rat) * M_lam0) + 8 * (p : Rat) * eta64 := by grind
  have hMdBound : 80 * ((n : Rat) + 1) * u64 * R.M_dfit + 36 * u64 * R.M_dfit ≤
      128 * ((n : Rat) + 1) * u64 * R.M_dfit := by
    have hm := Rat.mul_le_mul_of_nonneg_right
      (by have hn0 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg; grind : (1 : Rat) ≤ (n : Rat) + 1)
      h1
    grind
  have hMcBound : 24 * ((p : Rat) + 1) * u64 * R.M_conj + 12 * u64 * R.M_conj ≤
      64 * ((p : Rat) + 1) * u64 * R.M_conj := by
    have hm := Rat.mul_le_mul_of_nonneg_right
      (by have hp0 : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg; grind : (1 : Rat) ≤ (p : Rat) + 1)
      h3
    grind
  have hEtaBound : 80 * ((n : Rat) + 1) * eta64 + 10 * ((n : Rat) + 1) * eta64 + 4 * eta64 +
      32 * ((p : Rat) + 1) * eta64 + 16 * ((n : Rat) + (p : Rat) + 1) * eta64 + 4 * eta64 ≤
      128 * ((n : Rat) + (p : Rat) + 1) * eta64 + 4 * eta64 := by grind
  have hLamBound : 4 * u64 * ((p : Rat) * M_lam0 +
      (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)) ≤
      (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) := by grind
  have hEdualLe : 80 * ((n : Rat) + 1) * u64 * R.M_dfit + 36 * u64 * R.M_dfit +
      (14 / 8) * ((p : Rat) * R.δ_conj) + (1 / 8) * (2 * ((p : Rat) * R.δ_conj)) +
      24 * ((p : Rat) + 1) * u64 * R.M_conj + 12 * u64 * R.M_conj +
      80 * ((n : Rat) + 1) * eta64 + 10 * ((n : Rat) + 1) * eta64 + 4 * eta64 +
      32 * ((p : Rat) + 1) * eta64 + 16 * ((n : Rat) + (p : Rat) + 1) * eta64 + 4 * eta64 ≤
      R.E_dual_lo + 4 * eta64 := by
    unfold BwenBoxRegime.E_dual_lo; grind
  grind

#assert_std3 bwen_obj_le_Mfit_Mreg
#assert_std3 regime_primal_pow2
#assert_std3 lam0_sum_hi_step
#assert_std3 lam0_sum_lo_step
#assert_std3 leaf_dual_exit_bound

end

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafDualMathComp
