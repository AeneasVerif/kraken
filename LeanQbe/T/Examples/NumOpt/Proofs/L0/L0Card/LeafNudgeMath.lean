/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafCcdCardMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.FlatLemmas
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.LeafNudgeMath`: Early-Stop KKT Closure & Exact-Card Nudge Math (`<= std3`)

Pure (`<= std3`, zero C0 stepping) math for early-stop (`1e-13`) and exact-card leaf nudging in
`bwen_l0_card_node_propose_comp_wp`:
1. `l0_card_early_stop_dual_gap`: early-stop sweep → `B.obj β' - B.dualObj (B.res β') ≤ stopGap`.
2. `l0_card_nudge_coord_step` & `l0_card_nudge_obj_le`: RN-even exact-card leaf nudge arithmetic &
   total objective perturbation `≤ (3 / 8) * tol + l0CardNudgeErr R`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafNudgeMath

open LeanQbe.T LeanQbe.T.FC FC.Head Float.Model
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath

public section

/-! ## 1. Early-Stop (`1e-13`) Leaf KKT Dual-Gap Closure -/

theorem l0_card_early_stop_dual_gap {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin)
    {steps : List (ApproxStep p)} (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    {β0 : RVec p} (hβ0 : B.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - B.coordTarget (approxCycle pre β0) st.coord).abs ≤ l0CardEpsCoord R)
    (hstepMove : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - approxCycle pre β0 st.coord).abs ≤ l0CardStopDeltaEff) :
    let β' := approxCycle steps β0
    B.obj β' - B.dualObj (B.res β') ≤ l0CardLeafStopGapEff R := by
  intro β'
  have hlen : steps.length = p := by
    have := congrArg List.length hcoords; simp at this; exact this
  have hnodup : (steps.map ApproxStep.coord).Nodup := by
    rw [hcoords]; exact List.nodup_finRange p
  have hβ'Box : B.BoxFeas β' :=
    leaf_approxCycle_boxFeas steps hβ0 (fun st hst _ => hstepBox st hst)
  have hsplit_j : ∀ j : Fin p,
      steps = steps.take j.val ++ steps[j.val]'(by omega) :: steps.drop (j.val + 1) ∧
      (steps[j.val]'(by omega)).coord = j := fun j => by
    have hj : j.val < steps.length := by omega
    refine ⟨by rw [← List.drop_eq_getElem_cons hj, List.take_append_drop], ?_⟩
    have hmap := congrArg (fun l => l[j.val]?) hcoords
    rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      List.getElem?_eq_getElem (by simp [j.isLt]), List.getElem_finRange] at hmap
    exact Option.some.inj hmap
  have hdec := B.dualGap_decomposition β' (B.res β')
  have hres0 : normSq (vecSub (B.res β') (B.res β')) = 0 := by
    unfold normSq vecSub ratSq
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by grind), finSum_zero]
  have hepsNN := l0CardEpsCoord_nonneg R hρPos
  have hstopNN : (0 : Rat) ≤ l0CardStopDeltaEff := rat_div_nonneg (by decide) (by decide)
  let Δv := ((p + 1 : Nat) : Rat) * (n : Rat) * ratSq R.M_X *
    (l0CardStopDeltaEff + l0CardEpsCoord R)
  have hterm : ∀ j : Fin p,
      B.penCoord j (β' j) + B.conjCoord j (B.corr β' j) - B.corr β' j * β' j ≤
        ratSq Δv / (2 * R.ρMin) +
          (R.M_lam + R.M_ρ * R.M_β + (n : Rat) * R.M_X * R.M_r) * l0CardEpsCoord R := fun j => by
    have ⟨hsp, hcj⟩ := hsplit_j j
    let pre := steps.take j.val; let st := steps[j.val]'(by omega)
    let suf := steps.drop (j.val + 1); let β_j := approxCycle pre β0
    have htail_nodup : ((st :: suf).map ApproxStep.coord).Nodup := by
      rw [hsp, List.map_append] at hnodup; exact (List.nodup_append.mp hnodup).2.1
    simp only [List.map_cons, List.nodup_cons] at htail_nodup
    have hβ'j : β' j = st.value := by
      dsimp only [β']; rw [hsp, approxCycle_append]
      change approxCycle suf (applyApproxStep β_j st) j = st.value
      rw [approxCycle_apply_of_not_mem (hcj ▸ htail_nodup.1)]
      unfold applyApproxStep; rw [ite_eq_left (hacc st (List.getElem_mem (by omega)))]
      unfold setCoord; rw [hcj, ite_eq_left rfl]
    have hclose : (β' j - B.coordTarget β_j j).abs ≤ l0CardEpsCoord R := by
      rw [hβ'j]; have h := hstepErr pre st suf hsp; rwa [hcj] at h
    have hmoveAll : ∀ k : Fin p, k ≠ j → (β' k - β_j k).abs ≤ l0CardStopDeltaEff := fun k hkj => by
      by_cases hlt : k.val < j.val
      · have hnotSuf : k ∉ (st :: suf).map ApproxStep.coord := by
          intro hmem
          have hmemPre : k ∈ pre.map ApproxStep.coord := by
            have h1 := hsplit_j k
            have hkl : k.val < pre.length := by simp [pre]; omega
            refine List.mem_map.mpr ⟨steps[k.val]'(by omega), ?_, h1.2⟩
            have : steps[k.val]'(by omega) = pre[k.val]'hkl := by simp [pre]
            rw [this]; exact List.getElem_mem hkl
          rw [hsp, List.map_append, List.nodup_append] at hnodup
          exact hnodup.2.2 k hmemPre k hmem rfl
        have heq : β' k = β_j k := by
          dsimp only [β']; rw [hsp, approxCycle_append]
          exact approxCycle_apply_of_not_mem hnotSuf
        rw [heq, show β_j k - β_j k = 0 by grind, show (0 : Rat).abs = 0 by decide]; exact hstopNN
      · have hgt : j.val < k.val := by have : k.val ≠ j.val := fun h => hkj (Fin.ext h); omega
        have ⟨hspk, hck⟩ := hsplit_j k
        let prek := steps.take k.val; let stk := steps[k.val]'(by omega)
        let sufk := steps.drop (k.val + 1)
        have htailk : ((stk :: sufk).map ApproxStep.coord).Nodup := by
          rw [hspk, List.map_append] at hnodup; exact (List.nodup_append.mp hnodup).2.1
        simp only [List.map_cons, List.nodup_cons] at htailk
        have hβ'k : β' k = stk.value := by
          dsimp only [β']; rw [hspk, approxCycle_append]
          change approxCycle sufk (applyApproxStep (approxCycle prek β0) stk) k = stk.value
          rw [approxCycle_apply_of_not_mem (hck ▸ htailk.1)]
          unfold applyApproxStep; rw [ite_eq_left (hacc stk (List.getElem_mem (by omega)))]
          unfold setCoord; rw [hck, ite_eq_left rfl]
        have hmid : prek = pre ++ (steps.drop j.val).take (k.val - j.val) := by
          dsimp only [prek, pre]
          have : k.val = j.val + (k.val - j.val) := by omega
          conv => lhs; rw [this, List.take_add]
        have hnotMid : k ∉ ((steps.drop j.val).take (k.val - j.val)).map ApproxStep.coord := by
          intro hmem
          have hmemPrek : k ∈ prek.map ApproxStep.coord := by
            rw [hmid, List.map_append]; exact List.mem_append_right _ hmem
          have hmemTail : k ∈ (stk :: sufk).map ApproxStep.coord :=
            List.mem_map.mpr ⟨stk, List.mem_cons_self, hck⟩
          rw [hspk, List.map_append, List.nodup_append] at hnodup
          exact hnodup.2.2 k hmemPrek k hmemTail rfl
        have hβjk : approxCycle prek β0 k = β_j k := by
          rw [hmid, approxCycle_append]; exact approxCycle_apply_of_not_mem hnotMid
        rw [hβ'k, ← hβjk]; have hm := hstepMove prek stk sufk hspk; rwa [hck] at hm
    have hcorr : (B.corr β' j - (B.corr β_j j + B.colSq j * (β_j j - B.coordTarget β_j j))).abs ≤
        Δv := by
      let t_j := B.coordTarget β_j j
      have hdiff : B.corr β' j - B.corr β_j j =
          -finSum (fun k : Fin p => dot (B.col j) (B.col k) * (β' k - β_j k)) := by
        unfold BwenProblem.corr dot BwenProblem.res vecSub BwenProblem.matVec BwenProblem.col
        rw [← finSum_sub]
        have h1 : finSum (fun i : Fin n => B.X i j * (B.y i - finSum (fun k => B.X i k * β' k)) -
            B.X i j * (B.y i - finSum (fun k => B.X i k * β_j k))) =
            -finSum (fun i : Fin n => finSum (fun k : Fin p =>
              (B.X i j * B.X i k) * (β' k - β_j k))) := by
          have hneg : -finSum (fun i : Fin n => finSum (fun k : Fin p =>
              (B.X i j * B.X i k) * (β' k - β_j k))) =
              finSum (fun i : Fin n => (-1 : Rat) * finSum (fun k : Fin p =>
                (B.X i j * B.X i k) * (β' k - β_j k))) := by
            rw [finSum_mul_left]; grind
          rw [hneg]; refine finSum_congr fun i => ?_
          have h2 : finSum (fun k : Fin p => B.X i k * β' k) -
              finSum (fun k : Fin p => B.X i k * β_j k) =
              finSum (fun k : Fin p => B.X i k * (β' k - β_j k)) := by
            rw [← finSum_sub]; exact finSum_congr fun k => by grind
          have h3 : B.X i j * finSum (fun k : Fin p => B.X i k * (β' k - β_j k)) =
              finSum (fun k : Fin p => (B.X i j * B.X i k) * (β' k - β_j k)) := by
            rw [← finSum_mul_left]; exact finSum_congr fun k => by grind
          grind
        rw [h1, finSum_swap]; congr 1; refine finSum_congr fun k => ?_
        rw [Rat.mul_comm, ← finSum_mul_left]; exact finSum_congr fun i => by grind
      have hrewrite : B.corr β' j - (B.corr β_j j + B.colSq j * (β_j j - t_j)) =
          -finSum (fun k : Fin p =>
            if k = j then B.colSq j * (β' j - t_j)
            else dot (B.col j) (B.col k) * (β' k - β_j k)) := by
        rw [show B.corr β' j - (B.corr β_j j + B.colSq j * (β_j j - t_j)) =
          (B.corr β' j - B.corr β_j j) - B.colSq j * (β_j j - t_j) by grind, hdiff]
        have hjj : dot (B.col j) (B.col j) = B.colSq j := by
          unfold dot BwenProblem.colSq normSq ratSq; rfl
        have hsplit : finSum (fun k : Fin p => dot (B.col j) (B.col k) * (β' k - β_j k)) +
            B.colSq j * (β_j j - t_j) =
            finSum (fun k : Fin p =>
              if k = j then B.colSq j * (β' j - t_j)
              else dot (B.col j) (B.col k) * (β' k - β_j k)) := by
          have hs := finSum_ite_eq j (B.colSq j * (β_j j - t_j))
          rw [← hs, ← finSum_add]; refine finSum_congr fun k => ?_
          by_cases hkj : k = j
          · subst hkj; simp only [↓reduceIte, hjj]; grind
          · simp only [hkj, ↓reduceIte]; grind
        grind
      rw [hrewrite, rat_abs_neg]
      refine Rat.le_trans (finSum_abs_le _) ?_
      have hdotBd : ∀ k : Fin p, (dot (B.col j) (B.col k)).abs ≤ (n : Rat) * ratSq R.M_X :=
        fun k => by
          unfold dot BwenProblem.col; refine Rat.le_trans (finSum_abs_le _) ?_
          rw [← finSum_const (n := n)]; refine finSum_le fun i => by
            rw [rat_abs_mul]; unfold ratSq
            exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (R.hX i k)
      have hcolBd : (B.colSq j).abs ≤ (n : Rat) * ratSq R.M_X := by
        rw [show B.colSq j = dot (B.col j) (B.col j) by
          unfold dot BwenProblem.colSq normSq ratSq; rfl]
        exact hdotBd j
      have htermLe : finSum (fun k : Fin p =>
            (if k = j then B.colSq j * (β' j - t_j)
             else dot (B.col j) (B.col k) * (β' k - β_j k)).abs) ≤
          (p : Rat) * ((n : Rat) * ratSq R.M_X * (l0CardStopDeltaEff + l0CardEpsCoord R)) := by
        rw [← finSum_const (n := p)]; refine finSum_le fun k => ?_
        by_cases hkj : k = j
        · simp only [hkj, ↓reduceIte, rat_abs_mul]
          exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hcolBd (by grind)
        · simp only [hkj, ↓reduceIte, rat_abs_mul]
          exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (hdotBd k)
            (by have := hmoveAll k hkj; grind)
      have hple : (p : Rat) ≤ ((p + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; grind
      have hfacNN : 0 ≤ (n : Rat) * ratSq R.M_X * (l0CardStopDeltaEff + l0CardEpsCoord R) :=
        Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg R.M_X)) (by grind)
      have hm := Rat.mul_le_mul_of_nonneg_right hple hfacNN
      dsimp only [Δv]; grind
    have hcorrBd : (B.corr β' j).abs ≤ (n : Rat) * R.M_X * R.M_r := by
      unfold BwenProblem.corr dot BwenProblem.col; refine Rat.le_trans (finSum_abs_le _) ?_
      have hc : (n : Rat) * R.M_X * R.M_r = (n : Rat) * (R.M_X * R.M_r) := by grind
      rw [hc, ← finSum_const (n := n)]
      refine finSum_le fun i => by
        rw [rat_abs_mul]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
          (regime_res_abs_le_Mr R hβ'Box i).2
    exact bwen_leaf_stop_coord_gap B R hρPos j hβ'Box hepsNN hclose hcorr hcorrBd
  have hsum := finSum_le hterm
  rw [finSum_const] at hsum
  unfold l0CardLeafStopGapEff
  dsimp only [Δv] at hsum; rw [hres0] at hdec
  unfold BwenProblem.dualGap at hdec
  have hcorrEq : ∀ j : Fin p, B.xtVec (B.res β') j = B.corr β' j := fun _ => rfl
  simp only [hcorrEq] at hdec
  have hsub : finSum (fun j : Fin p => B.penCoord j (β' j) + B.conjCoord j (B.corr β' j) -
      B.corr β' j * β' j) =
    finSum (fun j : Fin p => B.penCoord j (β' j) + B.conjCoord j (B.corr β' j) -
      β' j * B.corr β' j) := finSum_congr fun j => by grind
  grind

/-! ## 2. Exact-Card Leaf Nudge Arithmetic & Objective Perturbation (`<= std3`) -/

private theorem rn_add_nonneg_tight {a b r : BitVec 64} {Bnd : Rat}
    (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true)
    (ha0 : 0 ≤ f64ValRat a) (hb0 : 0 ≤ f64ValRat b)
    (hle : f64ValRat a + f64ValRat b ≤ Bnd) (hB : Bnd ≤ pow2Z 650)
    (hRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a) (unpackFloat .d b)) r) :
    f64IsFinite r = true ∧ 0 ≤ f64ValRat r ∧
    (1 - u64) * (f64ValRat a + f64ValRat b) ≤ f64ValRat r ∧
    f64ValRat r ≤ (1 + u64) * (f64ValRat a + f64ValRat b) := by
  have ⟨hnn, hno⟩ := fadd_nearestOrOverflow haF hbF
  have heq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan hRel hnn
  have hrF : f64IsFinite r = true := by
    rw [heq]; refine f64IsFinite_of_nearestOrOverflow_lt hno ?_
    rw [rat_abs_eq, ite_eq_left (by grind)]
    exact pow2Z_le_lt_maxFinP (Rat.le_trans hle hB) (by omega)
  have hrel := fadd_exact_subnormal_relErr haF hbF (heq ▸ hrF)
  rw [← heq, rat_abs_eq (f64ValRat a + f64ValRat b), ite_eq_left (by grind), rat_abs_le_iff] at hrel
  exact ⟨hrF, rn_fadd_nonneg haF hbF ha0 hb0 hrF hRel, by grind, by grind⟩

private theorem nudge_sum4_bounds {axr lamM x2W rhoW s1W s2W s3W ljW : BitVec 64} {M : Rat}
    (hMnn : 0 ≤ M) (hM639 : M ≤ pow2Z 639)
    (haxrF : f64IsFinite axr = true) (haxrNN : 0 ≤ f64ValRat axr)
    (hlamMF : f64IsFinite lamM = true) (hlamMNN : 0 ≤ f64ValRat lamM)
    (hx2F : f64IsFinite x2W = true) (hx2NN : 0 ≤ f64ValRat x2W)
    (hrhoF : f64IsFinite rhoW = true) (hrhoNN : 0 ≤ f64ValRat rhoW)
    (hrawLe : 1 + f64ValRat axr + f64ValRat lamM + f64ValRat x2W + f64ValRat rhoW ≤ M)
    (hs1Rel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d 0x3FF0000000000000#64) (unpackFloat .d axr)) s1W)
    (hs2Rel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s1W) (unpackFloat .d lamM)) s2W)
    (hs3Rel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s2W) (unpackFloat .d x2W)) s3W)
    (hljRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s3W) (unpackFloat .d rhoW)) ljW) :
    f64IsFinite ljW = true ∧ 0 ≤ f64ValRat ljW ∧
    (15 / 16) * (1 + f64ValRat axr + f64ValRat lamM + f64ValRat x2W + f64ValRat rhoW) ≤
      f64ValRat ljW ∧
    f64ValRat ljW ≤ (17 / 16) * M := by
  have h1u2 : (1 + u64) ≤ 2 := by have := u64_le_half; grind
  have hM640 := pow2Z_two_mul_le hM639 (c := 640) (by omega)
  have hM641 := pow2Z_two_mul_le hM640 (c := 641) (by omega)
  have hM642 := pow2Z_two_mul_le hM641 (c := 642) (by omega)
  have ⟨hs1F, hs1NN, hs1Lo, hs1Hi⟩ := rn_add_nonneg_tight f64IsFinite_one haxrF
    (by rw [f64ValRat_one]; decide) haxrNN (by rw [f64ValRat_one]; grind)
    (Rat.le_trans hM639 (pow2Z_le_of_le (by omega))) hs1Rel
  rw [f64ValRat_one] at hs1Lo hs1Hi
  have hs1Le2 : f64ValRat s1W ≤ 2 * (1 + f64ValRat axr) := by
    have := Rat.mul_le_mul_of_nonneg_right h1u2 (show 0 ≤ 1 + f64ValRat axr by grind); grind
  have ⟨hs2F, hs2NN, hs2Lo, hs2Hi⟩ := rn_add_nonneg_tight hs1F hlamMF hs1NN hlamMNN
    (by grind : f64ValRat s1W + f64ValRat lamM ≤ 2 * M)
    (Rat.le_trans hM640 (pow2Z_le_of_le (by omega))) hs2Rel
  have hs2Le4 : f64ValRat s2W ≤ 4 * M := by
    have := Rat.mul_le_mul_of_nonneg_right h1u2 (show 0 ≤ f64ValRat s1W + f64ValRat lamM by grind)
    grind
  have h5M : 5 * M ≤ pow2Z 642 := by
    have : 5 * M ≤ 2 * (2 * (2 * M)) := by grind
    exact Rat.le_trans this hM642
  have ⟨hs3F, hs3NN, hs3Lo, hs3Hi⟩ := rn_add_nonneg_tight hs2F hx2F hs2NN hx2NN
    (by grind : f64ValRat s2W + f64ValRat x2W ≤ 5 * M)
    (Rat.le_trans h5M (pow2Z_le_of_le (by omega))) hs3Rel
  have hs3Le10 : f64ValRat s3W + f64ValRat rhoW ≤ 2 * (2 * (2 * (2 * M))) := by
    have := Rat.mul_le_mul_of_nonneg_right h1u2 (show 0 ≤ f64ValRat s2W + f64ValRat x2W by grind)
    grind
  have h16M : 2 * (2 * (2 * (2 * M))) ≤ pow2Z 643 := pow2Z_two_mul_le hM642 (c := 643) (by omega)
  have ⟨hljF, hljNN, hljLo, hljHi⟩ : f64IsFinite ljW = true ∧ 0 ≤ f64ValRat ljW ∧
      (1 - u64) * (f64ValRat s3W + f64ValRat rhoW) ≤ f64ValRat ljW ∧
      f64ValRat ljW ≤ (1 + u64) * (f64ValRat s3W + f64ValRat rhoW) := by
    have ⟨hnn, hno⟩ := fadd_nearestOrOverflow hs3F hrhoF
    have heq : ljW = f64Add s3W rhoW := floatResultRel_eq_pack_of_res_not_nan hljRel hnn
    have hrF : f64IsFinite ljW = true := by
      rw [heq]; refine f64IsFinite_of_nearestOrOverflow_lt hno ?_
      rw [rat_abs_eq, ite_eq_left (by grind)]
      exact pow2Z_le_lt_maxFinP (Rat.le_trans hs3Le10 h16M) (by omega)
    have hrel := fadd_exact_subnormal_relErr hs3F hrhoF (heq ▸ hrF)
    rw [← heq, rat_abs_eq (f64ValRat s3W + f64ValRat rhoW), ite_eq_left (by grind),
      rat_abs_le_iff] at hrel
    exact ⟨hrF, rn_fadd_nonneg hs3F hrhoF hs3NN hrhoNN hrF hljRel, by grind, by grind⟩
  have hu : u64 ≤ 1 / 128 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
  have h1uLo : (15 / 16 : Rat) ≤ (1 - u64) * (1 - u64) * (1 - u64) * (1 - u64) := by
    have h1 : (127 / 128 : Rat) ≤ 1 - u64 := by grind
    have h2 := rat_mul_le_mul (by grind) (by grind) h1 h1
    have h3 := rat_mul_le_mul (by grind) (by grind) h2 h2; grind
  have h1uHi : (1 + u64) * (1 + u64) * (1 + u64) * (1 + u64) ≤ 17 / 16 := by
    have h1 : 1 + u64 ≤ 129 / 128 := by grind
    have h2 := rat_mul_le_mul (by have := u64_pos; grind) (by have := u64_pos; grind) h1 h1
    have h2nn : 0 ≤ (1 + u64) * (1 + u64) :=
      Rat.mul_nonneg (by have := u64_pos; grind) (by have := u64_pos; grind)
    have h3 := rat_mul_le_mul h2nn h2nn h2 h2; grind
  have h01 : 0 ≤ 1 - u64 := by grind
  have hle1 : 1 - u64 ≤ 1 := by have := u64_pos; grind
  have hge1 : 1 ≤ 1 + u64 := by have := u64_pos; grind
  have h1p : 0 ≤ 1 + u64 := by grind
  have hLo : (15 / 16) * (1 + f64ValRat axr + f64ValRat lamM + f64ValRat x2W + f64ValRat rhoW) ≤
      f64ValRat ljW := by
    have hB : (1 - u64) * ((1 - u64) * (1 + f64ValRat axr) + f64ValRat lamM) ≤ f64ValRat s2W :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (by grind) h01) hs2Lo
    have hC : (1 - u64) * ((1 - u64) * ((1 - u64) * (1 + f64ValRat axr) + f64ValRat lamM) +
        f64ValRat x2W) ≤ f64ValRat s3W :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (by grind) h01) hs3Lo
    have hD : (1 - u64) * ((1 - u64) * ((1 - u64) * ((1 - u64) * (1 + f64ValRat axr) +
        f64ValRat lamM) + f64ValRat x2W) + f64ValRat rhoW) ≤ f64ValRat ljW :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (by grind) h01) hljLo
    have hS1 : (1 - u64) * (1 - u64) * (1 - u64) * (1 - u64) ≤ 1 - u64 := by
      have hm1 := rat_mul_le_mul h01 h01 hle1 hle1
      have hm2 := rat_mul_le_mul (Rat.mul_nonneg h01 h01) h01 hm1 hle1
      have hm3 := Rat.mul_le_mul_of_nonneg_right hm2 h01; grind
    have hS2 : (1 - u64) * (1 - u64) * (1 - u64) * (1 - u64) ≤ (1 - u64) * (1 - u64) := by
      have hm1 := rat_mul_le_mul h01 h01 hle1 hle1
      have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (Rat.mul_nonneg h01 h01); grind
    have hS3 : (1 - u64) * (1 - u64) * (1 - u64) * (1 - u64) ≤
        (1 - u64) * (1 - u64) * (1 - u64) := by
      have hm := Rat.mul_le_mul_of_nonneg_left hle1 (Rat.mul_nonneg (Rat.mul_nonneg h01 h01) h01)
      grind
    have m1 := Rat.mul_le_mul_of_nonneg_right hS3 hlamMNN
    have m2 := Rat.mul_le_mul_of_nonneg_right hS2 hx2NN
    have m3 := Rat.mul_le_mul_of_nonneg_right hS1 hrhoNN
    have m4 := Rat.mul_le_mul_of_nonneg_right h1uLo
      (show 0 ≤ 1 + f64ValRat axr + f64ValRat lamM + f64ValRat x2W + f64ValRat rhoW by grind)
    grind
  have hHi : f64ValRat ljW ≤ (17 / 16) * M := by
    have hB : f64ValRat s2W ≤ (1 + u64) * ((1 + u64) * (1 + f64ValRat axr) + f64ValRat lamM) :=
      Rat.le_trans hs2Hi (Rat.mul_le_mul_of_nonneg_left (by grind) h1p)
    have hC : f64ValRat s3W ≤ (1 + u64) * ((1 + u64) * ((1 + u64) * (1 + f64ValRat axr) +
        f64ValRat lamM) + f64ValRat x2W) :=
      Rat.le_trans hs3Hi (Rat.mul_le_mul_of_nonneg_left (by grind) h1p)
    have hD : f64ValRat ljW ≤ (1 + u64) * ((1 + u64) * ((1 + u64) * ((1 + u64) *
        (1 + f64ValRat axr) + f64ValRat lamM) + f64ValRat x2W) + f64ValRat rhoW) :=
      Rat.le_trans hljHi (Rat.mul_le_mul_of_nonneg_left (by grind) h1p)
    have hS1 : 1 + u64 ≤ (1 + u64) * (1 + u64) * (1 + u64) * (1 + u64) := by
      have hm1 := rat_mul_le_mul (by decide) (by decide) hge1 hge1
      have hm2 := rat_mul_le_mul (by grind) (by decide) hm1 hge1
      have hm3 := Rat.mul_le_mul_of_nonneg_left hm2 h1p; grind
    have hS2 : (1 + u64) * (1 + u64) ≤ (1 + u64) * (1 + u64) * (1 + u64) * (1 + u64) := by
      have hm1 := rat_mul_le_mul (by decide) (by decide) hge1 hge1
      have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (Rat.mul_nonneg h1p h1p); grind
    have hS3 : (1 + u64) * (1 + u64) * (1 + u64) ≤
        (1 + u64) * (1 + u64) * (1 + u64) * (1 + u64) := by
      have hm := Rat.mul_le_mul_of_nonneg_left hge1 (Rat.mul_nonneg (Rat.mul_nonneg h1p h1p) h1p)
      grind
    have m1 := Rat.mul_le_mul_of_nonneg_right hS3 hlamMNN
    have m2 := Rat.mul_le_mul_of_nonneg_right hS2 hx2NN
    have m3 := Rat.mul_le_mul_of_nonneg_right hS1 hrhoNN
    have m4 := Rat.mul_le_mul_of_nonneg_left hrawLe
      (by have := Rat.mul_nonneg h1p h1p; exact Rat.mul_nonneg this this)
    have m5 := Rat.mul_le_mul_of_nonneg_right h1uHi hMnn; grind
  exact ⟨hljF, hljNN, hLo, hHi⟩

private theorem f64ValRat_abs_le_maxFinP_loc {x : BitVec 64} (hx : f64IsFinite x = true) :
    (f64ValRat x).abs ≤ f64ValRat ivMaxFinP := by
  have hexp : f64Exp x < 2047 := (f64IsFinite_iff_exp_lt x).mp hx
  have hmant : f64Mant x ≤ 2 ^ 52 - 1 := by
    have h1 : f64Mant x ≤ (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat := by
      unfold f64Mant; rw [BitVec.toNat_and]; exact Nat.and_le_right
    have h2 : (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := rfl
    omega
  have habsEq : (f64ValRat x).abs = f64MagRat x := by
    unfold f64ValRat; have hnn := f64MagRat_nonneg x
    cases f64Sign x <;> simp only [Bool.false_eq_true, ↓reduceIte, rat_abs_neg] <;>
      rw [rat_abs_eq, ite_eq_left hnn]
  rw [habsEq, f64ValRat_maxFinP]
  unfold f64MagRat
  by_cases he0 : f64Exp x = 0
  · simp only [he0, beq_self_eq_true, ↓reduceIte]
    have h1 : (f64Mant x : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (by omega)
    exact rat_mul_le_mul Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos _)) h1
      (pow2Z_le_of_le (by omega))
  · simp only [beq_eq_false_iff_ne.mpr he0, Bool.false_eq_true, ↓reduceIte]
    have h1 : ((2 ^ 52 + f64Mant x : Nat) : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (by omega)
    exact rat_mul_le_mul Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos _)) h1
      (pow2Z_le_of_le (by omega))

private theorem nudge_div_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) {S : Rat} {ljW denomPW tolW denW scaledW : BitVec 64}
    (hS1 : 1 ≤ S) (hSLe : S ≤ (4 / 3) * l0CardNudgeLMax R)
    (hM639 : (4 / 3) * l0CardNudgeLMax R ≤ pow2Z 639)
    (hljF : f64IsFinite ljW = true) (hljNN : 0 ≤ f64ValRat ljW)
    (hljLo : (15 / 16) * S ≤ f64ValRat ljW)
    (hljHi : f64ValRat ljW ≤ (17 / 16) * ((4 / 3) * l0CardNudgeLMax R))
    (hdenPF : f64IsFinite denomPW = true) (hdenPV : f64ValRat denomPW = 4 * ((p + 1 : Nat) : Rat))
    (htolF : f64IsFinite tolW = true) (htolMin : l0CardNudgeMinTol R < f64ValRat tolW)
    (hdenRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d denomPW) (unpackFloat .d ljW)) denW)
    (hscRel : floatResultRel .d (UnpackedFloat.div .binary64
      (unpackFloat .d tolW) (unpackFloat .d denW)) scaledW) :
    f64IsFinite denW = true ∧ 0 < f64ValRat denW ∧ f64IsFinite scaledW = true ∧
    l0CardMinNudge ≤ f64ValRat scaledW ∧
    S * f64ValRat scaledW ≤ (9 / 8) * f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat)) := by
  have h1sNN : 0 ≤ l0CardNudgeLMax R := by grind
  have hdenPPos : 0 < f64ValRat denomPW := by
    rw [hdenPV]; have : (0 : Rat) < ((p + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _)
    grind
  have hdenP17 : f64ValRat denomPW ≤ pow2Z 17 := by
    rw [hdenPV]
    have hle : 4 * (p + 1) ≤ 2 ^ 17 := by unfold l0CardMaxP at hpM; omega
    have hcast : ((4 * (p + 1) : Nat) : Rat) ≤ pow2Z 17 := by
      change _ ≤ pow2Z ((17 : Nat) : Int); rw [pow2Z_ofNat_eq 17]
      exact Rat.natCast_le_natCast.mpr hle
    rw [Rat.natCast_mul] at hcast; grind
  have hljLe640 : f64ValRat ljW ≤ pow2Z 640 := by
    have h1 := pow2Z_two_mul_le hM639 (c := 640) (by omega); grind
  have ⟨hdenNN, hdenNO⟩ := fmul_nearestOrOverflow hdenPF hljF
  have hdenEq : denW = f64Mul denomPW ljW := floatResultRel_eq_pack_of_res_not_nan hdenRel hdenNN
  have hdenF : f64IsFinite denW = true := by
    rw [hdenEq]; refine f64IsFinite_of_nearestOrOverflow_lt hdenNO ?_
    rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg (Rat.le_of_lt hdenPPos) hljNN)]
    exact pow2Z_le_lt_maxFinP
      (pow2Z_mul_le (Rat.le_of_lt hdenPPos) hljNN hdenP17 hljLe640 (c := 657) (by omega)) (by omega)
  have hdenMix := fmul_mixedRnErr hdenPF hljF (hdenEq ▸ hdenF)
  unfold MixedRnErr at hdenMix; rw [← hdenEq, rat_abs_eq (f64ValRat denomPW * f64ValRat ljW),
    ite_eq_left (Rat.mul_nonneg (Rat.le_of_lt hdenPPos) hljNN), rat_abs_le_iff] at hdenMix
  have hdenGeS : (63 / 64) * (4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW) ≤ f64ValRat denW := by
    have hu : u64 ≤ 1 / 128 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
    have hprodGe : 7 ≤ 4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW := by
      have hp1 : 1 ≤ p := R.hDims.2.2.1
      have h2 : (2 : Rat) ≤ ((p + 1 : Nat) : Rat) := by
        change ((2 : Nat) : Rat) ≤ _; exact Rat.natCast_le_natCast.mpr (by omega)
      have h3 := rat_mul_le_mul (by decide : (0 : Rat) ≤ 8) (by grind : (0 : Rat) ≤ 15 / 16)
        (by grind : 8 ≤ 4 * ((p + 1 : Nat) : Rat)) (by grind : 15 / 16 ≤ f64ValRat ljW)
      grind
    have he : eta64 ≤ 1 / 64 := by
      have := eta64_le_pow2Z; have := pow2Z_le_of_le (show (-1075 : Int) ≤ -6 by omega)
      have h64 : pow2Z (-6) = 1 / 64 := by
        have := pow2Z_add 6 (-6)
        rw [show (6 : Int) + -6 = 0 by omega, pow2Z_zero, pow2Z_6_eq] at this; grind
      grind
    have hm := Rat.mul_le_mul_of_nonneg_right hu
      (by grind : 0 ≤ 4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW)
    rw [hdenPV] at hdenMix; grind
  have hdenGe4 : 4 ≤ f64ValRat denW := by
    have hp1 : 1 ≤ p := R.hDims.2.2.1
    have h2 : (2 : Rat) ≤ ((p + 1 : Nat) : Rat) := by
      change ((2 : Nat) : Rat) ≤ _; exact Rat.natCast_le_natCast.mpr (by omega)
    have h3 := rat_mul_le_mul (by decide : (0 : Rat) ≤ 8) (by grind : (0 : Rat) ≤ 15 / 16)
      (by grind : 8 ≤ 4 * ((p + 1 : Nat) : Rat)) (by grind : 15 / 16 ≤ f64ValRat ljW)
    grind
  have hdenPos : 0 < f64ValRat denW := by grind
  have htolPos : 0 < f64ValRat tolW := by
    unfold l0CardNudgeMinTol l0CardMinNudge at htolMin
    have hp1 : (0 : Rat) < ((p + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _)
    have hm := rat_mul_pos (rat_mul_pos (by grind : (0 : Rat) < 8 * ((p + 1 : Nat) : Rat))
      (by grind : (0 : Rat) < l0CardNudgeLMax R + 1)) (pow2Z_pos (-900))
    grind
  have ⟨hscNN, hscNO⟩ := fdiv_nearestOrOverflow htolF hdenF (by grind)
  have hscEq : scaledW = f64Div tolW denW := floatResultRel_eq_pack_of_res_not_nan hscRel hscNN
  have hscF : f64IsFinite scaledW = true := by
    rw [hscEq]; refine f64IsFinite_of_nearestOrOverflow_lt hscNO ?_
    have hqNN : 0 ≤ f64ValRat tolW / f64ValRat denW := rat_div_nonneg (Rat.le_of_lt htolPos) hdenPos
    rw [rat_abs_eq, ite_eq_left hqNN]
    have htolMax := f64ValRat_abs_le_maxFinP_loc htolF
    rw [rat_abs_eq, ite_eq_left (Rat.le_of_lt htolPos)] at htolMax
    have hinv := rat_one_div_le_one_div (by decide : (0 : Rat) < 4) hdenGe4
    have hm := rat_mul_le_mul (Rat.le_of_lt htolPos) (rat_div_nonneg (by decide) hdenPos)
      htolMax hinv
    have heq : f64ValRat tolW * (1 / f64ValRat denW) = f64ValRat tolW / f64ValRat denW := by grind
    have hmfPos : 0 < f64ValRat ivMaxFinP := by
      have := pow2Z_1023_lt_maxFinP; have := pow2Z_pos 1023; grind
    rw [heq] at hm; grind
  have hscMix := fdiv_mixedRnErr htolF hdenF (by grind) (hscEq ▸ hscF)
  unfold MixedRnErr at hscMix; rw [← hscEq, rat_abs_eq (f64ValRat tolW / f64ValRat denW),
    ite_eq_left (rat_div_nonneg (Rat.le_of_lt htolPos) hdenPos), rat_abs_le_iff] at hscMix
  have hdenUb : f64ValRat denW ≤ 6 * ((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1) := by
    have hdpNN := Rat.le_of_lt hdenPPos
    have hu : u64 ≤ 1 / 64 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
    have hm1 := Rat.mul_le_mul_of_nonneg_left hljHi hdpNN
    have hm2 := Rat.mul_le_mul_of_nonneg_right hu (Rat.mul_nonneg hdpNN hljNN)
    have he : eta64 ≤ 1 := by
      have := eta64_le_pow2Z; have := pow2Z_le_of_le (show (-1075 : Int) ≤ 0 by omega)
      rw [pow2Z_zero] at this; grind
    have hp1 : (1 : Rat) ≤ ((p + 1 : Nat) : Rat) := by
      change ((1 : Nat) : Rat) ≤ _; exact Rat.natCast_le_natCast.mpr (Nat.succ_pos _)
    rw [hdenPV] at hm1 hm2 hdenMix; grind
  have hscGeMin : l0CardMinNudge ≤ f64ValRat scaledW := by
    unfold l0CardNudgeMinTol at htolMin
    have h6pos : 0 < 6 * ((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1) := by
      have : (0 : Rat) < ((p + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _)
      exact rat_mul_pos (by grind) (by grind)
    have hinv := rat_one_div_le_one_div hdenPos hdenUb
    have hqGe : (4 / 3) * l0CardMinNudge ≤ f64ValRat tolW / f64ValRat denW := by
      have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt htolMin)
        (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) h6pos)
      have h2 := Rat.mul_le_mul_of_nonneg_left hinv (Rat.le_of_lt htolPos)
      have hne : ((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1) ≠ 0 := by grind
      have he1 : 8 * ((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1) * l0CardMinNudge *
          (1 / (6 * ((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1))) =
          (4 / 3) * l0CardMinNudge := by grind
      have he2 : f64ValRat tolW * (1 / f64ValRat denW) = f64ValRat tolW / f64ValRat denW := by grind
      rw [he1] at h1; rw [he2] at h2; grind
    have hu : u64 ≤ 1 / 8 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
    have hmnPos : 0 < l0CardMinNudge := pow2Z_pos (-900)
    have hm := rat_mul_le_mul (by grind : (0 : Rat) ≤ 7 / 8)
      (by grind : (0 : Rat) ≤ (4 / 3) * l0CardMinNudge)
      (by grind : (7 / 8 : Rat) ≤ 1 - u64) hqGe
    have he : eta64 ≤ (1 / 16) * l0CardMinNudge := by
      unfold eta64 l0CardMinNudge
      have h1 : pow2Z (-1075) ≤ pow2Z (-904) := pow2Z_le_of_le (by omega)
      have h2 : pow2Z (-900) = 16 * pow2Z (-904) := by
        rw [show (-900 : Int) = ((4 : Nat) : Int) + (-904) by omega, pow2Z_add, pow2Z_ofNat_eq 4]
        grind
      grind
    grind
  have h4pPos : 0 < 4 * ((p + 1 : Nat) : Rat) := by rw [← hdenPV]; exact hdenPPos
  have hSpos : 0 < S := by grind
  have hdenGeRaw : (945 / 1024) * (4 * ((p + 1 : Nat) : Rat) * S) ≤ f64ValRat denW := by
    have hm := Rat.mul_le_mul_of_nonneg_left hljLo (Rat.le_of_lt h4pPos); grind
  have hinv := rat_one_div_le_one_div (rat_mul_pos (by grind : (0 : Rat) < 945 / 1024)
    (rat_mul_pos h4pPos hSpos)) hdenGeRaw
  have hqUb : f64ValRat tolW / f64ValRat denW ≤
      (1024 / 945) * (f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat) * S)) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hinv (Rat.le_of_lt htolPos)
    have he1 : f64ValRat tolW * (1 / f64ValRat denW) = f64ValRat tolW / f64ValRat denW := by grind
    have he2 : f64ValRat tolW * (1 / (945 / 1024 * (4 * ((p + 1 : Nat) : Rat) * S))) =
        (1024 / 945) * (f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat) * S)) := by
      have : S ≠ 0 := by grind
      have : 4 * ((p + 1 : Nat) : Rat) ≠ 0 := by grind
      grind
    rwa [he1, he2] at hm
  have hSqUb : S * (f64ValRat tolW / f64ValRat denW) ≤
      (1024 / 945) * (f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat))) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hqUb (Rat.le_of_lt hSpos)
    have hcancel : S * ((1024 / 945) * (f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat) * S))) =
        (1024 / 945) * (f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat))) := by
      have : S ≠ 0 := by grind
      have : 4 * ((p + 1 : Nat) : Rat) ≠ 0 := by grind
      grind
    rwa [hcancel] at hm
  have hSeta : S * eta64 ≤ (1 / 64) * (f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat))) := by
    have hSLe2 : S ≤ 2 * (l0CardNudgeLMax R + 1) := by grind
    have he64 : eta64 ≤ (1 / 64) * l0CardMinNudge := by
      unfold eta64 l0CardMinNudge
      have h1 : pow2Z (-1075) ≤ pow2Z (-906) := pow2Z_le_of_le (by omega)
      have h2 : pow2Z (-900) = 64 * pow2Z (-906) := by
        rw [show (-900 : Int) = ((6 : Nat) : Int) + (-906) by omega, pow2Z_add, pow2Z_ofNat_eq 6]
        grind
      grind
    have hm := rat_mul_le_mul (Rat.le_of_lt hSpos) (Rat.le_of_lt eta64_pos) hSLe2 he64
    have htolDiv : 2 * (l0CardNudgeLMax R + 1) * l0CardMinNudge ≤
        f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat)) := by
      unfold l0CardNudgeMinTol at htolMin; rw [rat_le_div_iff h4pPos]; grind
    grind
  have hSsc := Rat.mul_le_mul_of_nonneg_left hscMix.2 (Rat.le_of_lt hSpos)
  have h1u1024 : (1 + u64) * (1024 / 945) + 1 / 64 ≤ 9 / 8 := by
    have := u64_mul_32_le_quarter; have := u64_pos; grind
  have hm1 := Rat.mul_le_mul_of_nonneg_left hSqUb (by have := u64_pos; grind : 0 ≤ 1 + u64)
  have hm2 := Rat.mul_le_mul_of_nonneg_right h1u1024 (rat_div_nonneg (Rat.le_of_lt htolPos) h4pPos)
  exact ⟨hdenF, hdenPos, hscF, hscGeMin, by grind⟩

/-- Exact RN-even arithmetic for one nudged `FIXED1` coordinate in `bwen_l0_card_node_propose`. -/
theorem l0_card_nudge_coord_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) {β : RVec p} {rVec : RVec n} (j : Fin p)
    (hβBox : B.BoxFeas β) (h0in : B.lo j ≤ 0 ∧ 0 ≤ B.hi j) (hnotZ : ¬(B.lo j = 0 ∧ B.hi j = 0))
    (hrRef : ∀ i : Fin n, (rVec i - B.res β i).abs ≤ l0LeafDeltaR0 R)
    {x2W xrW lpW lnW rhoW loW hiW tolW denomPW : BitVec 64}
    (hx2F : f64IsFinite x2W = true) (hx2NN : 0 ≤ f64ValRat x2W)
    (hx2Err : (f64ValRat x2W - B.colSq j).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i => (B.X i j * B.X i j).abs) + 2 * (n : Rat) * eta64)
    (hxrF : f64IsFinite xrW = true)
    (hxrErr : (f64ValRat xrW - dot (B.col j) rVec).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i => (B.X i j * rVec i).abs) + 2 * (n : Rat) * eta64)
    (hlpF : f64IsFinite lpW = true) (hlpV : f64ValRat lpW = B.lamPos j)
    (hlnF : f64IsFinite lnW = true) (hlnV : f64ValRat lnW = B.lamNeg j)
    (hrhoF : f64IsFinite rhoW = true) (hrhoV : f64ValRat rhoW = B.rho j)
    (hloF : f64IsFinite loW = true) (hloV : f64ValRat loW = B.lo j)
    (hhiF : f64IsFinite hiW = true) (hhiV : f64ValRat hiW = B.hi j)
    (htolF : f64IsFinite tolW = true) (htolMin : l0CardNudgeMinTol R < f64ValRat tolW)
    (hdenPF : f64IsFinite denomPW = true) (hdenPV : f64ValRat denomPW = 4 * ((p + 1 : Nat) : Rat))
    {s1W s2W s3W ljW denW scaledW : BitVec 64}
    (hlamM : let lamM := if fcmpLeaf .gt .d lpW lnW then lpW else lnW
      let axr := xrW &&& 0x7FFFFFFFFFFFFFFF#64
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d 0x3FF0000000000000#64) (unpackFloat .d axr)) s1W ∧
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d s1W) (unpackFloat .d lamM)) s2W ∧
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d s2W) (unpackFloat .d x2W)) s3W ∧
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d s3W) (unpackFloat .d rhoW)) ljW ∧
      floatResultRel .d (UnpackedFloat.mul .binary64
        (unpackFloat .d denomPW) (unpackFloat .d ljW)) denW ∧
      floatResultRel .d (UnpackedFloat.div .binary64
        (unpackFloat .d tolW) (unpackFloat .d denW)) scaledW) :
    let e0 := if f64IsFinite scaledW && fcmpLeaf .lt .d scaledW 0x3D719799812DEA11#64
      then scaledW else 0x3D719799812DEA11#64
    let e := if !f64IsFinite e0 || fcmpLeaf .lt .d e0 0x07B0000000000000#64
      then 0x07B0000000000000#64 else e0
    let bNew :=
      if fcmpLeaf .gt .d hiW 0#64 then
        if fcmpLeaf .gt .d e hiW then hiW else e
      else
        let ne := e ^^^ 0x8000000000000000#64
        if fcmpLeaf .lt .d ne loW then loW else ne
    f64IsFinite ljW = true ∧ 0 < f64ValRat ljW ∧
    f64IsFinite denW = true ∧ 0 < f64ValRat denW ∧
    f64IsFinite scaledW = true ∧
    f64IsFinite bNew = true ∧ f64ValRat bNew ≠ 0 ∧
    B.lo j ≤ f64ValRat bNew ∧ f64ValRat bNew ≤ B.hi j ∧
    (f64ValRat bNew).abs ≤ 1 ∧ (p : Rat) * (f64ValRat bNew).abs ≤ 1 ∧
    ((B.corr β j).abs + max (B.lamPos j) (B.lamNeg j) + B.colSq j + B.rho j) *
        (f64ValRat bNew).abs ≤
      ((3 / 2) * f64ValRat tolW + 4 * l0CardNudgeErr R) / (4 * ((p + 1 : Nat) : Rat)) := by
  have hL0 := l0_card_base_pow2_bounds R hpM
  have ⟨_, _, _, hMrHat416, hnMX2_420, _, _, _, _⟩ := hL0
  have hn20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
  have hp14 : (p : Rat) ≤ pow2Z 14 := cardMaxP_le_pow2Z14 hpM
  let lamM := if fcmpLeaf .gt .d lpW lnW then lpW else lnW
  let axr := xrW &&& 0x7FFFFFFFFFFFFFFF#64
  rcases hlamM with ⟨hs1Rel, hs2Rel, hs3Rel, hljRel, hdenRel, hscRel⟩
  have hlamMF : f64IsFinite lamM = true := by dsimp only [lamM]; split <;> assumption
  have hlamMV : f64ValRat lamM = max (B.lamPos j) (B.lamNeg j) := by
    dsimp only [lamM]
    by_cases hgt : fcmpLeaf .gt .d lpW lnW = true
    · simp only [hgt, ↓reduceIte]
      have h1 := (fcmpLeaf_eq_rat_gt hlpF hlnF).mp hgt
      rw [hlpV, hlnV] at h1
      change f64ValRat lpW = if B.lamPos j ≤ B.lamNeg j then B.lamNeg j else B.lamPos j
      simp [show ¬(B.lamPos j ≤ B.lamNeg j) by grind, hlpV]
    · simp only [hgt]
      have h1 : B.lamPos j ≤ B.lamNeg j :=
        Classical.byContradiction fun hc =>
          hgt ((fcmpLeaf_eq_rat_gt hlpF hlnF).mpr (by rw [hlpV, hlnV]; grind))
      change f64ValRat lnW = if B.lamPos j ≤ B.lamNeg j then B.lamNeg j else B.lamPos j
      simp [h1, hlnV]
  have hlamMNN : 0 ≤ f64ValRat lamM := by
    rw [hlamMV]; change 0 ≤ if B.lamPos j ≤ B.lamNeg j then B.lamNeg j else B.lamPos j
    have := (R.hlamNN j).1; have := (R.hlamNN j).2; split <;> grind
  have hlamMLe : f64ValRat lamM ≤ R.M_lam := by
    rw [hlamMV]; change (if B.lamPos j ≤ B.lamNeg j then B.lamNeg j else B.lamPos j) ≤ R.M_lam
    have := (R.hlam j).1; have := (R.hlam j).2; split <;> grind
  have hcolLe : B.colSq j ≤ (n : Rat) * ratSq R.M_X := by
    unfold BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq R.M_X]; simp [R.hMX, R.hX i j]
  have hcolAbsEq : finSum (fun i : Fin n => (B.X i j * B.X i j).abs) = B.colSq j := by
    unfold BwenProblem.colSq normSq BwenProblem.col
    refine finSum_congr fun i => ?_
    have hnn : 0 ≤ B.X i j * B.X i j := ratSq_nonneg (B.X i j)
    rw [rat_abs_eq, ite_eq_left hnn]; rfl
  have h2nu : 2 * (n : Rat) * u64 ≤ 1 / 4 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt u64_pos) hn20 u64_le_pow2Z
      (c := -33) (by omega)
    have h2 := pow2Z_two_mul_le h1 (c := -32) (by omega)
    have h3 : pow2Z (-32) ≤ 1 / 4 := by
      rw [← pow2Z_neg2_eq]; exact pow2Z_le_of_le (by omega)
    grind
  have h2ne : 2 * (n : Rat) * eta64 ≤ 1 / 16 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt eta64_pos) hn20 eta64_le_pow2Z
      (c := -1055) (by omega)
    have h2 := pow2Z_two_mul_le h1 (c := -1054) (by omega)
    have h3 : pow2Z (-1054) ≤ 1 / 16 := by
      have : (1 / 16 : Rat) = pow2Z (-4) := by
        have := pow2Z_add 4 (-4)
        rw [show (4 : Int) + -4 = 0 by omega, pow2Z_zero, pow2Z_4_eq] at this; grind
      rw [this]; exact pow2Z_le_of_le (by omega)
    grind
  have hcolLeX2 : B.colSq j ≤ (4 / 3) * f64ValRat x2W + 1 / 8 := by
    rw [hcolAbsEq] at hx2Err; have hcsqNN : 0 ≤ B.colSq j := normSq_nonneg _
    have hm := Rat.mul_le_mul_of_nonneg_right h2nu hcsqNN
    rw [rat_abs_le_iff] at hx2Err; grind
  have hrHat : ∀ i : Fin n, (rVec i).abs ≤ l0LeafMrHat R := fun i => by
    have htri := rat_abs_add_le (rVec i - B.res β i) (B.res β i)
    rw [show rVec i - B.res β i + B.res β i = rVec i by grind] at htri
    have hres := (regime_res_abs_le_Mr R hβBox i).2
    have hδLe : l0LeafDeltaR0 R ≤ l0LeafDeltaRMax R := by
      unfold l0LeafDeltaR0 l0LeafDeltaRMax
      have ha := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p))
        (Rat.le_of_lt u64_pos)) R.M_r_nonneg
      have hb := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos); grind
    have hc := hrRef i; unfold l0LeafMrHat; grind
  have hxrAbsSum : finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤
      (n : Rat) * R.M_X * l0LeafMrHat R := by
    have hc : (n : Rat) * R.M_X * l0LeafMrHat R = (n : Rat) * (R.M_X * l0LeafMrHat R) := by grind
    rw [hc, ← finSum_const (n := n)]
    refine finSum_le fun i => by
      rw [rat_abs_mul]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
        (hrHat i)
  have hxrDriftErr :
      (dot (B.col j) rVec - B.corr β j).abs ≤ (n : Rat) * R.M_X * l0LeafDeltaR0 R := by
    unfold BwenProblem.corr dot BwenProblem.col
    have heq : finSum (fun i => B.X i j * rVec i) - finSum (fun i => B.X i j * B.res β i) =
        finSum (fun i => B.X i j * (rVec i - B.res β i)) := by
      have h1 := finSum_sub (fun i => B.X i j * rVec i) (fun i => B.X i j * B.res β i)
      rw [← h1]; exact finSum_congr fun i => by grind
    rw [heq]; refine Rat.le_trans (finSum_abs_le _) ?_
    have hc : (n : Rat) * R.M_X * l0LeafDeltaR0 R =
        (n : Rat) * (R.M_X * l0LeafDeltaR0 R) := by grind
    rw [hc, ← finSum_const (n := n)]
    refine finSum_le fun i => by
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hrRef i)
  let errXr := 2 * (n : Rat) * (n : Rat) * u64 * R.M_X * l0LeafMrHat R + 2 * (n : Rat) * eta64 +
    (n : Rat) * R.M_X * l0LeafDeltaR0 R
  have hxrTotErr : (f64ValRat xrW - B.corr β j).abs ≤ errXr := by
    have htri := rat_abs_add_le
      (f64ValRat xrW - dot (B.col j) rVec) (dot (B.col j) rVec - B.corr β j)
    rw [show f64ValRat xrW - dot (B.col j) rVec + (dot (B.col j) rVec - B.corr β j) =
      f64ValRat xrW - B.corr β j by grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_left hxrAbsSum
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n)))
        (Rat.le_of_lt u64_pos))
    dsimp only [errXr]; grind
  have haxrF : f64IsFinite axr = true := by dsimp only [axr]; rw [f64IsFinite_fabs]; exact hxrF
  have haxrV : f64ValRat axr = (f64ValRat xrW).abs := f64ValRat_fabs xrW
  have haxrNN : 0 ≤ f64ValRat axr := by rw [haxrV]; exact rat_abs_nonneg _
  have hrhoNN : 0 ≤ f64ValRat rhoW := hrhoV ▸ B.hrho j
  have haxrLe : f64ValRat axr ≤ (5 / 4) * ((n : Rat) * R.M_X * l0LeafMrHat R) + 1 / 16 := by
    rw [haxrV]
    have hdotAbs : (dot (B.col j) rVec).abs ≤ (n : Rat) * R.M_X * l0LeafMrHat R := by
      unfold dot BwenProblem.col; exact Rat.le_trans (finSum_abs_le _) hxrAbsSum
    have ht := rat_abs_add_le (f64ValRat xrW - dot (B.col j) rVec) (dot (B.col j) rVec)
    rw [show f64ValRat xrW - dot (B.col j) rVec + dot (B.col j) rVec = f64ValRat xrW by grind] at ht
    have hm := Rat.mul_le_mul_of_nonneg_left hxrAbsSum
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n)))
        (Rat.le_of_lt u64_pos))
    have hm2 := Rat.mul_le_mul_of_nonneg_right h2nu
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX) (l0LeafMrHat_nonneg R))
    grind
  have hx2Le : f64ValRat x2W ≤ (5 / 4) * ((n : Rat) * ratSq R.M_X) + 1 / 16 := by
    rw [hcolAbsEq] at hx2Err
    have hm := Rat.mul_le_mul_of_nonneg_left hcolLe
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n)))
        (Rat.le_of_lt u64_pos))
    have hm2 := Rat.mul_le_mul_of_nonneg_right h2nu
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X))
    rw [rat_abs_le_iff] at hx2Err; grind
  have hNudge638 : l0CardNudgeLMax R ≤ pow2Z 638 := by
    unfold l0CardNudgeLMax
    have h1 := pow2Z_mul_le Rat.natCast_nonneg R.hMX hn20 R.hNoOverflow.1 (c := 220) (by omega)
    have h2 := pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg R.hMX) (l0LeafMrHat_nonneg R)
      h1 hMrHat416 (c := 636) (by omega)
    have h3 : (1 : Rat) ≤ pow2Z 200 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h4 := pow2Z_sum_le h3 R.hNoOverflow.2.2.2.1 (k := 200) (c := 201)
      (by omega) (by omega) (by omega)
    have h5 := pow2Z_sum_le hnMX2_420 R.hNoOverflow.2.2.2.2.1 (k := 420) (c := 421)
      (by omega) (by omega) (by omega)
    have h6 := pow2Z_sum_le h4 h5 (k := 421) (c := 422) (by omega) (by omega) (by omega)
    have h7 := pow2Z_sum_le h2 h6 (k := 636) (c := 637) (by omega) (by omega) (by omega)
    have h8 := pow2Z_le_of_le (show (637 : Int) ≤ 638 by omega); grind
  have h1sNN : 0 ≤ l0CardNudgeLMax R := by
    unfold l0CardNudgeLMax
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX)
      (l0LeafMrHat_nonneg R)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X)
    have := R.hMlam; have := R.hMρ; grind
  have hM639 : (4 / 3) * l0CardNudgeLMax R ≤ pow2Z 639 := by
    have h1 := pow2Z_two_mul_le hNudge638 (c := 639) (by omega); grind
  let S := 1 + f64ValRat axr + f64ValRat lamM + f64ValRat x2W + f64ValRat rhoW
  have hrawLe : S ≤ (4 / 3) * l0CardNudgeLMax R := by
    have hrhoLe : f64ValRat rhoW ≤ R.M_ρ := hrhoV ▸ R.hrhoHi j
    have hnxr : 0 ≤ (n : Rat) * R.M_X * l0LeafMrHat R :=
      Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg R.hMX) (l0LeafMrHat_nonneg R)
    have hnx2 : 0 ≤ (n : Rat) * ratSq R.M_X :=
      Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg R.M_X)
    dsimp only [S]; unfold l0CardNudgeLMax; have := R.hMlam; have := R.hMρ; grind
  have ⟨hljF, hljNN, hljLo, hljHi⟩ := nudge_sum4_bounds (M := (4 / 3) * l0CardNudgeLMax R)
    (by grind) hM639 haxrF haxrNN hlamMF hlamMNN hx2F hx2NN hrhoF hrhoNN hrawLe
    hs1Rel hs2Rel hs3Rel hljRel
  have hljPos : 0 < f64ValRat ljW := by grind
  have ⟨hdenF, hdenPos, hscF, hscGeMin, hprodRaw⟩ := nudge_div_step R hpM (S := S)
    (by dsimp only [S]; grind) hrawLe hM639 hljF hljNN hljLo hljHi hdenPF hdenPV htolF htolMin
    hdenRel hscRel
  -- Resolve `e0`, `e`, and `bNew`
  let e0 := if f64IsFinite scaledW && fcmpLeaf .lt .d scaledW 0x3D719799812DEA11#64
    then scaledW else 0x3D719799812DEA11#64
  let e := if !f64IsFinite e0 || fcmpLeaf .lt .d e0 0x07B0000000000000#64
    then 0x07B0000000000000#64 else e0
  have he0F : f64IsFinite e0 = true := by
    dsimp only [e0]; split; exact hscF; exact f64IsFinite_1e12
  have he0Bds : l0CardMinNudge ≤ f64ValRat e0 ∧ f64ValRat e0 ≤ f64ValRat scaledW ∧
      f64ValRat e0 ≤ pow2Z (-39) := by
    have ⟨h12Lo, h12Hi⟩ := f64ValRat_1e12_bounds
    dsimp only [e0]
    by_cases hlt : fcmpLeaf .lt .d scaledW 0x3D719799812DEA11#64 = true
    · simp only [hscF, hlt, Bool.and_self, ↓reduceIte]
      have hltR := (fcmpLeaf_eq_rat_lt hscF f64IsFinite_1e12).mp hlt
      exact ⟨hscGeMin, Rat.le_refl, Rat.le_trans (Rat.le_of_lt hltR) h12Hi⟩
    · simp only [hscF, hlt, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hgeR : f64ValRat 0x3D719799812DEA11#64 ≤ f64ValRat scaledW :=
        Classical.byContradiction fun hc =>
          hlt ((fcmpLeaf_eq_rat_lt hscF f64IsFinite_1e12).mpr (by grind))
      exact ⟨h12Lo, hgeR, h12Hi⟩
  have heEq : e = e0 := by
    dsimp only [e]
    have hnotLt : fcmpLeaf .lt .d e0 0x07B0000000000000#64 = false := by
      cases h : fcmpLeaf .lt .d e0 0x07B0000000000000#64 with
      | false => rfl
      | true =>
        have hlt := (fcmpLeaf_eq_rat_lt he0F f64IsFinite_minNudge).mp h
        rw [f64ValRat_minNudge] at hlt; grind
    simp [he0F, hnotLt]
  have heF : f64IsFinite e = true := heEq ▸ he0F
  have hePos : 0 < f64ValRat e := by
    rw [heEq]; have : (0 : Rat) < l0CardMinNudge := pow2Z_pos (-900); grind
  have heLeSc : f64ValRat e ≤ f64ValRat scaledW := heEq ▸ he0Bds.2.1
  have heLe39 : f64ValRat e ≤ pow2Z (-39) := heEq ▸ he0Bds.2.2
  have h1pLe1 : (p : Rat) * pow2Z (-39) ≤ 1 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos (-39))) hp14 Rat.le_refl
      (c := 0) (by omega)
    rwa [pow2Z_zero] at h1
  have h39Le1 : pow2Z (-39) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  let bNew :=
    if fcmpLeaf .gt .d hiW 0#64 then
      if fcmpLeaf .gt .d e hiW then hiW else e
    else
      let ne := e ^^^ 0x8000000000000000#64
      if fcmpLeaf .lt .d ne loW then loW else ne
  have hbNewProps : f64IsFinite bNew = true ∧ f64ValRat bNew ≠ 0 ∧
      B.lo j ≤ f64ValRat bNew ∧ f64ValRat bNew ≤ B.hi j ∧
      (f64ValRat bNew).abs ≤ f64ValRat e ∧ (f64ValRat bNew).abs ≤ R.M_β := by
    dsimp only [bNew]
    by_cases hhiPos : fcmpLeaf .gt .d hiW 0#64 = true
    · simp only [hhiPos, ↓reduceIte]
      have hhiGt : 0 < B.hi j := by
        have := (fcmpLeaf_eq_rat_gt hhiF f64IsFinite_zero).mp hhiPos
        rwa [f64ValRat_zero, hhiV] at this
      by_cases hegt : fcmpLeaf .gt .d e hiW = true
      · simp only [hegt, ↓reduceIte]
        have hgt := (fcmpLeaf_eq_rat_gt heF hhiF).mp hegt
        rw [hhiV] at hgt ⊢
        exact ⟨hhiF, by grind, by grind, Rat.le_refl,
          by rw [rat_abs_eq, ite_eq_left (by grind)]; grind, (R.hbox j).2⟩
      · simp only [hegt, Bool.false_eq_true, ↓reduceIte]
        have hle : f64ValRat e ≤ B.hi j :=
          Classical.byContradiction fun hc =>
            hegt ((fcmpLeaf_eq_rat_gt heF hhiF).mpr (by rw [hhiV]; grind))
        have hhiAbs := (R.hbox j).2
        rw [rat_abs_eq (B.hi j), ite_eq_left (by grind)] at hhiAbs
        exact ⟨heF, by grind, by grind, hle,
          by rw [rat_abs_eq, ite_eq_left (Rat.le_of_lt hePos)]; exact Rat.le_refl,
          by rw [rat_abs_eq, ite_eq_left (Rat.le_of_lt hePos)]; grind⟩
    · simp only [hhiPos, Bool.false_eq_true, ↓reduceIte]
      have hhi0 : B.hi j = 0 := by
        have hle0 : B.hi j ≤ 0 :=
          Classical.byContradiction fun hc =>
            hhiPos ((fcmpLeaf_eq_rat_gt hhiF f64IsFinite_zero).mpr
              (by rw [f64ValRat_zero, hhiV]; grind))
        grind
      have hloNeg : B.lo j < 0 :=
        Classical.byContradiction fun hc => hnotZ ⟨by grind, hhi0⟩
      have hneF : f64IsFinite (e ^^^ 0x8000000000000000#64) = true := by rwa [f64IsFinite_fneg]
      have hneV : f64ValRat (e ^^^ 0x8000000000000000#64) = -f64ValRat e := f64ValRat_neg e
      by_cases hnelt : fcmpLeaf .lt .d (e ^^^ 0x8000000000000000#64) loW = true
      · simp only [hnelt, ↓reduceIte]
        have hlt := (fcmpLeaf_eq_rat_lt hneF hloF).mp hnelt
        rw [hneV, hloV] at hlt; rw [hloV]
        exact ⟨hloF, by grind, Rat.le_refl, by grind,
          by rw [rat_abs_eq, ite_eq_right (by grind)]; grind, (R.hbox j).1⟩
      · simp only [hnelt, Bool.false_eq_true, ↓reduceIte]
        have hge : B.lo j ≤ -f64ValRat e :=
          Classical.byContradiction fun hc =>
            hnelt ((fcmpLeaf_eq_rat_lt hneF hloF).mpr (by rw [hneV, hloV]; grind))
        have hloAbs := (R.hbox j).1
        rw [rat_abs_eq (B.lo j), ite_eq_right (by grind)] at hloAbs
        rw [hneV]
        exact ⟨hneF, by grind, hge, by grind,
          by rw [rat_abs_neg, rat_abs_eq, ite_eq_left (Rat.le_of_lt hePos)]; exact Rat.le_refl,
          by rw [rat_abs_neg, rat_abs_eq, ite_eq_left (Rat.le_of_lt hePos)]; grind⟩
  obtain ⟨hbF, hbNe, hbLo, hbHi, hbAbsE, hbAbsMb⟩ := hbNewProps
  have hbAbs1 : (f64ValRat bNew).abs ≤ 1 := Rat.le_trans hbAbsE (Rat.le_trans heLe39 h39Le1)
  have hpbAbs1 : (p : Rat) * (f64ValRat bNew).abs ≤ 1 :=
    Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hbAbsE heLe39) Rat.natCast_nonneg) h1pLe1
  have hLexactLe : (B.corr β j).abs + max (B.lamPos j) (B.lamNeg j) + B.colSq j + B.rho j ≤
      (4 / 3) * S + errXr := by
    have hcorrLe : (B.corr β j).abs ≤ f64ValRat axr + errXr := by
      have ht := rat_abs_add_le (B.corr β j - f64ValRat xrW) (f64ValRat xrW)
      rw [show B.corr β j - f64ValRat xrW + f64ValRat xrW = B.corr β j by grind] at ht
      have hsym : (B.corr β j - f64ValRat xrW).abs = (f64ValRat xrW - B.corr β j).abs := by
        rw [show B.corr β j - f64ValRat xrW = -(f64ValRat xrW - B.corr β j) by grind, rat_abs_neg]
      rw [haxrV]; grind
    dsimp only [S]; rw [← hlamMV, ← hrhoV]; grind
  have h1 := Rat.mul_le_mul_of_nonneg_right hLexactLe (rat_abs_nonneg (f64ValRat bNew))
  have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hbAbsE heLeSc)
    (show 0 ≤ (4 / 3) * S by dsimp only [S]; grind)
  have herrNN : 0 ≤ errXr := Rat.le_trans (rat_abs_nonneg _) hxrTotErr
  have h3 := Rat.mul_le_mul_of_nonneg_left hbAbsMb herrNN
  have h4 : errXr * R.M_β = 4 * l0CardNudgeErr R / (4 * ((p + 1 : Nat) : Rat)) := by
    unfold l0CardNudgeErr; dsimp only [errXr]
    have hne : ((p + 1 : Nat) : Rat) ≠ 0 := by
      have : (0 : Rat) < ((p + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _); grind
    grind
  refine ⟨hljF, hljPos, hdenF, hdenPos, hscF, hbF, hbNe, hbLo, hbHi, hbAbs1, hpbAbs1, ?_⟩
  grind

/-- Combines `l0_card_nudge_coord_step` across all `p` coords via `bwen_nudge_obj_increase_le`! -/
theorem l0_card_nudge_obj_le {n p : Nat} (B : BwenProblem n p) (R : BwenBoxRegime B)
    {β β' : RVec p} {tol : Rat} (htol : 0 ≤ tol)
    (hZeroOrEq : ∀ j : Fin p, β' j = β j ∨ β j = 0)
    (hBound : ∀ j : Fin p, β' j ≠ β j →
      (β' j).abs ≤ 1 ∧ (p : Rat) * (β' j).abs ≤ 1 ∧
      ((B.corr β j).abs + max (B.lamPos j) (B.lamNeg j) + B.colSq j + B.rho j) * (β' j).abs ≤
        ((3 / 2) * tol + 4 * l0CardNudgeErr R) / (4 * ((p + 1 : Nat) : Rat))) :
    B.obj β' - B.obj β ≤ (3 / 8) * tol + l0CardNudgeErr R := by
  have hnn : 0 ≤ (3 / 2) * tol + 4 * l0CardNudgeErr R := by
    have := l0CardNudgeErr_nonneg R; grind
  have h := bwen_nudge_obj_increase_le B (tol := (3 / 2) * tol + 4 * l0CardNudgeErr R) hnn
    hZeroOrEq hBound
  grind

#assert_std3 l0_card_early_stop_dual_gap
#assert_std3 l0_card_nudge_coord_step
#assert_std3 l0_card_nudge_obj_le

end

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafNudgeMath
