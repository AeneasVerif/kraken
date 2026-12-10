/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.VerifiedSolveCore`: Code-Level Convergence WP Proofs (`<= std3`)

Verifies the safeguarded start gate and core monotone solver of `bwen_verified_solver.h`:
1. `bwen_vsolv_safeguarded_start_wp`: certified 0-cycle warm-start exit and interval objective
   safeguard gate `P_hi(beta) <= P_lo(beta_0)` with rollback to `bwenZeroClamp`.
2. `bwen_vsolv_solve_core_wp`: code-level Tier-1 convergence directly on `Func.wp` for BOTH
   strongly-convex (`ρMin > 0` geometric-with-floor) AND non-strongly-convex (`ρ = 0` reciprocal
   `O(1/K)` trapping) regimes, plus certified a posteriori Fenchel duality on `return true`.
3. `bwen_vsolv_solve_core_tier2_dgn_wp`: bonus Tier-2 Devolder–Glineur–Nesterov `(δ, L)`-oracle
   telescoping `O(L R² / (2 K)) + δ` convergence bridge directly on `Func.wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Struct Framing, Null-Split, & Zero-Clamp Bit-Level Helpers -/

private theorem array64_split_null (p : BitVec 64) (ws : List (BitVec 64)) :
    array64 p ws =
      ((if p = 0#64 then emp else array64 p ws) ⋆
       (if p = 0#64 then array64 p ws else emp)) := by
  by_cases h : p = 0#64 <;> simp [h, emp_sep, sep_emp]

private theorem bwenVsolvCfgMem_eq_cells (cfgPtr : BitVec 64) (cfg : BwenVsolvCfgStruct) :
    BwenVsolvCfgMem cfgPtr cfg =
      (cell64 cfgPtr cfg.tol ⋆
       cell64 (cfgPtr + 8#64) cfg.maxIters ⋆
       cell (t := i32) (cfgPtr + 16#64) cfg.enableScreen ⋆
       cell (t := i32) (cfgPtr + 20#64) cfg.checkFreq ⋆
       cell (t := i32) (cfgPtr + 24#64) cfg.warmStart ⋆
       cell (t := i32) (cfgPtr + 28#64) cfg.reserved) := by
  unfold BwenVsolvCfgMem BwenVsolvCfgStruct.toWords
  change (cell64 cfgPtr cfg.tol ⋆
    (cell64 (cfgPtr + 8#64) cfg.maxIters ⋆
      (cell64 (cfgPtr + 8#64 + 8#64) (u32PairToU64 cfg.enableScreen cfg.checkFreq) ⋆
        (cell64 (cfgPtr + 8#64 + 8#64 + 8#64) (u32PairToU64 cfg.warmStart cfg.reserved) ⋆
          emp)))) = _
  rw [show cfgPtr + 8#64 + 8#64 = cfgPtr + 16#64 by bv_omega,
      show cfgPtr + 16#64 + 8#64 = cfgPtr + 24#64 by bv_omega,
      ← cell_i32_pair_eq_cell64 (cfgPtr + 16#64) cfg.enableScreen cfg.checkFreq,
      ← cell_i32_pair_eq_cell64 (cfgPtr + 24#64) cfg.warmStart cfg.reserved,
      show cfgPtr + 16#64 + 4 = cfgPtr + 20#64 by bv_omega,
      show cfgPtr + 24#64 + 4 = cfgPtr + 28#64 by bv_omega, sep_emp]
  ac_rfl

private theorem bwenVsolvStateMem_split_cert (stPtr : BitVec 64) (st : BwenVsolvStateStruct) :
    BwenVsolvStateMem stPtr st =
      (BwenCertOutMem stPtr st.cert ⋆
       array64 (stPtr + 72#64)
         [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
          st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters]) := by
  unfold BwenVsolvStateMem BwenVsolvStateStruct.toWords BwenCertOutMem
  rw [array64_append, bwenCertOutStruct_toWords_length]

private def VsolvPtrsEq (st' st : BwenVsolvStateStruct) : Prop :=
  st'.pBeta = st.pBeta ∧ st'.pTheta = st.pTheta ∧ st'.pScreen = st.pScreen ∧
  st'.pColNorm2 = st.pColNorm2 ∧ st'.pColNormHi = st.pColNormHi ∧
  st'.pGrpFrob = st.pGrpFrob ∧ st'.pR = st.pR ∧ st'.pWork2n = st.pWork2n ∧
  st'.pBetaPrev = st.pBetaPrev ∧ st'.pBetaTmp = st.pBetaTmp ∧ st'.pRTmp = st.pRTmp

private theorem vsolvPtrsEq_refl (st : BwenVsolvStateStruct) : VsolvPtrsEq st st :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem vsolvPtrsEq_trans {a b c : BwenVsolvStateStruct}
    (h1 : VsolvPtrsEq a b) (h2 : VsolvPtrsEq b c) : VsolvPtrsEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2.2⟩

private def ivClamp0 (loW hiW : BitVec 64) : BitVec 64 :=
  if fcmpLeaf .lt .d 0#64 loW then loW
  else if fcmpLeaf .gt .d 0#64 hiW then hiW
  else 0#64

private theorem decodeLoBound_not_nan {w : BitVec 64} {opt : Option Rat}
    (h : decodeLoBound w = some opt) :
    ¬((9218868437227405312#64 : BitVec 64).toNat < (w &&& 9223372036854775807#64).toNat) := by
  intro hlt
  have hbv : ivExpMask < (w &&& ivAbsMask) := BitVec.lt_def.mpr hlt
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite w = true
  · have hnan := (f64IsNaN_iff w).mpr hbv
    rw [isFloatNaN_of_f64IsFinite_true hf] at hnan
    cases hnan
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hni
      have heq : w = 0xFFF0000000000000#64 := beq_iff_eq.mp hni
      subst heq; exact absurd hbv (by decide)
    · cases h

private theorem decodeHiBound_not_nan {w : BitVec 64} {opt : Option Rat}
    (h : decodeHiBound w = some opt) :
    ¬((9218868437227405312#64 : BitVec 64).toNat < (w &&& 9223372036854775807#64).toNat) := by
  intro hlt
  have hbv : ivExpMask < (w &&& ivAbsMask) := BitVec.lt_def.mpr hlt
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite w = true
  · have hnan := (f64IsNaN_iff w).mpr hbv
    rw [isFloatNaN_of_f64IsFinite_true hf] at hnan
    cases hnan
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hpi
      have heq : w = 0x7FF0000000000000#64 := beq_iff_eq.mp hpi
      subst heq; exact absurd hbv (by decide)
    · cases h

private theorem decodeLoBound_some_some {w : BitVec 64} {v : Rat}
    (h : decodeLoBound w = some (some v)) :
    f64IsFinite w = true ∧ f64ValRat w = v := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h
    exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> cases h

private theorem decodeHiBound_some_some {w : BitVec 64} {v : Rat}
    (h : decodeHiBound w = some (some v)) :
    f64IsFinite w = true ∧ f64ValRat w = v := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h
    exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> cases h

/-! ## 2. Pure Tier-1 & Tier-2 Convergence Lemmas (`<= std3`) -/

/-- Exact rational baseline start `clamp(0, lo[j], hi[j])` on possibly infinite `UnifiedProb`
box bounds (`none` = `±∞`). -/
@[expose] public def unifiedZeroClamp (P : UnifiedProb) : RVec P.p :=
  fun j =>
    match P.lo j, P.hi j with
    | some l, some h => ratClamp l h 0
    | some l, none => if 0 < l then l else 0
    | none, some h => if h < 0 then h else 0
    | none, none => 0

private theorem ivClamp0_valRat_eq_unifiedZeroClamp {ps : BwenProbStruct} {pb : ProbBufs}
    {P : UnifiedProb} (hVal : ValidatedProb ps pb P) (j : Fin P.p) :
    let loW := pb.loWs.getD j.val 0#64
    let hiW := pb.hiWs.getD j.val 0#64
    f64IsFinite (ivClamp0 loW hiW) = true ∧
    f64ValRat (ivClamp0 loW hiW) = unifiedZeroClamp P j := by
  have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j
  have hloD : decodeLoBound (pb.loWs.getD j.val 0#64) = some (P.lo j) := hC.2.2.2.2.2.2.1
  have hhiD : decodeHiBound (pb.hiWs.getD j.val 0#64) = some (P.hi j) := hC.2.2.2.2.2.2.2
  have hbox := P.hbox j
  have hltNinf : fcmpLeaf .lt .d 0#64 0xFFF0000000000000#64 = false := by decide
  have hgtPinf : fcmpLeaf .gt .d 0#64 0x7FF0000000000000#64 = false := by decide
  dsimp only [ivClamp0, unifiedZeroClamp]
  cases hlo : P.lo j with
  | none =>
    rw [hlo] at hloD hbox
    have hloEq : pb.loWs.getD j.val 0#64 = 0xFFF0000000000000#64 := by
      unfold decodeLoBound at hloD
      by_cases hf : f64IsFinite (pb.loWs.getD j.val 0#64) = true
      · simp only [hf, ↓reduceIte] at hloD; cases hloD
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hloD
        split at hloD
        · exact beq_iff_eq.mp ‹_›
        · cases hloD
    rw [hloEq, hltNinf]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases hhi : P.hi j with
    | none =>
      rw [hhi] at hhiD
      have hhiEq : pb.hiWs.getD j.val 0#64 = 0x7FF0000000000000#64 := by
        unfold decodeHiBound at hhiD
        by_cases hf : f64IsFinite (pb.hiWs.getD j.val 0#64) = true
        · simp only [hf, ↓reduceIte] at hhiD; cases hhiD
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD
          split at hhiD
          · exact beq_iff_eq.mp ‹_›
          · cases hhiD
      rw [hhiEq, hgtPinf]; simp [f64IsFinite_zero, f64ValRat_zero]
    | some hv =>
      rw [hhi] at hhiD
      obtain ⟨hhiF, hhiV⟩ := decodeHiBound_some_some hhiD
      by_cases hgt : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD j.val 0#64) = true
      · have hlt : hv < 0 := by
          have := (fcmpLeaf_eq_rat_gt f64IsFinite_zero hhiF).mp hgt
          rw [f64ValRat_zero, hhiV] at this; exact this
        simp only [hgt, hlt, ↓reduceIte]; exact ⟨hhiF, hhiV⟩
      · have hnlt : ¬(hv < 0) := fun hc => hgt ((fcmpLeaf_eq_rat_gt f64IsFinite_zero hhiF).mpr
          (by rw [f64ValRat_zero, hhiV]; exact hc))
        simp only [hgt, hnlt, ↓reduceIte]; exact ⟨f64IsFinite_zero, f64ValRat_zero⟩
  | some lv =>
    rw [hlo] at hloD hbox
    obtain ⟨hloF, hloV⟩ := decodeLoBound_some_some hloD
    cases hhi : P.hi j with
    | none =>
      rw [hhi] at hhiD
      have hhiEq : pb.hiWs.getD j.val 0#64 = 0x7FF0000000000000#64 := by
        unfold decodeHiBound at hhiD
        by_cases hf : f64IsFinite (pb.hiWs.getD j.val 0#64) = true
        · simp only [hf, ↓reduceIte] at hhiD; cases hhiD
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD
          split at hhiD
          · exact beq_iff_eq.mp ‹_›
          · cases hhiD
      rw [hhiEq, hgtPinf]
      by_cases hlt : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.val 0#64) = true
      · have hpos : 0 < lv := by
          have := (fcmpLeaf_eq_rat_lt f64IsFinite_zero hloF).mp hlt
          rw [f64ValRat_zero, hloV] at this; exact this
        simp only [hlt, hpos, ↓reduceIte]; exact ⟨hloF, hloV⟩
      · have hnpos : ¬(0 < lv) := fun hc => hlt ((fcmpLeaf_eq_rat_lt f64IsFinite_zero hloF).mpr
          (by rw [f64ValRat_zero, hloV]; exact hc))
        simp only [hlt, hnpos, Bool.false_eq_true, ↓reduceIte]
        exact ⟨f64IsFinite_zero, f64ValRat_zero⟩
    | some hv =>
      rw [hhi] at hhiD hbox
      obtain ⟨hhiF, hhiV⟩ := decodeHiBound_some_some hhiD
      have hord : lv ≤ hv := of_decide_eq_true hbox
      have ⟨hf, hval, _, _⟩ :=
        ivClamp_zero_eq_bwenZeroClamp hloF hhiF (by rw [hloV, hhiV]; exact hord)
      rw [hloV, hhiV] at hval
      exact ⟨hf, hval⟩

private theorem bwenVsolvMaxItersEff_pos (cfg : BwenVsolvCfgStruct) :
    0 < bwenVsolvMaxItersEff cfg := by
  unfold bwenVsolvMaxItersEff
  by_cases h : cfg.maxIters = 0#64
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hne : cfg.maxIters.toNat ≠ 0 := fun hz =>
      h (BitVec.eq_of_toNat_eq (by simpa using hz))
    omega

private theorem bwenCycleFactorQ_bounds (p : Nat) {ρMin L : Rat} (hρ : 0 < ρMin) :
    0 ≤ bwenCycleFactorQ p ρMin L ∧ bwenCycleFactorQ p ρMin L < 1 := by
  let c := bwenCycleRatioC p ρMin L
  have hcNN : 0 ≤ c := by
    dsimp only [c, bwenCycleRatioC]
    exact rat_div_nonneg
      (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind) (ratSq_nonneg L))
      (rat_mul_pos hρ hρ)
  have h1cPos : 0 < 1 + c := by grind
  refine ⟨rat_div_nonneg hcNN h1cPos, ?_⟩
  change c / (1 + c) < 1
  have hdiv := rat_div_le_div_of_nonneg_right (show c ≤ 1 + c by grind) h1cPos
  have hne : c / (1 + c) ≠ 1 := fun h => by
    have := congrArg (· * (1 + c)) h; grind
  have h1 : (1 + c) / (1 + c) = 1 := by grind
  rw [h1] at hdiv; grind

private theorem tier1_zeroClamp_arr_eq {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) {ws : List (BitVec 64)}
    (hws : ∀ j : Fin P.p, ws.getD j.val 0#64 =
      ivClamp0 (pb.loWs.getD j.val 0#64) (pb.hiWs.getD j.val 0#64))
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    (∀ j : Fin P.p, f64IsFinite (ws.getD j.val 0#64) = true) ∧
    (fun j : Fin P.p => f64ValRat (ws.getD j.val 0#64)) = bwenZeroClamp B := by
  intro B
  have hcoord : ∀ j : Fin P.p,
      f64IsFinite (ws.getD j.val 0#64) = true ∧
      f64ValRat (ws.getD j.val 0#64) = bwenZeroClamp B j := by
    intro j
    rw [hws j]
    have ⟨hf, hv⟩ := ivClamp0_valRat_eq_unifiedZeroClamp hVal j
    refine ⟨hf, ?_⟩
    rw [hv]; unfold unifiedZeroClamp bwenZeroClamp
    rw [hlo j, hhi j]; rfl
  exact ⟨fun j => (hcoord j).1, funext fun j => (hcoord j).2⟩

/-- Baseline Tier-1 safeguarded-start postcondition shared by rollback and cold-start. -/
private def Tier1StartOk (P : UnifiedProb) (betaWs : List (BitVec 64)) : Prop :=
  ∀ (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j),
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
    B.BoxFeas β ∧
    (P.ng = 0 → B.obj β ≤ B.obj (bwenZeroClamp B))

private theorem tier1StartOk_of_zeroClamp {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) {ws : List (BitVec 64)}
    (hws : ∀ j : Fin P.p, ws.getD j.val 0#64 =
      ivClamp0 (pb.loWs.getD j.val 0#64) (pb.hiWs.getD j.val 0#64)) :
    Tier1StartOk P ws := by
  intro loVal hiVal hlo hhi hcurv
  obtain ⟨hfin, heq⟩ := tier1_zeroClamp_arr_eq hVal hws loVal hiVal hlo hhi hcurv
  dsimp only
  refine ⟨hfin, heq ▸ bwenZeroClamp_boxFeas _, fun _ => ?_⟩
  rw [heq]; exact Rat.le_refl

private theorem tier1StartOk_of_primal_gate {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) {betaWs prevWs : List (BitVec 64)} {pLo pHi : BitVec 64}
    (hprev : ∀ j : Fin P.p, prevWs.getD j.val 0#64 =
      ivClamp0 (pb.loWs.getD j.val 0#64) (pb.hiWs.getD j.val 0#64))
    (hPloF : f64IsFinite pLo = true)
    (hPloBd : ∀ sβ : Fin P.effNg → Rat,
      P.NormBounds (fun j => f64ValRat (prevWs.getD j.val 0#64)) sβ →
      f64ValRat pLo ≤ P.unifiedObj (fun j => f64ValRat (prevWs.getD j.val 0#64)) sβ)
    (hPhiF : f64IsFinite pHi = true)
    (hBetaFin : ∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true)
    (hBox : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hPhiEx : ∃ sβ : Fin P.effNg → Rat,
      P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ∧
      P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ≤ f64ValRat pHi)
    (hCmp : fcmpLeaf .le .d pHi pLo = true) :
    Tier1StartOk P betaWs := by
  intro loVal hiVal hlo hhi hcurv
  dsimp only
  refine ⟨hBetaFin, (P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv _).mpr hBox,
    fun hng0 => ?_⟩
  have hbwen := hbwen_of_validated_ng0 hVal hng0
  obtain ⟨sβ, _, hPhiBd⟩ := hPhiEx
  have h1 := tier1_obj_le_primal_upper loVal hiVal hlo hhi hcurv hbwen _ sβ hPhiBd
  have h2 : f64ValRat pHi ≤ f64ValRat pLo := (fcmpLeaf_eq_rat_le hPhiF hPloF).mp hCmp
  have h3 := tier1_primal_lower_le_obj loVal hiVal hlo hhi hcurv hbwen _ hPloBd
  obtain ⟨_, hprevEq⟩ := tier1_zeroClamp_arr_eq hVal hprev loVal hiVal hlo hhi hcurv
  rw [hprevEq] at h3
  exact Rat.le_trans h1 (Rat.le_trans h2 h3)

/-- Core Tier-1 loop invariant maintained at every cycle `k = st.iters.toNat` of
`bwen_vsolv_solve_core`'s `while (st->iters < max_iters)` loop (simultaneously tracking BOTH
Regime A `ρMin > 0` geometric contraction AND Regime B `ρ = 0` reciprocal trapping!). -/
private def Tier1LoopInv (P : UnifiedProb) (tolBits : BitVec 64) (maxItersEff k : Nat)
    (betaWs : List (BitVec 64)) : Prop :=
  P.ng = 0 →
  f64IsFinite tolBits = true →
  0 ≤ f64ValRat tolBits →
  maxItersEff < 2 ^ 63 →
  ∀ (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    (βstar : RVec P.p) (H0 : Rat),
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    B.BoxFeas βstar →
    B.obj (bwenZeroClamp B) - B.obj βstar ≤ H0 →
    0 ≤ H0 →
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
    B.BoxFeas β ∧
    (0 < R.ρMin → R.cMin = R.ρMin →
      B.obj β - B.obj βstar ≤
        ratPow (bwenCycleFactorQ P.p R.ρMin R.L) k * H0 +
          R.E_cyc / (1 - bwenCycleFactorQ P.p R.ρMin R.L)) ∧
    (0 < finSum (fun j : Fin P.p => ratSq (hiVal j - loVal j)) → 0 < R.L →
      0 < H0 → 0 < f64ValRat tolBits →
      4 * R.E_w ≤ f64ValRat tolBits →
      4 * R.E_floor_rho0 ≤ R.a_ccd * ratSq (f64ValRat tolBits) →
      let b_eff := if 1 / H0 ≤ (5 / 32) * R.a_ccd then 1 / H0 else (5 / 32) * R.a_ccd
      let h := B.obj β - B.obj βstar
      h ≤ f64ValRat tolBits ∨
        (f64ValRat tolBits < h ∧ h ≤ H0 ∧ 1 / H0 + b_eff * (k : Rat) ≤ 1 / h))

private theorem tier1LoopInv_zero {P : UnifiedProb} {tolBits : BitVec 64} {maxItersEff : Nat}
    {betaWs : List (BitVec 64)} (hStart : Tier1StartOk P betaWs) :
    Tier1LoopInv P tolBits maxItersEff 0 betaWs := by
  intro hng0 _ _ _ loVal hiVal hlo hhi hcurv R βstar H0
  dsimp only
  intro hstar hH0 _
  obtain ⟨hfin, hbox, hobjLe⟩ := hStart loVal hiVal hlo hhi hcurv
  have hobj0 := hobjLe hng0
  have hh0 : (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
      (fun j => f64ValRat (betaWs.getD j.val 0#64)) -
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤ H0 := by grind
  refine ⟨hfin, hbox, fun hρPos _ => ?_, fun _ _ _ htolPos _ _ => ?_⟩
  · have ⟨_, hq1⟩ := bwenCycleFactorQ_bounds P.p (L := R.L) hρPos
    have hEdiv : 0 ≤ R.E_cyc / (1 - bwenCycleFactorQ P.p R.ρMin R.L) :=
      rat_div_nonneg (R.E_cyc_nonneg hρPos) (by grind)
    rw [ratPow_zero]; grind
  · by_cases hle :
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
          (fun j => f64ValRat (betaWs.getD j.val 0#64)) -
          (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤ f64ValRat tolBits
    · exact Or.inl hle
    · right
      have hgt : f64ValRat tolBits <
          (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
            (fun j => f64ValRat (betaWs.getD j.val 0#64)) -
            (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar := by grind
      have hinv := rat_one_div_le_one_div (by grind) hh0
      refine ⟨hgt, hh0, ?_⟩
      change 1 / H0 + _ * (0 : Rat) ≤ _; grind

private theorem tier1LoopInv_step {P : UnifiedProb} {tolBits : BitVec 64} {maxItersEff k : Nat}
    {cn2Ws betaWs betaWs' : List (BitVec 64)}
    (hCn2 : ∀ (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j),
      (∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) →
      ColNorm2Ok (P.toBwenProblem loVal hiVal hlo hhi hcurv) cn2Ws)
    (hInv : Tier1LoopInv P tolBits maxItersEff k betaWs)
    (hStep : P.ng = 0 → Tier1CycleProgress P cn2Ws betaWs betaWs') :
    Tier1LoopInv P tolBits maxItersEff (k + 1) betaWs' := by
  intro hng0 htolF htolNN hmax63 loVal hiVal hlo hhi hcurv R βstar H0
  dsimp only
  intro hstar hH0 hH0nn
  obtain ⟨hfin0, hbox0, hRegA0, hRegB0⟩ :=
    hInv hng0 htolF htolNN hmax63 loVal hiVal hlo hhi hcurv R βstar H0 hstar hH0 hH0nn
  have hX200 : ∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200 := fun i j =>
    Rat.le_trans (R.hX i j) R.hNoOverflow.1
  have hCn2B := hCn2 loVal hiVal hlo hhi hcurv hX200
  obtain ⟨hfin1, hbox1, hProg⟩ :=
    hStep hng0 loVal hiVal hlo hhi hcurv R hCn2B hfin0 hbox0
  obtain ⟨hStepA, hStepB⟩ := hProg βstar hstar
  refine ⟨hfin1, hbox1, fun hρPos hcMin => ?_, fun hDbox hL hH0p htolP hEw hEfl => ?_⟩
  · have ⟨hq0, hq1⟩ := bwenCycleFactorQ_bounds P.p (L := R.L) hρPos
    exact contractive_floor_step hq0 hq1 (hRegA0 hρPos hcMin) (hStepA hρPos hcMin)
  · have haPos : 0 < R.a_ccd := R.a_ccd_pos hDbox hL
    have hbH0 : (if 1 / H0 ≤ (5 / 32) * R.a_ccd then 1 / H0 else (5 / 32) * R.a_ccd) ≤ 1 / H0 := by
      split
      · exact Rat.le_refl
      · grind
    have hba : (if 1 / H0 ≤ (5 / 32) * R.a_ccd then 1 / H0 else (5 / 32) * R.a_ccd) ≤
        (5 / 32) * R.a_ccd := by
      split
      · assumption
      · exact Rat.le_refl
    exact reciprocal_trapping_step haPos htolP hbH0 hba hEw hEfl (hStepB hDbox hL).1
      (hRegB0 hDbox hL hH0p htolP hEw hEfl)

private theorem tier1LoopInv_exit {P : UnifiedProb} {tolBits : BitVec 64} {maxItersEff : Nat}
    {betaWs : List (BitVec 64)}
    (hInv : Tier1LoopInv P tolBits maxItersEff maxItersEff betaWs) :
    Tier1SolveConverges P tolBits maxItersEff betaWs := by
  intro hng0 htolF htolNN hmax63 loVal hiVal hlo hhi hcurv R βstar H0
  dsimp only
  intro hstar hH0 hH0nn hReg
  obtain ⟨hfin, hbox, hRegA, hRegB⟩ :=
    hInv hng0 htolF htolNN hmax63 loVal hiVal hlo hhi hcurv R βstar H0 hstar hH0 hH0nn
  refine ⟨hfin, hbox, ?_⟩
  rcases hReg with ⟨hρPos, hcMin, hFloor, hK⟩ | ⟨hDbox, hL, hH0p, htolP, hEw, hEfl, hK⟩
  · exact Rat.le_trans (hRegA hρPos hcMin) (bwenCodeIterBound_hit hρPos hH0nn hFloor hK)
  · have haPos : 0 < R.a_ccd := R.a_ccd_pos hDbox hL
    have hbPos : 0 < (if 1 / H0 ≤ (5 / 32) * R.a_ccd then 1 / H0 else (5 / 32) * R.a_ccd) := by
      split
      · exact rat_div_pos (by decide) hH0p
      · exact rat_mul_pos (by grind) haPos
    exact reciprocal_trapping_exit_le htolP hbPos
      (hRegB hDbox hL hH0p htolP hEw hEfl) (bwenCodeIterBoundRho0_fuel R hK)

/-- Single-step Devolder–Glineur–Nesterov `(δ, L)`-oracle contract for
`bwen_vsolv_monotone_block_cycle` on an arbitrary Tier-2 convex composite objective `F`. -/
@[expose] public def Tier2DgnCycleStep {p : Nat} (F : RVec p → Rat) (βstar : RVec p)
    (L delta : Rat) (betaWs betaWs' : List (BitVec 64)) : Prop :=
  let β : RVec p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  let β' : RVec p := fun j => f64ValRat (betaWs'.getD j.val 0#64)
  F β' ≤ F β ∧
  F β' - F βstar ≤
    (L / 2) * (normSq (vecSub β βstar) - normSq (vecSub β' βstar)) + delta

private def Tier2DgnLoopInv {p : Nat} (F : RVec p → Rat) (βstar : RVec p) (L delta : Rat)
    (betaWs0 : List (BitVec 64)) (k : Nat) (betaWs : List (BitVec 64)) : Prop :=
  let β0 : RVec p := fun j => f64ValRat (betaWs0.getD j.val 0#64)
  let β : RVec p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  (k : Rat) * (F β - F βstar) ≤
    (L / 2) * (normSq (vecSub β0 βstar) - normSq (vecSub β βstar)) + (k : Rat) * delta

private theorem tier2DgnLoopInv_zero {p : Nat} (F : RVec p → Rat) (βstar : RVec p)
    (L delta : Rat) (betaWs0 : List (BitVec 64)) :
    Tier2DgnLoopInv F βstar L delta betaWs0 0 betaWs0 := by
  unfold Tier2DgnLoopInv; dsimp only
  change (0 : Rat) * _ ≤ (L / 2) * (_ - _) + (0 : Rat) * delta
  grind

private theorem tier2DgnLoopInv_step {p : Nat} {F : RVec p → Rat} {βstar : RVec p}
    {L delta : Rat} {betaWs0 betaWs betaWs' : List (BitVec 64)} {k : Nat}
    (hInv : Tier2DgnLoopInv F βstar L delta betaWs0 k betaWs)
    (hStep : Tier2DgnCycleStep F βstar L delta betaWs betaWs') :
    Tier2DgnLoopInv F βstar L delta betaWs0 (k + 1) betaWs' := by
  unfold Tier2DgnLoopInv at hInv ⊢
  unfold Tier2DgnCycleStep at hStep
  let β0 : RVec p := fun j => f64ValRat (betaWs0.getD j.val 0#64)
  let β : RVec p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  let β' : RVec p := fun j => f64ValRat (betaWs'.getD j.val 0#64)
  change (k : Rat) * (F β - F βstar) ≤
    (L / 2) * (normSq (vecSub β0 βstar) - normSq (vecSub β βstar)) + (k : Rat) * delta at hInv
  change F β' ≤ F β ∧
    F β' - F βstar ≤
      (L / 2) * (normSq (vecSub β βstar) - normSq (vecSub β' βstar)) + delta at hStep
  change ((k + 1 : Nat) : Rat) * (F β' - F βstar) ≤
    (L / 2) * (normSq (vecSub β0 βstar) - normSq (vecSub β' βstar)) +
      ((k + 1 : Nat) : Rat) * delta
  have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
  rw [hcast]
  have hk0 : (0 : Rat) ≤ (k : Rat) := Rat.natCast_nonneg
  have hdec := Rat.mul_le_mul_of_nonneg_left (show F β' - F βstar ≤ F β - F βstar by grind) hk0
  grind

private theorem tier2DgnLoopInv_exit {p : Nat} {F : RVec p → Rat} {βstar : RVec p}
    {L delta : Rat} {betaWs0 betaWs : List (BitVec 64)} {K : Nat}
    (hL : 0 ≤ L) (hK : 0 < K)
    (hInv : Tier2DgnLoopInv F βstar L delta betaWs0 K betaWs) :
    let β0 : RVec p := fun j => f64ValRat (betaWs0.getD j.val 0#64)
    let β : RVec p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    F β - F βstar ≤ (L * normSq (vecSub β0 βstar)) / (2 * (K : Rat)) + delta := by
  let β0 : RVec p := fun j => f64ValRat (betaWs0.getD j.val 0#64)
  let β : RVec p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  change (K : Rat) * (F β - F βstar) ≤
    (L / 2) * (normSq (vecSub β0 βstar) - normSq (vecSub β βstar)) + (K : Rat) * delta at hInv
  change F β - F βstar ≤ (L * normSq (vecSub β0 βstar)) / (2 * (K : Rat)) + delta
  have hKpos : (0 : Rat) < (K : Rat) := Rat.natCast_lt_natCast.mpr hK
  have hnn : 0 ≤ (L / 2) * normSq (vecSub β βstar) :=
    Rat.mul_nonneg (rat_div_nonneg hL (by decide)) (normSq_nonneg _)
  have hnum : (K : Rat) * (F β - F βstar) ≤
      (L / 2) * normSq (vecSub β0 βstar) + (K : Rat) * delta := by grind
  have hdiv := rat_div_le_div_of_nonneg_right hnum hKpos
  have hKne : (K : Rat) ≠ 0 := by grind
  have hl : (K : Rat) * (F β - F βstar) / (K : Rat) = F β - F βstar := by grind
  have hr : ((L / 2) * normSq (vecSub β0 βstar) + (K : Rat) * delta) / (K : Rat) =
      (L * normSq (vecSub β0 βstar)) / (2 * (K : Rat)) + delta := by grind
  rw [hl, hr] at hdiv
  exact hdiv

/-! ## 3. Shared `FullMem` Framing & Callee Wrappers -/

private theorem wp_bind_mem_fresh {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} {P : Mem 64 → Prop}
    (hP : P m) (hk : ∀ m', P m' → wp Γ Q X e m') : wp Γ Q X e m :=
  hk m hP

private def FullMem (probPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (cfgPtr : BitVec 64) (cfg : BwenVsolvCfgStruct)
    (stPtr : BitVec 64) (st : BwenVsolvStateStruct) (sb : VsolvBufs)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ R

private def VsolvStateRest (stPtr : BitVec 64) (st : BwenVsolvStateStruct) : Mem 64 → Prop :=
  array64 (stPtr + 72#64)
    [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
     st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters]

private theorem vsolvStateMem_split_cert (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
    (sb : VsolvBufs) :
    VsolvStateMem stPtr st sb =
      (BwenCertOutMem stPtr st.cert ⋆ VsolvStateRest stPtr st ⋆
        array64 st.pBeta sb.betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pR sb.rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
        array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
        array64 st.pRTmp sb.rTmpWs) := by
  unfold VsolvStateMem VsolvStateRest
  rw [bwenVsolvStateMem_split_cert]

private def ProbRest (ps : BwenProbStruct) (pb : ProbBufs) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  array64 ps.pRho pb.rhoWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws)

private def BufRest (pTheta pColNorm2 pColNormHi pGrpFrob pR pWork2n pBetaTmp pRTmp : BitVec 64)
    (thetaWs cn2Ws cnhWs gfrobWs rWs w2nWs betaTmpWs rTmpWs : List (BitVec 64)) :
    Mem 64 → Prop :=
  array64 pTheta thetaWs ⋆ array64 pColNorm2 cn2Ws ⋆
  array64 pColNormHi cnhWs ⋆ array64 pGrpFrob gfrobWs ⋆
  array64 pR rWs ⋆ array64 pWork2n w2nWs ⋆
  array64 pBetaTmp betaTmpWs ⋆ array64 pRTmp rTmpWs

private theorem fullMem_view {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {cfg : BwenVsolvCfgStruct}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop} {m : Mem 64} :
    FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m ↔
      (array64 probPtr
         [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
          ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
       cell64 cfgPtr cfg.tol ⋆ cell64 (cfgPtr + 8#64) cfg.maxIters ⋆
       cell (t := i32) (cfgPtr + 16#64) cfg.enableScreen ⋆
       cell (t := i32) (cfgPtr + 20#64) cfg.checkFreq ⋆
       cell (t := i32) (cfgPtr + 24#64) cfg.warmStart ⋆
       cell (t := i32) (cfgPtr + 28#64) cfg.reserved ⋆
       array64 stPtr
         [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo,
          st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
          st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
          st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
       array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
       array64 st.pBeta sb.betaWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
       array (t := i8) st.pScreen sb.scrBs ⋆
       (ProbRest ps pb ⋆
        BufRest st.pTheta st.pColNorm2 st.pColNormHi st.pGrpFrob st.pR st.pWork2n
          st.pBetaTmp st.pRTmp
          sb.thetaWs sb.cn2Ws sb.cnhWs sb.gfrobWs sb.rWs sb.w2nWs
          sb.betaTmpWs sb.rTmpWs ⋆ R)) m := by
  unfold FullMem ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem BwenVsolvStateMem
    BwenVsolvStateStruct.toWords BwenCertOutStruct.toWords ProbRest BufRest
  simp only [List.cons_append, List.nil_append]
  rw [bwenVsolvCfgMem_eq_cells]
  constructor <;> intro h <;> exact sep_cast h (by ac_rfl)

private theorem mk_refresh_spec {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hVal : ValidatedProb ps pb P) (hWf : VsolvBufsWf P.n P.p P.ng st sb)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hCont : ∀ (rWs' : List (BitVec 64)) (m' : Mem 64),
      VsolvBufsWf P.n P.p P.ng st { sb with rWs := rWs' } →
      FullMem probPtr ps pb cfgPtr cfg stPtr st { sb with rWs := rWs' } R m' →
      Q () m') :
    bwenVsolvRefreshResidualSpec (probPtr, st.pBeta, st.pR, ()) m Q X := by
  let R' : Mem 64 → Prop :=
    BwenVsolvCfgMem cfgPtr cfg ⋆ BwenVsolvStateMem stPtr st ⋆
    array64 st.pTheta sb.thetaWs ⋆ array (t := i8) st.pScreen sb.scrBs ⋆
    array64 st.pColNorm2 sb.cn2Ws ⋆ array64 st.pColNormHi sb.cnhWs ⋆
    array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
    array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
    array64 st.pRTmp sb.rTmpWs ⋆ R
  refine ⟨ps, pb, P, sb.betaWs, sb.rWs, R', ?_, hVal, hWf.1, hWf.2.2.2.2.2.2.1,
    fun rWs' m' hrL hm' _ => ?_⟩
  · unfold FullMem VsolvStateMem at hm; dsimp only [R']; exact sep_cast hm (by ac_rfl)
  · refine hCont rWs' m' ⟨hWf.1, hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1,
      hWf.2.2.2.2.2.1, hrL, hWf.2.2.2.2.2.2.2⟩ ?_
    unfold FullMem VsolvStateMem; dsimp only [R'] at hm'; exact sep_cast hm' (by ac_rfl)

private theorem mk_rescale_spec {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hVal : ValidatedProb ps pb P) (hWf : VsolvBufsWf P.n P.p P.ng st sb)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hCont : ∀ (ok : Bool) (thetaWs' : List (BitVec 64)) (cert' : BwenCertOutStruct) (m' : Mem 64),
      VsolvBufsWf P.n P.p P.ng { st with cert := cert' } { sb with thetaWs := thetaWs' } →
      FullMem probPtr ps pb cfgPtr cfg stPtr { st with cert := cert' }
        { sb with thetaWs := thetaWs' } R m' →
      Q (ok, ()) m') :
    bwenRescaleDualForBetaSpec (probPtr, st.pBeta, st.pR, st.pTheta, stPtr, ()) m Q X := by
  let R' : Mem 64 → Prop :=
    (if st.pBeta = 0#64 then array64 st.pBeta sb.betaWs else emp) ⋆
    BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateRest stPtr st ⋆
    array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
    array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R
  refine ⟨ps, pb, P, sb.betaWs, sb.rWs, sb.thetaWs, st.cert, R', ?_, hVal,
    fun _ => hWf.1, hWf.2.2.2.2.2.2.1, hWf.2.1,
    fun ok thetaWs' cert' m' hthL hm' _ => ?_⟩
  · unfold FullMem at hm; rw [vsolvStateMem_split_cert, array64_split_null st.pBeta] at hm
    dsimp only [R']; exact sep_cast hm (by ac_rfl)
  · refine hCont ok thetaWs' cert' m' ⟨hWf.1, hthL, hWf.2.2⟩ ?_
    unfold FullMem; rw [vsolvStateMem_split_cert, array64_split_null st.pBeta]
    dsimp only [VsolvStateRest, R'] at hm' ⊢; exact sep_cast hm' (by ac_rfl)

private theorem mk_checkVal_spec {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hVal : ValidatedProb ps pb P) (hWf : VsolvBufsWf P.n P.p P.ng st sb)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hCont : ∀ (ok : Bool) (w2nWs' : List (BitVec 64)) (cert' : BwenCertOutStruct) (m' : Mem 64),
      VsolvBufsWf P.n P.p P.ng { st with cert := cert' } { sb with w2nWs := w2nWs' } →
      FullMem probPtr ps pb cfgPtr cfg stPtr { st with cert := cert' }
        { sb with w2nWs := w2nWs' } R m' →
      (ok = true →
        cert'.certified = 1#64 ∧ cert'.errCode = bwenErrOk ∧
        (f64IsFinite cert'.rad_hi = true →
          0 ≤ f64ValRat cert'.rad_hi ∧
          2 * f64ValRat cert'.gap_hi ≤ ratSq (f64ValRat cert'.rad_hi)) ∧
        (∀ i : Fin P.n, f64IsFinite (sb.thetaWs.getD i.val 0#64) = true) ∧
        (let θ : RVec P.n := fun i => f64ValRat (sb.thetaWs.getD i.val 0#64)
         ∃ C : Fin P.effNg → Rat,
           f64ValRat cert'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
           ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) ∧
        UnifiedCertWitness P sb.betaWs cfg.tol cert'.D_lo cert'.P_hi cert'.gap_hi) →
      Q (ok, ()) m') :
    bwenCheckCertValidatedSpec
      (probPtr, st.pBeta, st.pTheta, cfg.tol, st.pWork2n, stPtr, ()) m Q X := by
  let R' : Mem 64 → Prop :=
    BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateRest stPtr st ⋆
    array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
    array64 st.pR sb.rWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
    array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R
  refine ⟨ps, pb, P, sb.betaWs, sb.thetaWs, sb.w2nWs, st.cert, R', ?_, hVal,
    hWf.1, hWf.2.1, hWf.2.2.2.2.2.2.2.1,
    fun ok w2nWs' cert' m' hw2nL hm' hok => ?_⟩
  · unfold FullMem at hm; rw [vsolvStateMem_split_cert] at hm
    dsimp only [R']; exact sep_cast hm (by ac_rfl)
  · refine hCont ok w2nWs' cert' m'
      ⟨hWf.1, hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1, hWf.2.2.2.2.2.1,
       hWf.2.2.2.2.2.2.1, hw2nL, hWf.2.2.2.2.2.2.2.2⟩ ?_ hok
    unfold FullMem; rw [vsolvStateMem_split_cert]
    dsimp only [VsolvStateRest, R'] at hm' ⊢; exact sep_cast hm' (by ac_rfl)

private theorem mk_primLo_spec {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [f64]} {X : XPost}
    (hVal : ValidatedProb ps pb P) (hWf : VsolvBufsWf P.n P.p P.ng st sb)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hCont : ∀ (pLo : BitVec 64) (w2nWs' : List (BitVec 64)) (m' : Mem 64),
      VsolvBufsWf P.n P.p P.ng st { sb with w2nWs := w2nWs' } →
      FullMem probPtr ps pb cfgPtr cfg stPtr st { sb with w2nWs := w2nWs' } R m' →
      (f64IsFinite pLo = true →
        (∀ j : Fin P.p, f64IsFinite (sb.betaPrevWs.getD j.val 0#64) = true) ∧
        let β : RVec P.p := fun j => f64ValRat (sb.betaPrevWs.getD j.val 0#64)
        P.BoxFeas β ∧
        ∀ sβ : Fin P.effNg → Rat, P.NormBounds β sβ → f64ValRat pLo ≤ P.unifiedObj β sβ) →
      Q (pLo, ()) m') :
    bwenVsolvPrimalLowerSpec (probPtr, st.pBetaPrev, st.pWork2n, ()) m Q X := by
  let R' : Mem 64 → Prop :=
    BwenVsolvCfgMem cfgPtr cfg ⋆ BwenVsolvStateMem stPtr st ⋆
    array64 st.pBeta sb.betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
    array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
    array64 st.pR sb.rWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
    array64 st.pRTmp sb.rTmpWs ⋆ R
  refine ⟨ps, pb, P, sb.betaPrevWs, sb.w2nWs, R', ?_, hVal,
    hWf.2.2.2.2.2.2.2.2.1, hWf.2.2.2.2.2.2.2.1,
    fun pLo w2nWs' m' hw2nL hm' hpLo => ?_⟩
  · unfold FullMem VsolvStateMem at hm; dsimp only [R']; exact sep_cast hm (by ac_rfl)
  · refine hCont pLo w2nWs' m'
      ⟨hWf.1, hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1, hWf.2.2.2.2.2.1,
       hWf.2.2.2.2.2.2.1, hw2nL, hWf.2.2.2.2.2.2.2.2⟩ ?_ hpLo
    unfold FullMem VsolvStateMem; dsimp only [R'] at hm'; exact sep_cast hm' (by ac_rfl)

private theorem mk_primalUpper_spec {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hVal : ValidatedProb ps pb P) (hWf : VsolvBufsWf P.n P.p P.ng st sb)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hCont : ∀ (ok : Bool) (w2nWs' : List (BitVec 64)) (cert' : BwenCertOutStruct) (m' : Mem 64),
      VsolvBufsWf P.n P.p P.ng { st with cert := cert' } { sb with w2nWs := w2nWs' } →
      FullMem probPtr ps pb cfgPtr cfg stPtr { st with cert := cert' }
        { sb with w2nWs := w2nWs' } R m' →
      (ok = true →
        f64IsFinite cert'.P_hi = true ∧
        (∀ j : Fin P.p, f64IsFinite (sb.betaWs.getD j.val 0#64) = true) ∧
        let β : RVec P.p := fun j => f64ValRat (sb.betaWs.getD j.val 0#64)
        P.BoxFeas β ∧
        ∃ sβ : Fin P.effNg → Rat,
          P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat cert'.P_hi) →
      Q (ok, ()) m') :
    bwenPrimalUpperSpec (probPtr, st.pBeta, st.pWork2n, stPtr, ()) m Q X := by
  let R' : Mem 64 → Prop :=
    BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateRest stPtr st ⋆
    array64 st.pTheta sb.thetaWs ⋆ array (t := i8) st.pScreen sb.scrBs ⋆
    array64 st.pColNorm2 sb.cn2Ws ⋆ array64 st.pColNormHi sb.cnhWs ⋆
    array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆
    array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
    array64 st.pRTmp sb.rTmpWs ⋆ R
  refine ⟨ps, pb, P, sb.betaWs, sb.w2nWs, st.cert, R', ?_, hVal,
    hWf.1, hWf.2.2.2.2.2.2.2.1,
    fun ok w2nWs' cert' m' hw2nL hm' hok => ?_⟩
  · unfold FullMem at hm; rw [vsolvStateMem_split_cert] at hm
    dsimp only [R']; exact sep_cast hm (by ac_rfl)
  · refine hCont ok w2nWs' cert' m'
      ⟨hWf.1, hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1, hWf.2.2.2.2.2.1,
       hWf.2.2.2.2.2.2.1, hw2nL, hWf.2.2.2.2.2.2.2.2⟩ ?_ hok
    unfold FullMem; rw [vsolvStateMem_split_cert]
    dsimp only [VsolvStateRest, R'] at hm' ⊢; exact sep_cast hm' (by ac_rfl)

set_option maxHeartbeats 600000 in
/-- `bwen_vsolv_safeguarded_start` satisfies `bwenVsolvSafeguardedStartSpec`. -/
public theorem bwen_vsolv_safeguarded_start_wp (Γ : Env)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPrimLo : Γ.Has "bwen_vsolv_primal_lower" bwenVsolvPrimalLowerSpec) :
    ∀ xs m Q X, bwenVsolvSafeguardedStartSpec xs m Q X →
      Func.wp Γ bwen_vsolv_safeguarded_start_body xs m Q X := by
  rintro ⟨probPtr, cfgPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, cfg, st, sb, R, hm, hVal, hWf, hQ⟩
  unfold Func.wp bwen_vsolv_safeguarded_start_body
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let SafeKeep : BwenVsolvStateStruct → VsolvBufs → Prop := fun st' sb' =>
    VsolvPtrsEq st' st ∧ st'.iters = st.iters ∧
    sb'.scrBs = sb.scrBs ∧ sb'.cn2Ws = sb.cn2Ws ∧ sb'.cnhWs = sb.cnhWs ∧
    sb'.gfrobWs = sb.gfrobWs ∧ sb'.betaTmpWs = sb.betaTmpWs ∧ sb'.rTmpWs = sb.rTmpWs
  -- Outer join after `if (cfg->warm_start == 2u) ... else ...`
  refine wp_join0
    (fun mJ => ∃ (st1 : BwenVsolvStateStruct) (sb1 : VsolvBufs),
      SafeKeep st1 sb1 ∧ VsolvBufsWf P.n P.p P.ng st1 sb1 ∧
      FullMem probPtr ps pb cfgPtr cfg stPtr st1 sb1 R mJ)
    (fun _ mJ ⟨st1, sb1, hKeep1, hWf1, hm1⟩ => ?_)
    (fun J hJ => ?_)
  · -- Post-if/else join body: Loop 1 (`beta_prev[j] = iv_clamp(0.0, lo[j], hi[j])`),
    -- `primal_lower`, `primal_upper`, and optional rollback Loop 2!
    have hm1V := fullMem_view.mp hm1
    sym =>
      fsteps_nogrp
      ftactic =>
        -- Loop 1: fill `st1.beta_prev[0..p)` with `ivClamp0 (lo[j]) (hi[j])`
        refine wp_loop_inv_mu (ts := [i64])
          (fun (j, ()) ml => j.toNat ≤ P.p ∧
            ∃ prevWs : List (BitVec 64),
              prevWs.length = P.p ∧
              (∀ k : Fin P.p, k.val < j.toNat →
                prevWs.getD k.val 0#64 =
                  ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64)) ∧
              FullMem probPtr ps pb cfgPtr cfg stPtr st1 { sb1 with betaPrevWs := prevWs } R ml)
          (fun (j, ()) => P.p - j.toNat)
          (fun J1 hJ1 => ?_)
          (fun J1 (j, ()) ml ⟨hjLe, prevWs, hprevL, hprevEq, hml⟩ ih1 => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ⟨Nat.zero_le _, sb1.betaPrevWs, hWf1.2.2.2.2.2.2.2.2.1,
                fun _ h => by simp at h, hm1⟩
        · have hmlV := fullMem_view.mp hml
          sym =>
            fsteps_nogrp
            · -- `j < p`: step body of Loop 1 (with `iv_clamp` join!)
              ftactic =>
                have hjLt : j.toNat < P.p := by omega
                have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
                have hloN := decodeLoBound_not_nan hC.2.2.2.2.2.2.1
                have hhiN := decodeHiBound_not_nan hC.2.2.2.2.2.2.2
                have hloG : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
                  getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                have hhiG : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
                  getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                have hloN' :
                    ¬((9218868437227405312#64 : BitVec 64).toNat <
                      (pb.loWs[j.toNat]'(by omega) &&& 9223372036854775807#64).toNat) :=
                  hloG ▸ hloN
                have hhiN' :
                    ¬((9218868437227405312#64 : BitVec 64).toNat <
                      (pb.hiWs[j.toNat]'(by omega) &&& 9223372036854775807#64).toNat) :=
                  hhiG ▸ hhiN
                -- `iv_clamp(0.0, lo[j], hi[j])` inlines into a 1-arg `[f64]` join!
                refine wp_join_same (ts := [f64])
                  (fun (v, ()) =>
                    v = ivClamp0 (pb.loWs.getD j.toNat 0#64) (pb.hiWs.getD j.toNat 0#64))
                  (fun _ (v, ()) hv => ?_)
                  (fun Jcl hJcl => ?_)
                · -- Store `v` into `st1.pBetaPrev[j]` and step `j -> j + 1`
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hPpMax; omega)
                        rw [hj1]; omega
                    · tactic =>
                        have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hPpMax; omega)
                        have hidx : (j * 8#64).toNat / 8 = j.toNat :=
                          bv64_mul8_div8 j (by unfold bwenMaxDim at hPpMax; omega)
                        refine ⟨by rw [hj1]; omega, prevWs.set j.toNat v,
                          by simp [hprevL], fun k hk => ?_, ?_⟩
                        · rw [hj1] at hk
                          by_cases hkj : k.val = j.toNat
                          · rw [hkj, getD_set_self prevWs j.toNat v 0#64 (by omega), hv]
                          · rw [getD_set_ne prevWs j.toNat k.val v 0#64 (by omega)]
                            exact hprevEq k (by omega)
                        · apply fullMem_view.mpr
                          rw [← hidx]
                          framecalc
                · -- Entry of `iv_clamp(0.0, lo[j], hi[j])`: inner NaN join is unreachable (`False`)
                  refine wp_join0_same False
                    (fun _ hFalse => False.elim hFalse)
                    (fun Jnan hJnan => ?_)
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hltT : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) = true := by
                          rw [← hloG]; exact (by assumption)
                        dsimp only [ivClamp0]; rw [hltT]; simp only [↓reduceIte]; exact hloG
                    · tactic =>
                        have hltF : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) = false := by
                          rw [← hloG]; exact (by assumption)
                        have hgtT : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD j.toNat 0#64) = true := by
                          rw [← hhiG]; exact (by assumption)
                        dsimp only [ivClamp0]; rw [hltF, hgtT]
                        simp only [Bool.false_eq_true, ↓reduceIte]; exact hhiG
                    · tactic =>
                        have hltF : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) = false := by
                          rw [← hloG]; exact (by assumption)
                        have hgtF : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD j.toNat 0#64) = false := by
                          rw [← hhiG]; exact (by assumption)
                        dsimp only [ivClamp0]; rw [hltF, hgtF]; rfl
            · -- Loop 1 exit (`j = p`)
              ftactic =>
                have hprevAll : ∀ k : Fin P.p,
                    prevWs.getD k.val 0#64 =
                      ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64) :=
                  fun k => hprevEq k (by omega)
                let sb2 : VsolvBufs := { sb1 with betaPrevWs := prevWs }
                have hWf2 : VsolvBufsWf P.n P.p P.ng st1 sb2 :=
                  ⟨hWf1.1, hWf1.2.1, hWf1.2.2.1, hWf1.2.2.2.1, hWf1.2.2.2.2.1,
                   hWf1.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.1,
                   hprevL, hWf1.2.2.2.2.2.2.2.2.2⟩
                refine head_wp_call (vs := (probPtr, st1.pBetaPrev, st1.pWork2n, ())) rfl
                  (hPrimLo _ _ _ X (mk_primLo_spec hVal hWf2 hml
                    fun pLo w2nWs2 m2 hWf3 hm2 hpLo => ?_))
                let sb3 : VsolvBufs := { sb2 with w2nWs := w2nWs2 }
                have hm2V := fullMem_view.mp hm2
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pWork2n, stPtr, ())) rfl
                      (hPrimal _ _ _ X (mk_primalUpper_spec hVal hWf3 hm2
                        fun okHi w2nWs3 cert3 m3 hWf4 hm3 hokHi => ?_))
                    let st4 : BwenVsolvStateStruct := { st1 with cert := cert3 }
                    let sb4 : VsolvBufs := { sb3 with w2nWs := w2nWs3 }
                    have hKeep4 : SafeKeep st4 sb4 := hKeep1
                    -- Join for `return false` (carries live-out `j : i64`)
                    refine wp_join_group (ts := [i64])
                      (fun _ mF => ∃ (stF : BwenVsolvStateStruct) (sbF : VsolvBufs),
                        SafeKeep stF sbF ∧ VsolvBufsWf P.n P.p P.ng stF sbF ∧
                        FullMem probPtr ps pb cfgPtr cfg stPtr stF sbF R mF ∧
                        Tier1StartOk P sbF.betaWs)
                      (fun _ _ mF ⟨stF, sbF, hKeepF, hWfF, hmF, hStartF⟩ => ?_)
                      (fun Jret hJret => ?_)
                    · sym =>
                        fsteps_nogrp
                        tactic =>
                          rcases hKeepF with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
                            hit, hs1, hs2, hs3, hs4, hs5, hs6⟩
                          exact hQ false stF sbF mF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit
                            hs1 hs2 hs3 hs4 hs5 hs6 hWfF hmF (fun h => nomatch h) (fun _ => hStartF)
                    · -- Inner join for rollback Loop 2 (`st->beta[j] = st->beta_prev[j]`)
                      have hm3V := fullMem_view.mp hm3
                      refine wp_join0_same_unit
                        (fun _ => ?_)
                        (fun Jrb hJrb => ?_)
                      · -- Rollback Loop 2 body
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_loop_inv_mu (ts := [i64])
                              (fun (j2, ()) ml2 => j2.toNat ≤ P.p ∧
                                ∃ betaWs' : List (BitVec 64),
                                  betaWs'.length = P.p ∧
                                  (∀ k : Fin P.p, k.val < j2.toNat →
                                    betaWs'.getD k.val 0#64 = prevWs.getD k.val 0#64) ∧
                                  FullMem probPtr ps pb cfgPtr cfg stPtr st4
                                    { sb4 with betaWs := betaWs' } R ml2)
                              (fun (j2, ()) => P.p - j2.toNat)
                              (fun J2 hJ2 => ?_)
                              (fun J2 (j2, ()) ml2 ⟨hj2Le, betaWs', hbL', hbEq, hml2⟩ ih2 => ?_)
                            · sym =>
                                fsteps
                                tactic =>
                                  exact ⟨Nat.zero_le _, sb4.betaWs, hWf4.1,
                                    fun _ h => by simp at h, hm3⟩
                            · have hml2V := fullMem_view.mp hml2
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hj1 := bv64_add1_toNat j2
                                      (by unfold bwenMaxDim at hPpMax; omega)
                                    rw [hj1]; omega
                                · tactic =>
                                    have hj1 := bv64_add1_toNat j2
                                      (by unfold bwenMaxDim at hPpMax; omega)
                                    have hlt2 : j2.toNat < P.p := by omega
                                    have hget : prevWs[j2.toNat]'(by omega) =
                                        prevWs.getD j2.toNat 0#64 :=
                                      getElem_eq_getD prevWs 0#64 (by omega) rfl
                                    refine ⟨by rw [hj1]; omega,
                                      betaWs'.set j2.toNat (prevWs[j2.toNat]'(by omega)),
                                      by simp [hbL'], fun k hk => ?_, ?_⟩
                                    · rw [hj1] at hk
                                      by_cases hkj : k.val = j2.toNat
                                      · rw [hkj, getD_set_self betaWs' j2.toNat _ 0#64 (by omega),
                                          hget]
                                      · rw [getD_set_ne betaWs' j2.toNat k.val _ 0#64 (by omega)]
                                        exact hbEq k (by omega)
                                    · apply fullMem_view.mpr
                                      change (array64 probPtr _ ⋆ cell64 _ _ ⋆ cell64 _ _ ⋆
                                        cell (t := i32) _ _ ⋆ cell (t := i32) _ _ ⋆
                                        cell (t := i32) _ _ ⋆ cell (t := i32) _ _ ⋆
                                        array64 stPtr _ ⋆ array64 ps.pLo _ ⋆ array64 ps.pHi _ ⋆
                                        array64 st4.pBeta _ ⋆ array64 st4.pBetaPrev sb4.betaPrevWs ⋆
                                        array (t := i8) st4.pScreen sb4.scrBs ⋆
                                        (ProbRest ps pb ⋆
                                          BufRest st4.pTheta st4.pColNorm2 st4.pColNormHi
                                            st4.pGrpFrob st4.pR st4.pWork2n st4.pBetaTmp st4.pRTmp
                                            sb4.thetaWs sb4.cn2Ws sb4.cnhWs sb4.gfrobWs sb4.rWs
                                            sb4.w2nWs sb4.betaTmpWs sb4.rTmpWs ⋆ R)) _
                                      framecalc
                                · tactic =>
                                    have hbAll : ∀ k : Fin P.p,
                                        betaWs'.getD k.val 0#64 =
                                          ivClamp0 (pb.loWs.getD k.val 0#64)
                                            (pb.hiWs.getD k.val 0#64) := fun k => by
                                      rw [hbEq k (by omega), hprevAll k]
                                    exact ⟨st4, { sb4 with betaWs := betaWs' }, hKeep4,
                                      ⟨hbL', hWf4.2⟩, hml2,
                                      tier1StartOk_of_zeroClamp hVal hbAll⟩
                      · -- Condition `!(iv_is_finite(P_lo_0) && ok_hi && st->cert.P_hi <= P_lo_0)`
                        sym =>
                          fsteps_nogrp
                          all_goals tactic =>
                            first
                            | exact hJrb
                            | (have hPloF : f64IsFinite pLo = true :=
                                 (f64IsFinite_iff_expMask pLo).mpr (by assumption)
                               obtain ⟨_, _, hPloBd⟩ := hpLo hPloF
                               obtain ⟨hPhiF, hBetaFin, hBox, hPhiEx⟩ := hokHi (by assumption)
                               exact ⟨st4, sb4, hKeep4, hWf4, hm3,
                                 tier1StartOk_of_primal_gate hVal hprevAll hPloF hPloBd
                                   hPhiF hBetaFin hBox hPhiEx (by assumption)⟩)
  · -- Entry (`if (cfg->warm_start == 2u) ... else ...`)
    have hmV := fullMem_view.mp hm
    sym =>
      fsteps_nogrp
      · -- `cfg.warmStart == 2#32`
        ftactic =>
          refine head_wp_call
            (vs := (probPtr, st.pBeta, st.pTheta, cfg.tol, st.pWork2n, stPtr, ())) rfl
            (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWf hm
              fun okC w2nWs1 cert1 m1 hWf1 hm1 hokC => ?_))
          cases okC
          · sym =>
              fsteps_nogrp
              tactic =>
                exact ⟨{ st with cert := cert1 }, { sb with w2nWs := w2nWs1 },
                  ⟨vsolvPtrsEq_refl st, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hWf1, hm1⟩
          · sym =>
              fsteps_nogrp
              tactic =>
                exact hQ true { st with cert := cert1 } { sb with w2nWs := w2nWs1 } m1
                  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  rfl rfl rfl rfl rfl rfl hWf1 hm1 (fun _ => hokC rfl) (fun h => nomatch h)
      · -- `cfg.warmStart ≠ 2#32`
        ftactic =>
          refine head_wp_call (vs := (probPtr, st.pBeta, st.pR, ())) rfl
            (hRefr _ _ _ X (mk_refresh_spec hVal hWf hm fun rWs1 m1 hWf1 hm1 => ?_))
          let sb1 : VsolvBufs := { sb with rWs := rWs1 }
          have hm1V := fullMem_view.mp hm1
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call (vs := (probPtr, st.pBeta, st.pR, st.pTheta, stPtr, ())) rfl
                (hRescale _ _ _ X (mk_rescale_spec hVal hWf1 hm1
                  fun okR thWs2 cert2 m2 hWf2 hm2 => ?_))
              let st2 : BwenVsolvStateStruct := { st with cert := cert2 }
              let sb2 : VsolvBufs := { sb1 with thetaWs := thWs2 }
              cases okR
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    exact ⟨st2, sb2,
                      ⟨vsolvPtrsEq_refl st, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hWf2, hm2⟩
              · have hm2V := fullMem_view.mp hm2
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call
                      (vs := (probPtr, st.pBeta, st.pTheta, cfg.tol, st.pWork2n, stPtr, ())) rfl
                      (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWf2 hm2
                        fun okC w2nWs3 cert3 m3 hWf3 hm3 hokC => ?_))
                    let st3 : BwenVsolvStateStruct := { st2 with cert := cert3 }
                    let sb3 : VsolvBufs := { sb2 with w2nWs := w2nWs3 }
                    cases okC
                    · sym =>
                        fsteps_nogrp
                        tactic =>
                          exact ⟨st3, sb3,
                            ⟨vsolvPtrsEq_refl st, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hWf3, hm3⟩
                    · sym =>
                        fsteps_nogrp
                        tactic =>
                          exact hQ true st3 sb3 m3
                            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                            rfl rfl rfl rfl rfl rfl hWf3 hm3
                            (fun _ => hokC rfl) (fun h => nomatch h)

/-! ## 4. Parameterized Core Solver WP Proof (`bwen_vsolv_solve_core_wp_gen`) -/

private def ColNorm2AllOk (P : UnifiedProb) (cn2Ws : List (BitVec 64)) : Prop :=
  ∀ (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j),
    (∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) →
    ColNorm2Ok (P.toBwenProblem loVal hiVal hlo hhi hcurv) cn2Ws

private def StartInfo (P : UnifiedProb) (cfg : BwenVsolvCfgStruct)
    (betaWs0 : List (BitVec 64)) : Prop :=
  betaWs0.length = P.p ∧
  Tier1StartOk P betaWs0 ∧
  (cfg.warmStart = 0#32 →
    (fun j : Fin P.p => f64ValRat (betaWs0.getD j.val 0#64)) = unifiedZeroClamp P)

private def CertifiedExitOk (P : UnifiedProb) (cfg : BwenVsolvCfgStruct)
    (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) : Prop :=
  st'.cert.certified = 1#64 ∧ st'.cert.errCode = bwenErrOk ∧
  ((cfg.warmStart ≠ 2#32 ∨ st'.iters ≠ 0#64) → ColNormHiOk P sb'.cnhWs) ∧
  (f64IsFinite st'.cert.rad_hi = true →
    0 ≤ f64ValRat st'.cert.rad_hi ∧
    2 * f64ValRat st'.cert.gap_hi ≤ ratSq (f64ValRat st'.cert.rad_hi)) ∧
  (∀ i : Fin P.n, f64IsFinite (sb'.thetaWs.getD i.val 0#64) = true) ∧
  (let θ : RVec P.n := fun i => f64ValRat (sb'.thetaWs.getD i.val 0#64)
   ∃ C : Fin P.effNg → Rat,
     f64ValRat st'.cert.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
     ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) ∧
  UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi

/-- Parameterized contract for `bwen_vsolv_monotone_block_cycle` specialized to a fixed `P` and
step relation `CycleRel cn2Ws betaWs betaWs'`. -/
@[expose] public def bwenVsolvMonotoneBlockCycleSpecFor (P : UnifiedProb)
    (CycleRel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64] [f64] :=
  fun (probPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      ∀ (md : BitVec 64) (sb' : VsolvBufs) (m' : Mem 64),
        sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws →
        sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs → sb'.w2nWs = sb.w2nWs →
        sb'.betaPrevWs = sb.betaPrevWs → sb'.rTmpWs = sb.rTmpWs →
        VsolvBufsWf P.n P.p P.ng st sb' →
        (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb' ⋆ R) m' →
        CycleRel sb.cn2Ws sb.betaWs sb'.betaWs →
        Q (md, ()) m'

private theorem validatedProb_unique {ps : BwenProbStruct} {pb : ProbBufs} {P P' : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hVal' : ValidatedProb ps pb P') : P' = P := by
  have hn : P'.n = P.n := hVal'.1.symm.trans hVal.1
  have hp : P'.p = P.p := hVal'.2.1.symm.trans hVal.2.1
  have hng : P'.ng = P.ng := hVal'.2.2.1.symm.trans hVal.2.2.1
  refine unifiedProb_eq_of_fields hn hp hng ?_ ?_ ?_ ?_ ?_
  · intro i j
    have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j).2
    have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).2
    dsimp only at h1 h2; rw [← h1, ← h2]
    exact congrArg (fun idx => f64ValRat (pb.xWs.getD idx 0#64))
      (congrArg (fun x => j.val * x + i.val) hn)
  · intro i
    have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i).2
    have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨i.val, by omega⟩).2
    dsimp only at h1 h2; rw [← h1, ← h2]
  · intro j
    have h1 := hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j
    have h2 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.val, by omega⟩
    dsimp only at h1 h2
    exact ⟨h1.2.1.symm.trans h2.2.1, h1.2.2.2.1.symm.trans h2.2.2.2.1,
      h1.2.2.2.2.2.1.symm.trans h2.2.2.2.2.2.1,
      Option.some.inj (h1.2.2.2.2.2.2.1.symm.trans h2.2.2.2.2.2.2.1),
      Option.some.inj (h1.2.2.2.2.2.2.2.symm.trans h2.2.2.2.2.2.2.2)⟩
  · intro k
    by_cases h0 : P.ng = 0
    · have h0' : P'.ng = 0 := hng.trans h0
      have hkLt : k.val < 2 := by
        have := k.isLt; simp only [h0', beq_self_eq_true, ↓reduceIte] at this; exact this
      rcases (show k.val = 0 ∨ k.val = 1 by omega) with hk0 | hk1
      · have hke1 : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
        have hke2 : (⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩ :
            Fin ((if P.ng == 0 then 1 else P.ng) + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
        rw [hke2, hke1, P'.hgPtr0, P.hgPtr0]
      · have hke1 : k = ⟨if P'.ng == 0 then 1 else P'.ng, Nat.lt_succ_self _⟩ :=
          Fin.ext (by simp [h0', hk1])
        have hke2 : (⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩ :
            Fin ((if P.ng == 0 then 1 else P.ng) + 1)) =
            ⟨if P.ng == 0 then 1 else P.ng, Nat.lt_succ_self _⟩ :=
          Fin.ext (by simp [h0, hk1])
        rw [hke2, hke1, P'.hgPtrLast, P.hgPtrLast, hp]
    · have hpos : P.ng > 0 := by omega
      have hpos' : P'.ng > 0 := by omega
      have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos').1 k
      have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos).1
        ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩
      exact h1.symm.trans h2
  · intro g
    by_cases h0 : P.ng = 0
    · have h0' : P'.ng = 0 := hng.trans h0
      have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h0').2.2 g
      have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h0).2.2
        ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · have hpos : P.ng > 0 := by omega
      have hpos' : P'.ng > 0 := by omega
      have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos').2 g
      have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos).2
        ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩
      exact ⟨Option.some.inj (h1.1.symm.trans h2.1), h1.2.2.symm.trans h2.2.2⟩

private def RawProbLens (ps : BwenProbStruct) (pb : ProbBufs) : Prop :=
  ps.n.toNat ≤ bwenMaxDim → ps.p.toNat ≤ bwenMaxDim →
    pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
    pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
    pb.hiWs.length = ps.p.toNat ∧
    (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧
      pb.gWws.length = ps.nGroups.toNat)

private theorem rawProbLens_of_validated {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) : RawProbLens ps pb := by
  intro _ _
  have hPn := hVal.1; have hPp := hVal.2.1; have hPng := hVal.2.2.1
  exact ⟨hPn ▸ hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.1,
    hPn ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPp ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun hgt _ => hPng ▸ hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hPng ▸ hgt)⟩

private theorem mk_validate_spec {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hpNe : probPtr ≠ 0#64) (hLens : RawProbLens ps pb)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hCont : ∀ ok : Bool, (ok = true ↔ ∃ P : UnifiedProb, ValidatedProb ps pb P) → Q (ok, ()) m) :
    bwenValidateProbSpec (probPtr, ()) m Q X :=
  ⟨fun h0 => absurd h0 hpNe, fun _ =>
    ⟨ps, pb, BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ R,
      sep_cast hm (by unfold FullMem; ac_rfl), hLens, hCont⟩⟩

private theorem mk_preNorm_spec {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hVal : ValidatedProb ps pb P) (hWf : VsolvBufsWf P.n P.p P.ng st sb)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hCont : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → st'.iters = st.iters →
      sb'.betaWs = sb.betaWs → sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs →
      sb'.rWs = sb.rWs → sb'.w2nWs = sb.w2nWs → sb'.betaPrevWs = sb.betaPrevWs →
      sb'.betaTmpWs = sb.betaTmpWs → sb'.rTmpWs = sb.rTmpWs →
      VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      ((∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) → ok = true) →
      (ok = true → ColNormHiOk P sb'.cnhWs ∧ ColNorm2AllOk P sb'.cn2Ws) →
      Q (ok, ()) m') :
    bwenVsolvPrecomputeNormsSpec (probPtr, stPtr, ()) m Q X := by
  refine ⟨ps, pb, P, st, sb, BwenVsolvCfgMem cfgPtr cfg ⋆ R,
    sep_cast hm (by unfold FullMem; ac_rfl), hVal, hWf,
    fun ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit _ _ _ _
        hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hWf' hm' hComp hSound =>
      hCont ok st' sb' m' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hit
        hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hWf'
        (sep_cast hm' (by unfold FullMem; ac_rfl)) hComp hSound⟩

private theorem mk_safeStart_spec {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hVal : ValidatedProb ps pb P) (hWf : VsolvBufsWf P.n P.p P.ng st sb)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hCont : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → st'.iters = st.iters →
      sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws → sb'.cnhWs = sb.cnhWs →
      sb'.gfrobWs = sb.gfrobWs → sb'.betaTmpWs = sb.betaTmpWs → sb'.rTmpWs = sb.rTmpWs →
      VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      (ok = true →
        st'.cert.certified = 1#64 ∧ st'.cert.errCode = bwenErrOk ∧
        (f64IsFinite st'.cert.rad_hi = true →
          0 ≤ f64ValRat st'.cert.rad_hi ∧
          2 * f64ValRat st'.cert.gap_hi ≤ ratSq (f64ValRat st'.cert.rad_hi)) ∧
        (∀ i : Fin P.n, f64IsFinite (sb'.thetaWs.getD i.val 0#64) = true) ∧
        (let θ : RVec P.n := fun i => f64ValRat (sb'.thetaWs.getD i.val 0#64)
         ∃ C : Fin P.effNg → Rat,
           f64ValRat st'.cert.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
           ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) ∧
        UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi) →
      (ok = false → Tier1StartOk P sb'.betaWs) →
      Q (ok, ()) m') :
    bwenVsolvSafeguardedStartSpec (probPtr, cfgPtr, stPtr, ()) m Q X :=
  ⟨ps, pb, P, cfg, st, sb, R, hm, hVal, hWf,
    fun ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit
        hb1 hb2 hb3 hb4 hb5 hb6 hWf' hm' hT hF =>
      hCont ok st' sb' m' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hit
        hb1 hb2 hb3 hb4 hb5 hb6 hWf' hm' hT hF⟩

private theorem mk_monoBlk_spec {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [f64]} {X : XPost}
    {CycleRel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}
    (hVal : ValidatedProb ps pb P) (hWf : VsolvBufsWf P.n P.p P.ng st sb)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hCont : ∀ (md : BitVec 64) (sb' : VsolvBufs) (m' : Mem 64),
      sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws →
      sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs → sb'.w2nWs = sb.w2nWs →
      sb'.betaPrevWs = sb.betaPrevWs → sb'.rTmpWs = sb.rTmpWs →
      VsolvBufsWf P.n P.p P.ng st sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st sb' R m' →
      CycleRel sb.cn2Ws sb.betaWs sb'.betaWs →
      Q (md, ()) m') :
    bwenVsolvMonotoneBlockCycleSpecFor P CycleRel (probPtr, stPtr, ()) m Q X :=
  ⟨ps, pb, st, sb, BwenVsolvCfgMem cfgPtr cfg ⋆ R,
    sep_cast hm (by unfold FullMem; ac_rfl), hVal, hWf,
    fun md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hWf' hm' hRel =>
      hCont md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hWf'
        (sep_cast hm' (by unfold FullMem; ac_rfl)) hRel⟩

set_option maxHeartbeats 1200000 in
private theorem bwen_vsolv_solve_core_wp_gen (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartSpec)
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {mem : Mem 64} {Q : Post [.bool]} {X : XPost}
    {CycleRel : UnifiedProb → List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}
    {GoalPost : UnifiedProb → List (BitVec 64) → Prop}
    {LoopInv : UnifiedProb → List (BitVec 64) → List (BitVec 64) → Nat → List (BitVec 64) → Prop}
    (hMonoBlk : ∀ P : UnifiedProb, ValidatedProb ps pb P →
      Γ.Has "bwen_vsolv_monotone_block_cycle"
        (bwenVsolvMonotoneBlockCycleSpecFor P (CycleRel P)))
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R mem)
    (hpNe : probPtr ≠ 0#64) (hsNe : stPtr ≠ 0#64)
    (hLens : RawProbLens ps pb)
    (hWf : VsolvBufsWf ps.n.toNat ps.p.toNat ps.nGroups.toNat st sb)
    (hBadTol : ∀ P : UnifiedProb, ValidatedProb ps pb P →
      (f64IsFinite cfg.tol = false ∨ ¬(0 ≤ f64ValRat cfg.tol)) → GoalPost P sb.betaWs)
    (hPreFail : ∀ P : UnifiedProb, ValidatedProb ps pb P →
      f64IsFinite cfg.tol = true → 0 ≤ f64ValRat cfg.tol →
      (¬∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) →
      ∀ betaWs', GoalPost P betaWs')
    (hCert : ∀ (P : UnifiedProb) (betaWs : List (BitVec 64)) (Dlo Phi ghi : BitVec 64),
      ValidatedProb ps pb P →
      UnifiedCertWitness P betaWs cfg.tol Dlo Phi ghi → GoalPost P betaWs)
    (hInit : ∀ (P : UnifiedProb) (cn2Ws betaWs0 : List (BitVec 64)),
      ValidatedProb ps pb P →
      f64IsFinite cfg.tol = true → 0 ≤ f64ValRat cfg.tol →
      ColNorm2AllOk P cn2Ws → StartInfo P cfg betaWs0 → LoopInv P cn2Ws betaWs0 0 betaWs0)
    (hStep : ∀ (P : UnifiedProb) (cn2Ws betaWs0 : List (BitVec 64)) (k : Nat)
      (betaWs betaWs' : List (BitVec 64)),
      ValidatedProb ps pb P →
      ColNorm2AllOk P cn2Ws → StartInfo P cfg betaWs0 →
      LoopInv P cn2Ws betaWs0 k betaWs → CycleRel P cn2Ws betaWs betaWs' →
      LoopInv P cn2Ws betaWs0 (k + 1) betaWs')
    (hExit : ∀ (P : UnifiedProb) (cn2Ws betaWs0 betaWs : List (BitVec 64)),
      ValidatedProb ps pb P →
      f64IsFinite cfg.tol = true → 0 ≤ f64ValRat cfg.tol →
      ColNorm2AllOk P cn2Ws → StartInfo P cfg betaWs0 →
      LoopInv P cn2Ws betaWs0 (bwenVsolvMaxItersEff cfg) betaWs → GoalPost P betaWs)
    (hQ : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st →
      VsolvBufsWf ps.n.toNat ps.p.toNat ps.nGroups.toNat st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      (ok = true → ∃ P : UnifiedProb, ValidatedProb ps pb P ∧ CertifiedExitOk P cfg st' sb') →
      (cfgPtr ≠ 0#64 → ∀ P : UnifiedProb, ValidatedProb ps pb P → GoalPost P sb'.betaWs) →
      Q (ok, ()) m') :
    Func.wp Γ bwen_vsolv_solve_core_body (probPtr, cfgPtr, stPtr, ()) mem Q X := by
  unfold Func.wp bwen_vsolv_solve_core_body
  -- Outer join 1: `if (!bwen_validate_prob(prob) || cfg == NULL || st == NULL)` error block
  refine wp_join0_same (cfgPtr = 0#64 ∨ ∀ P : UnifiedProb, ¬ValidatedProb ps pb P)
    (fun _ hbad1 => ?_)
    (fun Jbad1 hJbad1 => ?_)
  · -- Error block 1: sets `st->cert.err_code = 1`, returns `false`
    let stErr : BwenVsolvStateStruct :=
      { st with cert := { st.cert with errCode := bwenErrBadProb } }
    refine wp_join0
      (fun mErr => FullMem probPtr ps pb cfgPtr cfg stPtr stErr sb R mErr)
      (fun _ mErr hmErr => ?_)
      (fun Jret1 hJret1 => ?_)
    · sym =>
        fsteps_nogrp
        tactic =>
          refine hQ false stErr sb mErr (vsolvPtrsEq_refl st) hWf hmErr
            (fun h => nomatch h) fun hne P hV => ?_
          rcases hbad1 with h0 | hno
          · exact absurd h0 hne
          · exact absurd hV (hno P)
    · have hmV := fullMem_view.mp hm
      sym =>
        fsteps_nogrp
        tactic =>
          apply fullMem_view.mpr
          dsimp only [stErr, bwenErrBadProb]
          framecalc
  -- Entry of join 1: call `bwen_validate_prob(prob)`
  refine head_wp_call (vs := (probPtr, ())) rfl
    (hValidate _ _ _ X (mk_validate_spec hpNe hLens hm fun okV hokV => ?_))
  cases okV
  · sym =>
      fsteps_nogrp
      tactic =>
        right; intro P hV
        have h := hokV.mpr ⟨P, hV⟩; cases h
  obtain ⟨P, hVal⟩ := hokV.mp rfl
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWfP : VsolvBufsWf P.n P.p P.ng st sb := hPn ▸ hPp ▸ hPng ▸ hWf
  have hQP : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st →
      VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      (ok = true → CertifiedExitOk P cfg st' sb') →
      (cfgPtr ≠ 0#64 → GoalPost P sb'.betaWs) →
      Q (ok, ()) m' := fun ok st' sb' m' hpt hwf' hm' hok hgp =>
    hQ ok st' sb' m' hpt (hPn.symm ▸ hPp.symm ▸ hPng.symm ▸ hwf') hm'
      (fun hT => ⟨P, hVal, hok hT⟩)
      (fun hne P' hVal' => (validatedProb_unique hVal hVal') ▸ hgp hne)
  sym =>
    fsteps_nogrp
    · -- `cfgPtr = 0#64` jumps to `Jbad1`
      tactic => exact Or.inl (by assumption)
    · -- Valid `prob`, `cfgPtr ≠ 0#64`, `stPtr ≠ 0#64`!
      ftactic =>
        have hcfgNe : cfgPtr ≠ 0#64 := by assumption
        -- Join 2: `if (!iv_is_finite(cfg->tol) || !(cfg->tol >= 0.0))` error block
        refine wp_join0_same (f64IsFinite cfg.tol = false ∨ ¬(0 ≤ f64ValRat cfg.tol))
          (fun _ hbad => ?_) (fun Jbad2 hJbad2 => ?_)
        · -- Error block 2: sets `st->cert.err_code = BWEN_ERR_BAD_PROB`, returns `false`
          have hmV := fullMem_view.mp hm
          let stErr : BwenVsolvStateStruct :=
            { st with cert := { st.cert with errCode := bwenErrBadProb } }
          sym =>
            fsteps_nogrp
            tactic =>
              refine hQP false stErr sb _ (vsolvPtrsEq_refl st) hWfP ?_
                (fun h => nomatch h) (fun _ => hBadTol P hVal hbad)
              apply fullMem_view.mpr; dsimp only [stErr, bwenErrBadProb]; framecalc
        have hmV := fullMem_view.mp hm
        sym =>
          fsteps_nogrp
          · -- `cfg->tol` finite & `cfg->tol >= 0.0`!
            ftactic =>
              have htolF : f64IsFinite cfg.tol = true :=
                (f64IsFinite_iff_expMask cfg.tol).mpr (by assumption)
              have htolNN : 0 ≤ f64ValRat cfg.tol :=
                (fcmpLeaf_ge_zero_iff htolF).mp (by assumption)
              -- Ternary 1: `max_iters = (cfg->max_iters == 0ULL) ? 5000ULL : cfg->max_iters`
              refine wp_join_same (ts := [i64])
                (fun (maxIters, ()) => maxIters.toNat = bwenVsolvMaxItersEff cfg)
                (fun _ (maxIters, ()) hMaxEq => ?_) (fun Jmi hJmi => ?_)
              rotate_left 1
              · sym =>
                  fsteps_nogrp
                  · tactic =>
                      unfold bwenVsolvMaxItersEff
                      have h0 : cfg.maxIters = 0#64 := by assumption
                      simp [h0]
                  · tactic =>
                      unfold bwenVsolvMaxItersEff
                      have hne : cfg.maxIters ≠ 0#64 := by assumption
                      simp [hne]
              -- Ternary 2: `check_freq = (cfg->check_freq == 0u) ? 10ULL : (u64)cfg->check_freq`
              refine wp_join_same_uncond (ts := [i64])
                (fun _ (chkFreq, ()) => ?_) (fun Jcf hJcf => ?_)
              rotate_left 1
              · sym => fsteps_nogrp; all_goals tactic => exact hJcf _
              -- `st->iters = 0ULL; while (j < p) { screen[j] = 0; if (warm_start == 0) beta[j] = clamp; }`
              sym =>
                fsteps_nogrp
                ftactic =>
                  let st0 : BwenVsolvStateStruct := { st with iters := 0#64 }
                  have hWf0 : VsolvBufsWf P.n P.p P.ng st0 sb := hWfP
                  refine wp_bind_mem_fresh
                    (P := FullMem probPtr ps pb cfgPtr cfg stPtr st0 sb R)
                    (by apply fullMem_view.mpr; dsimp only [st0]; framecalc)
                    fun m0 hm0 => ?_
                  refine wp_loop_inv_mu (ts := [i64])
                    (fun (j, ()) ml => j.toNat ≤ P.p ∧
                      ∃ (scrBs' : List (BitVec 8)) (betaWs' : List (BitVec 64)),
                        scrBs'.length = P.p ∧ betaWs'.length = P.p ∧
                        (cfg.warmStart = 0#32 →
                          ∀ k : Fin P.p, k.val < j.toNat →
                            betaWs'.getD k.val 0#64 =
                              ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64)) ∧
                        FullMem probPtr ps pb cfgPtr cfg stPtr st0
                          { sb with scrBs := scrBs', betaWs := betaWs' } R ml)
                    (fun (j, ()) => P.p - j.toNat)
                    (fun Ji hJi => ?_)
                    (fun Ji (j, ()) ml
                      ⟨hjLe, scrBs', betaWs', hscrL, hbetaL, hbetaEq, hml⟩ ihI => ?_)
                  · sym =>
                      fsteps
                      tactic =>
                        exact ⟨Nat.zero_le _, sb.scrBs, sb.betaWs, hWf0.2.2.1, hWf0.1,
                          fun _ _ h => by simp at h, hm0⟩
                  have hmlV := fullMem_view.mp hml
                  sym =>
                    fsteps_nogrp
                    · -- `j < p`: `screen[j] = 0; if (warm_start == 0) beta[j] = ...`
                      ftactic =>
                        have hjLt : j.toNat < P.p := by omega
                        refine wp_join0
                          (fun mA => ∃ betaWs'' : List (BitVec 64),
                            betaWs''.length = P.p ∧
                            (cfg.warmStart = 0#32 →
                              ∀ k : Fin P.p, k.val < j.toNat + 1 →
                                betaWs''.getD k.val 0#64 =
                                  ivClamp0 (pb.loWs.getD k.val 0#64)
                                    (pb.hiWs.getD k.val 0#64)) ∧
                            FullMem probPtr ps pb cfgPtr cfg stPtr st0
                              { sb with scrBs := scrBs'.set j.toNat 0#8,
                                        betaWs := betaWs'' } R mA)
                          (fun _ mA ⟨betaWs'', hbL'', hbEq'', hmA⟩ => ?_)
                          (fun Jws hJws => ?_)
                        · sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hj1 := bv64_add1_toNat j
                                  (by unfold bwenMaxDim at hPpMax; omega)
                                rw [hj1]; omega
                            · tactic =>
                                have hj1 := bv64_add1_toNat j
                                  (by unfold bwenMaxDim at hPpMax; omega)
                                exact ⟨by rw [hj1]; omega, scrBs'.set j.toNat 0#8, betaWs'',
                                  by simp [hscrL], hbL'',
                                  fun h0 k hk => hbEq'' h0 k (by rw [hj1] at hk; exact hk), hmA⟩
                        -- Entry of `if (cfg->warm_start == 0u)`
                        sym =>
                          fsteps_nogrp
                          · -- `cfg.warmStart == 0#32`: `iv_clamp(0.0, lo[j], hi[j])`
                            ftactic =>
                              have hC :=
                                hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
                              have hloN := decodeLoBound_not_nan hC.2.2.2.2.2.2.1
                              have hhiN := decodeHiBound_not_nan hC.2.2.2.2.2.2.2
                              have hloG : pb.loWs[j.toNat]'(by omega) =
                                  pb.loWs.getD j.toNat 0#64 :=
                                getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                              have hhiG : pb.hiWs[j.toNat]'(by omega) =
                                  pb.hiWs.getD j.toNat 0#64 :=
                                getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                              have hloN' :
                                  ¬((9218868437227405312#64 : BitVec 64).toNat <
                                    (pb.loWs[j.toNat]'(by omega) &&&
                                      9223372036854775807#64).toNat) := hloG ▸ hloN
                              have hhiN' :
                                  ¬((9218868437227405312#64 : BitVec 64).toNat <
                                    (pb.hiWs[j.toNat]'(by omega) &&&
                                      9223372036854775807#64).toNat) := hhiG ▸ hhiN
                              refine wp_join_same (ts := [f64])
                                (fun (v, ()) =>
                                  v = ivClamp0 (pb.loWs.getD j.toNat 0#64)
                                    (pb.hiWs.getD j.toNat 0#64))
                                (fun _ (v, ()) hv => ?_) (fun Jcl hJcl => ?_)
                              · sym =>
                                  fsteps_nogrp
                                  tactic =>
                                    have hidx : (j * 8#64).toNat / 8 = j.toNat :=
                                      bv64_mul8_div8 j (by unfold bwenMaxDim at hPpMax; omega)
                                    refine ⟨betaWs'.set j.toNat v, by simp [hbetaL],
                                      fun h0 k hk => ?_, ?_⟩
                                    · by_cases hkj : k.val = j.toNat
                                      · rw [hkj, getD_set_self betaWs' j.toNat v 0#64
                                          (by omega), hv]
                                      · rw [getD_set_ne betaWs' j.toNat k.val v 0#64 (by omega)]
                                        exact hbetaEq h0 k (by omega)
                                    · apply fullMem_view.mpr; rw [← hidx]; framecalc
                              · refine wp_join0_same False (fun _ hF => False.elim hF)
                                  (fun Jnan hJnan => ?_)
                                sym =>
                                  fsteps_nogrp
                                  · tactic =>
                                      have hltT : fcmpLeaf .lt .d 0#64
                                          (pb.loWs.getD j.toNat 0#64) = true := by
                                        rw [← hloG]; exact (by assumption)
                                      dsimp only [ivClamp0]; rw [hltT]
                                      simp only [↓reduceIte]; exact hloG
                                  · tactic =>
                                      have hltF : fcmpLeaf .lt .d 0#64
                                          (pb.loWs.getD j.toNat 0#64) = false := by
                                        rw [← hloG]; exact (by assumption)
                                      have hgtT : fcmpLeaf .gt .d 0#64
                                          (pb.hiWs.getD j.toNat 0#64) = true := by
                                        rw [← hhiG]; exact (by assumption)
                                      dsimp only [ivClamp0]; rw [hltF, hgtT]
                                      simp only [Bool.false_eq_true, ↓reduceIte]; exact hhiG
                                  · tactic =>
                                      have hltF : fcmpLeaf .lt .d 0#64
                                          (pb.loWs.getD j.toNat 0#64) = false := by
                                        rw [← hloG]; exact (by assumption)
                                      have hgtF : fcmpLeaf .gt .d 0#64
                                          (pb.hiWs.getD j.toNat 0#64) = false := by
                                        rw [← hhiG]; exact (by assumption)
                                      dsimp only [ivClamp0]; rw [hltF, hgtF]; rfl
                          · -- `cfg.warmStart ≠ 0#32`: skip beta init, jump `Jws`
                            tactic =>
                              refine ⟨betaWs', hbetaL, fun h0 => absurd h0 (by assumption), ?_⟩
                              apply fullMem_view.mpr; framecalc
                    · -- Exit init loop (`j = p`)! Fast 0-cycle exit on `warm_start == 2u`, then `precompute_norms`!
                      ftactic =>
                        let sbInit : VsolvBufs := { sb with scrBs := scrBs', betaWs := betaWs' }
                        have hWfInit : VsolvBufsWf P.n P.p P.ng st0 sbInit :=
                          ⟨hbetaL, hWf0.2.1, hscrL, hWf0.2.2.2⟩
                        refine wp_join0
                          (fun mP =>
                            ∃ (stP : BwenVsolvStateStruct) (sbP : VsolvBufs),
                              VsolvPtrsEq stP st ∧ stP.iters = 0#64 ∧
                              sbP.betaWs = betaWs' ∧ sbP.scrBs = scrBs' ∧
                              VsolvBufsWf P.n P.p P.ng stP sbP ∧
                              FullMem probPtr ps pb cfgPtr cfg stPtr stP sbP R mP)
                          (fun _ mP ⟨stP, sbP, hPtrsP, hItPZ, hBwsP, hScrP, hWfP2, hmP⟩ => ?_)
                          (fun Jpre hJpre => ?_)
                        rotate_left 1
                        · -- Entry of `if (cfg->warm_start == 2u) { if (bwen_check_cert_validated(...)) return true; }`
                          sym =>
                            fsteps_nogrp
                            · -- `cfg.warmStart == 2#32`
                              ftactic =>
                                have hws2 : cfg.warmStart = 2#32 := by assumption
                                refine head_wp_call
                                  (vs := (probPtr, st0.pBeta, st0.pTheta, cfg.tol,
                                    st0.pWork2n, stPtr, ())) rfl
                                  (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfInit hml
                                    fun okC w2nC certC mC hWfC hmC hOkC => ?_))
                                let stC : BwenVsolvStateStruct := { st0 with cert := certC }
                                let sbC : VsolvBufs := { sbInit with w2nWs := w2nC }
                                cases okC
                                · sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      exact ⟨stC, sbC, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                        rfl, rfl, rfl⟩, rfl, rfl, rfl, hWfC, hmC⟩
                                · sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hOkC rfl
                                      exact hQP true stC sbC mC
                                        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                                        hWfC hmC
                                        (fun _ => ⟨h1, h2, fun hne => by
                                          rcases hne with hne | hne
                                          · exact absurd hws2 hne
                                          · exact absurd rfl hne, h3, h4, h5, hw⟩)
                                        (fun _ => hCert P _ _ _ _ hVal hw)
                            · -- `cfg.warmStart ≠ 2#32`
                              tactic =>
                                exact ⟨st0, sbInit, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                  rfl, rfl, rfl⟩, rfl, rfl, rfl, hWfInit, hml⟩
                        -- Now run `bwen_vsolv_precompute_norms(prob, st)`!
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
                              (hPreNorm _ _ _ X (mk_preNorm_spec hVal hWfP2 hmP
                                fun okPre st1 sb1 m1 hPtrs1' hIt1 hB1 _ _ _ _ _ _ _ hWf1 hm1
                                    hCompPre hSoundPre => ?_))
                            have hPtrs1 : VsolvPtrsEq st1 st := vsolvPtrsEq_trans hPtrs1' hPtrsP
                            cases okPre
                            · -- `!precompute_norms`: set `err_code = 3`, return `false`
                              have hm1V := fullMem_view.mp hm1
                              let stErr : BwenVsolvStateStruct :=
                                { st1 with cert := { st1.cert with errCode := bwenErrPrimalNonfin } }
                              have hNotX : ¬∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200 :=
                                fun hX => by have hT := hCompPre hX; cases hT
                              sym =>
                                fsteps_nogrp
                                tactic =>
                                  refine hQP false stErr sb1 _ hPtrs1 hWf1 ?_ (fun h => nomatch h)
                                    (fun _ => hPreFail P hVal htolF htolNN hNotX sb1.betaWs)
                                  apply fullMem_view.mpr
                                  dsimp only [stErr, bwenErrPrimalNonfin]; framecalc
                            -- `precompute_norms` succeeded!
                            obtain ⟨hCnh1, hCn21⟩ := hSoundPre rfl
                            have hIt1Z : st1.iters = 0#64 := hIt1.trans hItPZ
                            have hml1 := hm1
                            let sb2 : VsolvBufs := sb1
                            have hWf2 : VsolvBufsWf P.n P.p P.ng st1 sb2 := hWf1
                            have hmlV1 := fullMem_view.mp hml1
                            sym =>
                              fsteps_nogrp
                              ftactic => {
                            -- Join before `u64 since_chk = 0ULL; while (st->iters < max_iters)`
                            refine wp_join0
                              (fun mS =>
                                ∃ (stS : BwenVsolvStateStruct) (sbS : VsolvBufs),
                                  VsolvPtrsEq stS st ∧ stS.iters = 0#64 ∧
                                  sbS.cn2Ws = sb1.cn2Ws ∧ sbS.cnhWs = sb1.cnhWs ∧
                                  VsolvBufsWf P.n P.p P.ng stS sbS ∧
                                  FullMem probPtr ps pb cfgPtr cfg stPtr stS sbS R mS ∧
                                  StartInfo P cfg sbS.betaWs)
                              (fun _ mS
                                ⟨stS, sbS, hPtrsS, hItS, hCn2S, hCnhS, hWfS, hmS, hStartS⟩ => ?_)
                              (fun Jmain hJmain => ?_)
                            rotate_left 1
                            · -- Entry to `if (cfg->warm_start != 0u) ... else ...`
                              sym =>
                                fsteps_nogrp
                                · -- `cfg.warmStart ≠ 0#32`: `bwen_vsolv_safeguarded_start`
                                  ftactic =>
                                    have hwsNe : cfg.warmStart ≠ 0#32 := by assumption
                                    refine head_wp_call (vs := (probPtr, cfgPtr, stPtr, ())) rfl
                                      (hSafeStart _ _ _ X (mk_safeStart_spec hVal hWf2 hml1
                                        fun okS stS sbS mS hPtrsS hItS _ hCn2S hCnhS _ _ _
                                            hWfS hmS hT hF => ?_))
                                    cases okS
                                    · sym =>
                                        fsteps_nogrp
                                        tactic =>
                                          exact ⟨stS, sbS, vsolvPtrsEq_trans hPtrsS hPtrs1,
                                            hItS.trans hIt1Z, hCn2S, hCnhS, hWfS, hmS,
                                            ⟨hWfS.1, hF rfl, fun h0 => absurd h0 hwsNe⟩⟩
                                    · sym =>
                                        fsteps_nogrp
                                        tactic =>
                                          obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hT rfl
                                          exact hQP true stS sbS mS
                                            (vsolvPtrsEq_trans hPtrsS hPtrs1) hWfS hmS
                                            (fun _ => ⟨h1, h2, fun _ => hCnhS ▸ hCnh1, h3, h4, h5,
                                              hw⟩)
                                            (fun _ => hCert P _ _ _ _ hVal hw)
                                · -- `cfg.warmStart == 0#32`: cold-start cert check
                                  ftactic =>
                                    have hwsEq : cfg.warmStart = 0#32 := by assumption
                                    have hbAll : ∀ k : Fin P.p,
                                        sb2.betaWs.getD k.val 0#64 =
                                          ivClamp0 (pb.loWs.getD k.val 0#64)
                                            (pb.hiWs.getD k.val 0#64) :=
                                      fun k => by
                                        dsimp only [sb2]; rw [hB1, hBwsP]
                                        exact hbetaEq hwsEq k (by omega)
                                    have hStartCold : StartInfo P cfg sb2.betaWs :=
                                      ⟨hWf2.1, tier1StartOk_of_zeroClamp hVal hbAll,
                                        fun _ => funext fun k => by
                                          rw [hbAll k]
                                          exact (ivClamp0_valRat_eq_unifiedZeroClamp hVal k).2⟩
                                    refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pR, ())) rfl
                                      (hRefr _ _ _ X (mk_refresh_spec hVal hWf2 hml1
                                        fun rWs3 m3 hWf3 hm3 => ?_))
                                    let sb3 : VsolvBufs := { sb2 with rWs := rWs3 }
                                    have hm3V := fullMem_view.mp hm3
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine head_wp_call
                                          (vs := (probPtr, st1.pBeta, st1.pR, st1.pTheta,
                                            stPtr, ())) rfl
                                          (hRescale _ _ _ X (mk_rescale_spec hVal hWf3 hm3
                                            fun okR thWs4 cert4 m4 hWf4 hm4 => ?_))
                                        let st4 : BwenVsolvStateStruct := { st1 with cert := cert4 }
                                        let sb4 : VsolvBufs := { sb3 with thetaWs := thWs4 }
                                        cases okR
                                        · sym =>
                                            fsteps_nogrp
                                            tactic =>
                                              exact ⟨st4, sb4, hPtrs1, hIt1Z, rfl, rfl,
                                                hWf4, hm4, hStartCold⟩
                                        have hm4V := fullMem_view.mp hm4
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine head_wp_call
                                              (vs := (probPtr, st1.pBeta, st1.pTheta, cfg.tol,
                                                st1.pWork2n, stPtr, ())) rfl
                                              (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWf4 hm4
                                                fun okC w2n5 cert5 m5 hWf5 hm5 hokC => ?_))
                                            let st5 : BwenVsolvStateStruct :=
                                              { st4 with cert := cert5 }
                                            let sb5 : VsolvBufs := { sb4 with w2nWs := w2n5 }
                                            cases okC
                                            · sym =>
                                                fsteps_nogrp
                                                tactic =>
                                                  exact ⟨st5, sb5, hPtrs1, hIt1Z, rfl, rfl,
                                                    hWf5, hm5, hStartCold⟩
                                            · sym =>
                                                fsteps_nogrp
                                                tactic =>
                                                  obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hokC rfl
                                                  exact hQP true st5 sb5 m5 hPtrs1 hWf5 hm5
                                                    (fun _ => ⟨h1, h2, fun _ => hCnh1, h3, h4, h5,
                                                      hw⟩)
                                                    (fun _ => hCert P _ _ _ _ hVal hw)
                            -- Main `while (st->iters < max_iters)` loop + post-loop!
                            let betaWs0 := sbS.betaWs
                            have hLoop0 : LoopInv P sb1.cn2Ws betaWs0 0 sbS.betaWs :=
                              hInit P sb1.cn2Ws betaWs0 hVal htolF htolNN hCn21 hStartS
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_loop_group (ts := [i64])
                                  (fun n (_, ()) ml =>
                                    ∃ (stL : BwenVsolvStateStruct) (sbL : VsolvBufs),
                                      VsolvPtrsEq stL st ∧
                                      stL.iters.toNat ≤ bwenVsolvMaxItersEff cfg ∧
                                      n = bwenVsolvMaxItersEff cfg - stL.iters.toNat ∧
                                      sbL.cn2Ws = sb1.cn2Ws ∧ sbL.cnhWs = sb1.cnhWs ∧
                                      VsolvBufsWf P.n P.p P.ng stL sbL ∧
                                      FullMem probPtr ps pb cfgPtr cfg stPtr stL sbL R ml ∧
                                      LoopInv P sb1.cn2Ws betaWs0 stL.iters.toNat sbL.betaWs)
                                  (fun Jw n (sc, ()) ml ihW
                                    ⟨stL, sbL, hPtrsL, hItLe, hnEq, hCn2L, hCnhL, hWfL, hmL,
                                      hInvL⟩ => ?_)
                                  (fun Jw hJw => ?_)
                                rotate_left 1
                                · -- Entry to `while (st->iters < max_iters)`
                                  sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      have h0 : stS.iters.toNat = 0 := by rw [hItS]; rfl
                                      exact hJw (bwenVsolvMaxItersEff cfg) (0#64, ()) mS
                                        ⟨stS, sbS, hPtrsS, by omega, by omega,
                                          hCn2S, hCnhS, hWfS, hmS, h0.symm ▸ hLoop0⟩
                                -- Body of `while (st->iters < max_iters)`
                                have hmLV := fullMem_view.mp hmL
                                sym =>
                                  fsteps_nogrp
                                  · -- `st->iters < max_iters`: execute one monotone block cycle!
                                    ftactic =>
                                      have hItLt : stL.iters.toNat < bwenVsolvMaxItersEff cfg := by
                                        have : stL.iters.toNat < maxIters.toNat := by assumption
                                        omega
                                      refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
                                        (hMonoBlk P hVal _ _ _ X (mk_monoBlk_spec hVal hWfL hmL
                                          fun md sbL1 mL1 _ _ hCn2_1 hCnh_1 _ _ _ _
                                              hWfL1 hmL1 hRel1 => ?_))
                                      have hInv1 : LoopInv P sb1.cn2Ws betaWs0 (stL.iters.toNat + 1)
                                          sbL1.betaWs :=
                                        hStep P sb1.cn2Ws betaWs0 stL.iters.toNat sbL.betaWs
                                          sbL1.betaWs hVal hCn21 hStartS hInvL (hCn2L ▸ hRel1)
                                      have hmL1V := fullMem_view.mp hmL1
                                      let stL1 : BwenVsolvStateStruct :=
                                        { stL with iters := stL.iters + 1#64 }
                                      have hItAdd : stL1.iters.toNat = stL.iters.toNat + 1 :=
                                        bv64_add1_toNat stL.iters (by have := maxIters.isLt; omega)
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_bind_mem_fresh
                                            (P := FullMem probPtr ps pb cfgPtr cfg stPtr stL1
                                              sbL1 R)
                                            (by
                                              apply fullMem_view.mpr
                                              dsimp only [stL1]; framecalc)
                                            fun mL1' hmL1' => ?_
                                          have hWfL1' : VsolvBufsWf P.n P.p P.ng stL1 sbL1 := hWfL1
                                          refine wp_join_group (ts := [i64])
                                            (fun _ mN =>
                                              ∃ (stN : BwenVsolvStateStruct) (sbN : VsolvBufs),
                                                VsolvPtrsEq stN st ∧ stN.iters = stL1.iters ∧
                                                sbN.betaWs = sbL1.betaWs ∧
                                                sbN.cn2Ws = sb1.cn2Ws ∧ sbN.cnhWs = sb1.cnhWs ∧
                                                VsolvBufsWf P.n P.p P.ng stN sbN ∧
                                                FullMem probPtr ps pb cfgPtr cfg stPtr stN sbN R mN)
                                            (fun _ (scN, ()) mN
                                              ⟨stN, sbN, hPtrsN, hItN, hBN, hCn2N, hCnhN, hWfN,
                                                hmN⟩ => ?_)
                                            (fun Jnx hJnx => ?_)
                                          · -- Jump back to `Jw` with decreased measure!
                                            sym =>
                                              fsteps_nogrp
                                              tactic =>
                                                refine ihW
                                                  (bwenVsolvMaxItersEff cfg - stN.iters.toNat)
                                                  (scN, ()) mN (by rw [hItN, hItAdd]; omega)
                                                  ⟨stN, sbN, hPtrsN, by rw [hItN, hItAdd]; omega,
                                                    rfl, hCn2N, hCnhN, hWfN, hmN,
                                                    hItN ▸ hBN ▸ (hItAdd.symm ▸ hInv1)⟩
                                          -- Inner join for mid-loop cert check
                                          refine wp_join0_same_unit (fun _ => ?_)
                                            (fun Jck hJck => ?_)
                                          rotate_left 1
                                          · -- Condition `since_chk >= check_freq || md <= 1e-15`
                                            sym =>
                                              fsteps_nogrp
                                              all_goals tactic =>
                                                first
                                                | exact hJck
                                                | exact ⟨stL1, sbL1, hPtrsL, rfl, rfl,
                                                    hCn2_1.trans hCn2L, hCnh_1.trans hCnhL,
                                                    hWfL1', hmL1'⟩
                                          -- Mid-loop cert check body (`mL1'`, clean `hmL1'V`!)
                                          have hmL1'V := fullMem_view.mp hmL1'
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine head_wp_call
                                                (vs := (probPtr, stL1.pBeta, stL1.pR, ())) rfl
                                                (hRefr _ _ _ X (mk_refresh_spec hVal hWfL1' hmL1'
                                                  fun rWsC mC hWfC hmC => ?_))
                                              let sbC1 : VsolvBufs := { sbL1 with rWs := rWsC }
                                              have hmCV := fullMem_view.mp hmC
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine head_wp_call
                                                    (vs := (probPtr, stL1.pBeta, stL1.pR,
                                                      stL1.pTheta, stPtr, ())) rfl
                                                    (hRescale _ _ _ X (mk_rescale_spec hVal hWfC hmC
                                                      fun okR thWsC certC mC2 hWfC2 hmC2 => ?_))
                                                  let stC2 : BwenVsolvStateStruct :=
                                                    { stL1 with cert := certC }
                                                  let sbC2 : VsolvBufs :=
                                                    { sbC1 with thetaWs := thWsC }
                                                  cases okR
                                                  · sym =>
                                                      fsteps_nogrp
                                                      tactic =>
                                                        exact ⟨stC2, sbC2, hPtrsL, rfl, rfl,
                                                          hCn2_1.trans hCn2L, hCnh_1.trans hCnhL,
                                                          hWfC2, hmC2⟩
                                                  have hmC2V := fullMem_view.mp hmC2
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      refine head_wp_call
                                                        (vs := (probPtr, stL1.pBeta, stL1.pTheta,
                                                          cfg.tol, stL1.pWork2n, stPtr, ())) rfl
                                                        (hCheckVal _ _ _ X
                                                          (mk_checkVal_spec hVal hWfC2 hmC2
                                                            fun okC w2nC certC3 mC3 hWfC3 hmC3
                                                                hokC => ?_))
                                                      let stC3 : BwenVsolvStateStruct :=
                                                        { stC2 with cert := certC3 }
                                                      let sbC3 : VsolvBufs :=
                                                        { sbC2 with w2nWs := w2nC }
                                                      cases okC
                                                      · sym =>
                                                          fsteps_nogrp
                                                          tactic =>
                                                            exact ⟨stC3, sbC3, hPtrsL, rfl, rfl,
                                                              hCn2_1.trans hCn2L,
                                                              hCnh_1.trans hCnhL, hWfC3, hmC3⟩
                                                      · sym =>
                                                          fsteps_nogrp
                                                          tactic =>
                                                            obtain ⟨h1, h2, h3, h4, h5, hw⟩ :=
                                                              hokC rfl
                                                            exact hQP true stC3 sbC3 mC3 hPtrsL
                                                              hWfC3 hmC3
                                                              (fun _ => ⟨h1, h2,
                                                                fun _ =>
                                                                  (hCnh_1.trans hCnhL) ▸ hCnh1,
                                                                h3, h4, h5, hw⟩)
                                                              (fun _ => hCert P _ _ _ _ hVal hw)
                                  · -- Loop exit (`¬(st->iters < max_iters)`)!
                                    ftactic =>
                                      have hItEq : stL.iters.toNat = bwenVsolvMaxItersEff cfg := by
                                        have hnot : ¬(stL.iters.toNat < maxIters.toNat) :=
                                          by assumption
                                        omega
                                      have hGoal : GoalPost P sbL.betaWs :=
                                        hExit P sb1.cn2Ws betaWs0 sbL.betaWs hVal htolF htolNN hCn21
                                          hStartS (hItEq ▸ hInvL)
                                      refine head_wp_call
                                        (vs := (probPtr, stL.pBeta, stL.pR, ())) rfl
                                        (hRefr _ _ _ X (mk_refresh_spec hVal hWfL hmL
                                          fun rWsF mF1 hWfF1 hmF1 => ?_))
                                      let sbF1 : VsolvBufs := { sbL with rWs := rWsF }
                                      have hmF1V := fullMem_view.mp hmF1
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine head_wp_call
                                            (vs := (probPtr, stL.pBeta, stL.pR, stL.pTheta,
                                              stPtr, ())) rfl
                                            (hRescale _ _ _ X (mk_rescale_spec hVal hWfF1 hmF1
                                              fun okR thWsF certF mF2 hWfF2 hmF2 => ?_))
                                          let stF2 : BwenVsolvStateStruct :=
                                            { stL with cert := certF }
                                          let sbF2 : VsolvBufs := { sbF1 with thetaWs := thWsF }
                                          cases okR
                                          · sym =>
                                              fsteps_nogrp
                                              tactic =>
                                                exact hQP false stF2 sbF2 mF2 hPtrsL hWfF2 hmF2
                                                  (fun h => nomatch h) (fun _ => hGoal)
                                          have hmF2V := fullMem_view.mp hmF2
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine head_wp_call
                                                (vs := (probPtr, stL.pBeta, stL.pTheta, cfg.tol,
                                                  stL.pWork2n, stPtr, ())) rfl
                                                (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfF2 hmF2
                                                  fun okC w2nF certF3 mF3 hWfF3 hmF3 hokC => ?_))
                                              let stF3 : BwenVsolvStateStruct :=
                                                { stF2 with cert := certF3 }
                                              let sbF3 : VsolvBufs := { sbF2 with w2nWs := w2nF }
                                              sym =>
                                                fsteps_nogrp
                                                tactic =>
                                                  refine hQP okC stF3 sbF3 mF3 hPtrsL hWfF3 hmF3
                                                    (fun hT => ?_) (fun _ => hGoal)
                                                  obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hokC hT
                                                  exact ⟨h1, h2, fun _ => hCnhL ▸ hCnh1, h3, h4,
                                                    h5, hw⟩
                              }
          · -- `!(cfg->tol >= 0.0)` -> `Jbad2`
            tactic =>
              have htolF : f64IsFinite cfg.tol = true :=
                (f64IsFinite_iff_expMask cfg.tol).mpr (by assumption)
              right; intro hnn
              have hge := (fcmpLeaf_ge_zero_iff htolF).mpr hnn
              have hne : fcmpLeaf .ge .d cfg.tol 0#64 = false := by assumption
              rw [hge] at hne; cases hne
          · -- `!iv_is_finite(cfg->tol)` -> `Jbad2`
            tactic =>
              left
              by_cases hf : f64IsFinite cfg.tol = true
              · exact absurd (by assumption) ((f64IsFinite_iff_expMask cfg.tol).mp hf)
              · exact Bool.eq_false_iff.mpr hf

/-! ## 5. Exported Code-Level Convergence Theorems (Tier-1 + Tier-2 DGN) & `#assert_std3` -/

/-- **Crown Jewel Tier-1 Code-Level Convergence Theorem for `bwen_vsolv_solve_core`:**
Directly on C0 `Func.wp Γ bwen_vsolv_solve_core_body`, proves BOTH certified Fenchel duality on
`return true` AND unconditional last-iterate convergence (`ρMin > 0` geometric + `ρ = 0` reciprocal
`O(1/K)` trapping) whenever `cfgPtr ≠ 0#64`! -/
public theorem bwen_vsolv_solve_core_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hMonoBlk : Γ.Has "bwen_vsolv_monotone_block_cycle" bwenVsolvMonotoneBlockCycleSpec)
    (hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartSpec) :
    ∀ xs m Q X, bwenVsolvSolveCoreSpec xs m Q X →
      Func.wp Γ bwen_vsolv_solve_core_body xs m Q X := by
  rintro ⟨probPtr, cfgPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, cfg, st, sb, R, hm, hpNe, hsNe, hLens, hWf, hQ⟩
  refine bwen_vsolv_solve_core_wp_gen Γ hValidate hRescale hCheckVal hRefr hPreNorm hSafeStart
    (CycleRel := fun P cn2Ws b b' => P.ng = 0 → Tier1CycleProgress P cn2Ws b b')
    (GoalPost := fun P betaWs' => Tier1SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) betaWs')
    (LoopInv := fun P _ _ k betaWs => Tier1LoopInv P cfg.tol (bwenVsolvMaxItersEff cfg) k betaWs)
    (fun P _ xs m Q' X' ⟨ps', pb', st', sb', R', hm', hV', hW', hk'⟩ =>
      hMonoBlk xs m Q' X' ⟨ps', pb', P, st', sb', R', hm', hV', hW', hk'⟩)
    hm hpNe hsNe hLens hWf ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro P _ hbad _ htolF htolNN _
    rcases hbad with hf | hn
    · rw [hf] at htolF; cases htolF
    · exact absurd htolNN hn
  · intro P _ _ _ hNotX _ _ _ _ _ loVal hiVal hlo hhi hcurv Rreg
    exfalso
    exact hNotX fun i j => Rat.le_trans (Rreg.hX i j) Rreg.hNoOverflow.1
  · intro P betaWs Dlo Phi ghi hVal hw hng0 _ _ _ loVal hiVal hlo hhi hcurv _ βstar _
    dsimp only
    intro hstar _ _ _
    exact tier1_obj_sub_le_of_cert_validated hVal hng0 hw loVal hiVal hlo hhi hcurv hstar
  · intro P _ _ _ _ _ _ hStart
    exact tier1LoopInv_zero hStart.2.1
  · intro P cn2Ws _ k betaWs betaWs' _ hCn2 _ hInv hStep
    exact tier1LoopInv_step hCn2 hInv hStep
  · intro P _ _ betaWs _ _ _ _ _ hInv
    exact tier1LoopInv_exit hInv
  · intro ok st' sb' m' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hWf' hm' hCertOk hConv
    exact hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hWf' hm' hCertOk hConv

/-- Devolder–Glineur–Nesterov `(δ, L)`-oracle contract for `bwen_vsolv_monotone_block_cycle` on an
arbitrary Tier-2 convex composite objective `F : RVec P.p → Rat`. -/
@[expose] public def bwenVsolvMonotoneBlockCycleDgnSpec
    (P : UnifiedProb) (F : RVec P.p → Rat) (βstar : RVec P.p) (L delta : Rat) :
    Spec [i64, i64] [f64] :=
  bwenVsolvMonotoneBlockCycleSpecFor P (fun _ betaWs betaWs' =>
    Tier2DgnCycleStep F βstar L delta betaWs betaWs')

/-- Unconditional Tier-2 Devolder–Glineur–Nesterov `(δ, L)`-oracle convergence postcondition
achieved by `bwen_vsolv_solve_core` (for both `return true` early certification AND max-iters exit,
covering `ELITIST_L12`, `GROUP_SGL_L2`, and `BWEN` with `ρ = 0`, with zero Hoffman constants!). -/
@[expose] public def Tier2DgnSolveConverges (P : UnifiedProb) (F : RVec P.p → Rat)
    (βstar : RVec P.p) (L delta : Rat) (cfg : BwenVsolvCfgStruct)
    (betaWs' : List (BitVec 64)) : Prop :=
  0 ≤ L →
  f64IsFinite cfg.tol = true →
  0 ≤ f64ValRat cfg.tol →
  (∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) →
  (∀ (betaWs : List (BitVec 64)) (Dlo Phi ghi : BitVec 64),
    UnifiedCertWitness P betaWs cfg.tol Dlo Phi ghi →
    F (fun j => f64ValRat (betaWs.getD j.val 0#64)) - F βstar ≤ f64ValRat cfg.tol) →
  let βOut : RVec P.p := fun j => f64ValRat (betaWs'.getD j.val 0#64)
  let K : Nat := bwenVsolvMaxItersEff cfg
  F βOut - F βstar ≤ f64ValRat cfg.tol ∨
    ∃ β0 : RVec P.p,
      F βOut - F βstar ≤ (L * normSq (vecSub β0 βstar)) / (2 * (K : Rat)) + delta ∧
      (cfg.warmStart = 0#32 → β0 = unifiedZeroClamp P) ∧
      (∀ (loVal hiVal : RVec P.p)
        (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
        (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j),
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β0)

/-- Cold-start `≤ tol` corollary of `Tier2DgnSolveConverges` (covers unconstrained Elitist/SGL). -/
public theorem Tier2DgnSolveConverges.le_tol_of_cold_start
    {P : UnifiedProb} {F : RVec P.p → Rat} {βstar : RVec P.p} {L delta : Rat}
    {cfg : BwenVsolvCfgStruct} {betaWs' : List (BitVec 64)}
    (hConv : Tier2DgnSolveConverges P F βstar L delta cfg betaWs')
    (hL : 0 ≤ L) (htolF : f64IsFinite cfg.tol = true) (htolNN : 0 ≤ f64ValRat cfg.tol)
    (hX : ∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200)
    (hFcert : ∀ (betaWs : List (BitVec 64)) (Dlo Phi ghi : BitVec 64),
      UnifiedCertWitness P betaWs cfg.tol Dlo Phi ghi →
      F (fun j => f64ValRat (betaWs.getD j.val 0#64)) - F βstar ≤ f64ValRat cfg.tol)
    (hcold : cfg.warmStart = 0#32)
    (hK : (L * normSq (vecSub (unifiedZeroClamp P) βstar)) /
        (2 * (bwenVsolvMaxItersEff cfg : Rat)) + delta ≤ f64ValRat cfg.tol) :
    F (fun j => f64ValRat (betaWs'.getD j.val 0#64)) - F βstar ≤ f64ValRat cfg.tol := by
  rcases hConv hL htolF htolNN hX hFcert with hle | ⟨β0, hbd, h0, _⟩
  · exact hle
  · rw [h0 hcold] at hbd; exact Rat.le_trans hbd hK

/-- Finite-box `≤ tol` corollary of `Tier2DgnSolveConverges` (valid for ANY `warm_start` mode). -/
public theorem Tier2DgnSolveConverges.le_tol_of_box
    {P : UnifiedProb} {F : RVec P.p → Rat} {βstar : RVec P.p} {L delta : Rat}
    {cfg : BwenVsolvCfgStruct} {betaWs' : List (BitVec 64)}
    (hConv : Tier2DgnSolveConverges P F βstar L delta cfg betaWs')
    (hL : 0 ≤ L) (htolF : f64IsFinite cfg.tol = true) (htolNN : 0 ≤ f64ValRat cfg.tol)
    (hX : ∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200)
    (hFcert : ∀ (betaWs : List (BitVec 64)) (Dlo Phi ghi : BitVec 64),
      UnifiedCertWitness P betaWs cfg.tol Dlo Phi ghi →
      F (fun j => f64ValRat (betaWs.getD j.val 0#64)) - F βstar ≤ f64ValRat cfg.tol)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hstar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar)
    (hK : (L * finSum (fun j : Fin P.p => ratSq (hiVal j - loVal j))) /
        (2 * (bwenVsolvMaxItersEff cfg : Rat)) + delta ≤ f64ValRat cfg.tol) :
    F (fun j => f64ValRat (betaWs'.getD j.val 0#64)) - F βstar ≤ f64ValRat cfg.tol := by
  rcases hConv hL htolF htolNN hX hFcert with hle | ⟨β0, hbd, _, hbox⟩
  · exact hle
  · have hdiam : normSq (vecSub β0 βstar) ≤
        finSum (fun j : Fin P.p => ratSq (hiVal j - loVal j)) :=
      bwen_box_diam_sq (P.toBwenProblem loVal hiVal hlo hhi hcurv)
        (hbox loVal hiVal hlo hhi hcurv) hstar
    have hKpos : (0 : Rat) < 2 * (bwenVsolvMaxItersEff cfg : Rat) := by
      have := Rat.natCast_pos.mpr (bwenVsolvMaxItersEff_pos cfg); grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hdiam hL
    have hdiv := rat_div_le_div_of_nonneg_right hmul hKpos
    exact Rat.le_trans hbd (by grind)

/-- Code-level Tier-2 DGN `(δ, L)`-oracle contract for `bwen_vsolv_solve_core`. -/
@[expose] public def bwenVsolvSolveCoreTier2DgnSpec
    (P : UnifiedProb) (F : RVec P.p → Rat) (βstar : RVec P.p) (L delta : Rat) :
    Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, cfgPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs)
      (cfg : BwenVsolvCfgStruct) (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      probPtr ≠ 0#64 ∧ stPtr ≠ 0#64 ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
        st'.pBeta = st.pBeta → st'.pTheta = st.pTheta → st'.pScreen = st.pScreen →
        st'.pColNorm2 = st.pColNorm2 → st'.pColNormHi = st.pColNormHi →
        st'.pGrpFrob = st.pGrpFrob → st'.pR = st.pR → st'.pWork2n = st.pWork2n →
        st'.pBetaPrev = st.pBetaPrev → st'.pBetaTmp = st.pBetaTmp →
        st'.pRTmp = st.pRTmp →
        VsolvBufsWf P.n P.p P.ng st' sb' →
        (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆
          VsolvStateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          st'.cert.certified = 1#64 ∧ st'.cert.errCode = bwenErrOk ∧
          ((cfg.warmStart ≠ 2#32 ∨ st'.iters ≠ 0#64) → ColNormHiOk P sb'.cnhWs) ∧
          (f64IsFinite st'.cert.rad_hi = true →
            0 ≤ f64ValRat st'.cert.rad_hi ∧
            2 * f64ValRat st'.cert.gap_hi ≤ ratSq (f64ValRat st'.cert.rad_hi)) ∧
          (∀ i : Fin P.n, f64IsFinite (sb'.thetaWs.getD i.val 0#64) = true) ∧
          (let θ : RVec P.n := fun i => f64ValRat (sb'.thetaWs.getD i.val 0#64)
           ∃ C : Fin P.effNg → Rat,
             f64ValRat st'.cert.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
             ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) ∧
          UnifiedCertWitness P sb'.betaWs cfg.tol
            st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi) →
        (cfgPtr ≠ 0#64 → Tier2DgnSolveConverges P F βstar L delta cfg sb'.betaWs) →
        Q (ok, ()) m'

/-- **Bonus Tier-2 Devolder–Glineur–Nesterov `(δ, L)`-Oracle Bridge Theorem on C0 `Func.wp`:**
Directly on `Func.wp Γ bwen_vsolv_solve_core_body`, given a DGN `(δ, L)`-oracle contract on
`bwen_vsolv_monotone_block_cycle`, maintains the exact telescoping invariant
`k * (F β_k - F β*) ≤ (L / 2) * (‖β_0 - β*‖₂² - ‖β_k - β*‖₂²) + k * δ` across the C0 `while`
loop to establish `F β_K - F β* ≤ (L * ‖β_0 - β*‖₂²) / (2 * K) + δ` (or `≤ tol` on early
certification)! -/
public theorem bwen_vsolv_solve_core_tier2_dgn_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartSpec)
    (P : UnifiedProb) (F : RVec P.p → Rat) (βstar : RVec P.p) (L delta : Rat)
    (hMonoDgn : Γ.Has "bwen_vsolv_monotone_block_cycle"
      (bwenVsolvMonotoneBlockCycleDgnSpec P F βstar L delta)) :
    ∀ xs m Q X, bwenVsolvSolveCoreTier2DgnSpec P F βstar L delta xs m Q X →
      Func.wp Γ bwen_vsolv_solve_core_body xs m Q X := by
  rintro ⟨probPtr, cfgPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, cfg, st, sb, R, hm, hpNe, hsNe, hVal0, hWf0, hQ⟩
  have hPn : ps.n.toNat = P.n := hVal0.1
  have hPp : ps.p.toNat = P.p := hVal0.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal0.2.2.1
  refine bwen_vsolv_solve_core_wp_gen Γ hValidate hRescale hCheckVal hRefr hPreNorm hSafeStart
    (CycleRel := fun P' _ b b' => ∀ hEq : P' = P, Tier2DgnCycleStep F βstar L delta b b')
    (GoalPost := fun P' betaWs' => ∀ hEq : P' = P,
      Tier2DgnSolveConverges P F βstar L delta cfg betaWs')
    (LoopInv := fun P' _ betaWs0 k betaWs => ∀ hEq : P' = P,
      Tier2DgnLoopInv F βstar L delta betaWs0 k betaWs)
    (fun P' hVal' xs m Q' X' hSpec => by
      have hEq : P' = P := validatedProb_unique hVal0 hVal'
      subst hEq
      obtain ⟨ps', pb', st', sb', R', hm', hV', hW', hk'⟩ := hSpec
      exact hMonoDgn xs m Q' X' ⟨ps', pb', st', sb', R', hm', hV', hW',
        fun md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hwf' hm'' hStep =>
          hk' md sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hwf' hm'' (fun _ => hStep)⟩)
    hm hpNe hsNe (rawProbLens_of_validated hVal0) (hPn.symm ▸ hPp.symm ▸ hPng.symm ▸ hWf0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro P' _ hbad _ _ htolF htolNN _ _
    rcases hbad with hf | hn
    · rw [hf] at htolF; cases htolF
    · exact absurd htolNN hn
  · intro P' _ _ _ hNotX _ hEq _ _ _ hX _
    subst hEq; exact absurd hX hNotX
  · intro P' betaWs Dlo Phi ghi _ hw hEq _ _ _ _ hFcert
    subst hEq; exact Or.inl (hFcert betaWs Dlo Phi ghi hw)
  · intro P' _ betaWs0 _ _ _ _ _ _
    exact tier2DgnLoopInv_zero F βstar L delta betaWs0
  · intro P' _ betaWs0 k betaWs betaWs' _ _ _ hInv hStep hEq
    exact tier2DgnLoopInv_step (hInv hEq) (hStep hEq)
  · intro P' _ betaWs0 betaWs _ _ _ _ hStart hInv hEq hL _ _ _ _
    subst hEq
    right
    refine ⟨fun j => f64ValRat (betaWs0.getD j.val 0#64),
      tier2DgnLoopInv_exit hL (bwenVsolvMaxItersEff_pos cfg) (hInv rfl),
      hStart.2.2, fun loVal hiVal hlo hhi hcurv => (hStart.2.1 loVal hiVal hlo hhi hcurv).2.1⟩
  · intro ok st' sb' m' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hWf' hm' hCertOk hConv
    exact hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      (hPn ▸ hPp ▸ hPng ▸ hWf') hm'
      (fun hT => by
        obtain ⟨P', hVal', hC⟩ := hCertOk hT
        exact (validatedProb_unique hVal0 hVal') ▸ hC)
      (fun hne => hConv hne P hVal0 rfl)

#assert_std3 bwen_vsolv_safeguarded_start_wp
#assert_std3 bwen_vsolv_solve_core_wp
#assert_std3 bwen_vsolv_solve_core_tier2_dgn_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
