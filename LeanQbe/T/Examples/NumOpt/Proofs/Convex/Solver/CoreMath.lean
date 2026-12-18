/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
public import Init.Data.Rat.Lemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `NumOpt.Proofs.Solver.CoreMath`: Framing, Zero-Clamp, & Convergence Helpers (`<= std3`)

Shared struct framing, `ivClamp0` bit-level lemmas, Tier-1/Tier-2 DGN loop-invariant lemmas,
and `FullMem` callee wrappers used by `SafeguardedStart` and `VerifiedSolveCore`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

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

public theorem array64_split_null (p : BitVec 64) (ws : List (BitVec 64)) :
    array64 p ws =
      ((if p = 0#64 then emp else array64 p ws) ⋆
       (if p = 0#64 then array64 p ws else emp)) := by
  by_cases h : p = 0#64 <;> simp [h, emp_sep, sep_emp]

public theorem bwenVsolvCfgMem_eq_cells (cfgPtr : BitVec 64) (cfg : BwenVsolvCfgStruct) :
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
  rw [show cfgPtr + 8#64 + 8#64 = cfgPtr + 16#64 by wnf_omega,
      show cfgPtr + 16#64 + 8#64 = cfgPtr + 24#64 by wnf_omega,
      ← cell_i32_pair_eq_cell64 (cfgPtr + 16#64) cfg.enableScreen cfg.checkFreq,
      ← cell_i32_pair_eq_cell64 (cfgPtr + 24#64) cfg.warmStart cfg.reserved,
      show cfgPtr + 16#64 + 4 = cfgPtr + 20#64 by wnf_omega,
      show cfgPtr + 24#64 + 4 = cfgPtr + 28#64 by wnf_omega, sep_emp]
  fperm

public theorem bwenVsolvStateMem_split_cert (stPtr : BitVec 64) (st : BwenVsolvStateStruct) :
    BwenVsolvStateMem stPtr st =
      (BwenCertOutMem stPtr st.cert ⋆
       array64 (stPtr + 72#64)
         [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
          st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters]) := by
  unfold BwenVsolvStateMem BwenVsolvStateStruct.toWords BwenCertOutMem
  rw [array64_append, bwenCertOutStruct_toWords_length]

@[expose] public def VsolvPtrsEq (st' st : BwenVsolvStateStruct) : Prop :=
  st'.pBeta = st.pBeta ∧ st'.pTheta = st.pTheta ∧ st'.pScreen = st.pScreen ∧
  st'.pColNorm2 = st.pColNorm2 ∧ st'.pColNormHi = st.pColNormHi ∧
  st'.pGrpFrob = st.pGrpFrob ∧ st'.pR = st.pR ∧ st'.pWork2n = st.pWork2n ∧
  st'.pBetaPrev = st.pBetaPrev ∧ st'.pBetaTmp = st.pBetaTmp ∧ st'.pRTmp = st.pRTmp

public theorem vsolvPtrsEq_refl (st : BwenVsolvStateStruct) : VsolvPtrsEq st st :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem vsolvPtrsEq_trans {a b c : BwenVsolvStateStruct}
    (h1 : VsolvPtrsEq a b) (h2 : VsolvPtrsEq b c) : VsolvPtrsEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2.2⟩

@[expose] public def ivClamp0 (loW hiW : BitVec 64) : BitVec 64 :=
  if fcmpLeaf .lt .d 0#64 loW then loW
  else if fcmpLeaf .gt .d 0#64 hiW then hiW
  else 0#64

public theorem decodeLoBound_not_nan {w : BitVec 64} {opt : Option Rat}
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

public theorem decodeHiBound_not_nan {w : BitVec 64} {opt : Option Rat}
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

public theorem decodeLoBound_some_some {w : BitVec 64} {v : Rat}
    (h : decodeLoBound w = some (some v)) :
    f64IsFinite w = true ∧ f64ValRat w = v := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h
    exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> cases h

public theorem decodeHiBound_some_some {w : BitVec 64} {v : Rat}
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

public theorem ivClamp0_valRat_eq_unifiedZeroClamp {ps : BwenProbStruct} {pb : ProbBufs}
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

public theorem bwenVsolvMaxItersEff_pos (cfg : BwenVsolvCfgStruct) :
    0 < bwenVsolvMaxItersEff cfg := by
  unfold bwenVsolvMaxItersEff
  by_cases h : cfg.maxIters = 0#64
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hne : cfg.maxIters.toNat ≠ 0 := fun hz =>
      h (BitVec.eq_of_toNat_eq (by simpa using hz))
    omega

public theorem bwenCycleFactorQ_bounds (p : Nat) {ρMin L : Rat} (hρ : 0 < ρMin) :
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

public theorem tier1_zeroClamp_arr_eq {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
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
@[expose] public def Tier1StartOk (P : UnifiedProb) (betaWs : List (BitVec 64)) : Prop :=
  ∀ (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j),
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
    B.BoxFeas β ∧
    (P.ng = 0 → B.obj β ≤ B.obj (bwenZeroClamp B))

public theorem tier1StartOk_of_zeroClamp {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) {ws : List (BitVec 64)}
    (hws : ∀ j : Fin P.p, ws.getD j.val 0#64 =
      ivClamp0 (pb.loWs.getD j.val 0#64) (pb.hiWs.getD j.val 0#64)) :
    Tier1StartOk P ws := by
  intro loVal hiVal hlo hhi hcurv
  obtain ⟨hfin, heq⟩ := tier1_zeroClamp_arr_eq hVal hws loVal hiVal hlo hhi hcurv
  dsimp only
  refine ⟨hfin, heq ▸ bwenZeroClamp_boxFeas _, fun _ => ?_⟩
  rw [heq]; exact Rat.le_refl

public theorem tier1StartOk_of_primal_gate {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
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
@[expose] public def Tier1LoopInv (P : UnifiedProb) (tolBits : BitVec 64) (maxItersEff k : Nat)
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
    (0 < R.ρMin → R.ρMin ≤ R.cMin →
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

public theorem tier1LoopInv_zero {P : UnifiedProb} {tolBits : BitVec 64} {maxItersEff : Nat}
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

public theorem tier1LoopInv_step {P : UnifiedProb} {tolBits : BitVec 64} {maxItersEff k : Nat}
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
  refine ⟨hfin1, hbox1, fun hρPos hρLe => ?_, fun hDbox hL hH0p htolP hEw hEfl => ?_⟩
  · have ⟨hq'0, hq'Le, hq1⟩ :=
      BwenBoxRegime.bwenCycleFactorQCurv_le (L := R.L) P.p hρPos hρLe
    exact contractive_floor_step_of_le_q hq'0 hq'Le hq1 hH0nn
      (R.E_cyc_curv_floor_eq hρPos) (hRegA0 hρPos hρLe) (hStepA hρPos hρLe)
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

public theorem tier1LoopInv_exit {P : UnifiedProb} {tolBits : BitVec 64} {maxItersEff : Nat}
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

@[expose] public def Tier2DgnLoopInv {p : Nat} (F : RVec p → Rat) (βstar : RVec p) (L delta : Rat)
    (betaWs0 : List (BitVec 64)) (k : Nat) (betaWs : List (BitVec 64)) : Prop :=
  let β0 : RVec p := fun j => f64ValRat (betaWs0.getD j.val 0#64)
  let β : RVec p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  (k : Rat) * (F β - F βstar) ≤
    (L / 2) * (normSq (vecSub β0 βstar) - normSq (vecSub β βstar)) + (k : Rat) * delta

public theorem tier2DgnLoopInv_zero {p : Nat} (F : RVec p → Rat) (βstar : RVec p)
    (L delta : Rat) (betaWs0 : List (BitVec 64)) :
    Tier2DgnLoopInv F βstar L delta betaWs0 0 betaWs0 := by
  unfold Tier2DgnLoopInv; dsimp only
  change (0 : Rat) * _ ≤ (L / 2) * (_ - _) + (0 : Rat) * delta
  grind

public theorem tier2DgnLoopInv_step {p : Nat} {F : RVec p → Rat} {βstar : RVec p}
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

public theorem tier2DgnLoopInv_exit {p : Nat} {F : RVec p → Rat} {βstar : RVec p}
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

public theorem wp_bind_mem_fresh {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} {P : Mem 64 → Prop}
    (hP : P m) (hk : ∀ m', P m' → wp Γ Q X e m') : wp Γ Q X e m :=
  hk m hP

@[expose] public def FullMem (probPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (cfgPtr : BitVec 64) (cfg : BwenVsolvCfgStruct)
    (stPtr : BitVec 64) (st : BwenVsolvStateStruct) (sb : VsolvBufs)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ R

@[expose] public def VsolvStateRest (stPtr : BitVec 64)
    (st : BwenVsolvStateStruct) : Mem 64 → Prop :=
  array64 (stPtr + 72#64)
    [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
     st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters]

public theorem vsolvStateMem_split_cert (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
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

@[expose] public def ProbRest (ps : BwenProbStruct) (pb : ProbBufs) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  array64 ps.pRho pb.rhoWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws)

@[expose] public def BufRest
    (pTheta pColNorm2 pColNormHi pGrpFrob pR pWork2n pBetaTmp pRTmp : BitVec 64)
    (thetaWs cn2Ws cnhWs gfrobWs rWs w2nWs betaTmpWs rTmpWs : List (BitVec 64)) :
    Mem 64 → Prop :=
  array64 pTheta thetaWs ⋆ array64 pColNorm2 cn2Ws ⋆
  array64 pColNormHi cnhWs ⋆ array64 pGrpFrob gfrobWs ⋆
  array64 pR rWs ⋆ array64 pWork2n w2nWs ⋆
  array64 pBetaTmp betaTmpWs ⋆ array64 pRTmp rTmpWs

public theorem fullMem_view {probPtr cfgPtr stPtr : BitVec 64}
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
  constructor <;> intro h <;> exact sep_cast h (by fperm)

public theorem mk_refresh_spec {probPtr cfgPtr stPtr : BitVec 64}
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
  · unfold FullMem VsolvStateMem at hm; dsimp only [R']; exact sep_cast hm (by fperm)
  · refine hCont rWs' m' ⟨hWf.1, hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1,
      hWf.2.2.2.2.2.1, hrL, hWf.2.2.2.2.2.2.2⟩ ?_
    unfold FullMem VsolvStateMem; dsimp only [R'] at hm'; exact sep_cast hm' (by fperm)

public theorem mk_rescale_spec {probPtr cfgPtr stPtr : BitVec 64}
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
    dsimp only [R']; exact sep_cast hm (by fperm)
  · refine hCont ok thetaWs' cert' m' ⟨hWf.1, hthL, hWf.2.2⟩ ?_
    unfold FullMem; rw [vsolvStateMem_split_cert, array64_split_null st.pBeta]
    dsimp only [VsolvStateRest, R'] at hm' ⊢; exact sep_cast hm' (by fperm)

public theorem mk_checkVal_spec {probPtr cfgPtr stPtr : BitVec 64}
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
    dsimp only [R']; exact sep_cast hm (by fperm)
  · refine hCont ok w2nWs' cert' m'
      ⟨hWf.1, hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1, hWf.2.2.2.2.2.1,
       hWf.2.2.2.2.2.2.1, hw2nL, hWf.2.2.2.2.2.2.2.2⟩ ?_ hok
    unfold FullMem; rw [vsolvStateMem_split_cert]
    dsimp only [VsolvStateRest, R'] at hm' ⊢; exact sep_cast hm' (by fperm)

public theorem mk_primLo_spec {probPtr cfgPtr stPtr : BitVec 64}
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
  · unfold FullMem VsolvStateMem at hm; dsimp only [R']; exact sep_cast hm (by fperm)
  · refine hCont pLo w2nWs' m'
      ⟨hWf.1, hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1, hWf.2.2.2.2.2.1,
       hWf.2.2.2.2.2.2.1, hw2nL, hWf.2.2.2.2.2.2.2.2⟩ ?_ hpLo
    unfold FullMem VsolvStateMem; dsimp only [R'] at hm'; exact sep_cast hm' (by fperm)

public theorem mk_primalUpper_spec {probPtr cfgPtr stPtr : BitVec 64}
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
    dsimp only [R']; exact sep_cast hm (by fperm)
  · refine hCont ok w2nWs' cert' m'
      ⟨hWf.1, hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1, hWf.2.2.2.2.2.1,
       hWf.2.2.2.2.2.2.1, hw2nL, hWf.2.2.2.2.2.2.2.2⟩ ?_ hok
    unfold FullMem; rw [vsolvStateMem_split_cert]
    dsimp only [VsolvStateRest, R'] at hm' ⊢; exact sep_cast hm' (by fperm)



namespace Kit

open Float.Model

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

public theorem betaTmp_addr_eq (base g0 : BitVec 64) {p : Nat}
    (hg0 : g0.toNat ≤ p) (hpM : p ≤ bwenMaxDim) :
    base + g0 * 8#64 = base + BitVec.ofNat 64 (8 * g0.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  unfold bwenMaxDim at hpM
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mul_comm 8]
public theorem bv64_add1_of_lt_maxDim (x : BitVec 64) {m : Nat}
    (hlt : x.toNat < m) (hm : m ≤ bwenMaxDim) :
    (x + 1).toNat = x.toNat + 1 ∧ x.toNat + 1 ≤ m ∧ m - (x.toNat + 1) < m - x.toNat := by
  have h1 := bv64_add1_toNat x (by unfold bwenMaxDim at hm; omega)
  exact ⟨h1, by omega, by omega⟩
public theorem bv64_addr_idx (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])
public theorem bv64_addr_idx1 (base j : BitVec 64) :
    base + j = base + BitVec.ofNat 64 (i8.bytes * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Ty.bytes, Ty.size])
public theorem bv64_addr_idx4 (base j : BitVec 64) :
    base + j * 4#64 = base + BitVec.ofNat 64 (4 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])
public theorem bwenAlign8_bv_eq_ofNat (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [bwenAlign8_bv_eq x hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold bwenAlign8; omega)]
public theorem colSlice_abs_bound {n n' : Nat} (hn : n' = n) (hnM : n ≤ bwenMaxDim)
    {xCol : RVec n} {xjWs : List (BitVec 64)}
    (hx : ∀ i : Fin n, f64ValRat (xjWs.getD i.val 0#64) = xCol i)
    (hb : ∀ i : Fin n, (xCol i).abs ≤ pow2Z 200) :
    2 * finSum (fun i : Fin n' =>
      (f64ValRat (xjWs.getD i.val 0#64) * f64ValRat (xjWs.getD i.val 0#64)).abs) +
      2 * (n' : Rat) * eta64 < pow2Z 900 := by
  subst hn
  have hEq : finSum (fun i : Fin n' =>
      (f64ValRat (xjWs.getD i.val 0#64) * f64ValRat (xjWs.getD i.val 0#64)).abs) =
      finSum (fun i : Fin n' => (xCol i * xCol i).abs) :=
    finSum_congr fun i => by rw [hx i]
  rw [hEq]; exact colSq_dot_bound_of_pow200 hnM hb
public theorem colSlice_getD {xWs : List (BitVec 64)} {off n : Nat}
    (hb : off + n ≤ xWs.length) (i : Fin n) :
    ((xWs.drop off).take n).getD i.val 0#64 = xWs.getD (off + i.val) 0#64 := by
  rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
    getElem_eq_getD xWs 0#64 (by omega) rfl]
public theorem colSlice_len_getD {xWs : List (BitVec 64)} {off n : Nat}
    (hb : off + n ≤ xWs.length) :
    ((xWs.drop off).take n).length = n ∧
    ∀ i : Fin n, ((xWs.drop off).take n).getD i.val 0#64 = xWs.getD (off + i.val) 0#64 := by
  refine ⟨by simp; omega, fun i => ?_⟩
  rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
    getElem_eq_getD xWs 0#64 (by omega) rfl]
public theorem col_off_bound {j n p len : Nat} (hj : j < p) (hlen : len = n * p) :
    j * n + n ≤ len := by
  have h1 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p n] at h1; omega
public theorem eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hnlt : ¬(a < b)) : a = b := by omega
public theorem eq_of_le_of_not_ult {a b : BitVec 64} {n : Nat}
    (hb : b.toNat = n) (hle : a.toNat ≤ n)
    (hF : decide (a.toNat < b.toNat) = false) : a.toNat = n :=
  Nat.le_antisymm hle (Nat.not_lt.mp (hb ▸ (decide_eq_false_iff_not.mp hF)))
public theorem f64ValRat_zero0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
public theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi
public theorem lt_2_58_of_le_maxDim {n : Nat} (h : n ≤ bwenMaxDim) : n < 2 ^ 58 := by
  unfold bwenMaxDim at h; omega
public theorem lt_of_lt_succ_ne {a b : Nat} (h : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne
public theorem lt_pow64_sub1_of_lt_dim {j n : Nat} (hj : j < n) (hn : n ≤ bwenMaxDim) :
    j + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans hj hn) (by decide)
public theorem mul_toNat_col {j nB : BitVec 64} {n p : Nat}
    (hPn : nB.toNat = n) (hj : j.toNat < p) (hnM : n ≤ bwenMaxDim) (hpM : p ≤ bwenMaxDim) :
    (j * nB).toNat = j.toNat * n := by
  rw [BitVec.toNat_mul, hPn]
  have h1 := Nat.mul_le_mul (show j.toNat ≤ 1048576 by unfold bwenMaxDim at hpM; omega)
    (show n ≤ 1048576 by unfold bwenMaxDim at hnM; omega)
  exact Nat.mod_eq_of_lt (by omega)
public theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
public theorem pow2Z_neg_nat (k : Nat) (hk : 0 < k) :
    pow2Z (-(k : Int)) = 1 / ((2 ^ k : Nat) : Rat) := by
  let _ := hk
  have hne : pow2Z (k : Int) ≠ 0 := Rat.ne_of_gt (pow2Z_pos (k : Int))
  have hmul : pow2Z (k : Int) * pow2Z (-(k : Int)) = 1 := by
    rw [← pow2Z_add, Int.add_right_neg]; rfl
  have h1 := congrArg (· * (pow2Z (k : Int))⁻¹) hmul
  rw [Rat.one_mul, Rat.mul_comm (pow2Z (k : Int)), Rat.mul_assoc,
    Rat.mul_inv_cancel _ hne, Rat.mul_one] at h1
  rw [h1, Rat.div_def, Rat.one_mul, ← pow2Z_ofNat_eq k]
private theorem rat_abs_of_nn {x : Rat} (hx : 0 ≤ x) : x.abs = x := by
  rw [rat_abs_eq, ite_eq_left hx]
public theorem r_abs_np {a : Rat} (ha : a ≤ 0) : a.abs = -a := by
  rw [rat_abs_eq]; by_cases h : 0 ≤ a
  · rw [ite_eq_left h, Rat.le_antisymm ha h, Rat.neg_zero]
  · rw [ite_eq_right h]
public theorem r_add_div (a b d : Rat) : a / d + b / d = (a + b) / d := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul]
public theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
public theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
public theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
public theorem r_div2_eq (a : Rat) : a / 2 = (1 / 2) * a := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
public theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
public theorem r_e_nn : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
public theorem r_le_add_comm_of_sub {a b c : Rat} (h : a - b ≤ c) : a ≤ b + c := by
  rw [Rat.add_comm]; exact Rat.sub_right_le_iff_le_add.mp h
public theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
public theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
public theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
public theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
public theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
public theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
public theorem r_nat_pos {n : Nat} (h : Nat.ble 1 n = true) : (0 : Rat) < (n : Rat) :=
  Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h)
public theorem r_nle (a b : Nat) (h : Nat.ble a b = true) :
    OfNat.ofNat (α := Rat) a ≤ OfNat.ofNat b := Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
public theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, beq_iff_eq.mp h]
public theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
public theorem r_sq_mul (a b : Rat) : ratSq (a * b) = ratSq a * ratSq b := by
  unfold ratSq; ac_rfl
public theorem r_sub_le_of_le_add {a b c : Rat} (h : a ≤ b + c) : a - b ≤ c := by
  rw [Rat.add_comm] at h; exact Rat.sub_right_le_iff_le_add.mpr h
public theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
public theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
public theorem r_tri_abs (a b : Rat) : a.abs ≤ (a - b).abs + b.abs := by
  have h := rat_abs_add_le (a - b) b
  rwa [show a - b + b = a by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]] at h
public theorem r_tri_sub (a b c : Rat) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  have h := rat_abs_add_le (a - b) (b - c)
  rwa [show a - b + (b - c) = a - c by
    simp only [Rat.sub_eq_add_neg]
    rw [show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl,
      Rat.neg_add_cancel, Rat.add_zero]] at h
public theorem r_u_nn : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
public theorem rat_abs_of_nonneg {a : Rat} (h : 0 ≤ a) : a.abs = a := by
  rw [rat_abs_eq]; simp [h]
public theorem store_array64_f64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) :=
  store_array64 v hi h
public theorem validatedProb_unique_t2 {ps : BwenProbStruct} {pb : ProbBufs} {P P' : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hVal' : ValidatedProb ps pb P') : P' = P := by
  have hn : P'.n = P.n := hVal'.1.symm.trans hVal.1
  have hp : P'.p = P.p := hVal'.2.1.symm.trans hVal.2.1
  have hng : P'.ng = P.ng := hVal'.2.2.1.symm.trans hVal.2.2.1
  refine unifiedProb_eq_of_fields hn hp hng ?_ ?_ ?_ ?_ ?_
  · intro i j
    have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j).2
    have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨i.val, hn ▸ i.isLt⟩ ⟨j.val, hp ▸ j.isLt⟩).2
    dsimp only at h1 h2; rw [← h1, ← h2]
    exact congrArg (fun idx => f64ValRat (pb.xWs.getD idx 0#64))
      (congrArg (fun x => j.val * x + i.val) hn)
  · intro i
    have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i).2
    have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨i.val, hn ▸ i.isLt⟩).2
    dsimp only at h1 h2; rw [← h1, ← h2]
  · intro j
    have h1 := hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j
    have h2 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.val, hp ▸ j.isLt⟩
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
      have hk01 : k.val = 0 ∨ k.val = 1 :=
        match k.val, hkLt with
        | 0, _ => Or.inl rfl
        | 1, _ => Or.inr rfl
        | _ + 2, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 _))
      rcases hk01 with hk0 | hk1
      · have hke1 : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
        have hke2 : (⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩ :
            Fin ((if P.ng == 0 then 1 else P.ng) + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
        rw [hke2, hke1, P'.hgPtr0, P.hgPtr0]
      · have hke1 : k = ⟨if P'.ng == 0 then 1 else P'.ng, Nat.lt_succ_self _⟩ :=
          Fin.ext (by simp [h0', hk1])
        have hke2 : (⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩ :
            Fin ((if P.ng == 0 then 1 else P.ng) + 1)) =
            ⟨if P.ng == 0 then 1 else P.ng, Nat.lt_succ_self _⟩ := Fin.ext (by simp [h0, hk1])
        rw [hke2, hke1, P'.hgPtrLast, P.hgPtrLast, hp]
    · have hpos : P.ng > 0 := Nat.pos_of_ne_zero h0
      have hpos' : P'.ng > 0 := hng.symm ▸ hpos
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
    · have hpos : P.ng > 0 := Nat.pos_of_ne_zero h0
      have hpos' : P'.ng > 0 := hng.symm ▸ hpos
      have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos').2 g
      have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos).2
        ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩
      exact ⟨Option.some.inj (h1.1.symm.trans h2.1), h1.2.2.symm.trans h2.2.2⟩
public theorem vsolv_ccd_join {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWs' rWs' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ array64 st.pBeta betaWs' ⋆ array64 st.pR rWs' ⋆
      array64 st.pColNorm2 sb.cn2Ws ⋆
      (BwenVsolvStateMem stPtr st ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNormHi sb.cnhWs ⋆
        array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
        array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
        array64 st.pRTmp sb.rTmpWs ⋆ R)) m) :
    (ProbMem probPtr ps pb ⋆
      VsolvStateMem stPtr st { sb with betaWs := betaWs', rWs := rWs' } ⋆ R) m := by
  unfold VsolvStateMem; exact sep_cast hm (by fperm)
public theorem vsolv_ccd_split {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m) :
    (ProbMem probPtr ps pb ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pR sb.rWs ⋆
      array64 st.pColNorm2 sb.cn2Ws ⋆
      (BwenVsolvStateMem stPtr st ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNormHi sb.cnhWs ⋆
        array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
        array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
        array64 st.pRTmp sb.rTmpWs ⋆ R)) m := by
  unfold VsolvStateMem at hm; exact sep_cast hm (by fperm)
public theorem vsolv_refr_join {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {rWs' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pR rWs' ⋆
      (BwenVsolvStateMem stPtr st ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
        array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R)) m) :
    (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st { sb with rWs := rWs' } ⋆ R) m := by
  unfold VsolvStateMem; exact sep_cast hm (by fperm)
public theorem vsolv_refr_split {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m) :
    (ProbMem probPtr ps pb ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pR sb.rWs ⋆
      (BwenVsolvStateMem stPtr st ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
        array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R)) m := by
  unfold VsolvStateMem at hm; exact sep_cast hm (by fperm)
public theorem wp_full_ld_cfg_checkFreq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = cfgPtr + 20#64)
    (hk : wp Γ Q X (k cfg.checkFreq) m) : wp Γ Q X (.load i32 a k) m :=
  ⟨cfg.checkFreq, ha ▸ loadVal_cell (t := i32) (by decide) (fperm% (fullMem_view.mp hm)), hk⟩
public theorem wp_full_ld_cfg_maxIters {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = cfgPtr + 8#64)
    (hk : wp Γ Q X (k cfg.maxIters) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨cfg.maxIters, ha ▸ loadVal_cell64 (fperm% (fullMem_view.mp hm)), hk⟩
public theorem wp_full_ld_cfg_tol {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = cfgPtr)
    (hk : wp Γ Q X (k cfg.tol) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨cfg.tol, ha ▸ loadVal_cell64 (fperm% (fullMem_view.mp hm)), hk⟩
public theorem wp_full_ld_cfg_warmStart {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = cfgPtr + 24#64)
    (hk : wp Γ Q X (k cfg.warmStart) m) : wp Γ Q X (.load i32 a k) m :=
  ⟨cfg.warmStart, ha ▸ loadVal_cell (t := i32) (by decide) (fperm% (fullMem_view.mp hm)), hk⟩
public theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩
public theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩
public theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => nomatch hc.symm.trans h⟩
public theorem wp_join0_same_eb {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : Prop)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont []), P → wp Γ Q X ((bodies (J, ())).get Member.here ()) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join0_same P hbody hentry
public theorem wp_join_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs m', P xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', P xs m' →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) m') :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group P hbody hentry
public theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry
public theorem wp_full_ld_betaPrev {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = st.pBetaPrev + j * 8#64)
    (hj : j.toNat < sb.betaPrevWs.length) (hk : wp Γ Q X (k (sb.betaPrevWs[j.toNat]'hj)) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨sb.betaPrevWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx st.pBetaPrev j)) ▸
      loadVal_array64 hj (fperm% (fullMem_view.mp hm)), hk⟩
public theorem wp_full_ld_hi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = ps.pHi + j * 8#64)
    (hj : j.toNat < pb.hiWs.length) (hk : wp Γ Q X (k (pb.hiWs[j.toNat]'hj)) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨pb.hiWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pHi j)) ▸ loadVal_array64 hj (fperm% (fullMem_view.mp hm)), hk⟩
public theorem wp_full_ld_lo {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = ps.pLo + j * 8#64)
    (hj : j.toNat < pb.loWs.length) (hk : wp Γ Q X (k (pb.loWs[j.toNat]'hj)) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨pb.loWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLo j)) ▸ loadVal_array64 hj (fperm% (fullMem_view.mp hm)), hk⟩
public theorem wp_full_st_screen {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    (j : BitVec 64) {v : Arg Val i8} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = st.pScreen + j)
    (hj : j.toNat < sb.scrBs.length)
    (hk : ∀ m', FullMem probPtr ps pb cfgPtr cfg stPtr st
      { sb with scrBs := sb.scrBs.set j.toNat v.val } R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i8) v a cont) m :=
  let haddr := ha.trans (bv64_addr_idx1 st.pScreen j)
  let ⟨hok, hst⟩ := store_array (t := i8) v.val (by decide) hj (fperm% (fullMem_view.mp hm))
  ⟨haddr ▸ hok, hk _ (fullMem_view.mpr (fperm% (haddr ▸ hst)))⟩
public theorem wp_full_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i))
    (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) (fperm% (fullMem_view.mp hm)), hk⟩
public theorem wp_full_ld_st_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (ha : a.val = stPtr + BitVec.ofNat 64 (8 * i))
    (hi : i < 21)
    (hv : ([st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo,
      st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
      st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
      st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] :
        List (BitVec 64))[i]'(list_lt 21 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 21 rfl hi) (fperm% (fullMem_view.mp hm)), hk⟩
public theorem wp_full_ld_st_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (ha : a.val = stPtr + BitVec.ofNat 64 (8 * i))
    (hi : i < 21)
    (hv : ([st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo,
      st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
      st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
      st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] :
        List (BitVec 64))[i]'(list_lt 21 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 21 rfl hi) (fperm% (fullMem_view.mp hm)), hk⟩
public theorem wp_full_st_errCode {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = stPtr + 64#64)
    (hk : ∀ m', FullMem probPtr ps pb cfgPtr cfg stPtr
      { st with cert := { st.cert with errCode := v.val } } sb R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m :=
  let xs : List (BitVec 64) :=
    [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo,
     st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
     st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
     st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters]
  let ⟨hok, hst⟩ :=
    store_array64 (a := stPtr) (xs := xs) (i := 8) v.val (list_lt 21 rfl (by decide))
      (fperm% (fullMem_view.mp hm))
  ⟨ha ▸ hok, hk _ (fullMem_view.mpr (by
    dsimp only [xs, List.set] at hst ⊢; exact fperm% (ha ▸ hst)))⟩
public theorem wp_full_st_iters {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = stPtr + 160#64)
    (hk : ∀ m', FullMem probPtr ps pb cfgPtr cfg stPtr
      { st with iters := v.val } sb R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m :=
  let xs : List (BitVec 64) :=
    [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo,
     st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
     st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
     st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters]
  let ⟨hok, hst⟩ :=
    store_array64 (a := stPtr) (xs := xs) (i := 20) v.val (list_lt 21 rfl (by decide))
      (fperm% (fullMem_view.mp hm))
  ⟨ha ▸ hok, hk _ (fullMem_view.mpr (by
    dsimp only [xs, List.set] at hst ⊢; exact fperm% (ha ▸ hst)))⟩
public theorem r_abs_lt0 {a : Rat} (ha : a < 0) : a.abs = -a := r_abs_np (Rat.le_of_lt ha)
public theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
public theorem r_f64_nn_of_nearest {x y : Rat} (hy : 0 ≤ y) (h : (x - y).abs ≤ (0 - y).abs) :
    0 ≤ x := by
  rw [show (0 : Rat) - y = -y by rw [Rat.sub_eq_add_neg, Rat.zero_add], rat_abs_neg,
    rat_abs_of_nn hy] at h
  have h2 := r_ar (c := y) (rat_abs_le_iff.mp h).1
  rwa [Rat.neg_add_cancel, Rat.sub_eq_add_neg, Rat.add_assoc,
    Rat.neg_add_cancel, Rat.add_zero] at h2
public theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h' := r_ar (c := -b) h; rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h'
public theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h' := r_ar (c := b) hle
    rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h')
public theorem r_abs_div_pos {a d : Rat} (hd : 0 < d) : (a / d).abs = a.abs / d := by
  have hm := rat_abs_mul (a / d) d
  rw [rat_abs_of_nn (Rat.le_of_lt hd), r_div_mul_cancel (Rat.ne_of_gt hd)] at hm
  rw [hm, Rat.mul_div_cancel (Rat.ne_of_gt hd)]
public theorem r_div_inv_div {a b c : Rat} (hb : b ≠ 0) (hc : c ≠ 0) :
    a * (1 / (b / c)) = c * (a / b) := by
  have hbc : b / c ≠ 0 := fun h => by
    have h1 := congrArg (· * c) h
    rw [Rat.zero_mul, r_div_mul_cancel hc] at h1; exact hb h1
  have hm : c / b * (b / c) = 1 := by
    rw [show c / b * (b / c) = (c / c) * (b / b) by simp only [Rat.div_def]; ac_rfl,
      show c / c = 1 by rw [Rat.div_def, Rat.mul_inv_cancel c hc],
      show b / b = 1 by rw [Rat.div_def, Rat.mul_inv_cancel b hb], Rat.mul_one]
  have hinv : 1 / (b / c) = c / b := by rw [← hm, Rat.mul_div_cancel hbc]
  rw [hinv, Rat.div_def, Rat.div_def]; ac_rfl
public theorem r_mul_div_mul_r {a b c : Rat} (hb : b ≠ 0) (hc : c ≠ 0) :
    a * c / (b * c) = a / b := by
  have hbc : b * c ≠ 0 := fun h => by
    have h1 := congrArg (· * c⁻¹) h
    rw [Rat.zero_mul, Rat.mul_assoc, Rat.mul_inv_cancel c hc, Rat.mul_one] at h1
    exact hb h1
  have hm : a / b * (b * c) = a * c := by
    rw [← Rat.mul_assoc, r_div_mul_cancel hb]
  rw [← hm, Rat.mul_div_cancel hbc]
public theorem r_one_div_mul_one_div {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    1 / a * (1 / b) = 1 / (a * b) := by
  have hab : a * b ≠ 0 := fun h => by
    have h1 := congrArg (· * b⁻¹) h
    rw [Rat.zero_mul, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one] at h1
    exact ha h1
  have hm : 1 / a * (1 / b) * (a * b) = 1 := by
    rw [show 1 / a * (1 / b) * (a * b) = (1 / a * a) * (1 / b * b) by ac_rfl,
      r_div_mul_cancel ha, r_div_mul_cancel hb, Rat.mul_one]
  have h := congrArg (· / (a * b)) hm
  rwa [Rat.mul_div_cancel hab] at h
public theorem r_le_one_mul {a b : Rat} (ha : a ≤ 1) (hb : 0 ≤ b) : a * b ≤ b := by
  have h := r_mr ha hb; rwa [Rat.one_mul] at h
public theorem r_one_le_mul {a b : Rat} (ha : 1 ≤ a) (hb : 0 ≤ b) : b ≤ a * b := by
  have h := r_mr ha hb; rwa [Rat.one_mul] at h
public theorem r_div_le_div_inv {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  rw [← r_mul_one_div a c, ← r_mul_one_div a b]; exact r_ml (rat_one_div_le_one_div hb hbc) ha
public theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
public theorem r_nat_ne {n : Nat} (h : Nat.ble 1 n = true) : (n : Rat) ≠ 0 :=
  Rat.ne_of_gt (r_nat_pos h)
public theorem r_qle (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (r_nat_pos h1), Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((d : Rat)⁻¹),
    ← Rat.mul_assoc, ← Rat.div_def, rat_le_div_iff (r_nat_pos h2),
    ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h3)
public theorem r_qle_n (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble a (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) ≤ (c : Rat)
  rw [rat_div_le_iff (r_nat_pos hb), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
public theorem r_qnn (a b : Nat) (hb : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b := rat_div_nonneg Rat.natCast_nonneg (r_nat_pos hb)
public theorem r_two_pos : (0 : Rat) < 2 := r_nat_pos (n := 2) rfl
public theorem r_abs_sub_self_le0 (x : Rat) : (x - x).abs ≤ 0 := by
  rw [Rat.sub_self, rat_abs_of_nn (r_nle 0 0 rfl)]; exact Rat.le_refl
public theorem r_p2_mul4_eq (k : Int) : 4 * pow2Z k = pow2Z (k + 2) := by
  rw [show k + 2 = (k + 1) + 1 by rw [Int.add_assoc]; rfl, pow2Z_add_one, pow2Z_add_one,
    ← Rat.mul_assoc, r_nmul 2 2 4 rfl]
public theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
public theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
public theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
public theorem r_1pu_nn : (0 : Rat) ≤ 1 + u64 := r_an (r_nle 0 1 rfl) r_u_nn
public theorem colSlice_props {n n' : Nat} (hn : n' = n) {xCol : RVec n}
    {xjWs : List (BitVec 64)}
    (hx : ∀ i : Fin n, f64IsFinite (xjWs.getD i.val 0#64) = true ∧
      f64ValRat (xjWs.getD i.val 0#64) = xCol i) :
    (∀ i : Fin n', f64IsFinite (xjWs.getD i.val 0#64) = true) ∧
    dot (fun i : Fin n' => f64ValRat (xjWs.getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (xjWs.getD i.val 0#64)) =
      finSum (fun i : Fin n => ratSq (xCol i)) ∧
    finSum (fun i : Fin n' =>
      (f64ValRat (xjWs.getD i.val 0#64) * f64ValRat (xjWs.getD i.val 0#64)).abs) =
      finSum (fun i : Fin n => ratSq (xCol i)) ∧
    normSq (fun i : Fin n' => f64ValRat (xjWs.getD i.val 0#64)) =
      finSum (fun i : Fin n => ratSq (xCol i)) ∧
    (∀ i : Fin n', 0 ≤ f64ValRat (xjWs.getD i.val 0#64) * f64ValRat (xjWs.getD i.val 0#64)) := by
  subst hn
  refine ⟨fun i => (hx i).1, ?_, ?_, ?_, fun i => ratSq_nonneg _⟩
  · unfold dot; exact finSum_congr fun i => by dsimp only; rw [(hx i).2]; rfl
  · refine finSum_congr fun i => ?_
    rw [(hx i).2]; exact rat_abs_of_nonneg (ratSq_nonneg (xCol i))
  · unfold normSq; exact finSum_congr fun i => by dsimp only; rw [(hx i).2]
public theorem wp_full_st_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    (j : BitVec 64) {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = st.pBeta + j * 8#64)
    (hj : j.toNat < sb.betaWs.length)
    (hk : ∀ m', FullMem probPtr ps pb cfgPtr cfg stPtr st
      { sb with betaWs := sb.betaWs.set j.toNat v.val } R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let haddr := ha.trans (bv64_addr_idx st.pBeta j)
  let ⟨hok, hst⟩ := store_array64_f64 v.val hj (fperm% (fullMem_view.mp hm))
  ⟨haddr ▸ hok, hk _ (fullMem_view.mpr (fperm% (haddr ▸ hst)))⟩
public theorem wp_full_st_betaPrev {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    (j : BitVec 64) {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) (ha : a.val = st.pBetaPrev + j * 8#64)
    (hj : j.toNat < sb.betaPrevWs.length)
    (hk : ∀ m', FullMem probPtr ps pb cfgPtr cfg stPtr st
      { sb with betaPrevWs := sb.betaPrevWs.set j.toNat v.val } R m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let haddr := ha.trans (bv64_addr_idx st.pBetaPrev j)
  let ⟨hok, hst⟩ := store_array64_f64 v.val hj (fperm% (fullMem_view.mp hm))
  ⟨haddr ▸ hok, hk _ (fullMem_view.mpr (fperm% (haddr ▸ hst)))⟩
public theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  rw [Rat.add_comm]; exact r_le_add_r ha
public theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_right_le_iff_le_add]; exact r_le_add_r hb
public theorem r_qeq_n (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (r_nat_ne hb)]
public theorem r_qlt_n (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble (a + 1) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b < OfNat.ofNat c := by
  have ⟨hb, hlt⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) < (c : Rat)
  refine Rat.not_le.mp fun hle => ?_
  have h1 := r_mr hle (Rat.le_of_lt (r_nat_pos hb))
  rw [r_div_mul_cancel (r_nat_ne hb), ← Rat.natCast_mul] at h1
  exact Nat.not_lt.mpr (Rat.natCast_le_natCast.mp h1) (Nat.le_of_ble_eq_true hlt)
public theorem r_qeq_q (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && (a * d == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  have h12 := beq_iff_eq.mp heq
  exact Rat.le_antisymm
    (r_qle a b c d (Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hb, hd⟩, Nat.ble_eq.mpr (h12 ▸ Nat.le_refl _)⟩))
    (r_qle c d a b (Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hd, hb⟩, Nat.ble_eq.mpr (h12 ▸ Nat.le_refl _)⟩))
public theorem r_u_mul_le (a c d : Nat)
    (h : (Nat.ble 1 d && Nat.ble (a * d) (c * 2 ^ 10)) = true) :
    OfNat.ofNat (α := Rat) a * u64 ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨hd, hle⟩ := Bool.and_eq_true_iff.mp h
  have hu10 : u64 ≤ 1 / ((2 ^ 10 : Nat) : Rat) := by
    unfold u64; rw [← pow2Z_neg_nat 10 (by decide)]; exact pow2Z_le_of_le (by decide)
  have hm := r_ml hu10 (r_nle 0 a rfl)
  rw [r_mul_one_div] at hm
  exact r_tr hm (r_qle a (2 ^ 10) c d (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨by decide, hd⟩, hle⟩))
private theorem u64_le_half_z : u64 ≤ 1 / 2 := by
  unfold u64
  rw [show (1 : Rat) / 2 = pow2Z (-1) by
    rw [show (-1 : Int) = -((1 : Nat) : Int) from rfl, pow2Z_neg_nat 1 (by decide)]; rfl]
  exact pow2Z_le_of_le (by decide)
public theorem r_1mu_nn : (0 : Rat) ≤ 1 - u64 :=
  r_sub_nn (r_tr u64_le_half_z (r_qle_n 1 2 1 rfl))
public theorem r_1pu_le2 : 1 + u64 ≤ 2 := by
  rw [← r_nadd 1 1 2 rfl]; exact r_al (r_tr u64_le_half_z (r_qle_n 1 2 1 rfl))
public theorem r_p2_mul8_eq (k : Int) : 8 * pow2Z k = pow2Z (k + 3) := by
  rw [show k + 3 = (k + 2) + 1 by rw [Int.add_assoc]; rfl, pow2Z_add_one, ← r_p2_mul4_eq,
    ← Rat.mul_assoc, r_nmul 2 4 8 rfl]
public theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
public theorem r_half_eq_one_sub : (1 / 2 : Rat) = 1 - 1 / 2 := by
  have h : (1 / 2 : Rat) + 1 / 2 = 1 := by rw [r_add_div, r_nadd 1 1 2 rfl, r_qeq_n 2 2 1 rfl]
  have h1 := congrArg (· + -(1 / 2 : Rat)) h
  rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1
  exact h1
public theorem r_nadd_q (c a b e : Nat) (h : (Nat.ble 1 b && (c * b + a == e)) = true) :
    OfNat.ofNat (α := Rat) c + OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  change (c : Rat) + (a : Rat) / (b : Rat) = (e : Rat) / (b : Rat)
  have hc : (c : Rat) = ((c * b : Nat) : Rat) / (b : Rat) :=
    (r_qeq_n (c * b) b c (Bool.and_eq_true_iff.mpr ⟨hb, beq_iff_eq.mpr rfl⟩)).symm
  rw [hc, Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add,
    beq_iff_eq.mp heq]
public theorem r_qmul_n (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]; exact r_qeq_n (a * c) b d h
public theorem r_qmul_q (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f && (a * c * f == e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * (OfNat.ofNat c / OfNat.ofNat d) =
      OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  have hbd : Nat.ble 1 (b * d) = true :=
    Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd))
  have hprod : (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) =
      ((a * c : Nat) : Rat) / ((b * d : Nat) : Rat) := by
    have hmul : (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) * ((b * d : Nat) : Rat) =
        ((a * c : Nat) : Rat) := by
      rw [Rat.natCast_mul, Rat.natCast_mul,
        show (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) * ((b : Rat) * (d : Rat)) =
          ((a : Rat) / (b : Rat) * (b : Rat)) * ((c : Rat) / (d : Rat) * (d : Rat)) by ac_rfl,
        r_div_mul_cancel (r_nat_ne hb), r_div_mul_cancel (r_nat_ne hd)]
    rw [← hmul, Rat.mul_div_cancel (r_nat_ne hbd)]
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) = (e : Rat) / (f : Rat)
  rw [hprod]
  exact r_qeq_q (a * c) (b * d) e f
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hbd, hf⟩, heq⟩)
public theorem r_qadd_n (a b c e : Nat) (h : (Nat.ble 1 b && (c * b + a == e)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c = OfNat.ofNat e / OfNat.ofNat b := by
  rw [Rat.add_comm]; exact r_nadd_q c a b e h
public theorem r_nmul_q (c a b d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) c * (OfNat.ofNat a / OfNat.ofNat b) = OfNat.ofNat d := by
  rw [Rat.mul_comm]; exact r_qmul_n a b c d h
public theorem r_inv_one_sub_le {x : Rat} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    1 / (1 - x) ≤ 1 + 2 * x := by
  have h1mx : 0 < 1 - x := r_sub_pos (r_le_lt hx (r_qlt_n 1 2 1 rfl))
  rw [rat_div_le_iff h1mx]
  have hsq : 0 ≤ x * (1 - 2 * x) := r_mn hx0 (r_sub_nn (by
    have h := r_ml hx (r_nle 0 2 rfl); rwa [r_nmul_q 2 1 2 1 rfl] at h))
  have hid : (1 + 2 * x) * (1 - x) = 1 + x * (1 - 2 * x) := by
    rw [r_mul_sub, r_mul_sub, Rat.add_mul, Rat.add_mul]
    simp only [Rat.one_mul, Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_add]
    rw [show 1 + 2 * x + (-x + -(2 * x * x)) = 1 + (2 * x + -x) + -(2 * x * x) by ac_rfl,
      show 2 * x + -x = x by
        rw [r_two_mul, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]]
    ac_rfl
  rw [hid]; exact r_le_add_r hsq
public theorem r_inv_one_sub_mul_le {x d : Rat} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (hd : 0 < d) :
    1 / ((1 - x) * d) ≤ (1 + 2 * x) / d := by
  have h1mx : 0 < 1 - x := r_sub_pos (r_le_lt hx (r_qlt_n 1 2 1 rfl))
  have h1u : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [rat_div_le_iff h1mx]
    have hsq : 0 ≤ x * (1 - 2 * x) := r_mn hx0 (r_sub_nn (by
      have h := r_ml hx (r_nle 0 2 rfl); rwa [r_nmul_q 2 1 2 1 rfl] at h))
    have hid : (1 + 2 * x) * (1 - x) = 1 + x * (1 - 2 * x) := by
      rw [r_mul_sub, r_mul_sub, Rat.add_mul, Rat.add_mul]
      simp only [Rat.one_mul, Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_add]
      rw [show 1 + 2 * x + (-x + -(2 * x * x)) = 1 + (2 * x + -x) + -(2 * x * x) by ac_rfl,
        show 2 * x + -x = x by
          rw [r_two_mul, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]]
      ac_rfl
    rw [hid]; exact r_le_add_r hsq
  have hm := r_mr h1u (rat_div_nonneg (r_nle 0 1 rfl) hd)
  rwa [r_one_div_mul_one_div (Rat.ne_of_gt h1mx) (Rat.ne_of_gt hd), r_mul_one_div] at hm

end Kit

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
