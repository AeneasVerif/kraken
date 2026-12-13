/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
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
  rw [show cfgPtr + 8#64 + 8#64 = cfgPtr + 16#64 by bv_omega,
      show cfgPtr + 16#64 + 8#64 = cfgPtr + 24#64 by bv_omega,
      ← cell_i32_pair_eq_cell64 (cfgPtr + 16#64) cfg.enableScreen cfg.checkFreq,
      ← cell_i32_pair_eq_cell64 (cfgPtr + 24#64) cfg.warmStart cfg.reserved,
      show cfgPtr + 16#64 + 4 = cfgPtr + 20#64 by bv_omega,
      show cfgPtr + 24#64 + 4 = cfgPtr + 28#64 by bv_omega, sep_emp]
  ac_rfl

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
  constructor <;> intro h <;> exact sep_cast h (by ac_rfl)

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
  · unfold FullMem VsolvStateMem at hm; dsimp only [R']; exact sep_cast hm (by ac_rfl)
  · refine hCont rWs' m' ⟨hWf.1, hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1,
      hWf.2.2.2.2.2.1, hrL, hWf.2.2.2.2.2.2.2⟩ ?_
    unfold FullMem VsolvStateMem; dsimp only [R'] at hm'; exact sep_cast hm' (by ac_rfl)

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
    dsimp only [R']; exact sep_cast hm (by ac_rfl)
  · refine hCont ok thetaWs' cert' m' ⟨hWf.1, hthL, hWf.2.2⟩ ?_
    unfold FullMem; rw [vsolvStateMem_split_cert, array64_split_null st.pBeta]
    dsimp only [VsolvStateRest, R'] at hm' ⊢; exact sep_cast hm' (by ac_rfl)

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
    dsimp only [R']; exact sep_cast hm (by ac_rfl)
  · refine hCont ok w2nWs' cert' m'
      ⟨hWf.1, hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1, hWf.2.2.2.2.2.1,
       hWf.2.2.2.2.2.2.1, hw2nL, hWf.2.2.2.2.2.2.2.2⟩ ?_ hok
    unfold FullMem; rw [vsolvStateMem_split_cert]
    dsimp only [VsolvStateRest, R'] at hm' ⊢; exact sep_cast hm' (by ac_rfl)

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
  · unfold FullMem VsolvStateMem at hm; dsimp only [R']; exact sep_cast hm (by ac_rfl)
  · refine hCont pLo w2nWs' m'
      ⟨hWf.1, hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1, hWf.2.2.2.2.2.1,
       hWf.2.2.2.2.2.2.1, hw2nL, hWf.2.2.2.2.2.2.2.2⟩ ?_ hpLo
    unfold FullMem VsolvStateMem; dsimp only [R'] at hm'; exact sep_cast hm' (by ac_rfl)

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
    dsimp only [R']; exact sep_cast hm (by ac_rfl)
  · refine hCont ok w2nWs' cert' m'
      ⟨hWf.1, hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2.1, hWf.2.2.2.2.2.1,
       hWf.2.2.2.2.2.2.1, hw2nL, hWf.2.2.2.2.2.2.2.2⟩ ?_ hok
    unfold FullMem; rw [vsolvStateMem_split_cert]
    dsimp only [VsolvStateRest, R'] at hm' ⊢; exact sep_cast hm' (by ac_rfl)


end LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
