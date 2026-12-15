/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ObbtHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ObbtDualRadius
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.El0psMathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.StepObbt`: Verified Nonneg OBBT WPs (`<= std3`)

FrameCalc V2 WP proofs for:
1. `l0c1_obbt_dual_radius`: root dual-sphere prep (stashes `dot_lo[j]` in `tile_cl_g[p + j]`,
   evaluates `l0c1_eval_cj_top`, computes fail-closed dual-sphere radius `r_hi` in `cert.tmp_hi`).
2. `l0c1_step_obbt`: strict-root nonnegative `u = X_j` OBBT (`tag 15`, `mode ∈ {0, 1}`),
   tightening `eff_hi = st->tmp_beta + p = prob->hi` via `nonneg_sphere_witness_bound`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepObbt

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.El0psMathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtDualRadius
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 3. Memory Framing & Split WP for `l0c1_step_obbt` -/

private def obbtStepShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 64#64) [st.pPoolBeta, st.pWork2n] ⋆
    array64 (stPtr + 112#64) [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64] ⋆
    array64 (stPtr + 152#64) [st.pTileMpMax, st.pTileMpCnt, st.pCjBuf] ⋆
    cell64 (stPtr + 192#64) st.cardK ⋆
    array64 (stPtr + 208#64) [st.maxDepth, st.nComps, st.nEvents, st.stride] ⋆
    array64 (stPtr + 280#64) [st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo])

private abbrev obbtStepCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi curP : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
  cell64 (stPtr + 56#64) st.pPoolPHi ⋆ cell64 (stPtr + 80#64) st.pColNormHi ⋆
  cell64 (stPtr + 88#64) st.pColNormOk ⋆ cell64 (stPtr + 96#64) st.pStackAssign ⋆
  cell64 (stPtr + 104#64) st.pStackMm ⋆ cell64 (stPtr + 144#64) st.pTileClG ⋆
  cell64 (stPtr + 176#64) st.pTmpBeta ⋆ cell64 (stPtr + 184#64) st.flags ⋆
  cell64 (stPtr + 200#64) st.poolM ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
  cell64 (stPtr + 248#64) st.sp ⋆ cell64 (stPtr + 256#64) st.tileCnt ⋆
  cell64 (stPtr + 264#64) curP ⋆ cell64 (stPtr + 272#64) st.leavesChecked ⋆
  obbtStepShield stPtr st

private def obbtStepNoTmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC curP : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 56#64) st.pPoolPHi ⋆ cell64 (stPtr + 80#64) st.pColNormHi ⋆
  cell64 (stPtr + 88#64) st.pColNormOk ⋆ cell64 (stPtr + 96#64) st.pStackAssign ⋆
  cell64 (stPtr + 104#64) st.pStackMm ⋆ cell64 (stPtr + 144#64) st.pTileClG ⋆
  cell64 (stPtr + 176#64) st.pTmpBeta ⋆ cell64 (stPtr + 184#64) st.flags ⋆
  cell64 (stPtr + 200#64) st.poolM ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
  cell64 (stPtr + 248#64) st.sp ⋆ cell64 (stPtr + 256#64) st.tileCnt ⋆
  cell64 (stPtr + 264#64) curP ⋆ cell64 (stPtr + 272#64) st.leavesChecked ⋆
  obbtStepShield stPtr st

fc_unfold obbtStepCells

private theorem obbtStepCells_split_tmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi curP : BitVec 64) :
    obbtStepCells stPtr st errC tlo thi curP =
      (cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        obbtStepNoTmp stPtr st errC curP) := by
  funext m; unfold obbtStepCells obbtStepNoTmp
  exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩

private theorem l0c1StMem_split_obbtStep (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      obbtStepCells stPtr st st.cert.err_code st.cert.tmp_lo st.cert.tmp_hi st.curPos := by
  unfold BwenL0C1StateMem obbtStepCells obbtStepShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code, st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi]
  let a2 := [st.pPoolBeta, st.pWork2n]
  let a3 := [st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm]
  let a4 := [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64]
  let a5 := [st.pTileClG]
  let a6 := [st.pTileMpMax, st.pTileMpCnt, st.pCjBuf]
  let a7 := [st.pTmpBeta, st.flags]
  let a8 := [st.cardK]
  let a9 := [st.poolM]
  let a10 := [st.maxDepth, st.nComps, st.nEvents, st.stride]
  let a11 := [st.poolLen, st.sp, st.tileCnt, st.curPos, st.leavesChecked]
  let a12 := [st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo]
  let pL := a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6
  let pR := a7 ++ a8 ++ a9 ++ a10 ++ a11 ++ a12
  have hpL : pL.length = 22 := rfl
  change array64 stPtr (pL ++ pR) = _
  rw [array64_append, hpL]
  have hLeft : array64 stPtr pL =
      (array64 stPtr a0 ⋆ cell64 (stPtr + 32#64) st.cert.err_code ⋆
        cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st.cert.tmp_hi ⋆
        cell64 (stPtr + 56#64) st.pPoolPHi ⋆ array64 (stPtr + 64#64) a2 ⋆
        cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
        cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
        array64 (stPtr + 112#64) a4 ⋆ cell64 (stPtr + 144#64) st.pTileClG ⋆
        array64 (stPtr + 152#64) a6) := by
    dsimp only [pL]; repeat rw [array64_append]
    have hl : a0.length = 4 ∧ a1.length = 4 ∧ a2.length = 2 ∧ a3.length = 4 ∧ a4.length = 4 ∧
        a5.length = 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [List.length_append, hl]
    have hc1 : array64 (stPtr + BitVec.ofNat 64 (8 * 4)) a1 =
        (cell64 (stPtr + 32#64) st.cert.err_code ⋆ cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆
          cell64 (stPtr + 48#64) st.cert.tmp_hi ⋆ cell64 (stPtr + 56#64) st.pPoolPHi) := by
      change (cell64 (stPtr + 32#64) st.cert.err_code ⋆
        (cell64 (stPtr + 32#64 + 8#64) st.cert.tmp_lo ⋆
          (cell64 (stPtr + 32#64 + 8#64 + 8#64) st.cert.tmp_hi ⋆
            (cell64 (stPtr + 32#64 + 8#64 + 8#64 + 8#64) st.pPoolPHi ⋆ emp)))) = _
      rw [sep_emp, show stPtr + 32#64 + 8#64 = stPtr + 40#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 40#64 + 8#64 = stPtr + 48#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 48#64 + 8#64 = stPtr + 56#64 by rw [BitVec.add_assoc]; rfl]
      simp only [sep_assoc]
    have hc3 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 4 + 2))) a3 =
        (cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
          cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm) := by
      change (cell64 (stPtr + 80#64) st.pColNormHi ⋆
        (cell64 (stPtr + 80#64 + 8#64) st.pColNormOk ⋆
          (cell64 (stPtr + 80#64 + 8#64 + 8#64) st.pStackAssign ⋆
            (cell64 (stPtr + 80#64 + 8#64 + 8#64 + 8#64) st.pStackMm ⋆ emp)))) = _
      rw [sep_emp, show stPtr + 80#64 + 8#64 = stPtr + 88#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 88#64 + 8#64 = stPtr + 96#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 96#64 + 8#64 = stPtr + 104#64 by rw [BitVec.add_assoc]; rfl]
      simp only [sep_assoc]
    rw [hc1, hc3, array64_one]
    change (array64 stPtr a0 ⋆ _ ⋆ array64 (stPtr + 64#64) a2 ⋆ _ ⋆
      array64 (stPtr + 112#64) a4 ⋆ cell64 (stPtr + 144#64) st.pTileClG ⋆
      array64 (stPtr + 152#64) a6) = _
    funext m; exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  have hRight : array64 (stPtr + BitVec.ofNat 64 (8 * 22)) pR =
      (cell64 (stPtr + 176#64) st.pTmpBeta ⋆ cell64 (stPtr + 184#64) st.flags ⋆
        cell64 (stPtr + 192#64) st.cardK ⋆ cell64 (stPtr + 200#64) st.poolM ⋆
        array64 (stPtr + 208#64) a10 ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
        cell64 (stPtr + 248#64) st.sp ⋆ cell64 (stPtr + 256#64) st.tileCnt ⋆
        cell64 (stPtr + 264#64) st.curPos ⋆ cell64 (stPtr + 272#64) st.leavesChecked ⋆
        array64 (stPtr + 280#64) a12) := by
    dsimp only [pR]; repeat rw [array64_append]
    have hl : a7.length = 2 ∧ a8.length = 1 ∧ a9.length = 1 ∧ a10.length = 4 ∧ a11.length = 5 :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [List.length_append, hl]
    rw [show stPtr + BitVec.ofNat 64 (8 * 22) = stPtr + 176#64 from rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * 2) = stPtr + 192#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (2 + 1)) = stPtr + 200#64 by
        rw [BitVec.add_assoc]; rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (2 + 1 + 1)) = stPtr + 208#64 by
        rw [BitVec.add_assoc]; rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 4)) = stPtr + 240#64 by
        rw [BitVec.add_assoc]; rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 4 + 5)) = stPtr + 280#64 by
        rw [BitVec.add_assoc]; rfl]
    have hc7 : array64 (stPtr + 176#64) a7 =
        (cell64 (stPtr + 176#64) st.pTmpBeta ⋆ cell64 (stPtr + 184#64) st.flags) := by
      change (cell64 (stPtr + 176#64) st.pTmpBeta ⋆
        (cell64 (stPtr + 176#64 + 8#64) st.flags ⋆ emp)) = _
      rw [sep_emp, show stPtr + 176#64 + 8#64 = stPtr + 184#64 by rw [BitVec.add_assoc]; rfl]
    have hc11 : array64 (stPtr + 240#64) a11 =
        (cell64 (stPtr + 240#64) st.poolLen ⋆ cell64 (stPtr + 248#64) st.sp ⋆
          cell64 (stPtr + 256#64) st.tileCnt ⋆ cell64 (stPtr + 264#64) st.curPos ⋆
          cell64 (stPtr + 272#64) st.leavesChecked) := by
      change (cell64 (stPtr + 240#64) st.poolLen ⋆
        (cell64 (stPtr + 240#64 + 8#64) st.sp ⋆
          (cell64 (stPtr + 240#64 + 8#64 + 8#64) st.tileCnt ⋆
            (cell64 (stPtr + 240#64 + 8#64 + 8#64 + 8#64) st.curPos ⋆
              (cell64 (stPtr + 240#64 + 8#64 + 8#64 + 8#64 + 8#64) st.leavesChecked ⋆ emp))))) = _
      rw [sep_emp, show stPtr + 240#64 + 8#64 = stPtr + 248#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 248#64 + 8#64 = stPtr + 256#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 256#64 + 8#64 = stPtr + 264#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 264#64 + 8#64 = stPtr + 272#64 by rw [BitVec.add_assoc]; rfl]
      simp only [sep_assoc]
    rw [hc7, hc11, array64_one, array64_one]
    funext m; exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  rw [hLeft, hRight]
  funext m; exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩

private theorem l0c1StMem_join_obbtStep (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi curP : BitVec 64) :
    obbtStepCells stPtr st errC tlo thi curP =
      BwenL0C1StateMem stPtr
        { st with
          cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi },
          curPos := curP } :=
  (l0c1StMem_split_obbtStep stPtr
    { st with
      cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi },
      curPos := curP }).symm

private def ObbtTightenInv (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64)
    (K : Nat) (dmin pCutVal : Rat) (compId : Fin P.p → Nat) (jLim : Nat)
    (hiWs : List (BitVec 64)) : Prop :=
  hiWs.length = P.p ∧
  ∀ k : Fin P.p,
    ∃ hOpt : Option Rat,
      decodeHiBound (hiWs.getD k.val 0#64) = some hOpt ∧
      hiOptLe hOpt (P.hi k) ∧ hiSat hOpt 0 ∧
      (k.val < jLim →
        ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β →
          unifiedL0Obj P lam0 β ≤ pCutVal → hiSat hOpt (β k)) ∧
      (jLim ≤ k.val → hOpt = P.hi k)

private theorem obbtTightenInv_init (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64)
    (K : Nat) (dmin pCutVal : Rat) (compId : Fin P.p → Nat)
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} (hVal : ValidatedL0C1Prob ps pb P) :
    ObbtTightenInv P lam0 flags K dmin pCutVal compId 0 pb.hiWs := by
  refine ⟨hVal.hhiL, fun k => ⟨P.hi k, hVal.hhiDec k, ?_, (hVal.hzero k).2,
    fun h => by omega, fun _ => rfl⟩⟩
  cases h : P.hi k with
  | none => trivial
  | some _ => exact Rat.le_refl

private theorem obbtTightenInv_keep {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K : Nat} {dmin pCutVal : Rat} {compId : Fin P.p → Nat} {j : Nat}
    {hiWs : List (BitVec 64)} (_hj : j < P.p)
    (hInv : ObbtTightenInv P lam0 flags K dmin pCutVal compId j hiWs) :
    ObbtTightenInv P lam0 flags K dmin pCutVal compId (j + 1) hiWs := by
  refine ⟨hInv.1, fun k => ?_⟩
  obtain ⟨hOpt, hdec, hle, h0, hlt, hge⟩ := hInv.2 k
  refine ⟨hOpt, hdec, hle, h0, fun hk β hF hO => ?_, fun hk => hge (by omega)⟩
  by_cases hkj : k.val = j
  · rw [hge (by omega)]; exact (hF.1 k).2
  · exact hlt (by omega) β hF hO

private theorem obbtTightenInv_set {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K : Nat} {dmin pCutVal : Rat} {compId : Fin P.p → Nat} {j : Nat}
    {hiWs : List (BitVec 64)} {hiN : BitVec 64} (hj : j < P.p)
    (hInv : ObbtTightenInv P lam0 flags K dmin pCutVal compId j hiWs)
    (hhiF : f64IsFinite hiN = true) (hhiNN : 0 ≤ f64ValRat hiN)
    (hlt : fcmpLeaf .lt .d hiN (hiWs.getD j 0#64) = true)
    (hBd : ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β →
      unifiedL0Obj P lam0 β ≤ pCutVal → β ⟨j, hj⟩ ≤ f64ValRat hiN) :
    ObbtTightenInv P lam0 flags K dmin pCutVal compId (j + 1) (hiWs.set j hiN) := by
  have hhiL := hInv.1
  refine ⟨by simp [hhiL], fun k => ?_⟩
  by_cases hkj : k.val = j
  · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf
    obtain ⟨oldOpt, hdecOld, _, _, _, hgeOld⟩ := hInv.2 ⟨j, hj⟩
    have hOldEq : oldOpt = P.hi ⟨j, hj⟩ := hgeOld (Nat.le_refl _)
    rw [hOldEq] at hdecOld
    refine ⟨some (f64ValRat hiN), ?_, obbt_hiOptLe_of_lt hdecOld hhiF hlt, hhiNN,
      fun _ β hF hO => hBd β hF hO, fun h => by omega⟩
    rw [list_set_getD_eq _ _ _ _ _ (by omega)]; simp [decodeHiBound, hhiF]
  · obtain ⟨hOpt, hdec, hle, h0, hltK, hgeK⟩ := hInv.2 k
    refine ⟨hOpt, ?_, hle, h0, fun hk => hltK (by omega), fun hk => hgeK (by omega)⟩
    rw [list_set_getD_eq _ _ _ _ _ (by omega)]; simp only [hkj, ↓reduceIte]; exact hdec

private theorem obbtTightenInv_finish {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K : Nat} {dmin pCutVal : Rat} {compId : Fin P.p → Nat}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {hiWs : List (BitVec 64)}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hInv : ObbtTightenInv P lam0 flags K dmin pCutVal compId P.p hiWs) :
    ∃ (hi' : Fin P.p → Option Rat) (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true),
      ValidatedL0C1Prob ps { pb with hiWs := hiWs } (unifiedProbWithHi P hi' hbox') ∧
      (∀ j : Fin P.p, hiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0) ∧
      ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β →
        unifiedL0Obj P lam0 β ≤ pCutVal → ∀ j : Fin P.p, hiSat (hi' j) (β j) := by
  let hi' : Fin P.p → Option Rat := fun j => (decodeHiBound (hiWs.getD j.val 0#64)).getD none
  have hEx : ∀ j : Fin P.p,
      decodeHiBound (hiWs.getD j.val 0#64) = some (hi' j) ∧
      hiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0 ∧
      ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β →
        unifiedL0Obj P lam0 β ≤ pCutVal → hiSat (hi' j) (β j) := by
    intro j
    obtain ⟨hOpt, hdec, hle, h0, hlt, _⟩ := hInv.2 j
    have heq : hi' j = hOpt := by dsimp only [hi']; rw [hdec]; rfl
    rw [heq]; exact ⟨hdec, hle, h0, hlt j.isLt⟩
  have hbox' : ∀ j : Fin P.p, optBoundLe (P.lo j) (hi' j) = true := by
    intro j
    have hlo0 := (hVal.hzero j).1; have hhi0 := (hEx j).2.2.1
    cases hl : P.lo j <;> cases hh : hi' j <;>
      simp only [optBoundLe, decide_eq_true_eq, loSat, hiSat, hl, hh] at hlo0 hhi0 ⊢
    exact Rat.le_trans hlo0 hhi0
  refine ⟨hi', hbox', ?_, fun j => ⟨(hEx j).2.1, (hEx j).2.2.1⟩,
    fun β hF hO j => (hEx j).2.2.2 β hF hO⟩
  exact
    { hn := hVal.hn, hp := hVal.hp, hng := hVal.hng, hPng := hVal.hPng,
      hPkind := hVal.hPkind, hPgWeight := hVal.hPgWeight,
      hn1 := hVal.hn1, hnM := hVal.hnM, hp1 := hVal.hp1, hpM := hVal.hpM,
      hpXNe := hVal.hpXNe, hpYNe := hVal.hpYNe, hpLpNe := hVal.hpLpNe,
      hpLnNe := hVal.hpLnNe, hpRhoNe := hVal.hpRhoNe, hpLoNe := hVal.hpLoNe,
      hxL := hVal.hxL, hyL := hVal.hyL, hlpL := hVal.hlpL, hlnL := hVal.hlnL,
      hrhoL := hVal.hrhoL, hloL := hVal.hloL, hhiL := hInv.1,
      hxVal := hVal.hxVal, hyFin := hVal.hyFin, hlpFin := hVal.hlpFin,
      hlnFin := hVal.hlnFin, hrhoFin := hVal.hrhoFin, hloDec := hVal.hloDec,
      hhiDec := fun j => (hEx j).1,
      hzero := fun j => ⟨(hVal.hzero j).1, (hEx j).2.2.1⟩ }

private theorem obbt_step_mk_wf {n p M md : Nat} {sb0 : L0C1Bufs}
    {cnHi : List (BitVec 64)} {cnOk : List (BitVec 8)}
    (hsb : L0C1BufsWf n p M md sb0) (h1 : cnHi.length = p) (h2 : cnOk.length = bwenAlign8 p) :
    L0C1BufsWf n p M md { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk } :=
  ⟨hsb.1, hsb.2.1, hsb.2.2.1, h1, h2, hsb.2.2.2.2.2.1, hsb.2.2.2.2.2.2.1,
    hsb.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.2.1,
    hsb.2.2.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.2.2.2.1,
    hsb.2.2.2.2.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private c0_subexpr! obbtTightenLoopSub from l0c1_step_obbt_body at [to_loop 2]

private c0_subexpr! obbtTightenAfterCacheSub from obbtTightenLoopSub at
  [body 0, to_jnz 1, jnzT, after_call "iv_norm2_sq_f64", to_jnz 1, jnzT,
   after_call "f64_sqrt_hi", to_jnz 1, jnzT, to_group 1, body 0]

private theorem obbt_tighten_after_cache_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    {probPtr stPtr rHi jBV cn2Lo cn2Hi cnHi : BitVec 64} {useDual : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs hiWsJ cnHiC : List (BitVec 64)} {cnOkC : List (BitVec 8)}
    {θ : RVec P.n} {st0 st1 : BwenL0C1StateStruct} {sb0 sb1 : L0C1Bufs}
    {R : Mem 64 → Prop} {mC : Mem 64} {J2 : Cont [i64]}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hLoAll0 : ∀ j : Fin P.p, P.lo j = some 0)
    (hXAllNN : ∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j)
    (hwf1 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb1)
    (hrNN : 0 ≤ f64ValRat rHi)
    (hDotLo1 : useDual = true → ∀ j : Fin P.p,
      f64IsFinite (sb1.tileClGWs.getD (P.p + j.val) 0#64) = true ∧
      f64ValRat (sb1.tileClGWs.getD (P.p + j.val) 0#64) ≤ dot (P.col j) θ)
    (hSph1 : ∀ β : RVec P.p,
      L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) β →
      unifiedL0Obj P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) β ≤
        f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
      normSq (vecSub (P.matVec β) (if useDual then vecSub P.y θ else P.y)) ≤
        ratSq (f64ValRat rHi))
    (hjLt2 : jBV.toNat < P.p)
    (hhiJL : hiWsJ.length = P.p) (hcnHiCL : cnHiC.length = P.p)
    (hcnOkCL : cnOkC.length = bwenAlign8 P.p)
    (_hCnC : ColNormCacheOk P pb cnHiC cnOkC)
    (hTightJ : ObbtTightenInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.cardK.toNat (f64ValRat st0.deltaMin)
      (f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64))
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      jBV.toNat hiWsJ)
    (hcn2LoF : f64IsFinite cn2Lo = true)
    (hcn2LoLe : f64ValRat cn2Lo ≤ normSq (P.col ⟨jBV.toNat, hjLt2⟩))
    (hcnNN : 0 ≤ f64ValRat cnHi)
    (hxAllFin : ∀ i : Fin P.n, f64IsFinite (pb.xWs.getD (jBV.toNat * P.n + i.val) 0#64) = true)
    (hColNorm : normSq (P.col ⟨jBV.toNat, hjLt2⟩) ≤ ratSq (f64ValRat cnHi))
    (hmC :
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 (st1.pTmpBeta + ps.p * 8#64) hiWsJ ⋆
        Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs) ⋆
        obbtStepCells stPtr st1 st1.cert.err_code cn2Lo cn2Hi st1.curPos ⋆
        array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pColNormHi cnHiC ⋆
        array (t := i8) st1.pColNormOk cnOkC ⋆
        array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆ array64 st1.pStackMm sb1.stackMmWs ⋆
        array64 st1.pTileClG sb1.tileClGWs ⋆
        Shield (array64 st1.pPoolBeta sb1.poolBetaWs ⋆ array64 st1.pWork2n sb1.w2nWs ⋆
          array (t := i8) st1.pTileAssign sb1.tileAssignBs ⋆
          array64 st1.pTileTheta sb1.tileThetaWs ⋆ array64 st1.pTileF64 sb1.tileF64Ws ⋆
          array64 st1.pTileU64 sb1.tileU64Ws ⋆ array64 st1.pTileMpMax sb1.tileMpMaxWs ⋆
          array64 st1.pTileMpCnt sb1.tileMpCntWs ⋆ array64 st1.pCjBuf sb1.cjWs ⋆
          array64 st1.pTmpBeta sb1.tmpBetaWs) ⋆ R) mC)
    (hFail1 : ∀ (errC tlo thi : BitVec 64) (hiWs cnHi : List (BitVec 64))
      (cnOk : List (BitVec 8)) (m' : Mem 64),
      hiWs.length = P.p → cnHi.length = P.p → cnOk.length = bwenAlign8 P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 (st1.pTmpBeta + ps.p * 8#64) hiWs ⋆
        Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs) ⋆
        obbtStepCells stPtr st1 errC tlo thi st1.curPos ⋆ array64 st1.pPoolPHi sb1.poolPHiWs ⋆
        array64 st1.pColNormHi cnHi ⋆ array (t := i8) st1.pColNormOk cnOk ⋆
        array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆ array64 st1.pStackMm sb1.stackMmWs ⋆
        array64 st1.pTileClG sb1.tileClGWs ⋆
        Shield (array64 st1.pPoolBeta sb1.poolBetaWs ⋆ array64 st1.pWork2n sb1.w2nWs ⋆
          array (t := i8) st1.pTileAssign sb1.tileAssignBs ⋆
          array64 st1.pTileTheta sb1.tileThetaWs ⋆ array64 st1.pTileF64 sb1.tileF64Ws ⋆
          array64 st1.pTileU64 sb1.tileU64Ws ⋆ array64 st1.pTileMpMax sb1.tileMpMaxWs ⋆
          array64 st1.pTileMpCnt sb1.tileMpCntWs ⋆ array64 st1.pCjBuf sb1.cjWs ⋆
          array64 st1.pTmpBeta sb1.tmpBetaWs) ⋆ R) m' →
      Q (false, ()) m')
    (hJ2Next : ∀ (tloN thiN : BitVec 64) (hiWsN : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 (st1.pTmpBeta + ps.p * 8#64) hiWsN ⋆
        Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs) ⋆
        obbtStepCells stPtr st1 st1.cert.err_code tloN thiN st1.curPos ⋆
        array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pColNormHi cnHiC ⋆
        array (t := i8) st1.pColNormOk cnOkC ⋆
        array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆ array64 st1.pStackMm sb1.stackMmWs ⋆
        array64 st1.pTileClG sb1.tileClGWs ⋆
        Shield (array64 st1.pPoolBeta sb1.poolBetaWs ⋆ array64 st1.pWork2n sb1.w2nWs ⋆
          array (t := i8) st1.pTileAssign sb1.tileAssignBs ⋆
          array64 st1.pTileTheta sb1.tileThetaWs ⋆ array64 st1.pTileF64 sb1.tileF64Ws ⋆
          array64 st1.pTileU64 sb1.tileU64Ws ⋆ array64 st1.pTileMpMax sb1.tileMpMaxWs ⋆
          array64 st1.pTileMpCnt sb1.tileMpCntWs ⋆ array64 st1.pCjBuf sb1.cjWs ⋆
          array64 st1.pTmpBeta sb1.tmpBetaWs) ⋆ R) m' →
      ObbtTightenInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
        (f64ValRat st0.deltaMin) (f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64))
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        (jBV.toNat + 1) hiWsN →
      J2 (jBV + 1#64, ()) m') :
    wp Γ Q X (obbtTightenAfterCacheSub probPtr stPtr ps.n ps.p useDual rHi
      (st1.pTmpBeta + ps.p * 8#64) (J2, ()) jBV (ps.pX + jBV * ps.n * 8#64) cn2Lo cnHi) mC := by
  unfold obbtTightenAfterCacheSub
  have hPn := hVal.hn; have hPp := hVal.hp; have hnM := hVal.hnM; have hpM := hVal.hpM
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let pCutVal := f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64)
  let jF : Fin P.p := ⟨jBV.toNat, hjLt2⟩
  let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
  have hxColL : xCol.length = P.n := col_take_len hVal.hxL hjLt2
  have hXColSplit := array64_col_split (base := ps.pX) hVal.hxL hjLt2 hPn hnM hpM
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs)
  let Rsb1Sh : Mem 64 → Prop :=
    Shield (array64 st1.pPoolBeta sb1.poolBetaWs ⋆ array64 st1.pWork2n sb1.w2nWs ⋆
      array (t := i8) st1.pTileAssign sb1.tileAssignBs ⋆ array64 st1.pTileTheta sb1.tileThetaWs ⋆
      array64 st1.pTileF64 sb1.tileF64Ws ⋆ array64 st1.pTileU64 sb1.tileU64Ws ⋆
      array64 st1.pTileMpMax sb1.tileMpMaxWs ⋆ array64 st1.pTileMpCnt sb1.tileMpCntWs ⋆
      array64 st1.pCjBuf sb1.cjWs ⋆ array64 st1.pTmpBeta sb1.tmpBetaWs)
  have hmC' : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 (st1.pTmpBeta + ps.p * 8#64) hiWsJ ⋆ RprobSh ⋆
      obbtStepCells stPtr st1 st1.cert.err_code cn2Lo cn2Hi st1.curPos ⋆
      array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pColNormHi cnHiC ⋆
      array (t := i8) st1.pColNormOk cnOkC ⋆
      array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆ array64 st1.pStackMm sb1.stackMmWs ⋆
      array64 st1.pTileClG sb1.tileClGWs ⋆ Rsb1Sh ⋆ R) mC := hmC
  clear hmC
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hNextJ : ∀ (tloN thiN : BitVec 64) (hiWsN : List (BitVec 64)) (m' : Mem 64),
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
            ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
            array64 (st1.pTmpBeta + ps.p * 8#64) hiWsN ⋆ RprobSh ⋆
            obbtStepCells stPtr st1 st1.cert.err_code tloN thiN st1.curPos ⋆
            array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pColNormHi cnHiC ⋆
            array (t := i8) st1.pColNormOk cnOkC ⋆
            array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆
            array64 st1.pStackMm sb1.stackMmWs ⋆ array64 st1.pTileClG sb1.tileClGWs ⋆
            Rsb1Sh ⋆ R) m' →
          ObbtTightenInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
            pCutVal compId (jBV.toNat + 1) hiWsN → J () m' := by
        intro tloN thiN hiWsN m' hm' hT'
        apply hJ () m'
        sym => fsteps; tactic => exact hJ2Next tloN thiN hiWsN m' hm' hT'
      clear hJ
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hcn2Pos : 0 < f64ValRat cn2Lo := f64Pos_of_gt_1e18 hcn2LoF (by assumption)
            let RdotY : Mem 64 → Prop :=
              array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
              array64 (st1.pTmpBeta + ps.p * 8#64) hiWsJ ⋆ RprobSh ⋆
              obbtStepNoTmp stPtr st1 st1.cert.err_code st1.curPos ⋆
              array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pColNormHi cnHiC ⋆
              array (t := i8) st1.pColNormOk cnOkC ⋆
              array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆
              array64 st1.pStackMm sb1.stackMmWs ⋆ array64 st1.pTileClG sb1.tileClGWs ⋆
              Rsb1Sh ⋆ R
            refine head_wp_call
              (vs := (ps.pX + jBV * ps.n * 8#64, ps.pY, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
              (hDot (ps.pX + jBV * ps.n * 8#64, ps.pY, ps.n, stPtr + 40#64, stPtr + 48#64, ())
                mC _ X
                ⟨xCol, pb.yWs, cn2Lo, cn2Hi, RdotY,
                  by dsimp only [RdotY, obbtStepNoTmp]; framecalc using hmC',
                  fun mR hmR => ⟨by
                    dsimp only [RdotY] at hmR; rw [hXColSplit] at hmR; dsimp only [xCol]
                    exact ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                      ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
                      (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
                       array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
                         (pb.xWs.drop (jBV.toNat * P.n + P.n))) ⋆ array64 ps.pY pb.yWs ⋆
                      array64 (st1.pTmpBeta + ps.p * 8#64) hiWsJ ⋆ RprobSh ⋆
                      obbtStepNoTmp stPtr st1 st1.cert.err_code st1.curPos ⋆
                      array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pColNormHi cnHiC ⋆
                      array (t := i8) st1.pColNormOk cnOkC ⋆
                      array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆
                      array64 st1.pStackMm sb1.stackMmWs ⋆ array64 st1.pTileClG sb1.tileClGWs ⋆
                      Rsb1Sh ⋆ R, by framecalc using hmR⟩,
                    ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆
                      array64 (st1.pTmpBeta + ps.p * 8#64) hiWsJ ⋆ RprobSh ⋆
                      obbtStepNoTmp stPtr st1 st1.cert.err_code st1.curPos ⋆
                      array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pColNormHi cnHiC ⋆
                      array (t := i8) st1.pColNormOk cnOkC ⋆
                      array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆
                      array64 st1.pStackMm sb1.stackMmWs ⋆ array64 st1.pTileClG sb1.tileClGWs ⋆
                      Rsb1Sh ⋆ R, by dsimp only [RdotY] at hmR; framecalc using hmR⟩⟩,
                  by omega, by rw [hVal.hyL, hPn], by unfold bwenMaxDim at hnM; omega,
                  fun okY xyLo xyHi mY hmY hokY => ?_⟩)
            have hmY' : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                array64 (st1.pTmpBeta + ps.p * 8#64) hiWsJ ⋆ RprobSh ⋆
                obbtStepCells stPtr st1 st1.cert.err_code xyLo xyHi st1.curPos ⋆
                array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pColNormHi cnHiC ⋆
                array (t := i8) st1.pColNormOk cnOkC ⋆
                array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆
                array64 st1.pStackMm sb1.stackMmWs ⋆ array64 st1.pTileClG sb1.tileClGWs ⋆
                Rsb1Sh ⋆ R) mY := by
              dsimp only [RdotY] at hmY; rw [obbtStepCells_split_tmp]; framecalc using hmY
            clear hmY hmC'
            cases okY
            · sym => fsteps; tactic =>
                exact hFail1 5#64 xyLo xyHi hiWsJ cnHiC cnOkC _ hhiJL hcnHiCL hcnOkCL
                  (by dsimp only [RprobSh, Rsb1Sh] at *; framecalc)
            obtain ⟨_, _, _, _, hxyGe⟩ := hokY rfl
            have hxyDotEq : dot (fun i : Fin ps.n.toNat => f64ValRat (xCol.getD i.val 0#64))
                (fun i : Fin ps.n.toNat => f64ValRat (pb.yWs.getD i.val 0#64)) =
                dot (P.col jF) P.y := by
              have hf : ∀ (n' : Nat) (hE : n' = P.n),
                  dot (fun i : Fin n' => f64ValRat (xCol.getD i.val 0#64))
                    (fun i : Fin n' => f64ValRat (pb.yWs.getD i.val 0#64)) =
                      dot (P.col jF) P.y := by
                intro n' hE; subst hE; unfold dot UnifiedProb.col
                refine finSum_congr fun i => by
                  dsimp only [xCol]; rw [col_take_getD i.isLt, hVal.hxVal i jF (hxAllFin i),
                    (hVal.hyFin i).2]
              exact hf ps.n.toNat hPn
            rw [hxyDotEq] at hxyGe
            have hclg1L : sb1.tileClGWs.length = 16 * P.p := hwf1.2.2.2.2.2.2.2.2.2.2.2.1
            have hPAddJ : (ps.p + jBV).toNat = P.p + jBV.toNat := by
              rw [BitVec.toNat_add, hPp, Nat.mod_eq_of_lt (by unfold l0c1MaxP at hpM; omega)]
            sym =>
              fsteps_nogrp
              ftactic =>
                let dotLoJ := sb1.tileClGWs.getD (P.p + jBV.toNat) 0#64
                refine wp_join_group (ts := [f64])
                  (fun (baseBV, ()) mB =>
                    mB = mY ∧
                    (f64IsFinite baseBV = true →
                      if useDual = true then f64ValRat xyHi - f64ValRat dotLoJ ≤ f64ValRat baseBV
                      else baseBV = xyHi))
                  (fun _ (baseBV, ()) mB ⟨hmBEq, hBase⟩ => ?_)
                  (fun Jb hJb => ?_)
                · subst hmBEq
                  sym =>
                    fsteps_nogrp
                    fcall hMulHi; rename_i prodBV hProdBV
                    fsteps_nogrp
                    fcall hAddHi; rename_i numBV hNumBV
                    fsteps_nogrp
                    fcall hDivHi; rename_i hiN hHiN
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [])
                        (fun () m' => J () m')
                        (fun _ () m' h => by sym => fsteps; tactic => exact h)
                        (fun J1 hJ1 => ?_)
                      have hSkip0 : J () mB :=
                        hNextJ xyLo xyHi hiWsJ mB hmY' (obbtTightenInv_keep hjLt2 hTightJ)
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            rename_i pkHi hpkHi _ hmHi
                            rw [hpkHi] at hmHi
                            have hhiNF : f64IsFinite hiN = true :=
                              (f64IsFinite_iff_expMask hiN).mpr (by assumption)
                            have hhiNNN : 0 ≤ f64ValRat hiN :=
                              f64Ge_zero_of_cmp hhiNF (by assumption)
                            have hltRaw : fcmpLeaf .lt .d hiN
                                (hiWsJ.getD jBV.toNat 0#64) = true := by
                              rw [← getElem_eq_getD hiWsJ 0#64 (i := jBV.toNat) (by omega) rfl]
                              assumption
                            refine hNextJ xyLo xyHi (hiWsJ.set jBV.toNat hiN) _ ?_ ?_
                            · framecalc using hmHi
                            · refine obbtTightenInv_set hjLt2 hTightJ hhiNF hhiNNN hltRaw
                                fun β hF hO => ?_
                              have hβnn : ∀ k : Fin P.p, 0 ≤ β k := by
                                intro k; have h1 := (hF.1 k).1; rw [hLoAll0 k] at h1; exact h1
                              exact obbt_coord_bound_of_ops hXAllNN hβnn rfl hrNN hcnNN hcn2Pos
                                (hSph1 β hF hO) hColNorm hcn2LoLe hxyGe (fun h => (hDotLo1 h jF).2)
                                hBase (fun hf => (hProdBV hf).2.2) hNumBV
                                (fun hf => ⟨(hHiN hf).1, (hHiN hf).2.2.2⟩) hhiNF
                        · tactic => exact hSkip0
                        · tactic => exact hSkip0
                        · tactic => exact hSkip0
                · cases hdu : useDual
                  · sym => fsteps; tactic =>
                      exact ⟨rfl, fun _ => by simp only [hdu, Bool.false_eq_true, ↓reduceIte]⟩
                  · sym =>
                      fsteps_nogrp
                      fcall hSubHi; rename_i baseBV hSub
                      fsteps_nogrp
                      tactic =>
                        refine ⟨rfl, fun hf => ?_⟩
                        simp only [hdu, ↓reduceIte]
                        have h := (hSub hf).2.2
                        rw [getElem_eq_getD sb1.tileClGWs 0#64 (i := jBV.toNat + ps.p.toNat)
                          (by omega) rfl, hPp, Nat.add_comm] at h
                        exact h
        · tactic => exact hNextJ cn2Lo cn2Hi hiWsJ mC hmC' (obbtTightenInv_keep hjLt2 hTightJ)

private theorem obbt_tighten_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    {probPtr stPtr clenW pos2 rHi : BitVec 64} {useDual : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)} {θ : RVec P.n}
    {st0 st1 : BwenL0C1StateStruct} {sb0 sb1 : L0C1Bufs} {R : Mem 64 → Prop} {mR : Mem 64}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hObbt : l0c1HasObbt st0.flags = true)
    (hObbtPtr : ps.pHi = st0.pTmpBeta + BitVec.ofNat 64 (8 * P.p))
    (hLoAll0 : ∀ j : Fin P.p, P.lo j = some 0)
    (hXAllNN : ∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j)
    (hsp1 : st0.sp = 1#64) (htc0 : st0.tileCnt = 0#64) (hlc0 : st0.leavesChecked = 0#64)
    (hplM : st0.poolLen = st0.poolM)
    (hNoShard : l0c1HasShardInit st0.flags = false →
      (∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8) ∧
      sb0.stackMmWs.getD 0 0#64 = 0#64)
    (hcpEnd : st0.curPos.toNat ≤ (pos2 + if useDual then ps.n else 0#64).toNat ∧
      (pos2 + if useDual then ps.n else 0#64).toNat ≤ clenW.toNat ∧
      (pos2 + if useDual then ps.n else 0#64).toNat =
        st0.curPos.toNat + l0c1OpBodyWords P.n P.p certWs 15#64 st0.curPos.toNat)
    (hPt1 : L0C1PtEq st1 st0)
    (hpl1 : st1.poolLen = st0.poolLen) (hsp1' : st1.sp = st0.sp) (htc1 : st1.tileCnt = 0#64)
    (hlc1 : st1.leavesChecked = 0#64) (hmd1' : st1.minDLo = st0.minDLo)
    (hph1 : sb1.poolPHiWs = sb0.poolPHiWs) (hpb1 : sb1.poolBetaWs = sb0.poolBetaWs)
    (hsa1 : sb1.stackAssignBs = sb0.stackAssignBs) (hsm1 : sb1.stackMmWs = sb0.stackMmWs)
    (hwf1 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb1)
    (hm1 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st1 sb1 ⋆ R) mR)
    (hCn1 : ColNormCacheOk P pb sb1.colNormHiWs sb1.colNormOkBs)
    (hrNN : 0 ≤ f64ValRat rHi)
    (hDotLo1 : useDual = true → ∀ j : Fin P.p,
      f64IsFinite (sb1.tileClGWs.getD (P.p + j.val) 0#64) = true ∧
      f64ValRat (sb1.tileClGWs.getD (P.p + j.val) 0#64) ≤ dot (P.col j) θ)
    (hSph1 : ∀ β : RVec P.p,
      L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) β →
      unifiedL0Obj P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) β ≤
        f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
      normSq (vecSub (P.matVec β) (if useDual then vecSub P.y θ else P.y)) ≤
        ratSq (f64ValRat rHi))
    (hQ : ∀ (ok : Bool) (pb' : L0C1ProbBufs) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
      (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      pb'.xWs = pb.xWs → pb'.yWs = pb.yWs → pb'.lpWs = pb.lpWs → pb'.lnWs = pb.lnWs →
      pb'.rhoWs = pb.rhoWs → pb'.loWs = pb.loWs → pb'.hiWs.length = P.p →
      (l0c1HasObbt st0.flags = false → pb'.hiWs = pb.hiWs) →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        l0c1HasObbt st0.flags = true ∧
        st0.sp = 1#64 ∧ st0.tileCnt = 0#64 ∧ st0.leavesChecked = 0#64 ∧
        st0.poolLen = st0.poolM ∧
        (l0c1HasShardInit st0.flags = false →
          (∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8) ∧
          sb0.stackMmWs.getD 0 0#64 = 0#64) ∧
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + l0c1OpBodyWords P.n P.p certWs 15#64
          st0.curPos.toNat ∧
        ColNormCacheOk P pb' sb'.colNormHiWs sb'.colNormOkBs ∧
        ∃ (hi' : Fin P.p → Option Rat) (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true),
          ValidatedL0C1Prob ps pb' (unifiedProbWithHi P hi' hbox') ∧
          (∀ j : Fin P.p, hiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0) ∧
          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
          let compId : Fin P.p → Nat := fun k =>
            if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          ∀ β : RVec P.p,
            L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
            unifiedL0Obj P lam0 β ≤ f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
            ∀ j : Fin P.p, hiSat (hi' j) (β j)) →
      Q (ok, ()) m') :
    wp Γ Q X (obbtTightenLoopSub probPtr stPtr ps.n ps.p pos2 useDual rHi
      (st1.pTmpBeta + ps.p * 8#64)) mR := by
  unfold obbtTightenLoopSub
  have hPn := hVal.hn; have hPp := hVal.hp; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hStrGeP : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let pCutVal := f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64)
  have hEffPtr : st1.pTmpBeta + ps.p * 8#64 = ps.pHi := by
    rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hObbtPtr]
    exact obbt_ptr_eq hPp (by unfold l0c1MaxP at hpM; omega)
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs)
  let Rsb1Sh : Mem 64 → Prop :=
    Shield (array64 st1.pPoolBeta sb1.poolBetaWs ⋆ array64 st1.pWork2n sb1.w2nWs ⋆
      array (t := i8) st1.pTileAssign sb1.tileAssignBs ⋆ array64 st1.pTileTheta sb1.tileThetaWs ⋆
      array64 st1.pTileF64 sb1.tileF64Ws ⋆ array64 st1.pTileU64 sb1.tileU64Ws ⋆
      array64 st1.pTileMpMax sb1.tileMpMaxWs ⋆ array64 st1.pTileMpCnt sb1.tileMpCntWs ⋆
      array64 st1.pCjBuf sb1.cjWs ⋆ array64 st1.pTmpBeta sb1.tmpBetaWs)
  have hm1U : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 (st1.pTmpBeta + ps.p * 8#64) pb.hiWs ⋆ RprobSh ⋆
      obbtStepCells stPtr st1 st1.cert.err_code st1.cert.tmp_lo st1.cert.tmp_hi st1.curPos ⋆
      array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pColNormHi sb1.colNormHiWs ⋆
      array (t := i8) st1.pColNormOk sb1.colNormOkBs ⋆
      array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆ array64 st1.pStackMm sb1.stackMmWs ⋆
      array64 st1.pTileClG sb1.tileClGWs ⋆ Rsb1Sh ⋆ R) mR := by
    rw [hEffPtr]
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm1
    rw [l0c1StMem_split_obbtStep] at hm1
    dsimp only [RprobSh, Rsb1Sh]; unfold Shield; framecalc using hm1
  have hPack1 : ∀ (errC tlo thi curP : BitVec 64) (hiWs cnHi : List (BitVec 64))
      (cnOk : List (BitVec 8)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 (st1.pTmpBeta + ps.p * 8#64) hiWs ⋆ RprobSh ⋆
        obbtStepCells stPtr st1 errC tlo thi curP ⋆ array64 st1.pPoolPHi sb1.poolPHiWs ⋆
        array64 st1.pColNormHi cnHi ⋆ array (t := i8) st1.pColNormOk cnOk ⋆
        array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆ array64 st1.pStackMm sb1.stackMmWs ⋆
        array64 st1.pTileClG sb1.tileClGWs ⋆ Rsb1Sh ⋆ R) m' →
      (L0C1ProbMem probPtr ps { pb with hiWs := hiWs } ⋆ L0C1StateMem stPtr
        { st1 with
          cert := { st1.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi },
          curPos := curP }
        { sb1 with colNormHiWs := cnHi, colNormOkBs := cnOk } ⋆ R) m' := by
    intro errC tlo thi curP hiWs cnHi cnOk m' hm'
    rw [hEffPtr] at hm'
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
    rw [← l0c1StMem_join_obbtStep stPtr st1 errC tlo thi curP]
    dsimp only [RprobSh, Rsb1Sh] at hm'; unfold Shield at hm'; framecalc using hm'
  have hFail1 : ∀ (errC tlo thi : BitVec 64) (hiWs cnHi : List (BitVec 64))
      (cnOk : List (BitVec 8)) (m' : Mem 64),
      hiWs.length = P.p → cnHi.length = P.p → cnOk.length = bwenAlign8 P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 (st1.pTmpBeta + ps.p * 8#64) hiWs ⋆ RprobSh ⋆
        obbtStepCells stPtr st1 errC tlo thi st1.curPos ⋆ array64 st1.pPoolPHi sb1.poolPHiWs ⋆
        array64 st1.pColNormHi cnHi ⋆ array (t := i8) st1.pColNormOk cnOk ⋆
        array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆ array64 st1.pStackMm sb1.stackMmWs ⋆
        array64 st1.pTileClG sb1.tileClGWs ⋆ Rsb1Sh ⋆ R) m' →
      Q (false, ()) m' := by
    intro errC tlo thi hiWs cnHi cnOk m' hhiL h1 h2 hm'
    let cE := { st1.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi }
    let stE := { st1 with cert := cE, curPos := st1.curPos }
    have hPtE : L0C1PtEq stE st0 := l0c1PtEq_trans (l0c1PtEq_refl st1) hPt1
    exact hQ false { pb with hiWs := hiWs } stE
      { sb1 with colNormHiWs := cnHi, colNormOkBs := cnOk }
      m' hPtE hpl1 hsp1' (htc1.trans htc0.symm) (hlc1.trans hlc0.symm) hmd1'
      rfl rfl rfl rfl rfl rfl hhiL (fun hf => by rw [hObbt] at hf; cases hf)
      hph1 hpb1 hsa1 hsm1 (obbt_step_mk_wf hwf1 h1 h2)
      (hPack1 errC tlo thi st1.curPos hiWs cnHi cnOk m' hm') (fun h => nomatch h)
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  clear hm1
  refine wp_loop_inv (ts := [i64])
    (fun (jBV, ()) mJ =>
      ∃ (tloJ thiJ : BitVec 64) (hiWsJ cnHiJ : List (BitVec 64)) (cnOkJ : List (BitVec 8)),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
          ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 (st1.pTmpBeta + ps.p * 8#64) hiWsJ ⋆ RprobSh ⋆
          obbtStepCells stPtr st1 st1.cert.err_code tloJ thiJ st1.curPos ⋆
          array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pColNormHi cnHiJ ⋆
          array (t := i8) st1.pColNormOk cnOkJ ⋆
          array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆ array64 st1.pStackMm sb1.stackMmWs ⋆
          array64 st1.pTileClG sb1.tileClGWs ⋆ Rsb1Sh ⋆ R) mJ ∧
        cnHiJ.length = P.p ∧ cnOkJ.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
        ColNormCacheOk P pb cnHiJ cnOkJ ∧
        ObbtTightenInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) pCutVal
          compId jBV.toNat hiWsJ)
    (fun (jBV, ()) _ => P.p - jBV.toNat)
    (fun J2 hJ2 => by sym => fsteps; tactic =>
      exact ⟨st1.cert.tmp_lo, st1.cert.tmp_hi, pb.hiWs, sb1.colNormHiWs, sb1.colNormOkBs,
        hm1U, hwf1.2.2.2.1, hwf1.2.2.2.2.1, by omega, hCn1,
        obbtTightenInv_init P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) pCutVal
          compId hVal⟩)
    (fun J2 (jBV, ()) mJ ⟨tloJ, thiJ, hiWsJ, cnHiJ, cnOkJ, hmJ,
      hcnHiJL, hcnOkJL, hjLe, hCnJ, hTightJ⟩ ih2 => ?_)
  have hhiJL : hiWsJ.length = P.p := hTightJ.1
  by_cases hjDone2 : P.p ≤ jBV.toNat
  · have hjEq : jBV.toNat = P.p := by omega
    rw [hjEq] at hTightJ
    sym =>
      fsteps_nogrp
      ftactic =>
        let curEnd := pos2 + if useDual then ps.n else 0#64
        let cOk := { st1.cert with tmp_lo := tloJ, tmp_hi := thiJ }
        let stOk := { st1 with cert := cOk, curPos := curEnd }
        have hPtOk : L0C1PtEq stOk st0 := l0c1PtEq_trans (l0c1PtEq_refl st1) hPt1
        have hEnd : ∀ m' : Mem 64,
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
              ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
              array64 (st1.pTmpBeta + ps.p * 8#64) hiWsJ ⋆ RprobSh ⋆
              obbtStepCells stPtr st1 st1.cert.err_code tloJ thiJ curEnd ⋆
              array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pColNormHi cnHiJ ⋆
              array (t := i8) st1.pColNormOk cnOkJ ⋆
              array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆
              array64 st1.pStackMm sb1.stackMmWs ⋆ array64 st1.pTileClG sb1.tileClGWs ⋆
              Rsb1Sh ⋆ R) m' → Q (true, ()) m' := by
          intro m' hm'
          refine hQ true { pb with hiWs := hiWsJ } stOk
            { sb1 with colNormHiWs := cnHiJ, colNormOkBs := cnOkJ } m' hPtOk hpl1 hsp1'
            (htc1.trans htc0.symm) (hlc1.trans hlc0.symm) hmd1'
            rfl rfl rfl rfl rfl rfl hhiJL (fun hf => by rw [hObbt] at hf; cases hf)
            hph1 hpb1 hsa1 hsm1 (obbt_step_mk_wf hwf1 hcnHiJL hcnOkJL)
            (hPack1 st1.cert.err_code tloJ thiJ curEnd hiWsJ cnHiJ cnOkJ m' hm') ?_
          intro _
          obtain ⟨hi', hbox', hVal', hhiLe', hSound'⟩ := obbtTightenInv_finish hVal hTightJ
          exact ⟨hObbt, hsp1, htc0, hlc0, hplM, hNoShard, hcpEnd.1, hcpEnd.2.1, hcpEnd.2.2,
            hCnJ, hi', hbox', hVal', hhiLe', hSound'⟩
        cases useDual
        · sym => fsteps; tactic => exact hEnd _ (by framecalc)
        · sym => fsteps; tactic => exact hEnd _ (by framecalc)
  · have hjLt2 : jBV.toNat < P.p := by omega
    have hj12 := bv64_add1_toNat jBV (by unfold l0c1MaxP at hpM; omega)
    let jF : Fin P.p := ⟨jBV.toNat, hjLt2⟩
    have hXColSplit := array64_col_split (base := ps.pX) hVal.hxL hjLt2 hPn hnM hpM
    let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
    have hxColL : xCol.length = P.n := col_take_len hVal.hxL hjLt2
    let Rnorm2 : Mem 64 → Prop :=
      array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi] ⋆
      (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
       array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
         (pb.xWs.drop (jBV.toNat * P.n + P.n))) ⋆
      array64 ps.pY pb.yWs ⋆ array64 (st1.pTmpBeta + ps.p * 8#64) hiWsJ ⋆ RprobSh ⋆
      obbtStepNoTmp stPtr st1 st1.cert.err_code st1.curPos ⋆ array64 st1.pPoolPHi sb1.poolPHiWs ⋆
      array64 st1.pColNormHi cnHiJ ⋆ array (t := i8) st1.pColNormOk cnOkJ ⋆
      array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆ array64 st1.pStackMm sb1.stackMmWs ⋆
      array64 st1.pTileClG sb1.tileClGWs ⋆ Rsb1Sh ⋆ R
    have hmNorm2 : (cell64 (stPtr + 40#64) tloJ ⋆ cell64 (stPtr + 48#64) thiJ ⋆
        array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ Rnorm2) mJ := by
      rw [hXColSplit] at hmJ; dsimp only [xCol, Rnorm2, obbtStepNoTmp]; framecalc using hmJ
    sym =>
      fsteps_nogrp
      ftactic =>
        refine head_wp_call
          (vs := (ps.pX + jBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
          (hNorm (ps.pX + jBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ()) mJ _ X
            ⟨xCol, tloJ, thiJ, Rnorm2, hmNorm2, by omega, by unfold bwenMaxDim at hnM; omega,
              fun okN cn2Lo cn2Hi mN hmN hokN => ?_⟩)
        have hmN' : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
            array64 (st1.pTmpBeta + ps.p * 8#64) hiWsJ ⋆ RprobSh ⋆
            obbtStepCells stPtr st1 st1.cert.err_code cn2Lo cn2Hi st1.curPos ⋆
            array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pColNormHi cnHiJ ⋆
            array (t := i8) st1.pColNormOk cnOkJ ⋆
            array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆
            array64 st1.pStackMm sb1.stackMmWs ⋆
            array64 st1.pTileClG sb1.tileClGWs ⋆ Rsb1Sh ⋆ R) mN := by
          dsimp only [Rnorm2, xCol] at hmN
          rw [hXColSplit, obbtStepCells_split_tmp]; framecalc using hmN
        clear hmN hmNorm2
        cases okN
        · sym => fsteps; tactic =>
            exact hFail1 1#64 cn2Lo cn2Hi hiWsJ cnHiJ cnOkJ _ hhiJL hcnHiJL hcnOkJL (by framecalc)
        obtain ⟨hcn2LoF, _, _, hxColFin, hcn2LoLe, hcn2HiGe⟩ := hokN rfl
        sym =>
          fsteps_nogrp
          fcall hSqrtHi; rename_i cnHi hCnHi
          fsteps_nogrp
          · ftactic =>
              have hcnF : f64IsFinite cnHi = true :=
                (f64IsFinite_iff_expMask cnHi).mpr (by assumption)
              obtain ⟨_, _, hcnNN, hcnSq⟩ := hCnHi hcnF
              have hxAllFin : ∀ i : Fin P.n,
                  f64IsFinite (pb.xWs.getD (jBV.toNat * P.n + i.val) 0#64) = true := by
                intro i; have h := hxColFin ⟨i.val, by omega⟩
                dsimp only [xCol] at h; rw [col_take_getD i.isLt] at h; exact h
              have hColEq : normSq (fun i : Fin ps.n.toNat =>
                  f64ValRat (xCol.getD i.val 0#64)) = normSq (P.col jF) := by
                unfold normSq UnifiedProb.col
                have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
                    finSum (fun i : Fin n' => ratSq (f64ValRat (xCol.getD i.val 0#64))) =
                    finSum (fun i : Fin P.n => ratSq (P.X i jF)) := by
                  intro n' hnE; subst hnE; refine finSum_congr fun i => ?_
                  dsimp only [xCol]; rw [col_take_getD i.isLt, hVal.hxVal i jF (hxAllFin i)]
                exact hfn ps.n.toNat hPn
              rw [hColEq] at hcn2LoLe hcn2HiGe
              have hColNorm : normSq (P.col jF) ≤ ratSq (f64ValRat cnHi) :=
                Rat.le_trans hcn2HiGe hcnSq
              refine wp_join_group
                (fun () mC =>
                  ∃ (cnHiC : List (BitVec 64)) (cnOkC : List (BitVec 8)),
                    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                      array64 (st1.pTmpBeta + ps.p * 8#64) hiWsJ ⋆ RprobSh ⋆
                      obbtStepCells stPtr st1 st1.cert.err_code cn2Lo cn2Hi st1.curPos ⋆
                      array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pColNormHi cnHiC ⋆
                      array (t := i8) st1.pColNormOk cnOkC ⋆
                      array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆
                      array64 st1.pStackMm sb1.stackMmWs ⋆ array64 st1.pTileClG sb1.tileClGWs ⋆
                      Rsb1Sh ⋆ R) mC ∧
                    cnHiC.length = P.p ∧ cnOkC.length = bwenAlign8 P.p ∧
                    ColNormCacheOk P pb cnHiC cnOkC)
                (fun _ () mC ⟨cnHiC, cnOkC, hmC, hcnHiCL, hcnOkCL, hCnC⟩ => by
                  fsplit_wp (obbt_tighten_after_cache_wp (cn2Hi := cn2Hi) hAddHi hSubHi hMulHi
                    hDivHi hDot hVal hLoAll0 hXAllNN hwf1 hrNN hDotLo1 hSph1 hjLt2 hhiJL hcnHiCL
                    hcnOkCL hCnC hTightJ hcn2LoF hcn2LoLe hcnNN hxAllFin hColNorm hmC hFail1
                    (fun tloN thiN hiWsN m' hm' hT' => ih2 (jBV + 1, ()) m'
                      (by dsimp only; rw [hj12]; omega)
                      ⟨tloN, thiN, hiWsN, cnHiC, cnOkC, hm', hcnHiCL, hcnOkCL,
                        by rw [hj12]; omega, hCnC, by rw [hj12]; exact hT'⟩)))
                (fun Jc hJc => ?_)
              sym =>
                fsteps_nogrp
                · tactic =>
                    refine ⟨cnHiJ.set jBV.toNat cnHi, cnOkJ.set jBV.toNat 1#8,
                      by framecalc, by simp [hcnHiJL], by simp [hcnOkJL], ?_⟩
                    intro k hok
                    rw [list_set_getD_eq _ _ _ _ _ (by omega)] at hok
                    rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                    by_cases hkj : k.val = jBV.toNat
                    · have hkf : k = jF := Fin.ext hkj; subst hkf
                      simp only [jF, ↓reduceIte]; exact ⟨hcnF, hcnNN, hxAllFin, hColNorm⟩
                    · simp only [hkj, ↓reduceIte] at hok ⊢; exact hCnJ k hok
                · tactic => exact ⟨cnHiJ, cnOkJ, hmN', hcnHiJL, hcnOkJL, hCnJ⟩
          · tactic =>
              exact hFail1 1#64 cn2Lo cn2Hi hiWsJ cnHiJ cnOkJ _ hhiJL hcnHiJL hcnOkJL (by framecalc)

private c0_subexpr! obbtModeSub from l0c1_step_obbt_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0]

private theorem obbt_mode_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDualRad : Γ.Has "l0c1_obbt_dual_radius" l0c1ObbtDualRadiusSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {R : Mem 64 → Prop} {mJ : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hlamL : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hKLe : st0.cardK.toNat ≤ P.p)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hmd1 : 1 ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCn0 : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hPoolFin : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hObbt : l0c1HasObbt st0.flags = true)
    (hObbtPtr : ps.pHi = st0.pTmpBeta + BitVec.ofNat 64 (8 * P.p))
    (hLoAll0 : ∀ j : Fin P.p, P.lo j = some 0)
    (hXAllNN : ∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j)
    (hsp1 : st0.sp = 1#64) (htc0 : st0.tileCnt = 0#64) (hlc0 : st0.leavesChecked = 0#64)
    (hplM : st0.poolLen = st0.poolM)
    (hNoShard : l0c1HasShardInit st0.flags = false →
      (∀ k : Fin P.p, sb0.stackAssignBs.getD k.val 0#8 = 0#8) ∧
      sb0.stackMmWs.getD 0 0#64 = 0#64)
    (hpos2Le : st0.curPos.toNat + 2 ≤ certWs.length)
    (hVP : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlamFin : ∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)
    (hmJ : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) mJ)
    (hQ : ∀ (ok : Bool) (pb' : L0C1ProbBufs) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
      (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      pb'.xWs = pb.xWs → pb'.yWs = pb.yWs → pb'.lpWs = pb.lpWs → pb'.lnWs = pb.lnWs →
      pb'.rhoWs = pb.rhoWs → pb'.loWs = pb.loWs → pb'.hiWs.length = P.p →
      (l0c1HasObbt st0.flags = false → pb'.hiWs = pb.hiWs) →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        l0c1HasObbt st0.flags = true ∧
        st0.sp = 1#64 ∧ st0.tileCnt = 0#64 ∧ st0.leavesChecked = 0#64 ∧
        st0.poolLen = st0.poolM ∧
        (l0c1HasShardInit st0.flags = false →
          (∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8) ∧
          sb0.stackMmWs.getD 0 0#64 = 0#64) ∧
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + l0c1OpBodyWords P.n P.p certWs 15#64
          st0.curPos.toNat ∧
        ColNormCacheOk P pb' sb'.colNormHiWs sb'.colNormOkBs ∧
        ∃ (hi' : Fin P.p → Option Rat) (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true),
          ValidatedL0C1Prob ps pb' (unifiedProbWithHi P hi' hbox') ∧
          (∀ j : Fin P.p, hiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0) ∧
          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
          let compId : Fin P.p → Nat := fun k =>
            if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          ∀ β : RVec P.p,
            L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
            unifiedL0Obj P lam0 β ≤ f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
            ∀ j : Fin P.p, hiSat (hi' j) (β j)) →
      Q (ok, ()) m') :
    wp Γ Q X (obbtModeSub probPtr lam0Ptr compPtr certWPtr clenW stPtr st0.curPos ps.n ps.p
      (l0c1HasShardInit st0.flags)) mJ := by
  unfold obbtModeSub
  have hPn := hVal.hn; have hnM := hVal.hnM
  have hPtSelf := l0c1PtEq_refl st0
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolBeta sb0.poolBetaWs ⋆ array64 st0.pWork2n sb0.w2nWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hUnp : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
      obbtStepCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ RsbSh ⋆ R) mJ := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hmJ
    rw [l0c1StMem_split_obbtStep] at hmJ
    dsimp only [RprobSh, RsbSh]; unfold Shield; framecalc using hmJ
  have hCertRo : ∀ mR, R mR → ∃ Rc, (array64 certWPtr certWs ⋆ Rc) mR :=
    fun mR hmR => (hRo mR hmR).2.2
  obtain ⟨Pcert, hmCert, hRejCert⟩ := norm_ro_split
    (A := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
      obbtStepCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ RsbSh)
    (R := R) (ptr := certWPtr) (ws := certWs) (m := mJ) (by framecalc using hUnp) hCertRo
  have hPackCertErr : ∀ (errC : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
        obbtStepCells stPtr st0 errC st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
        array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array64 st0.pTileClG sb0.tileClGWs ⋆ RsbSh ⋆ array64 certWPtr certWs ⋆ Pcert) m' →
      Q (false, ()) m' := by
    intro errC m' hm'
    have h1 := hRejCert _ m' (by framecalc using hm')
    let cE := { st0.cert with err_code := errC }
    refine hQ false pb { st0 with cert := cE } sb0 m' hPtSelf rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl hVal.hhiL (fun _ => rfl) rfl rfl rfl rfl hsbWf ?_ (fun h => nomatch h)
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
    rw [← l0c1StMem_join_obbtStep stPtr st0 errC st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos]
    unfold Shield at h1; framecalc using h1
  clear hUnp
  have h1BV : (1#64 : BitVec 64).toNat = 1 := rfl
  have h2BV : (2#64 : BitVec 64).toNat = 2 := rfl
  have hcp1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 := by
    rw [BitVec.toNat_add, h1BV, Nat.mod_eq_of_lt (by omega)]
  have hcp2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2 := by
    rw [BitVec.toNat_add, h2BV, Nat.mod_eq_of_lt (by omega)]
  let modeBV := certWs[st0.curPos.toNat]'(by omega)
  let muBV := certWs[st0.curPos.toNat + 1]'(by omega)
  let pos2 := st0.curPos + 2#64
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hErrMode : J () mJ := by
        apply hJ () mJ
        sym => fsteps; tactic => exact hPackCertErr 8#64 _ (by framecalc)
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          have hmuF : f64IsFinite muBV = true :=
            (f64IsFinite_iff_expMask muBV).mpr (by assumption)
          have hmuNN : 0 ≤ f64ValRat muBV := f64Ge_zero_of_cmp hmuF (by assumption)
          let useDual : Bool := (modeBV == 0#64)
          refine wp_join_same (ts := [])
            (fun () => (useDual = true → l0c1HasShardInit st0.flags = false) ∧
              pos2.toNat + (if useDual then P.n else 0) ≤ certWs.length)
            (fun _ () ⟨hDualNoSh, hPosEndLe⟩ => ?_)
            (fun Jlen hJlen => by
              sym =>
                fsteps
                · tactic => exact hPackCertErr 8#64 _ (by framecalc)
                · tactic => exact hPackCertErr 8#64 _ (by framecalc)
                · tactic =>
                    have hdu : useDual = true := by
                      dsimp only [useDual]; simp only [beq_iff_eq]; assumption
                    have hns : l0c1HasShardInit st0.flags = false := by assumption
                    refine ⟨fun _ => hns, ?_⟩
                    simp only [hdu, ↓reduceIte]
                    have hle : (st0.curPos.toNat + 2 + ps.n.toNat) % 2 ^ 64 ≤ clenW.toNat := by
                      assumption
                    rw [hPn, Nat.mod_eq_of_lt (by unfold bwenMaxDim at hnM; omega), hclenEq] at hle
                    rw [hcp2]; omega
                · tactic =>
                    have hdu : useDual = false := by
                      dsimp only [useDual]; simp only [beq_eq_false_iff_ne]; assumption
                    refine ⟨fun h => Bool.noConfusion (hdu.symm.trans h), ?_⟩
                    simp only [hdu, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                    rw [hcp2]; omega)
          have hEndToNat : (pos2 + if useDual then ps.n else 0#64).toNat =
              pos2.toNat + (if useDual then P.n else 0) := by
            cases useDual <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · simp
            · rw [BitVec.toNat_add, hPn, hcp2,
                Nat.mod_eq_of_lt (by unfold bwenMaxDim at hnM; omega)]
          have hModeGet : modeBV = certWs.getD st0.curPos.toNat 0#64 :=
            getElem_eq_getD certWs 0#64 (by omega) rfl
          have hcpEnd : st0.curPos.toNat ≤ (pos2 + if useDual then ps.n else 0#64).toNat ∧
              (pos2 + if useDual then ps.n else 0#64).toNat ≤ clenW.toNat ∧
              (pos2 + if useDual then ps.n else 0#64).toNat =
                st0.curPos.toNat + l0c1OpBodyWords P.n P.p certWs 15#64 st0.curPos.toNat := by
            rw [hEndToNat, hclenEq]
            have hOp15 : l0c1OpBodyWords P.n P.p certWs 15#64 st0.curPos.toNat =
                2 + if certWs.getD st0.curPos.toNat 0#64 = 0#64 then P.n else 0 := by
              simp [l0c1OpBodyWords]
            rw [hOp15, ← hModeGet]
            cases hdu : useDual <;> simp only [hdu, Bool.false_eq_true, ↓reduceIte] at hPosEndLe ⊢
            · have hne : modeBV ≠ 0#64 := by
                dsimp only [useDual] at hdu; exact beq_eq_false_iff_ne.mp hdu
              simp only [hne, ↓reduceIte]; rw [hcp2] at hPosEndLe ⊢; omega
            · have heq : modeBV = 0#64 := by
                dsimp only [useDual] at hdu; exact beq_iff_eq.mp hdu
              simp only [heq, ↓reduceIte]; rw [hcp2] at hPosEndLe ⊢; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [f64])
                (fun (rHi, ()) mR =>
                  ∃ (st1 : BwenL0C1StateStruct) (sb1 : L0C1Bufs) (θ : RVec P.n),
                    L0C1PtEq st1 st0 ∧
                    st1.poolLen = st0.poolLen ∧ st1.sp = st0.sp ∧ st1.tileCnt = 0#64 ∧
                    st1.leavesChecked = 0#64 ∧ st1.minDLo = st0.minDLo ∧
                    sb1.poolPHiWs = sb0.poolPHiWs ∧ sb1.poolBetaWs = sb0.poolBetaWs ∧
                    sb1.stackAssignBs = sb0.stackAssignBs ∧ sb1.stackMmWs = sb0.stackMmWs ∧
                    L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb1 ∧
                    (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st1 sb1 ⋆ R) mR ∧
                    ColNormCacheOk P pb sb1.colNormHiWs sb1.colNormOkBs ∧
                    0 ≤ f64ValRat rHi ∧
                    (useDual = true → ∀ j : Fin P.p,
                      f64IsFinite (sb1.tileClGWs.getD (P.p + j.val) 0#64) = true ∧
                      f64ValRat (sb1.tileClGWs.getD (P.p + j.val) 0#64) ≤ dot (P.col j) θ) ∧
                    ∀ β : RVec P.p,
                      L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
                      unifiedL0Obj P lam0 β ≤
                        f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
                      normSq (vecSub (P.matVec β) (if useDual then vecSub P.y θ else P.y)) ≤
                        ratSq (f64ValRat rHi))
                (fun _ (rHi, ()) mR ⟨st1, sb1, θ, hPt1, hpl1, hsp1', htc1, hlc1, hmd1',
                  hph1, hpb1, hsa1, hsm1, hwf1, hm1, hCn1, hrNN, hDotLo1, hSph1⟩ => by
                  have hm1Tmp : (cell64 (stPtr + 176#64) st1.pTmpBeta ⋆
                      Shield (L0C1ProbMem probPtr ps pb ⋆
                        array64 stPtr ((l0c1StList st1).take 22) ⋆
                        array64 (stPtr + 184#64) ((l0c1StList st1).drop 23) ⋆
                        array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pPoolBeta sb1.poolBetaWs ⋆
                        array64 st1.pWork2n sb1.w2nWs ⋆ array64 st1.pColNormHi sb1.colNormHiWs ⋆
                        array (t := i8) st1.pColNormOk sb1.colNormOkBs ⋆
                        array (t := i8) st1.pStackAssign sb1.stackAssignBs ⋆
                        array64 st1.pStackMm sb1.stackMmWs ⋆
                        array (t := i8) st1.pTileAssign sb1.tileAssignBs ⋆
                        array64 st1.pTileTheta sb1.tileThetaWs ⋆
                        array64 st1.pTileF64 sb1.tileF64Ws ⋆ array64 st1.pTileU64 sb1.tileU64Ws ⋆
                        array64 st1.pTileClG sb1.tileClGWs ⋆
                        array64 st1.pTileMpMax sb1.tileMpMaxWs ⋆
                        array64 st1.pTileMpCnt sb1.tileMpCntWs ⋆
                        array64 st1.pCjBuf sb1.cjWs ⋆ array64 st1.pTmpBeta sb1.tmpBetaWs ⋆ R))
                      mR := by
                    unfold L0C1StateMem BwenL0C1StateMem at hm1; rw [l0c1StList_eq] at hm1
                    have h1 := array64_split_at stPtr (l0c1StList st1) 22 (by simp [l0c1StList])
                    have h2 := array64_split_at (stPtr + 176#64) ((l0c1StList st1).drop 22)
                      1 (by simp [l0c1StList])
                    have h22 : ((l0c1StList st1).drop 22).take 1 = [st1.pTmpBeta] := rfl
                    rw [h1, show BitVec.ofNat 64 (8 * 22) = 176#64 from rfl, h2, List.drop_drop,
                      show stPtr + 176#64 + BitVec.ofNat 64 (8 * 1) = stPtr + 184#64 by
                        rw [BitVec.add_assoc]; rfl, h22, array64_one] at hm1
                    unfold Shield; framecalc using hm1
                  clear hmJ hmCert hErrMode
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      fsplit_wp (obbt_tighten_loop_wp hAddHi hSubHi hMulHi hDivHi hSqrtHi hDot
                        hNorm hVal hObbt hObbtPtr hLoAll0 hXAllNN hsp1 htc0 hlc0 hplM hNoShard
                        hcpEnd hPt1 hpl1 hsp1' htc1 hlc1 hmd1' hph1 hpb1 hsa1 hsm1 hwf1 hm1 hCn1
                        hrNN hDotLo1 hSph1 hQ))
                (fun Jr hJr => ?_)
              cases hdu : useDual
              · have hphL : sb0.poolPHiWs.length = st0.poolM.toNat := hsbWf.1
                have hm1BV : (st0.poolM - 1#64).toNat = st0.poolM.toNat - 1 := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                    (by change 1 ≤ st0.poolM.toNat; omega))]; rfl
                sym =>
                  fsteps_nogrp
                  fstep
                  ftactic =>
                    have hErrPCut : J () mJ := by
                      apply hJ () mJ
                      sym => fsteps; tactic => exact hPackCertErr 8#64 _ (by framecalc)
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      fcall hMulHi; rename_i mul2 hMul2
                      fsteps_nogrp
                      fcall hSqrtHi; rename_i rHi hRHi
                      fsteps_nogrp
                      · tactic =>
                          have hrF : f64IsFinite rHi = true :=
                            (f64IsFinite_iff_expMask rHi).mpr (by assumption)
                          have ⟨hrNN, hSph⟩ := obbt_primal_sphere_rhi hVP hrF hRHi hMul2
                          have hpCutEq : sb0.poolPHiWs[st0.poolM.toNat - 1]'(by omega) =
                              sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64 :=
                            getElem_eq_getD sb0.poolPHiWs 0#64 (i := st0.poolM.toNat - 1)
                              (by omega) rfl
                          refine ⟨st0, sb0, fun _ => 0, hPtSelf, rfl, rfl, htc0,
                            hlc0, rfl, rfl, rfl, rfl, rfl, hsbWf, hmJ, hCn0, hrNN,
                            (fun h => by rw [hdu] at h; cases h), fun β _ hObj => ?_⟩
                          simp only [hdu, Bool.false_eq_true, ↓reduceIte]
                          rw [hpCutEq] at hSph; exact hSph β hObj
                      · tactic => exact hPackCertErr 5#64 _ (by framecalc)
              · let thPtr := certWPtr + pos2 * 8#64
                let thWs := (certWs.drop pos2.toNat).take P.n
                have hthL : thWs.length = P.n := by
                  simp only [thWs, List.length_take, List.length_drop]
                  simp only [hdu, ↓reduceIte] at hPosEndLe; omega
                have hThPtrEq : thPtr = certWPtr + BitVec.ofNat 64 (8 * pos2.toNat) :=
                  obbt_ptr_eq rfl (by rw [hcp2]; omega)
                have hThRo : ∀ mR, R mR → ∃ Rt, (array64 thPtr thWs ⋆ Rt) mR := by
                  intro mR hmR; obtain ⟨Rw, hRw⟩ := (hRo mR hmR).2.2
                  rw [hThPtrEq]; simp only [hdu, ↓reduceIte] at hPosEndLe
                  exact array64_slice_ro hRw hPosEndLe
                have hpCutF : f64IsFinite (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) = true :=
                  (hPoolFin (st0.poolM.toNat - 1) (by rw [hplM]; omega)).1
                obtain ⟨hsaAll0, hsm0⟩ := hNoShard (hDualNoSh hdu)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call
                      (vs := (probPtr, lam0Ptr, compPtr, thPtr, muBV, stPtr, ())) rfl
                      (hDualRad (probPtr, lam0Ptr, compPtr, thPtr, muBV, stPtr, ()) mJ _ X
                        ⟨ps, pb, P, lam0Ws, compWs, thWs, st0, sb0, R, hmJ,
                          fun mR hmR => ⟨(hRo mR hmR).1, (hRo mR hmR).2.1, hThRo mR hmR⟩,
                          hVal, hlamL, hcompL, hthL, hsbWf, hStrEq, hKLe, hM1, hMM, hplM,
                          hsp1, hmd1, hmdLe, htc0, hmuF, hmuNN, hCs, hCn0, hpCutF, hsaAll0, hsm0,
                          ⟨hVP, hlamFin⟩,
                          fun okD stD sbD mD hPtD hplD hspD htcD _ hlcD hmdD
                            hphD hpbD hsaD hsmD hwfD hmD hokD => ?_⟩)
                    cases okD
                    · sym => fsteps; tactic =>
                        exact hQ false pb stD sbD mD hPtD hplD hspD (htcD.trans htc0.symm)
                          hlcD hmdD rfl rfl rfl rfl rfl rfl hVal.hhiL (fun _ => rfl)
                          hphD hpbD hsaD hsmD hwfD hmD (fun h => nomatch h)
                    obtain ⟨hCnD, _, hrNND, _, hDotLoD, hSphD⟩ := hokD rfl
                    have hmDUnp : (cell64 (stPtr + 48#64) stD.cert.tmp_hi ⋆
                        Shield (L0C1ProbMem probPtr ps pb ⋆
                          obbtStepNoTmp stPtr stD stD.cert.err_code stD.curPos ⋆
                          cell64 (stPtr + 40#64) stD.cert.tmp_lo ⋆
                          array64 stD.pPoolPHi sbD.poolPHiWs ⋆
                          array64 stD.pPoolBeta sbD.poolBetaWs ⋆
                          array64 stD.pWork2n sbD.w2nWs ⋆ array64 stD.pColNormHi sbD.colNormHiWs ⋆
                          array (t := i8) stD.pColNormOk sbD.colNormOkBs ⋆
                          array (t := i8) stD.pStackAssign sbD.stackAssignBs ⋆
                          array64 stD.pStackMm sbD.stackMmWs ⋆
                          array (t := i8) stD.pTileAssign sbD.tileAssignBs ⋆
                          array64 stD.pTileTheta sbD.tileThetaWs ⋆
                          array64 stD.pTileF64 sbD.tileF64Ws ⋆ array64 stD.pTileU64 sbD.tileU64Ws ⋆
                          array64 stD.pTileClG sbD.tileClGWs ⋆
                          array64 stD.pTileMpMax sbD.tileMpMaxWs ⋆
                          array64 stD.pTileMpCnt sbD.tileMpCntWs ⋆
                          array64 stD.pCjBuf sbD.cjWs ⋆ array64 stD.pTmpBeta sbD.tmpBetaWs ⋆ R))
                        mD := by
                      unfold L0C1StateMem at hmD
                      rw [l0c1StMem_split_obbtStep, obbtStepCells_split_tmp] at hmD
                      unfold Shield; framecalc using hmD
                    sym => fsteps; tactic =>
                      exact ⟨stD, sbD, fun i => f64ValRat (thWs.getD i.val 0#64),
                        hPtD, hplD, hspD, htcD, hlcD.trans hlc0, hmdD, hphD, hpbD,
                        hsaD, hsmD, hwfD, hmD, hCnD, hrNND, fun _ => hDotLoD,
                        fun β hF hO => by simp only [hdu, ↓reduceIte]; exact hSphD β hF hO⟩

public theorem l0c1_step_obbt_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDualRad : Γ.Has "l0c1_obbt_dual_radius" l0c1ObbtDualRadiusSpec) :
    ∀ xs m Q X, l0c1StepObbtSpec xs m Q X →
      Func.wp Γ l0c1_step_obbt_body xs m Q X := by
  intro ⟨probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ⟨⟩⟩ m Q X
    ⟨ps, pb, P, lam0Ws, compWs, certWs, st0, sb0, R, hm, hRo, hVal, hlamL, hcompL,
      hclenEq, hclen58, hcpLe, hsbWf, hStrEq, hKLe, hM1, hMM, hplLe, hspLe, hmd1, hmdLe,
      hCs, hCn0, hPoolFin, hObbtHyp, ⟨hVP, hlamFin⟩, hQ⟩
  unfold Func.wp l0c1_step_obbt_body
  have hPp := hVal.hp; have hpM := hVal.hpM
  have hStrGeP : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  have hPtSelf := l0c1PtEq_refl st0
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolBeta sb0.poolBetaWs ⋆ array64 st0.pWork2n sb0.w2nWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hUnp : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
      obbtStepCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ RsbSh ⋆ R) m := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm
    rw [l0c1StMem_split_obbtStep] at hm
    dsimp only [RprobSh, RsbSh]; unfold Shield; framecalc using hm
  have hPackInit : ∀ (errC : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
        obbtStepCells stPtr st0 errC st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
        array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array64 st0.pTileClG sb0.tileClGWs ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m' := by
    intro errC m' hm'
    let cE := { st0.cert with err_code := errC }
    refine hQ false pb { st0 with cert := cE } sb0 m' hPtSelf rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl hVal.hhiL (fun _ => rfl) rfl rfl rfl rfl hsbWf ?_ (fun h => nomatch h)
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
    rw [← l0c1StMem_join_obbtStep stPtr st0 errC st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos]
    dsimp only [RprobSh, RsbSh] at hm'; unfold Shield at hm'; framecalc using hm'
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hSmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  have hSaGeP : P.p ≤ sb0.stackAssignBs.length := by
    rw [hSaL]; exact Nat.le_trans hStrGeP (Nat.le_mul_of_pos_left _ hmd1)
  have h2BV : (2#64 : BitVec 64).toNat = 2 := rfl
  have hcp2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2 := by
    rw [BitVec.toNat_add, h2BV, Nat.mod_eq_of_lt (by omega)]
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hErrRoot : J () m := by
        apply hJ () m
        sym => fsteps; tactic => exact hPackInit 8#64 _ (by framecalc)
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          have hObbt : l0c1HasObbt st0.flags = true := by
            unfold l0c1HasObbt l0c1FlagObbt; simp only [bne_iff_ne]; assumption
          have hsp1 : st0.sp = 1#64 := by assumption
          have htc0 : st0.tileCnt = 0#64 := by assumption
          have hlc0 : st0.leavesChecked = 0#64 := by assumption
          have hplM : st0.poolLen = st0.poolM := by assumption
          have hpos2Le : st0.curPos.toNat + 2 ≤ certWs.length := by omega
          obtain ⟨hObbtPtr, hLoAll0, hXAllNN⟩ := hObbtHyp hObbt
          have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
          have hShEq : ((st0.flags &&& 32) != 0) = l0c1HasShardInit st0.flags := rfl
          refine wp_join_same (ts := [i64])
            (fun _ => l0c1HasShardInit st0.flags = false →
              (∀ k : Fin P.p, sb0.stackAssignBs.getD k.val 0#8 = 0#8) ∧
              sb0.stackMmWs.getD 0 0#64 = 0#64)
            (fun _ _ hNoShard => by
              simp only [Blocks.get]; rw [hShEq]
              fsplit_wp (obbt_mode_wp hAddHi hSubHi hMulHi hDivHi hSqrtHi hDot hNorm
                hDualRad hRo hVal hlamL hcompL hclenEq hclen58 hsbWf hStrEq hKLe hM1 hMM hmd1 hmdLe
                hCs hCn0 hPoolFin hObbt hObbtPtr hLoAll0 hXAllNN hsp1 htc0 hlc0 hplM hNoShard
                hpos2Le hVP hlamFin hm hQ))
            (fun Jsh hJsh => ?_)
          sym =>
            fsteps_nogrp
            · -- `is_shard = true`: vacuously satisfies `l0c1HasShardInit st0.flags = false → ...`
              tactic =>
                intro hns
                have hnz : (st0.flags &&& 32#64) ≠ 0#64 := by assumption
                unfold l0c1HasShardInit l0c1FlagShardInit at hns
                simp only [bne_eq_false_iff_eq] at hns
                exact absurd hns hnz
            · -- `!is_shard`, `stack_mm[0] != 0`: reject
              tactic => exact hPackInit 8#64 _ (by framecalc)
            · -- `!is_shard`, `stack_mm[0] == 0`: check `∀ j < p, stack_assign[j] == 0`
              ftactic =>
                  have hsm0 : sb0.stackMmWs.getD 0 0#64 = 0#64 := by
                    rw [← getElem_eq_getD sb0.stackMmWs 0#64 (i := 0) (by omega) rfl]; assumption
                  refine wp_loop_inv (ts := [i64])
                    (fun (jBV, ()) mJ =>
                      mJ = m ∧ jBV.toNat ≤ P.p ∧
                      ∀ k : Fin P.p, k.val < jBV.toNat → sb0.stackAssignBs.getD k.val 0#8 = 0#8)
                    (fun (jBV, ()) _ => P.p - jBV.toNat)
                    (fun J1 hJ1 => by
                      sym => fsteps; tactic => exact ⟨rfl, by omega, fun _ h => by omega⟩)
                    (fun J1 (jBV, ()) mJ ⟨hmEq, hjLe, hsaSo⟩ ih1 => ?_)
                  subst hmEq
                  by_cases hjDone : P.p ≤ jBV.toNat
                  · have hsaAll0 : ∀ k : Fin P.p, sb0.stackAssignBs.getD k.val 0#8 = 0#8 :=
                      fun k => hsaSo k (by omega)
                    sym => fsteps; tactic => exact fun _ => ⟨hsaAll0, hsm0⟩
                  · have hjLt1 : jBV.toNat < P.p := by omega
                    have hj11 := bv64_add1_toNat jBV (by unfold l0c1MaxP at hpM; omega)
                    sym =>
                      fsteps_nogrp
                      · tactic => exact hPackInit 8#64 _ (by framecalc)
                      · tactic => rw [hj11]; omega
                      · tactic =>
                          have h0j : sb0.stackAssignBs.getD jBV.toNat 0#8 = 0#8 := by
                            rw [← getElem_eq_getD sb0.stackAssignBs 0#8 (i := jBV.toNat)
                              (by omega) rfl]
                            exact bv8_eq_of_setWidth32_eq (b := 0#8) (by assumption)
                          refine ⟨rfl, by rw [hj11]; omega, fun k hk => ?_⟩
                          rw [hj11] at hk
                          by_cases hkj : k.val = jBV.toNat
                          · rw [hkj]; exact h0j
                          · exact hsaSo k (by omega)

#assert_std3 l0c1_step_obbt_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepObbt
