/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ScreenTopCommon
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ScreenTopFin
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.TileColStepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ScreenTopHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.ScreenTopCol`: Column Loop WP for `l0c1_screen_top` (`<= std3`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopCol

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
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStepHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopCommon
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopFin
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem scr_col_ast_mp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {lam0Ptr compPtr certWPtr stPtr muB k1 fixLam0 conjHi jBV cj gBV gjHi : BitVec 64}
    {compDB : Bool} {Jb : Cont [f64]}
    {P : UnifiedProb} {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {ndTop : L0C1Node P.p} {θ : RVec P.n}
    {clgS mmaxS mcntS cjS : List (BitVec 64)}
    {Rast R : Mem 64 → Prop} {mA : Mem 64} {gF : Fin 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hpM : P.p ≤ l0c1MaxP) (hlam0L : lam0Ws.length = P.p)
    (hjLt : jBV.toNat < P.p) (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hgBV : gBV.toNat = gF.val)
    (hAstG : ndTop.raw ⟨jBV.toNat, hjLt⟩ = BitVec.ofNat 8 (3 + gF.val))
    (hNotF0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 1#8)
    (hmmNe : ndTop.mm ≠ 0#64)
    (hclgSL : clgS.length = l0c1TileB * P.p) (hmmaxSL : mmaxS.length = l0c1TileB * 64)
    (hmcntSL : mcntS.length = l0c1TileB * 64) (hcjSL : cjS.length = P.p)
    (hScanS : ScreenScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      ndTop θ (f64ValRat muB) jBV.toNat k1 fixLam0 conjHi clgS mmaxS mcntS cjS)
    (hcjF : f64IsFinite cj = true) (hgjF : f64IsFinite gjHi = true)
    (hgjGe : f64ValRat cj - f64ValRat (lam0Ws.getD jBV.toNat 0#64) ≤ f64ValRat gjHi)
    (hCjBound : ∀ z : Rat, loSat (P.lo ⟨jBV.toNat, hjLt⟩) z → hiSat (P.hi ⟨jBV.toNat, hjLt⟩) z →
      P.xtVec θ ⟨jBV.toNat, hjLt⟩ * z ≤ P.penCoord ⟨jBV.toNat, hjLt⟩ z + f64ValRat cj)
    (hmA : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
      cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
      array64 st0.pTileClG clgS ⋆ array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      Rast ⋆ R) mA)
    (hErrA : ∀ (errC : BitVec 64) (clg mmax mcnt : List (BitVec 64)) (m' : Mem 64),
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      (cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
        cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
        array64 st0.pTileClG clg ⋆ array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆
        Rast ⋆ R) m' → Q (false, ()) m')
    (hJb : ∀ (ch' : BitVec 64) (mN : Mem 64),
      (∃ clgN mmaxN mcntN : List (BitVec 64),
        (cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
          cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
          array64 st0.pTileClG clgN ⋆ array64 st0.pTileMpMax mmaxN ⋆ array64 st0.pTileMpCnt mcntN ⋆
          Rast ⋆ R) mN ∧
        clgN.length = l0c1TileB * P.p ∧ mmaxN.length = l0c1TileB * 64 ∧
          mcntN.length = l0c1TileB * 64 ∧
        ScreenScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
          (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
          ndTop θ (f64ValRat muB) (jBV.toNat +
            1) k1 fixLam0 ch' clgN mmaxN mcntN (cjS.set jBV.toNat cj)) →
      Jb (ch', ()) mN) :
    wp Γ Q X (scrColAstMpSub lam0Ptr stPtr muB compDB conjHi jBV cj (Jb, ()) gBV gjHi) mA := by
  unfold scrColAstMpSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k => if l0c1HasCompDist st0.flags then
    (compWs.getD k.val 0#64).toNat else 0
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hNe2 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 2#8 := by rw [hAstG]; exact (bv8_3_add_ne gF).2.2
  have hNe0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 0#8 := by rw [hAstG]; exact (bv8_3_add_ne gF).1
  have hmcnt64 : 64 ≤ mcntS.length := by rw [hmcntSL]; unfold l0c1TileB; omega
  have hmmax64 : 64 ≤ mmaxS.length := by rw [hmmaxSL]; unfold l0c1TileB; omega
  have hStoreInv : ∀ mM,
      (cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
        cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
        array64 st0.pTileClG clgS ⋆ array64 st0.pTileMpMax (mmaxS.set gF.val gjHi) ⋆
        array64 st0.pTileMpCnt mcntS ⋆ Rast ⋆ R) mM →
      (0 < (mcntS.getD gF.val 0#64).toNat →
        f64ValRat (mmaxS.getD gF.val 0#64) ≤ f64ValRat gjHi) →
      ∃ mmaxM : List (BitVec 64),
        (cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
          cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
          array64 st0.pTileClG clgS ⋆ array64 st0.pTileMpMax mmaxM ⋆ array64 st0.pTileMpCnt mcntS ⋆
          Rast ⋆ R) mM ∧
        mmaxM.length = l0c1TileB * 64 ∧
        (∀ g : Fin 64, g ≠ gF → mmaxM.getD g.val 0#64 = mmaxS.getD g.val 0#64) ∧
        f64IsFinite (mmaxM.getD gF.val 0#64) = true ∧
        f64ValRat cj - lam0 jF ≤ f64ValRat (mmaxM.getD gF.val 0#64) ∧
        (0 < (mcntS.getD gF.val 0#64).toNat →
          f64ValRat (mmaxS.getD gF.val 0#64) ≤ f64ValRat (mmaxM.getD gF.val 0#64)) := by
    intro mM hmM hMono
    refine ⟨mmaxS.set gF.val gjHi, hmM, by simp [hmmaxSL],
      (fun g hne => by
        rw [list_set_getD_eq _ _ _ _ _ (by unfold l0c1TileB at *; omega)]
        simp [show g.val ≠ gF.val from fun h => hne (Fin.ext h)]),
      (by rw [list_set_getD_eq _ _ _ _ _ (by unfold l0c1TileB at *; omega)]; simp [hgjF]),
      (by rw [list_set_getD_eq _ _ _ _ _ (by unfold l0c1TileB at *; omega)]
          simp only [↓reduceIte]; exact hgjGe),
      (fun hpos => by
        rw [list_set_getD_eq _ _ _ _ _ (by unfold l0c1TileB at *; omega)]
        simp only [↓reduceIte]; exact hMono hpos)⟩
  refine wp_join_group_eb (ts := [])
    (fun () mM =>
      ∃ mmaxM : List (BitVec 64),
        (cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
          cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
          array64 st0.pTileClG clgS ⋆ array64 st0.pTileMpMax mmaxM ⋆ array64 st0.pTileMpCnt mcntS ⋆
          Rast ⋆ R) mM ∧
        mmaxM.length = l0c1TileB * 64 ∧
        (∀ g : Fin 64, g ≠ gF → mmaxM.getD g.val 0#64 = mmaxS.getD g.val 0#64) ∧
        f64IsFinite (mmaxM.getD gF.val 0#64) = true ∧
        f64ValRat cj - lam0 jF ≤ f64ValRat (mmaxM.getD gF.val 0#64) ∧
        (0 < (mcntS.getD gF.val 0#64).toNat →
          f64ValRat (mmaxS.getD gF.val 0#64) ≤ f64ValRat (mmaxM.getD gF.val 0#64)))
    (fun Jm hJm => by
      refine wp_join_group_eb (ts := [])
        (fun () m1 => m1 = mA ∧
          (0 < (mcntS.getD gF.val 0#64).toNat →
            f64ValRat (mmaxS.getD gF.val 0#64) ≤ f64ValRat gjHi))
        (fun Js1 hJs1 => by
          sym =>
            fsteps_nogrp
            · tactic =>
                refine ⟨rfl, fun hpos => ?_⟩
                have h0 : mcntS[gBV.toNat]'(by omega) = 0#64 := by assumption
                rw [getElem_eq_getD mcntS 0#64 (by omega) rfl, hgBV] at h0
                rw [h0] at hpos; simp at hpos
            · tactic =>
                refine ⟨rfl, fun hpos => ?_⟩
                have hmF := ((hScanS.2.2.2.2 hmmNe gF).2 hpos).1
                have hgt : fcmpLeaf .gt .d gjHi (mmaxS[gBV.toNat]'(by omega)) = true := by
                  assumption
                rw [getElem_eq_getD mmaxS 0#64 (by omega) rfl, hgBV] at hgt
                exact Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hgjF hmF).mp hgt)
            · tactic =>
                have hpos : 0 < (mcntS.getD gF.val 0#64).toNat := by
                  rw [← hgBV, ← getElem_eq_getD mcntS 0#64 (by omega) rfl]
                  have hne : mcntS[gBV.toNat]'(by omega) ≠ 0#64 := by assumption
                  have : (mcntS[gBV.toNat]'(by omega)).toNat ≠ 0 := fun h =>
                    hne (BitVec.eq_of_toNat_eq h); omega
                have hmF := ((hScanS.2.2.2.2 hmmNe gF).2 hpos).1
                have hle : f64ValRat gjHi ≤ f64ValRat (mmaxS.getD gF.val 0#64) := by
                  refine Classical.byContradiction fun h => ?_
                  have hgt := (fcmpLeaf_eq_rat_gt hgjF hmF).mpr (by grind)
                  have hf : fcmpLeaf .gt .d gjHi (mmaxS[gBV.toNat]'(by omega)) = false := by
                    assumption
                  rw [getElem_eq_getD mmaxS 0#64 (by omega) rfl, hgBV] at hf
                  rw [hgt] at hf; cases hf
                exact ⟨mmaxS, hmA, hmmaxSL, fun _ _ => rfl, hmF, by grind, fun _ => Rat.le_refl⟩)
        (fun _ () _ ⟨rfl, hMono⟩ => by
          sym => fsteps_nogrp; tactic =>
            exact hStoreInv _ (by rw [← hgBV]; framecalc) hMono))
    (fun _ () mM ⟨mmaxM, hmM, hmmaxML, hmmaxOth, hmmaxGF, hmmaxGGe, hmmaxGMono⟩ => ?_)
  have hmcntLtP : (mcntS.getD gF.val 0#64).toNat ≤ P.p := by
    rw [(hScanS.2.2.2.2 hmmNe gF).1]; exact finCount_le_card _
  have hmcntInc : ((mcntS.getD gF.val 0#64) + 1#64).toNat = (mcntS.getD gF.val 0#64).toNat + 1 :=
    bv64_add1_toNat _ (by unfold l0c1MaxP at hpM; omega)
  let mcntM := mcntS.set gF.val (mcntS.getD gF.val 0#64 + 1#64)
  have hmcntML : mcntM.length = l0c1TileB * 64 := by simp [mcntM, hmcntSL]
  have hMpStep : ndTop.mm ≠ 0#64 → ∀ g : Fin 64,
      (mcntM.getD g.val 0#64).toNat = (mcntS.getD g.val 0#64).toNat + (if ndTop.raw ⟨jBV.toNat,
        hjLt⟩ == BitVec.ofNat 8 (3 + g.val) then 1 else 0) ∧
      (ndTop.raw ⟨jBV.toNat, hjLt⟩ = BitVec.ofNat 8 (3 + g.val) →
        f64IsFinite (mmaxM.getD g.val 0#64) = true ∧
        f64ValRat cj - lam0 ⟨jBV.toNat, hjLt⟩ ≤ f64ValRat (mmaxM.getD g.val 0#64) ∧
        (0 < (mcntS.getD g.val 0#64).toNat → f64ValRat (mmaxS.getD g.val 0#64) ≤
          f64ValRat (mmaxM.getD g.val 0#64))) ∧
      (ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ BitVec.ofNat 8 (3 + g.val) →
        mmaxM.getD g.val 0#64 = mmaxS.getD g.val 0#64) := by
    intro _ g
    dsimp only [mcntM]; rw [list_set_getD_eq _ _ _ _ _ (by unfold l0c1TileB at *; omega)]
    by_cases hgg : g = gF
    · subst hgg; simp only [↓reduceIte]
      refine ⟨by rw [hAstG]; simp only [beq_self_eq_true, ↓reduceIte, hmcntInc],
        fun _ => ⟨hmmaxGF, hmmaxGGe, hmmaxGMono⟩, fun h => absurd hAstG h⟩
    · have hneV : g.val ≠ gF.val := fun h => hgg (Fin.ext h)
      have hneT : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ BitVec.ofNat 8 (3 + g.val) := by
        rw [hAstG]; intro heq; have h1 := congrArg BitVec.toNat heq;
        simp only [BitVec.toNat_ofNat] at h1
        exact hgg (Fin.ext (by omega))
      simp [hneV, hneT]
      exact hmmaxOth g hgg
  have hmcntMEq : mcntM = mcntS.set gBV.toNat (mcntS[gBV.toNat]'(by omega) + 1#64) := by
    dsimp only [mcntM]; rw [← hgBV, getElem_eq_getD mcntS 0#64 (by omega) rfl]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group_eb (ts := [f64])
        (fun (ch', ()) mN =>
          ∃ clgN mmaxN mcntN : List (BitVec 64),
            (cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
              cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
              array64 st0.pTileClG clgN ⋆ array64 st0.pTileMpMax mmaxN ⋆
                array64 st0.pTileMpCnt mcntN ⋆
              Rast ⋆ R) mN ∧
            clgN.length = l0c1TileB * P.p ∧ mmaxN.length = l0c1TileB * 64 ∧
              mcntN.length = l0c1TileB * 64 ∧
            ScreenScanInv P lam0 st0.flags st0.nComps.toNat compId ndTop θ (f64ValRat muB)
              (jBV.toNat + 1) k1 fixLam0 ch' clgN mmaxN mcntN (cjS.set jBV.toNat cj))
        (fun Jc hJc => ?_)
        (fun _ (ch', ()) mN h => hJb ch' mN h)
      sym =>
        fsteps_nogrp
        · -- `comp_d` (`true` branch of `jnz compDB`): skip `conj_hi`!
          tactic =>
            have hcdT : l0c1HasCompDist st0.flags = true := by rw [← hCompDEq]; assumption
            have hMode := hScanS.2.2.2.1; rw [ite_eq_left hcdT] at hMode
            refine ⟨clgS, mmaxM, mcntM, by rw [hmcntMEq]; framecalc, hclgSL, hmmaxML, hmcntML, ?_⟩
            refine screenScanInv_step_active hjLt hcjSL hcjF hCjBound hScanS
              (by
                simp [hNe2]) (fun hF => by simp [hNe2]; exact ⟨hF,
                by rw [Rat.add_zero]; exact Rat.le_refl⟩)
              (by
                rw [ite_eq_left hcdT]
                exact ⟨fun hF => by simp [hNe2]; exact ⟨hF,
                  by rw [Rat.add_zero]; exact Rat.le_refl⟩,
                  fun c hc => ⟨(hMode.2 c hc).1, Rat.le_refl, fun _ h0 => absurd h0 hNe0⟩⟩)
              hMpStep
        · -- `!comp_d`: `dh = sub_hi(cj, add_lo(lam0[j], mu))`
          ftactic =>
            refine wp_with_ro_lam0 (P := cell64 (stPtr + 32#64) st0.cert.err_code ⋆
              cell64 (stPtr + 144#64) st0.pTileClG ⋆
              cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
              array64 st0.pTileClG clgS ⋆ array64 st0.pTileMpMax mmaxM ⋆
                array64 st0.pTileMpCnt mcntM ⋆ Rast)
              (by rw [hmcntMEq]; framecalc) hRo fun ⟨RlM, hRlM⟩ => ?_
            sym =>
              fsteps_nogrp
              fcall hAddLo; rename_i lmLo hLmLo
              fcall hSubHi; rename_i dh hDh
              fsteps
              · -- `is_finite(dh) && dh > 0.0`!
                fcall hAddHi; rename_i chN hChN; fsteps; tactic =>
                  have hcdF : l0c1HasCompDist st0.flags = false := by rw [← hCompDEq]; assumption
                  have hdhF : f64IsFinite dh = true :=
                    (f64IsFinite_iff_expMask dh).mpr (by assumption)
                  have hdhPos : 0 < f64ValRat dh := (fcmpLeaf_gt_zero_iff hdhF).mp (by assumption)
                  obtain ⟨_, hlmF, hdhGe⟩ := hDh hdhF
                  obtain ⟨_, _, hlmLe⟩ := hLmLo hlmF
                  rw [getElem_eq_getD lam0Ws 0#64 (by omega) rfl] at hlmLe
                  refine ⟨clgS, mmaxM, mcntM, by rw [hmcntMEq]; framecalc, hclgSL, hmmaxML, hmcntML,
                    ?_⟩
                  refine screenScanInv_step_active hjLt hcjSL hcjF hCjBound hScanS
                    (by simp [hNe2]) (fun hF =>
                      by simp [hNe2]; exact ⟨hF, by rw [Rat.add_zero]; exact Rat.le_refl⟩)
                    (by
                      rw [ite_eq_right (by rw [hcdF]; decide)]; intro hF
                      simp [hNotF0, hNe2]; obtain ⟨hCh0, _, hAdd⟩ := hChN hF
                      exact ⟨hCh0, rat_add_max_le hlmLe hdhGe (Rat.le_of_lt hdhPos) hAdd⟩)
                    hMpStep
              · -- `is_finite(dh) && !(dh > 0.0)`!
                tactic =>
                  have hcdF : l0c1HasCompDist st0.flags = false := by rw [← hCompDEq]; assumption
                  have hdhF : f64IsFinite dh = true :=
                    (f64IsFinite_iff_expMask dh).mpr (by assumption)
                  obtain ⟨_, hlmF, hdhGe⟩ := hDh hdhF
                  obtain ⟨_, _, hlmLe⟩ := hLmLo hlmF
                  rw [getElem_eq_getD lam0Ws 0#64 (by omega) rfl] at hlmLe
                  have hdhLe0 : f64ValRat dh ≤ 0 := by
                    refine Classical.byContradiction fun h => ?_
                    have hgt := (fcmpLeaf_gt_zero_iff hdhF).mpr (by grind)
                    have hf : fcmpLeaf .gt .d dh 0#64 = false := by
                      first | assumption | (change fcmpLeaf .gt .d dh 0 = false; assumption)
                    rw [hgt] at hf; cases hf
                  refine ⟨clgS, mmaxM, mcntM, by rw [hmcntMEq]; framecalc, hclgSL, hmmaxML, hmcntML,
                    ?_⟩
                  refine screenScanInv_step_active hjLt hcjSL hcjF hCjBound hScanS
                    (by simp [hNe2]) (fun hF =>
                      by simp [hNe2]; exact ⟨hF, by rw [Rat.add_zero]; exact Rat.le_refl⟩)
                    (by
                      rw [ite_eq_right (by rw [hcdF]; decide)]; intro hF
                      simp [hNotF0, hNe2]
                      exact ⟨hF, rat_add_max_le_self hlmLe hdhGe hdhLe0⟩)
                    hMpStep
              · -- `!is_finite(dh)` (`jnzF`): error 5!
                tactic =>
                  exact hErrA 5#64 clgS mmaxM mcntM _ hclgSL hmmaxML hmcntML
                    (by rw [hmcntMEq]; framecalc)

private theorem scr_col_ast_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {lam0Ptr compPtr certWPtr stPtr muB k1 fixLam0 conjHi jBV cj : BitVec 64}
    {astB : BitVec 8} {compDB : Bool} {J : Cont [i64, f64, f64]}
    {P : UnifiedProb} {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {ndTop : L0C1Node P.p} {θ : RVec P.n}
    {clgS mmaxS mcntS cjS : List (BitVec 64)}
    {Rast R : Mem 64 → Prop} {mA : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hpM : P.p ≤ l0c1MaxP) (hlam0L : lam0Ws.length = P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hjLt : jBV.toNat < P.p) (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hAstEq : astB = ndTop.raw ⟨jBV.toNat, hjLt⟩)
    (hNotF0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 1#8)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hwfTop : L0C1NodeWf st0.flags
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) ndTop)
    (hclgSL : clgS.length = l0c1TileB * P.p) (hmmaxSL : mmaxS.length = l0c1TileB * 64)
    (hmcntSL : mcntS.length = l0c1TileB * 64) (hcjSL : cjS.length = P.p)
    (hScanS : ScreenScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      ndTop θ (f64ValRat muB) jBV.toNat k1 fixLam0 conjHi clgS mmaxS mcntS cjS)
    (hcjF : f64IsFinite cj = true)
    (hCjBound : ∀ z : Rat, loSat (P.lo ⟨jBV.toNat, hjLt⟩) z → hiSat (P.hi ⟨jBV.toNat, hjLt⟩) z →
      P.xtVec θ ⟨jBV.toNat, hjLt⟩ * z ≤ P.penCoord ⟨jBV.toNat, hjLt⟩ z + f64ValRat cj)
    (hmA : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
      cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
      array64 st0.pTileClG clgS ⋆ array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      Rast ⋆ R) mA)
    (hErrA : ∀ (errC : BitVec 64) (clg mmax mcnt : List (BitVec 64)) (m' : Mem 64),
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      (cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
        cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
        array64 st0.pTileClG clg ⋆ array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆
        Rast ⋆ R) m' → Q (false, ()) m')
    (hJStep : (∀ (k1' fl' ch' : BitVec 64) (clgN mmaxN mcntN : List (BitVec 64)) (mN : Mem 64),
      (cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
        cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
        array64 st0.pTileClG clgN ⋆ array64 st0.pTileMpMax mmaxN ⋆ array64 st0.pTileMpCnt mcntN ⋆
        Rast ⋆ R) mN →
      clgN.length = l0c1TileB * P.p → mmaxN.length = l0c1TileB * 64 →
        mcntN.length = l0c1TileB * 64 →
      ScreenScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        ndTop θ (f64ValRat muB) (jBV.toNat + 1) k1' fl' ch' clgN mmaxN mcntN (cjS.set jBV.toNat cj)
          →
      J (k1', fl', ch', ()) mN) ∧ True) :
    wp Γ Q X (scrColAstSub lam0Ptr compPtr stPtr muB compDB k1 fixLam0 conjHi jBV astB (J,
      ()) cj) mA := by
  unfold scrColAstSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k => if l0c1HasCompDist st0.flags then
    (compWs.getD k.val 0#64).toNat else 0
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hk1Inc : (k1 + 1#64).toNat = k1.toNat + 1 := by
    have hle : k1.toNat ≤ P.p := by rw [hScanS.1]; exact finCount_le_card _
    exact bv64_add1_toNat k1 (by unfold l0c1MaxP at hpM; omega)
  have hRoA := certRo_lift (m := mA)
    (P := cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
      cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
      array64 st0.pTileClG clgS ⋆ array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
        Rast)
    (by exact sep_cast hmA (by ac_rfl)) hRo
  obtain ⟨⟨RlD, hRlD⟩, hCompD, _⟩ := hRoA
  refine wp_join_group_eb (ts := [i64, f64, f64])
    (fun (k1', fl', ch', ()) mN =>
      ∃ clgN mmaxN mcntN : List (BitVec 64),
        (cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
          cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
          array64 st0.pTileClG clgN ⋆ array64 st0.pTileMpMax mmaxN ⋆ array64 st0.pTileMpCnt mcntN ⋆
          Rast ⋆ R) mN ∧
        clgN.length = l0c1TileB * P.p ∧ mmaxN.length = l0c1TileB * 64 ∧
          mcntN.length = l0c1TileB * 64 ∧
        ScreenScanInv P lam0 st0.flags st0.nComps.toNat compId ndTop θ (f64ValRat muB)
          (jBV.toNat + 1) k1' fl' ch' clgN mmaxN mcntN (cjS.set jBV.toNat cj))
    (fun Ja hJa => ?_)
    (fun _ (k1', fl', ch', ()) mN ⟨clgN, mmaxN, mcntN, hmN, h1, h2, h3, hSc⟩ =>
      hJStep.1 k1' fl' ch' clgN mmaxN mcntN mN hmN h1 h2 h3 hSc)
  sym =>
    fsteps_nogrp
    · -- `ast == 2` (`FIXED1`): `k1++`, `fix_lam0 += lam0[j]`, `conj_hi += cj`!
      fcall hAddLo; rename_i flN hFlN
      fsteps_nogrp
      fcall hAddHi; rename_i chN hChN
      fsteps_nogrp; tactic =>
        have hf1 : ndTop.raw ⟨jBV.toNat, hjLt⟩ = 2#8 := by
          rw [← hAstEq]; exact bv8_eq_of_setWidth32_eq (b := 2#8) (by assumption)
        refine ⟨clgS, mmaxS, mcntS, hmA, hclgSL, hmmaxSL, hmcntSL, ?_⟩
        refine screenScanInv_step_active hjLt hcjSL hcjF hCjBound hScanS
          (by simp [hf1, hk1Inc])
          (fun hF => by
            obtain ⟨hFl0, _, hAdd⟩ := hFlN hF
            rw [getElem_eq_getD lam0Ws 0#64 (by omega) rfl] at hAdd
            simp [hf1]; exact ⟨hFl0, hAdd⟩)
          (by
            by_cases hcd : l0c1HasCompDist st0.flags = true
            · have hMode := hScanS.2.2.2.1; rw [ite_eq_left hcd] at hMode; rw [ite_eq_left hcd]
              refine ⟨(fun hF => by
                obtain ⟨hCh0, _, hAdd⟩ := hChN hF; simp [hf1]; exact ⟨hCh0, hAdd⟩),
                fun c hc => ⟨(hMode.2 c hc).1, Rat.le_refl,
                  fun _ h0 => absurd (hf1.symm.trans h0) (by decide)⟩⟩
            · rw [ite_eq_right hcd]; intro hF
              obtain ⟨hCh0, _, hAdd⟩ := hChN hF; simp [hf1]; exact ⟨hCh0, hAdd⟩)
          (fun _ g => ⟨by simp [hf1, (bv8_3_add_ne g).2.2.symm], fun h =>
            absurd (hf1.symm.trans h) (bv8_3_add_ne g).2.2.symm, fun _ => rfl⟩)
    · -- `ast != 2`: join `ch'` after `ast >= 3` vs `ast == 0`!
      ftactic =>
        refine wp_join_group_eb (ts := [f64])
          (fun (ch', ()) mN =>
            ∃ clgN mmaxN mcntN : List (BitVec 64),
              (cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
                cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                array64 st0.pTileClG clgN ⋆ array64 st0.pTileMpMax mmaxN ⋆
                  array64 st0.pTileMpCnt mcntN ⋆
                Rast ⋆ R) mN ∧
              clgN.length = l0c1TileB * P.p ∧ mmaxN.length = l0c1TileB * 64 ∧
                mcntN.length = l0c1TileB * 64 ∧
              ScreenScanInv P lam0 st0.flags st0.nComps.toNat compId ndTop θ (f64ValRat muB)
                (jBV.toNat + 1) k1 fixLam0 ch' clgN mmaxN mcntN (cjS.set jBV.toNat cj))
          (fun Jb hJb => ?_)
          (fun _ (ch', ()) mN h => by sym => fsteps_nogrp; tactic => exact h)
        sym =>
          fsteps_nogrp
          · -- `ast >= 3 && g >= 64`: error 8!
            tactic => exact hErrA 8#64 clgS mmaxS mcntS _ hclgSL hmmaxSL hmcntSL (by framecalc)
          · -- `ast >= 3 && g < 64`: `gj_hi = f64_sub_hi(cj, lam0[j])`!
            fcall hSubHi; rename_i gjHi hGjHi
            fsteps_nogrp
            · -- `is_finite(gj_hi)` (`jnzT`)!
              ftactic =>
                have hgjF : f64IsFinite gjHi = true :=
                  (f64IsFinite_iff_expMask gjHi).mpr (by assumption)
                have hgjGe : f64ValRat cj - lam0 jF ≤ f64ValRat gjHi := by
                  have h := (hGjHi hgjF).2.2
                  rwa [getElem_eq_getD lam0Ws 0#64 (by omega) rfl] at h
                have hsGe3 : 3 ≤ (ndTop.raw jF).toNat := by rw [← hAstEq]; omega
                have hgLt64 : (ndTop.raw jF).toNat - 3 < 64 := by
                  rw [← hAstEq]; omega
                let gF : Fin 64 := ⟨(ndTop.raw jF).toNat - 3, hgLt64⟩
                have hgIdx : gF.val = astB.toNat - 3 := by dsimp only [gF, jF]; rw [hAstEq]
                have hAstG : ndTop.raw ⟨jBV.toNat, hjLt⟩ = BitVec.ofNat 8 (3 + gF.val) := by
                  apply BitVec.eq_of_toNat_eq; dsimp only [gF, jF] at hsGe3 ⊢; simp; omega
                have hNe2 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 2#8 := by
                  rw [hAstG]; exact (bv8_3_add_ne gF).2.2
                have hNe0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 0#8 := by
                  rw [hAstG]; exact (bv8_3_add_ne gF).1
                have hmmNe : ndTop.mm ≠ 0#64 := by
                  rcases hwfTop.1 jF with h0 | h1 | h2 | ⟨g', _, hbt⟩
                  · exact absurd h0 hNe0
                  · exact absurd h1 hNotF0
                  · exact absurd h2 hNe2
                  · intro hz; rw [hz] at hbt; simp at hbt
                have hgBV : (BitVec.setWidth 64 (BitVec.setWidth 32 astB - 3#32)).toNat = gF.val :=
                  by
                  rw [hgIdx]
                  have ha3 : 3 ≤ astB.toNat := by rw [hAstEq]; exact hsGe3
                  have ha256 := astB.isLt
                  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub,
                    Nat.mod_eq_of_lt (Nat.lt_trans ha256 (by decide : 2 ^ 8 < 2 ^ 32))]
                  have h3 : (3#32 : BitVec 32).toNat = 3 := rfl
                  rw [h3]; omega
                exact scr_col_ast_mp_wp hAddLo hAddHi hSubHi hRo hpM hlam0L hjLt hCompDEq hgBV hAstG
                  hNotF0 hmmNe hclgSL hmmaxSL hmcntSL hcjSL hScanS hcjF hgjF hgjGe hCjBound hmA
                    hErrA
                  (fun ch' mN h => hJb (ch', ()) mN h)
            · -- `!is_finite(gj_hi)` (`jnzF`): error 5!
              tactic => exact hErrA 5#64 clgS mmaxS mcntS _ hclgSL hmmaxSL hmcntSL (by framecalc)
          · -- `ast == 0` (`UNDEC`): `dh = sub_hi(cj, add_lo(lam0[j], mu))`!
            fcall hAddLo; rename_i lmLo hLmLo
            fcall hSubHi; rename_i dh hDh
            fsteps_nogrp
            · -- `is_finite(dh)` (`jnzT`)!
              ftactic =>
                have hdhF : f64IsFinite dh = true :=
                  (f64IsFinite_iff_expMask dh).mpr (by assumption)
                obtain ⟨_, hlmF, hdhGe⟩ := hDh hdhF
                obtain ⟨_, _, hlmLe⟩ := hLmLo hlmF
                rw [getElem_eq_getD lam0Ws 0#64 (by omega) rfl] at hlmLe
                have hAst0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ = 0#8 := by
                  have hne2 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 2#8 := by
                    rw [← hAstEq]; exact bv8_ne_of_setWidth32_ne (b := 2#8) (by assumption)
                  have hlt3 : (ndTop.raw ⟨jBV.toNat, hjLt⟩).toNat < 3 := by rw [← hAstEq]; omega
                  apply BitVec.eq_of_toNat_eq
                  have h1 : (ndTop.raw ⟨jBV.toNat, hjLt⟩).toNat ≠ 1 := fun h =>
                    hNotF0 (BitVec.eq_of_toNat_eq h)
                  have h2 : (ndTop.raw ⟨jBV.toNat, hjLt⟩).toNat ≠ 2 := fun h =>
                    hne2 (BitVec.eq_of_toNat_eq h)
                  have h0 : (0#8 : BitVec 8).toNat = 0 := rfl; omega
                have hMpU : ndTop.mm ≠ 0#64 → ∀ g : Fin 64,
                    (mcntS.getD g.val 0#64).toNat = (mcntS.getD g.val 0#64).toNat +
                      (if ndTop.raw ⟨jBV.toNat, hjLt⟩ == BitVec.ofNat 8 (3 + g.val) then 1 else 0) ∧
                    (ndTop.raw ⟨jBV.toNat, hjLt⟩ = BitVec.ofNat 8 (3 + g.val) → False) ∧
                    (ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ BitVec.ofNat 8 (3 + g.val) →
                      mmaxS.getD g.val 0#64 = mmaxS.getD g.val 0#64) :=
                  fun _ g => ⟨by simp [hAst0, (bv8_3_add_ne g).1.symm], fun h =>
                    absurd (hAst0.symm.trans h) (bv8_3_add_ne g).1.symm, fun _ => rfl⟩
                refine wp_join_group_eb (ts := [f64])
                  (fun (ch', ()) mN =>
                    ∃ clgN mmaxN mcntN : List (BitVec 64),
                      (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                        cell64 (stPtr + 144#64) st0.pTileClG ⋆
                        cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
                          cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                        array64 st0.pTileClG clgN ⋆ array64 st0.pTileMpMax mmaxN ⋆
                          array64 st0.pTileMpCnt mcntN ⋆
                        Rast ⋆ R) mN ∧
                      clgN.length = l0c1TileB * P.p ∧ mmaxN.length = l0c1TileB * 64 ∧
                        mcntN.length = l0c1TileB * 64 ∧
                      ScreenScanInv P lam0 st0.flags st0.nComps.toNat compId ndTop θ (f64ValRat muB)
                        (jBV.toNat + 1) k1 fixLam0 ch' clgN mmaxN mcntN (cjS.set jBV.toNat cj))
                  (fun Jd hJd => ?_)
                  (fun _ (ch', ()) mN h => by sym => fsteps_nogrp; tactic => exact h)
                sym =>
                  fsteps_nogrp
                  · -- `dh > 0.0`!
                    ftactic =>
                      have hdhPos : 0 < f64ValRat dh :=
                        (fcmpLeaf_gt_zero_iff hdhF).mp (by assumption)
                      by_cases hcdB : l0c1HasCompDist st0.flags = true
                      · obtain ⟨RcD, hRcD⟩ := hCompD hcdB
                        have hcompL' := hcompL hcdB
                        have hcdBT : compDB = true := by rw [hCompDEq, hcdB]
                        have hVcd := hValid.2.2.2.2; rw [ite_eq_left hcdB] at hVcd
                        have hcidLt : compId jF < st0.nComps.toNat := hVcd.2.2 jF
                        have hcidEq : (compWs.getD jBV.toNat 0#64).toNat = compId jF := by
                          dsimp only [compId]; rw [ite_eq_left hcdB]
                        have hcidLen : (compWs[jBV.toNat]'(by omega)).toNat < clgS.length := by
                          rw [getElem_eq_getD compWs 0#64 (by omega) rfl, hcidEq, hclgSL];
                          unfold l0c1TileB; omega
                        have hMode := hScanS.2.2.2.1; rw [ite_eq_left hcdB] at hMode
                        sym =>
                          fsteps
                          · tactic =>
                              let clgN := clgS.set (compId jF) dh
                              refine ⟨clgN, mmaxS, mcntS, by dsimp only [clgN]; rw [← hcidEq,
                                ← getElem_eq_getD compWs 0#64 (by omega) rfl]; framecalc,
                                by simp [clgN, hclgSL], hmmaxSL, hmcntSL, ?_⟩
                              refine screenScanInv_step_active hjLt hcjSL hcjF hCjBound hScanS
                                (by
                                  simp [hAst0]) (fun hF => by simp [hAst0]; exact ⟨hF,
                                  by rw [Rat.add_zero]; exact Rat.le_refl⟩)
                                (by
                                  rw [ite_eq_left hcdB]
                                  refine ⟨fun hF => by simp [hAst0]; exact ⟨hF,
                                    by rw [Rat.add_zero]; exact Rat.le_refl⟩, fun c hc => ?_⟩
                                  dsimp only [clgN];
                                  rw [list_set_getD_eq _ _ _ _ _ (by unfold l0c1TileB at *; omega)]
                                  by_cases hcc : c = compId jF
                                  · subst hcc; simp only [↓reduceIte]
                                    have hcgF := (hMode.2 (compId jF) hcidLt).1
                                    have hgt2 : fcmpLeaf .gt .d dh (clgS[(compWs[jBV.toNat]'(by
                                      omega)).toNat]'hcidLen) = true := by assumption
                                    rw [getElem_eq_getD clgS 0#64 hcidLen rfl,
                                      getElem_eq_getD compWs 0#64 (by omega) rfl, hcidEq] at hgt2
                                    have hgtC := (fcmpLeaf_eq_rat_gt hdhF hcgF).mp hgt2
                                    exact ⟨hdhF, Rat.le_of_lt hgtC, fun _ _ => by grind⟩
                                  · simp only [hcc, ↓reduceIte]
                                    exact ⟨(hMode.2 c hc).1, Rat.le_refl, fun hcj _ =>
                                      absurd hcj.symm hcc⟩)
                                (fun hmm g => ⟨(hMpU hmm g).1, fun h =>
                                  False.elim ((hMpU hmm g).2.1 h), (hMpU hmm g).2.2⟩)
                          · tactic =>
                              have hcgF := (hMode.2 (compId jF) hcidLt).1
                              have hdhLe : f64ValRat dh ≤ f64ValRat (clgS.getD (compId jF) 0#64) :=
                                by
                                refine Classical.byContradiction fun h => ?_
                                have hgt2 := (fcmpLeaf_eq_rat_gt hdhF hcgF).mpr (by grind)
                                have hf : fcmpLeaf .gt .d dh (clgS[(compWs[jBV.toNat]'(by
                                  omega)).toNat]'hcidLen) = false := by assumption
                                rw [getElem_eq_getD clgS 0#64 hcidLen rfl,
                                  getElem_eq_getD compWs 0#64 (by omega) rfl, hcidEq] at hf
                                rw [hgt2] at hf; cases hf
                              refine ⟨clgS, mmaxS, mcntS, hmA, hclgSL, hmmaxSL, hmcntSL, ?_⟩
                              refine screenScanInv_step_active hjLt hcjSL hcjF hCjBound hScanS
                                (by
                                  simp [hAst0]) (fun hF => by simp [hAst0]; exact ⟨hF,
                                  by rw [Rat.add_zero]; exact Rat.le_refl⟩)
                                (by
                                  rw [ite_eq_left hcdB]
                                  exact ⟨fun hF => by simp [hAst0]; exact ⟨hF,
                                    by rw [Rat.add_zero]; exact Rat.le_refl⟩,
                                    fun c hc => ⟨(hMode.2 c hc).1, Rat.le_refl, fun hcj _ => by
                                      subst hcj; grind⟩⟩)
                                (fun hmm g => ⟨(hMpU hmm g).1, fun h =>
                                  False.elim ((hMpU hmm g).2.1 h), (hMpU hmm g).2.2⟩)
                      · have hcdBF : compDB = false := by
                          rw [hCompDEq]; exact Bool.eq_false_iff.mpr hcdB
                        sym =>
                          fsteps
                          fcall hAddHi; rename_i chN hChN; fsteps; tactic =>
                            refine ⟨clgS, mmaxS, mcntS, hmA, hclgSL, hmmaxSL, hmcntSL, ?_⟩
                            refine screenScanInv_step_active hjLt hcjSL hcjF hCjBound hScanS
                              (by
                                simp [hAst0]) (fun hF => by simp [hAst0]; exact ⟨hF,
                                by rw [Rat.add_zero]; exact Rat.le_refl⟩)
                              (by
                                rw [ite_eq_right hcdB]; intro hF; simp [hAst0]
                                obtain ⟨hCh0, _, hAdd⟩ := hChN hF
                                exact ⟨hCh0, rat_add_max_le hlmLe hdhGe (Rat.le_of_lt hdhPos) hAdd⟩)
                              (fun hmm g => ⟨(hMpU hmm g).1, fun h =>
                                False.elim ((hMpU hmm g).2.1 h), (hMpU hmm g).2.2⟩)
                  · -- `!(dh > 0.0)`: keep `clgS` & `conjHi`!
                    tactic =>
                      have hdhLe0 : f64ValRat dh ≤ 0 := by
                        refine Classical.byContradiction fun h => ?_
                        have hgt := (fcmpLeaf_gt_zero_iff hdhF).mpr (by grind)
                        have hf : fcmpLeaf .gt .d dh 0#64 = false := by
                          first | assumption | (change fcmpLeaf .gt .d dh 0 = false; assumption)
                        rw [hgt] at hf; cases hf
                      refine ⟨clgS, mmaxS, mcntS, hmA, hclgSL, hmmaxSL, hmcntSL, ?_⟩
                      refine screenScanInv_step_active hjLt hcjSL hcjF hCjBound hScanS
                        (by simp [hAst0]) (fun hF =>
                          by simp [hAst0]; exact ⟨hF, by rw [Rat.add_zero]; exact Rat.le_refl⟩)
                        (by
                          by_cases hcd : l0c1HasCompDist st0.flags = true
                          · have hMode := hScanS.2.2.2.1; rw [ite_eq_left hcd] at hMode;
                            rw [ite_eq_left hcd]
                            exact ⟨fun hF => by simp [hAst0]; exact ⟨hF,
                              by rw [Rat.add_zero]; exact Rat.le_refl⟩,
                              fun c hc => ⟨(hMode.2 c hc).1, Rat.le_refl,
                                fun _ _ => by have := (hMode.2 c hc).2.1; grind⟩⟩
                          · rw [ite_eq_right hcd]; intro hF; simp [hAst0]
                            exact ⟨hF, rat_add_max_le_self hlmLe hdhGe hdhLe0⟩)
                        (fun _ g => ⟨by simp [hAst0, (bv8_3_add_ne g).1.symm], fun h =>
                          absurd (hAst0.symm.trans h) (bv8_3_add_ne g).1.symm, fun _ => rfl⟩)
            · -- `!is_finite(dh)` (`jnzF`): error 5!
              tactic => exact hErrA 5#64 clgS mmaxS mcntS _ hclgSL hmmaxSL hmcntSL (by framecalc)

private theorem scr_col_body_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    {probPtr lam0Ptr compPtr certWPtr stPtr topPtr thPtr muB ctHi tauHi tloN thiN k1 fixLam0 conjHi
      jBV : BitVec 64}
    {astB : BitVec 8} {compDB : Bool} {J : Cont [i64, f64, f64]}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs thSlice : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {ndTop : L0C1Node P.p}
    {cnHiN clgS mmaxS mcntS cjS : List (BitVec 64)} {cnOkN topInit : List (BitVec 8)}
    {R RprobSh RsbSh RsaRest : Mem 64 → Prop} {mN : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPn : ps.n.toNat = P.n) (hn1 : 1 ≤ P.n) (hnM : P.n ≤ bwenMaxDim) (hpM : P.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hjLt : jBV.toNat < P.p) (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hAstEq : astB = ndTop.raw ⟨jBV.toNat, hjLt⟩) (hNotF0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 1#8)
    (hThSlice : thSlice.length = P.n ∧
      ∃ Rth, array64 certWPtr certWs = (array64 thPtr thSlice ⋆ Rth))
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hwfTop : L0C1NodeWf st0.flags
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) ndTop)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (htauNN : 0 ≤ f64ValRat tauHi)
    (htauNorm : normSq (fun i : Fin P.n => f64ValRat (thSlice.getD i.val 0#64)) ≤
      ratSq (f64ValRat tauHi))
    (hctLe : f64ValRat st0.nCoeffHi * f64ValRat tauHi ≤ f64ValRat ctHi)
    (hcnHiNL : cnHiN.length = P.p) (hcnOkNL : cnOkN.length = bwenAlign8 P.p)
    (htopL : topInit.length = bwenAlign8 P.p)
    (hclgSL : clgS.length = l0c1TileB * P.p) (hmmaxSL : mmaxS.length = l0c1TileB * 64)
    (hmcntSL : mcntS.length = l0c1TileB * 64) (hcjSL : cjS.length = P.p)
    (hCnN : ColNormCacheOk P pb cnHiN cnOkN) (hOkJ : cnOkN.getD jBV.toNat 0#8 ≠ 0#8)
    (hScanS : ScreenScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      ndTop (fun i : Fin P.n => f64ValRat (thSlice.getD i.val 0#64)) (f64ValRat muB)
      jBV.toNat k1 fixLam0 conjHi clgS mmaxS mcntS cjS)
    (hmN : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code tloN thiN st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiN ⋆
      array (t := i8) st0.pColNormOk cnOkN ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
      array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) mN)
    (hPackProb : ∀ m0,
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh) m0 ↔
      L0C1ProbMem probPtr ps pb m0)
    (hErrRow : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk top' : List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → top'.length = bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆
        array (t := i8) topPtr top' ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' → Q (false, ()) m')
    (hJStep : ∀ (k1' fl' ch' : BitVec 64) (tlo' thi' : BitVec 64)
      (cnHi' : List (BitVec 64)) (cnOk' : List (BitVec 8))
      (clg' mmax' mcnt' cj' : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 st0.cert.err_code tlo' thi' st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi' ⋆
        array (t := i8) st0.pColNormOk cnOk' ⋆
        array (t := i8) topPtr topInit ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg' ⋆
        array64 st0.pTileMpMax mmax' ⋆ array64 st0.pTileMpCnt mcnt' ⋆
        array64 st0.pCjBuf cj' ⋆ RsbSh ⋆ R) m' →
      cnHi'.length = P.p → cnOk'.length = bwenAlign8 P.p →
      clg'.length = l0c1TileB * P.p → mmax'.length = l0c1TileB * 64 →
      mcnt'.length = l0c1TileB * 64 → cj'.length = P.p →
      ColNormCacheOk P pb cnHi' cnOk' →
      ScreenScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        ndTop (fun i : Fin P.n => f64ValRat (thSlice.getD i.val 0#64)) (f64ValRat muB)
        (jBV.toNat + 1) k1' fl' ch' clg' mmax' mcnt' cj' →
      J (k1', fl', ch', ()) m') :
    wp Γ Q X (scrColBodySub probPtr lam0Ptr compPtr stPtr ps.n muB thPtr ctHi compDB
      k1 fixLam0 conjHi jBV astB (J, ()) (ps.pX + jBV * ps.n * 8#64)) mN := by
  unfold scrColBodySub
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  let θ : RVec P.n := fun i => f64ValRat (thSlice.getD i.val 0#64)
  have hXColSplit := array64_col_split (base := ps.pX) hVal.hxL hjLt hPn hnM hpM
  let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
  have hxColL : xCol.length = P.n := by
    simp only [xCol, List.length_take, List.length_drop, hVal.hxL]
    have h1 : jBV.toNat * P.n + P.n = (jBV.toNat + 1) * P.n := (Nat.succ_mul _ _).symm
    have h2 : (jBV.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hjLt
    have h3 : P.p * P.n = P.n * P.p := Nat.mul_comm P.p P.n; omega
  obtain ⟨_, hcnJNN, hxJFin, hcnJNorm⟩ := hCnN jF hOkJ
  let cnJ := cnHiN.getD jBV.toNat 0#64
  sym =>
    fsteps_nogrp
    fcall hMulHi; rename_i prodE hProdE
    fsteps_nogrp
    fcall hAddHi; rename_i errHi hErrHi
    fsteps_nogrp
    ftactic =>
      let RdotN : Mem 64 → Prop :=
        array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStNoTmp stPtr st0 st0.cert.err_code st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiN ⋆
        array (t := i8) st0.pColNormOk cnOkN ⋆
        array (t := i8) topPtr topInit ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
        array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
        array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R
      refine head_wp_call
        (vs := (ps.pX + jBV * ps.n * 8#64, thPtr, ps.n, errHi, stPtr + 40#64, stPtr + 48#64,
          ())) rfl
        (hDotNorm (ps.pX + jBV * ps.n * 8#64, thPtr, ps.n, errHi, stPtr + 40#64, stPtr + 48#64,
          ()) mN _ X
          ⟨xCol, thSlice, tloN, thiN, RdotN,
            scr_dot_norm_pack ▸ hmN,
            fun mR hmR => ⟨by
              dsimp only [RdotN] at hmR; rw [hXColSplit] at hmR; dsimp only [xCol]
              exact ⟨_, by framecalc using hmR⟩,
            by
              have hcert := certRo_lift (P :=
                array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                  ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
                scrStNoTmp stPtr st0 st0.cert.err_code st0.curPos ⋆
                array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiN ⋆
                array (t := i8) st0.pColNormOk cnOkN ⋆
                array (t := i8) topPtr topInit ⋆ RsaRest ⋆
                array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
                array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
                array64 st0.pCjBuf cjS ⋆ RsbSh)
                  (by dsimp only [RdotN] at hmR; exact sep_cast hmR (by ac_rfl)) hRo
              obtain ⟨RwD, hRwD⟩ := hcert.2.2
              obtain ⟨Rth, hThEq⟩ := hThSlice.2
              rw [hThEq] at hRwD; exact ⟨_, by framecalc using hRwD⟩⟩,
            by omega, by rw [hThSlice.1, hPn], by unfold bwenMaxDim at hnM; omega,
            fun okD dLo dHi mD hmD hokD => ?_⟩)
      have hmD' : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 st0.cert.err_code dLo dHi st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiN ⋆
        array (t := i8) st0.pColNormOk cnOkN ⋆
        array (t := i8) topPtr topInit ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
        array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
        array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) mD := scr_dot_norm_pack.symm ▸ hmD
      clear hmD
      cases okD
      · sym => fsteps; tactic =>
          exact hErrRow 5#64 dLo dHi cnHiN cnOkN topInit clgS mmaxS mcntS cjS _
            hcnHiNL hcnOkNL htopL hclgSL hmmaxSL hmcntSL hcjSL (by framecalc)
      obtain ⟨_, _, _, _, hposD, herrFinD⟩ := hokD rfl
      have herrF : f64IsFinite errHi = true := herrFinD (by omega)
      obtain ⟨hprF, _, haddE⟩ := hErrHi herrF
      obtain ⟨_, _, hmulE⟩ := hProdE hprF
      rw [getElem_eq_getD cnHiN 0#64 (by omega) rfl] at hmulE
      have hErrGe : f64ValRat st0.nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) +
        f64ValRat st0.etaN ≤ f64ValRat errHi :=
        cs_err_hi_bound hcnJNN hctLe hmulE haddE
      obtain ⟨_, _, nuHi, denLo, _, _, hnu, hden, hdenP, hcoeff, heta⟩ := hCs
      have hXtEnc : f64ValRat dLo ≤ P.xtVec θ jF ∧ P.xtVec θ jF ≤ f64ValRat dHi := by
        have hDotXt : dot (P.col jF) θ = P.xtVec θ jF := rfl
        have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
            let aV : RVec n' := fun i => f64ValRat (xCol.getD i.val 0#64)
            let bV : RVec n' := fun i => f64ValRat (thSlice.getD i.val 0#64)
            normSq aV ≤ ratSq (f64ValRat cnJ) ∧ normSq bV ≤ ratSq (f64ValRat tauHi) ∧
            dot aV bV = P.xtVec θ jF := by
          intro n' hnE; subst hnE; dsimp only
          have hxE : (fun i : Fin P.n => f64ValRat (xCol.getD i.val 0#64)) = P.col jF :=
            funext fun i => by dsimp only [xCol]; rw [col_take_getD i.isLt,
              hVal.hxVal i jF (hxJFin i)]; rfl
          have hbE : (fun i : Fin P.n => f64ValRat (thSlice.getD i.val 0#64)) = θ := funext fun _ =>
            rfl
          rw [hxE, hbE, hDotXt]; exact ⟨hcnJNorm, htauNorm, rfl⟩
        obtain ⟨hcaN', hcbN', hdotE⟩ := hfn ps.n.toNat hPn
        have hres := hposD (by omega) cnJ tauHi nuHi denLo st0.nCoeffHi st0.etaN
          hcnJNN htauNN hcaN' hcbN' (by rw [hPn]; exact hnu) hden hdenP hcoeff
          (by rw [hPn]; exact heta) hErrGe
        rwa [hdotE] at hres
      let Rconj : Mem 64 → Prop :=
        scrStCells stPtr st0 st0.cert.err_code dLo dHi st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiN ⋆
        array (t := i8) st0.pColNormOk cnOkN ⋆
        array (t := i8) topPtr topInit ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
        array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
        array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R
      sym =>
        fsteps_nogrp
        ftactic =>
          refine head_wp_call (vs := (probPtr, jBV, dLo, dHi, ())) rfl
            (hConj (probPtr, jBV, dLo, dHi, ()) mD _ X
              ⟨ps, pb, P, Rconj, hjLt,
                by
                  have h1 : ((array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                    ps.pLamNeg,
                      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                        RprobSh) ⋆ Rconj) mD :=
                    by dsimp only [Rconj]; exact sep_cast hmD' (by ac_rfl)
                  rcases sep_iff.mp h1 with ⟨mA, mB, rfl, hd, hA, hB⟩
                  exact sep_iff.mpr ⟨mA, mB, rfl, hd, (hPackProb mA).mp hA, hB⟩,
                hVal, fun cj hCj => ?_⟩)
          sym =>
            fsteps_nogrp
            · -- `is_finite(cj)` (`jnzT`)!
              ftactic =>
                have hcjF : f64IsFinite cj = true :=
                  (f64IsFinite_iff_expMask cj).mpr (by assumption)
                have hCjBound : ∀ z : Rat, loSat (P.lo jF) z → hiSat (P.hi jF) z →
                    P.xtVec θ jF * z ≤ P.penCoord jF z + f64ValRat cj :=
                  fun z hlo hhi => (hCj hcjF).2.2 (P.xtVec θ jF) z hXtEnc.1 hXtEnc.2 hlo hhi
                let cjN := cjS.set jBV.toNat cj
                have hcjNL : cjN.length = P.p := by simp [cjN, hcjSL]
                exact scr_col_ast_wp hAddLo hAddHi hSubHi hRo hpM hlam0L hcompL hjLt hCompDEq
                  hAstEq hNotF0 hValid hwfTop hclgSL hmmaxSL hmcntSL hcjSL
                  hScanS hcjF hCjBound
                  (scr_ast_pack ▸ (by dsimp only [cjN]; unfold scrStCells; framecalc))
                  (fun errC clg mmax mcnt m' h1 h2 h3 hm' =>
                    hErrRow errC dLo dHi cnHiN cnOkN topInit clg mmax mcnt cjN m'
                      hcnHiNL hcnOkNL htopL h1 h2 h3 hcjNL (scr_ast_pack.symm ▸ hm'))
                  ⟨fun k1' fl' ch' clgN mmaxN mcntN mN hmN' h1 h2 h3 hSc =>
                    hJStep k1' fl' ch' dLo dHi cnHiN cnOkN clgN mmaxN mcntN cjN mN
                      (scr_ast_pack.symm ▸ hmN') hcnHiNL hcnOkNL h1 h2 h3 hcjNL hCnN hSc, trivial⟩
            · -- `!is_finite(cj)` (`jnzF`): error 4!
              tactic =>
                exact hErrRow 4#64 dLo dHi cnHiN cnOkN topInit clgS mmaxS mcntS cjS _
                  hcnHiNL hcnOkNL htopL hclgSL hmmaxSL hmcntSL hcjSL (by framecalc)

private theorem scr_col_norm_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    {probPtr stPtr topPtr tloS thiS jBV : BitVec 64} {Jcn : Cont []}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHiS clgS mmaxS mcntS cjS : List (BitVec 64)} {cnOkS topInit : List (BitVec 8)}
    {RprobSh RsaRest RsbSh R : Mem 64 → Prop} {mS : Mem 64}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPn : ps.n.toNat = P.n) (hnM : P.n ≤ bwenMaxDim) (hpM : P.p ≤ l0c1MaxP)
    (hjLt : jBV.toNat < P.p)
    (hcnHiL : cnHiS.length = P.p) (hcnOkL : cnOkS.length = bwenAlign8 P.p)
    (htopL : topInit.length = bwenAlign8 P.p)
    (hclgSL : clgS.length = l0c1TileB * P.p) (hmmaxSL : mmaxS.length = l0c1TileB * 64)
    (hmcntSL : mcntS.length = l0c1TileB * 64) (hcjSL : cjS.length = P.p)
    (hCnS : ColNormCacheOk P pb cnHiS cnOkS)
    (hmS : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code tloS thiS st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
      array (t := i8) st0.pColNormOk cnOkS ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
      array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) mS)
    (hErrRow : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk top' : List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → top'.length = bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆
        array (t := i8) topPtr top' ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' → Q (false, ()) m')
    (hJcn : ∀ (tloN thiN : BitVec 64) (cnHiN : List (BitVec 64)) (cnOkN : List (BitVec 8)) (mN :
      Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 st0.cert.err_code tloN thiN st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiN ⋆
        array (t := i8) st0.pColNormOk cnOkN ⋆
        array (t := i8) topPtr topInit ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
        array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
        array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) mN →
      cnHiN.length = P.p → cnOkN.length = bwenAlign8 P.p →
      ColNormCacheOk P pb cnHiN cnOkN → cnOkN.getD jBV.toNat 0#8 ≠ 0#8 →
      Jcn () mN) :
    wp Γ Q X (scrColNormSub stPtr ps.n jBV (ps.pX + jBV * ps.n * 8#64) (Jcn, ())
      (stPtr + 40#64) (stPtr + 48#64)) mS := by
  unfold scrColNormSub
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hStrGeP : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  have hXColSplit := array64_col_split (base := ps.pX) hVal.hxL hjLt hPn hnM hpM
  let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
  have hxColL : xCol.length = P.n := by
    simp only [xCol, List.length_take, List.length_drop, hVal.hxL]
    have h1 : jBV.toNat * P.n + P.n = (jBV.toNat + 1) * P.n := (Nat.succ_mul _ _).symm
    have h2 : (jBV.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hjLt
    have h3 : P.p * P.n = P.n * P.p := Nat.mul_comm P.p P.n; omega
  let Rnorm : Mem 64 → Prop := scrColNormSh probPtr stPtr topPtr ps pb jBV.toNat P.n
    st0 sb0 cnHiS clgS mmaxS mcntS cjS cnOkS topInit RprobSh RsaRest RsbSh R
  apply head_wp_call (vs := (ps.pX + jBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
  refine hNorm (ps.pX + jBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ()) mS _ X
    ⟨xCol, tloS, thiS, Rnorm,
      by rw [hXColSplit] at hmS; dsimp only [xCol, Rnorm]; exact scr_col_norm_pack ▸ hmS,
      by rw [hxColL, hPn], by unfold bwenMaxDim at hnM; rw [hPn]; omega,
      fun okN nLo nHi mN1 hmN1 hokN => ?_⟩
  have hmN1' : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
    scrStCells stPtr st0 st0.cert.err_code nLo nHi st0.curPos ⋆
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
    array (t := i8) st0.pColNormOk cnOkS ⋆
    array (t := i8) topPtr topInit ⋆ RsaRest ⋆
    array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
    array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
    array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) mN1 := by
    rw [hXColSplit]; dsimp only [xCol, Rnorm] at hmN1; exact scr_col_norm_pack.symm ▸ hmN1
  clear hmN1
  cases okN
  · unfold scrStCells at hmN1' hErrRow
    sym => fsteps; tactic =>
      exact hErrRow 1#64 nLo nHi cnHiS cnOkS topInit clgS mmaxS mcntS cjS _
        hcnHiL hcnOkL htopL hclgSL hmmaxSL hmcntSL hcjSL (by framecalc)
  obtain ⟨_, _, _, hxColFin, _, hnHiGe⟩ := hokN rfl
  have hmSq : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 48#64) nHi ⋆ cell64 (stPtr + 80#64) st0.pColNormHi ⋆
      cell64 (stPtr + 88#64) st0.pColNormOk ⋆
      array64 st0.pColNormHi cnHiS ⋆ array (t := i8) st0.pColNormOk cnOkS ⋆
      scrColSqSh probPtr stPtr topPtr ps pb st0 sb0 nLo clgS mmaxS mcntS cjS topInit RprobSh RsaRest
        RsbSh R) mN1 :=
    scr_col_sq_pack ▸ hmN1'
  clear hmN1'
  sym =>
    fsteps_nogrp
    fcall hSqrtHi; rename_i cnHi hCnHi
    fsteps_nogrp
    ·
      -- `is_finite(cnHi)` (`jnzT`): store `col_norm_hi[j] = cnHi`, `col_norm_ok[j] = 1`, jump
      -- `Jcn`!
      tactic =>
        have hcnF : f64IsFinite cnHi = true := (f64IsFinite_iff_expMask cnHi).mpr (by assumption)
        obtain ⟨_, _, hcnNN, hcnSq⟩ := hCnHi hcnF
        have hxFinJ : ∀ i : Fin P.n, f64IsFinite (pb.xWs.getD (jF.val * P.n + i.val) 0#64) = true :=
          fun i => by
          have h := hxColFin ⟨i.val, by omega⟩; dsimp only [xCol] at h
          rw [col_take_getD i.isLt] at h; exact h
        have hNormJ : normSq (P.col jF) ≤ ratSq (f64ValRat cnHi) := by
          have hEq : normSq (fun i : Fin ps.n.toNat =>
            f64ValRat (xCol.getD i.val 0#64)) = normSq (P.col jF) := by
            unfold normSq
            have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
                finSum (fun i : Fin n' => ratSq (f64ValRat (xCol.getD i.val 0#64))) =
                finSum (fun i : Fin P.n => ratSq (P.col jF i)) := by
              intro n' hnE; subst hnE; refine finSum_congr fun i => ?_
              dsimp only [xCol]; rw [col_take_getD i.isLt, hVal.hxVal i jF (hxFinJ i)]; rfl
            exact hfn ps.n.toNat hPn
          rw [hEq] at hnHiGe; exact Rat.le_trans hnHiGe hcnSq
        refine hJcn nLo nHi (cnHiS.set jBV.toNat cnHi) (cnOkS.set jBV.toNat 1#8) _
          (scr_col_sq_pack.symm ▸ (by framecalc))
          (by simp [hcnHiL]) (by simp [hcnOkL]) ?_
          (by rw [list_set_getD_eq _ _ _ _ _ (by omega)]; simp only [↓reduceIte]; decide)
        intro k hne; rw [list_set_getD_eq _ _ _ _ _ (by omega)] at hne
        rw [list_set_getD_eq _ _ _ _ _ (by omega)]
        by_cases hkj : k.val = jBV.toNat
        · have hkf : k = jF := Fin.ext hkj; subst hkf
          dsimp only [jF]; simp only [↓reduceIte]; exact ⟨hcnF, hcnNN, hxFinJ, hNormJ⟩
        · simp only [hkj, ↓reduceIte] at hne ⊢; exact hCnS k hne
    · -- `!is_finite(cnHi)` (`jnzF`): error 1!
      tactic =>
        exact hErrRow 1#64 nLo nHi cnHiS cnOkS topInit clgS mmaxS mcntS cjS _
          hcnHiL hcnOkL htopL hclgSL hmmaxSL hmcntSL hcjSL (scr_col_sq_pack.symm ▸ (by framecalc))

public theorem scr_col_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr topPtr fixPtr thPtr muB nFixBV dualFit ctHi tauHi
      ttLo ttHi : BitVec 64}
    {compDB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs thSlice : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tol : Rat}
    {clg3 mmax4 mcnt4 : List (BitVec 64)} {topInit : List (BitVec 8)}
    {R RprobSh RsbSh RsaRest : Mem 64 → Prop} {m4 : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p) (hn1 : 1 ≤ P.n) (hnM : P.n ≤ bwenMaxDim)
    (hpM : P.p ≤ l0c1MaxP) (hp16k : P.p ≤ 16384)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hspPos : 0 < st0.sp.toNat) (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40)
    (hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2)
    (hposFit : st0.curPos.toNat + 2 + nFixBV.toNat + P.n ≤ certWs.length)
    (hnFixLe : nFixBV.toNat ≤ P.p) (htolNN : 0 ≤ tol)
    (hmuF : f64IsFinite muB = true) (hmuNN : 0 ≤ f64ValRat muB)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (htc0 : st0.tileCnt =
      0#64) (hplenEq : st0.poolLen = st0.poolM)
    (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hPtSelf : L0C1PtEq st0 st0) (htopPtr' : st0.pStackAssign + (st0.sp - 1#64) * st0.stride =
      topPtr)
    (hfixPtr' : certWPtr + (st0.curPos + 2#64) * 8#64 = fixPtr)
    (hThSlice : thSlice.length = P.n ∧
      array64 certWPtr certWs = (array64 thPtr thSlice ⋆
        array64 certWPtr (certWs.take (st0.curPos.toNat + 2 + nFixBV.toNat)) ⋆
        array64 (certWPtr + BitVec.ofNat 64 (8 * (st0.curPos.toNat + 2 + nFixBV.toNat + P.n)))
          (certWs.drop (st0.curPos.toNat + 2 + nFixBV.toNat + P.n))))
    (hRsaRest : RsaRest = Shield (array (t :=
      i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p))))
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCn0 : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hPoolFin : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)) [])
    (hdfLe : f64ValRat dualFit ≤ dot P.y (fun i : Fin P.n => f64ValRat (thSlice.getD i.val 0#64)) -
      (1 / 2 : Rat) * normSq (fun i : Fin P.n => f64ValRat (thSlice.getD i.val 0#64)))
    (htauNN : 0 ≤ f64ValRat tauHi)
    (htauNorm : normSq (fun i : Fin P.n => f64ValRat (thSlice.getD i.val 0#64)) ≤
      ratSq (f64ValRat tauHi))
    (hctLe : f64ValRat st0.nCoeffHi * f64ValRat tauHi ≤ f64ValRat ctHi)
    (htopL : topInit.length = bwenAlign8 P.p)
    (hclg3L : clg3.length = l0c1TileB * P.p) (hmmax4L : mmax4.length = l0c1TileB * 64)
    (hmcnt4L : mcnt4.length = l0c1TileB * 64) (hCjL : sb0.cjWs.length = P.p)
    (hcl3Ok : l0c1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat, clg3.getD c 0#64 = 0#64)
    (hmp4Ok : (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
      1)).mm ≠ 0#64 →
      ∀ g : Fin 64, (mcnt4.getD g.val 0#64).toNat = 0)
    (hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k)
    (hm4 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code ttLo ttHi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg3 ⋆
      array64 st0.pTileMpMax mmax4 ⋆ array64 st0.pTileMpCnt mcnt4 ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R) m4)
    (hPackProb : ∀ m0,
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh) m0 ↔
      L0C1ProbMem probPtr ps pb m0)
    (hMkWf : ∀ (cnHi : List (BitVec 64)) (cnOk sa' : List (BitVec 8)) (clg mmax mcnt cj :
      List (BitVec 64)),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p →
        sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, stackAssignBs := sa',
                   tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt, cjWs := cj })
    (hPackAll : ∀ (errC tlo thi curP : BitVec 64) (cnHi : List (BitVec 64)) (cnOk sa' :
      List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi curP ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆ array (t := i8) st0.pStackAssign sa' ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert :=
            { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi }, curPos := curP }
          { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, stackAssignBs := sa',
                     tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt, cjWs := cj } ⋆
                       R) m')
    (hErrRow : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk top' : List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → top'.length = bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆
        array (t := i8) topPtr top' ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = 0#64 →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.stackMmWs = sb0.stackMmWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
          (f64ValRat st0.deltaMin)
          (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
            st0.poolM.toNat
          (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
          (decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb0.stackMmWs st'.sp.toNat) []) →
      Q (ok, ()) m') :
    wp Γ Q X (scrColLoopSub probPtr lam0Ptr compPtr stPtr ps.n ps.p st0.cardK muB nFixBV
      (st0.curPos + 2#64) fixPtr thPtr topPtr
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)).mm
      dualFit ctHi compDB) m4 := by
  unfold scrColLoopSub
  have hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec := has_f64SubHi_of_pos hSubHiPos
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k => if l0c1HasCompDist st0.flags then
    (compWs.getD k.val 0#64).toNat else 0
  let ndTop := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
    1)
  let θ : RVec P.n := fun i => f64ValRat (thSlice.getD i.val 0#64)
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have hStrGeP : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  refine wp_loop_inv (ts := [i64, f64, f64, i64])
    (fun (k1, fixLam0, conjHi, jBV, ()) mS =>
      ∃ (tloS thiS : BitVec 64) (cnHiS : List (BitVec 64)) (cnOkS : List (BitVec 8))
        (clgS mmaxS mcntS cjS : List (BitVec 64)),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
          scrStCells stPtr st0 st0.cert.err_code tloS thiS st0.curPos ⋆
          array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
          array (t := i8) st0.pColNormOk cnOkS ⋆
          array (t := i8) topPtr topInit ⋆ RsaRest ⋆
          array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
          array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
          array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) mS ∧
        cnHiS.length = P.p ∧ cnOkS.length = bwenAlign8 P.p ∧
        clgS.length = l0c1TileB * P.p ∧ mmaxS.length = l0c1TileB * 64 ∧
        mcntS.length = l0c1TileB * 64 ∧ cjS.length = P.p ∧ jBV.toNat ≤ P.p ∧
        ColNormCacheOk P pb cnHiS cnOkS ∧
        ScreenScanInv P lam0 st0.flags st0.nComps.toNat compId ndTop θ (f64ValRat muB)
          jBV.toNat k1 fixLam0 conjHi clgS mmaxS mcntS cjS)
    (fun (_, _, _, jBV, ()) _ => P.p - jBV.toNat)
    (fun Js hJs => by
      sym => fsteps; tactic =>
        exact ⟨ttLo, ttHi, sb0.colNormHiWs, sb0.colNormOkBs, clg3, mmax4, mcnt4, sb0.cjWs, hm4,
          hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hclg3L, hmmax4L, hmcnt4L, hCjL, by omega,
          hCn0, screenScanInv_init (fun hcd c hc =>
            by rw [hcl3Ok hcd c hc]; exact ⟨f64IsFinite_zero, f64ValRat_zero⟩) hmp4Ok⟩)
    (fun Js (k1, fixLam0, conjHi, jBV, ()) mS
      ⟨tloS, thiS, cnHiS, cnOkS, clgS, mmaxS, mcntS, cjS, hmS, hcnHiL, hcnOkL,
       hclgSL, hmmaxSL, hmcntSL, hcjSL, hjLe, hCnS, hScanS⟩ ihs => ?_)
  have hRoS := certRo_lift (m := mS)
    (P := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code tloS thiS st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
      array (t := i8) st0.pColNormOk cnOkS ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
      array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      array64 st0.pCjBuf cjS ⋆ RsbSh)
    (by unfold scrStCells; framecalc using hmS) hRo
  obtain ⟨⟨RlS, hRlS⟩, hCompS, ⟨RwS, hRwS⟩⟩ := hRoS
  by_cases hjDone : P.p ≤ jBV.toNat
  · -- Exit scan (`j == p`): delegate to `scr_fin_wp`!
    have hjEqP : jBV.toNat = P.p := by omega
    rw [hjEqP] at hScanS
    sym => fstep; fstep; ftactic =>
      fsplit_wp (scr_fin_wp hAddLo hAddHi hSubLo hSubHiPos hMulHi
        hRo hPn hPp hpM hp16k hlam0L hclenEq hclen58 hStrEq hSaL hsbWf
        hspPos hspLe hspm1 hProdStack hcur2 hposFit hnFixLe htolNN hmuF hmuNN
        hKLe hM1 htc0 hplenEq hCompDEq hPtSelf htopPtr' hfixPtr' hRsaRest hValid hPoolFin hInv0
        hdfLe hcnHiL hcnOkL htopL hclgSL hmmaxSL hmcntSL hcjSL hCnS hTopEq hScanS
        hmS hMkWf hPackAll hErrRow hQ)
  ·
    -- Body of scan (`j < p`): skip `FIXED0`, else lazy `col_norm_ok[j]` + `iv_dot_norm_f64` +
    -- `l0c1_coord_conj_hi`!
    clear hRwS
    have hjLt : jBV.toNat < P.p := by omega
    have hj1 := bv64_add1_toNat jBV (by unfold l0c1MaxP at hpM; omega)
    let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
    have hTopJ : topInit.getD jBV.toNat 0#8 = ndTop.raw jF := hTopEq jF
    sym =>
      fsteps_nogrp
      fstep
      ftactic =>
        have hJStep : ∀ (k1' fl' ch' : BitVec 64) (tloN thiN : BitVec 64)
            (cnHiN : List (BitVec 64)) (cnOkN : List (BitVec 8))
            (clgN mmaxN mcntN cjN : List (BitVec 64)) (mN : Mem 64),
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
              scrStCells stPtr st0 st0.cert.err_code tloN thiN st0.curPos ⋆
              array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiN ⋆
              array (t := i8) st0.pColNormOk cnOkN ⋆
              array (t := i8) topPtr topInit ⋆ RsaRest ⋆
              array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgN ⋆
              array64 st0.pTileMpMax mmaxN ⋆ array64 st0.pTileMpCnt mcntN ⋆
              array64 st0.pCjBuf cjN ⋆ RsbSh ⋆ R) mN →
            cnHiN.length = P.p → cnOkN.length = bwenAlign8 P.p →
            clgN.length = l0c1TileB * P.p → mmaxN.length = l0c1TileB * 64 →
            mcntN.length = l0c1TileB * 64 → cjN.length = P.p →
            ColNormCacheOk P pb cnHiN cnOkN →
            ScreenScanInv P lam0 st0.flags st0.nComps.toNat compId ndTop θ (f64ValRat muB)
              (jBV.toNat + 1) k1' fl' ch' clgN mmaxN mcntN cjN →
            J (k1', fl', ch', ()) mN := by
          intro k1' fl' ch' tloN thiN cnHiN cnOkN clgN mmaxN mcntN cjN mN hmN h1 h2 h3 h4 h5 h6 h7
            h8
          apply hJ _ mN; sym =>
            fsteps_nogrp
            · tactic => rw [hj1]; omega
            · tactic =>
                exact ⟨tloN, thiN, cnHiN, cnOkN, clgN, mmaxN, mcntN, cjN, hmN, h1, h2, h3, h4, h5,
                  h6,
                  by rw [hj1]; omega, h7, by rw [hj1]; exact h8⟩
        clear hJ
        sym =>
          fsteps_nogrp
          · -- `ast == 1` (`FIXED0`): `cj_buf[j] = 0.0`, advance via `screenScanInv_skip_fixed0`!
            tactic =>
              have hf0 : ndTop.raw jF = 1#8 := by
                rw [← hTopJ, ← getElem_eq_getD topInit 0#8 (by omega) rfl]
                have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'(by omega)) = 1 := by assumption
                exact bv8_eq_of_setWidth32_eq (b := 1#8) h1
              exact hJStep k1 fixLam0 conjHi tloS thiS cnHiS cnOkS clgS mmaxS mcntS
                (cjS.set jBV.toNat 0#64) _
                (by framecalc) hcnHiL hcnOkL hclgSL hmmaxSL hmcntSL (by simp [hcjSL]) hCnS
                (screenScanInv_skip_fixed0 hjLt hcjSL hf0 hScanS)
          ·
            -- `ast != 1`: lazy `col_norm_ok[j]`, `iv_dot_norm_f64`, `l0c1_coord_conj_hi`, per-mode
            -- update!
            ftactic =>
              have hNotF0 : ndTop.raw jF ≠ 1#8 := by
                rw [← hTopJ, ← getElem_eq_getD topInit 0#8 (by omega) rfl]
                have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'(by omega)) ≠ 1 := by assumption
                exact bv8_ne_of_setWidth32_ne (b := 1#8) h1
              have hXColSplit := array64_col_split (base := ps.pX) hVal.hxL hjLt hPn hnM hpM
              let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
              have hxColL : xCol.length = P.n := by
                simp only [xCol, List.length_take, List.length_drop, hVal.hxL]
                have h1 : jBV.toNat * P.n + P.n = (jBV.toNat + 1) * P.n := (Nat.succ_mul _ _).symm
                have h2 : (jBV.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hjLt
                have h3 : P.p * P.n = P.n * P.p := Nat.mul_comm P.p P.n; omega
              -- Lazy `col_norm_ok[j]` population!
              refine wp_join_group_eb (ts := [])
                (fun () mN =>
                  ∃ (tloN thiN : BitVec 64) (cnHiN : List (BitVec 64)) (cnOkN : List (BitVec 8)),
                    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                          RprobSh ⋆
                      scrStCells stPtr st0 st0.cert.err_code tloN thiN st0.curPos ⋆
                      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiN ⋆
                      array (t := i8) st0.pColNormOk cnOkN ⋆
                      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
                      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
                      array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
                      array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) mN ∧
                    cnHiN.length = P.p ∧ cnOkN.length = bwenAlign8 P.p ∧
                    ColNormCacheOk P pb cnHiN cnOkN ∧ cnOkN.getD jBV.toNat 0#8 ≠ 0#8)
                (fun Jcn hJcn => ?_)
                (fun _ () mN ⟨tloN, thiN, cnHiN, cnOkN, hmN, hcnHiNL, hcnOkNL, hCnN, hOkJ⟩ => ?_)
              · sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact scr_col_norm_wp hSqrtHi hNorm hVal hPn hnM hpM hjLt
                        hcnHiL hcnOkL htopL hclgSL hmmaxSL hmcntSL hcjSL hCnS hmS hErrRow
                        (fun tloN thiN cnHiN cnOkN mN hmN h1 h2 h3 h4 =>
                          hJcn () mN ⟨tloN, thiN, cnHiN, cnOkN, hmN, h1, h2, h3, h4⟩)
                  · tactic =>
                      have hne0 : cnOkS.getD jBV.toNat 0#8 ≠ 0#8 := by
                        rw [← getElem_eq_getD cnOkS 0#8 (by omega) rfl]
                        have h1 : BitVec.setWidth 32 (cnOkS[jBV.toNat]'(by omega)) ≠ 0 := by
                          assumption
                        exact bv8_ne_of_setWidth32_ne (b := 0#8) h1
                      exact ⟨tloS, thiS, cnHiS, cnOkS, hmS, hcnHiL, hcnOkL, hCnS, hne0⟩
              -- Now `cnOkN[j] != 0`: delegate to `scr_col_body_wp`!
              have hAstEq : topInit[jBV.toNat]'(by omega) = ndTop.raw jF := by
                rw [getElem_eq_getD topInit 0#8 (by omega) rfl]; exact hTopJ
              exact scr_col_body_wp hAddLo hAddHi hSubHi hMulHi hDotNorm hConj
                hRo hVal hPn hn1 hnM hpM hlam0L hcompL hjLt hCompDEq hAstEq hNotF0
                ⟨hThSlice.1,
                  array64 certWPtr (certWs.take (st0.curPos.toNat + 2 + nFixBV.toNat)) ⋆
                  array64 (certWPtr + BitVec.ofNat 64 (8 * (st0.curPos.toNat + 2 + nFixBV.toNat +
                    P.n)))
                    (certWs.drop (st0.curPos.toNat + 2 + nFixBV.toNat + P.n)),
                  by rw [hThSlice.2]; ac_rfl⟩ hValid (hInv0.2.1 ndTop (List.mem_cons_self ..))
                hCs htauNN htauNorm hctLe hcnHiNL hcnOkNL htopL hclgSL hmmaxSL hmcntSL hcjSL
                hCnN hOkJ hScanS hmN hPackProb hErrRow hJStep


end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopCol
