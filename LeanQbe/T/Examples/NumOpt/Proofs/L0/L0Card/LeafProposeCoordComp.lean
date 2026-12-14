/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafCcdCardMath
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafProposeTailComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafNudgeMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.LeafProposeCoordComp`: Per-Coordinate CCD WP (`propC_coord_wp`)

Proves `propC_coord_wp` for a single active coordinate update in `bwen_l0_card_node_propose`
(`<= std3`, zero `sorry`, zero `maxHeartbeats` overrides, zero `ac_rfl`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeCoordComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafNudgeMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeTailComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Multi-Sweep Dot Helper & Coordinate Update (`propC_coord_upd_wp`, `propC_coord_wp`) -/

private theorem propC_ccd_dot_step {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {hlo : ∀ q, P.lo q = some (loVal q)}
    {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {a : Fin P.p → NodeState}
    {β : RVec P.p} {rCur : List (BitVec 64)} {i : Nat} (hiLt : i < P.n) (jFin : Fin P.p)
    (hpMax : P.p ≤ l0CardMaxP) {drift0 : Rat} (hDrMax : drift0 ≤ l0CardDeltaRMax Rg)
    (hβBox : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).BoxFeas β)
    (hrF : ∀ k : Fin P.n, f64IsFinite (rCur.getD k.val 0#64) = true)
    (hrDr : ∀ k : Fin P.n, (f64ValRat (rCur.getD k.val 0#64) -
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).res β k).abs ≤
      drift0)
    {x2 xr xW rW rX2p rX2 rXrp rXr : BitVec 64}
    (hx2F : f64IsFinite x2 = true) (hx2NN : 0 ≤ f64ValRat x2) (hxrF : f64IsFinite xr = true)
    (h0Z : i = 0 → f64ValRat x2 = 0 ∧ f64ValRat xr = 0)
    (hx2E : (f64ValRat x2 - rangeSum 0 i (fun k => P.X k jFin * P.X k jFin)).abs ≤
      (ratPow (1 + u64) i - 1) * rangeSum 0 i (fun k => (P.X k jFin * P.X k jFin).abs) +
        (i : Rat) * ratPow (1 + u64) i * eta64)
    (hxrE : (f64ValRat xr -
        rangeSum 0 i (fun k => P.X k jFin * f64ValRat (rCur.getD k.val 0#64))).abs ≤
      (ratPow (1 + u64) i - 1) *
        rangeSum 0 i (fun k => (P.X k jFin * f64ValRat (rCur.getD k.val 0#64)).abs) +
        (i : Rat) * ratPow (1 + u64) i * eta64)
    (hxF : f64IsFinite xW = true) (hxV : f64ValRat xW = P.X ⟨i, hiLt⟩ jFin)
    (hrEq : rW = rCur.getD i 0#64)
    (hrX2p : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xW) (unpackFloat .d xW)) rX2p)
    (hrX2 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2) (unpackFloat .d rX2p)) rX2)
    (hrXrp : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xW) (unpackFloat .d rW)) rXrp)
    (hrXr : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d xr) (unpackFloat .d rXrp)) rXr) :
    f64IsFinite rX2 = true ∧ 0 ≤ f64ValRat rX2 ∧ f64IsFinite rXr = true ∧
    (f64ValRat rX2 - rangeSum 0 (i + 1) (fun k => P.X k jFin * P.X k jFin)).abs ≤
      (ratPow (1 + u64) (i + 1) - 1) * rangeSum 0 (i + 1) (fun k => (P.X k jFin * P.X k jFin).abs) +
        ((i + 1 : Nat) : Rat) * ratPow (1 + u64) (i + 1) * eta64 ∧
    (f64ValRat rXr -
        rangeSum 0 (i + 1) (fun k => P.X k jFin * f64ValRat (rCur.getD k.val 0#64))).abs ≤
      (ratPow (1 + u64) (i + 1) - 1) *
        rangeSum 0 (i + 1) (fun k => (P.X k jFin * f64ValRat (rCur.getD k.val 0#64)).abs) +
        ((i + 1 : Nat) : Rat) * ratPow (1 + u64) (i + 1) * eta64 := by
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  let R_a := leafRegimeOf Pl0 Rg a
  have hBds := l0_card_regime_pow2_bounds Rg hpMax
  have hX2Le : rangeSum 0 (i + 1) (fun k => (P.X k jFin * P.X k jFin).abs) ≤
      (P.n : Rat) * ratSq Rg.M_X := by
    have hc : (P.n : Rat) * ratSq Rg.M_X = (P.n : Rat) * (Rg.M_X * Rg.M_X) := rfl
    rw [hc, ← finSum_const (n := P.n)]; unfold rangeSum; refine finSum_le fun k => ?_
    split
    · dsimp only; rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX k jFin) (Rg.hX k jFin)
    · exact Rat.mul_nonneg Rg.hMX Rg.hMX
  have hrHat : ∀ k : Fin P.n, (f64ValRat (rCur.getD k.val 0#64)).abs ≤ l0CardMrHat Rg := fun k => by
    have ht' := rat_abs_add_le (f64ValRat (rCur.getD k.val 0#64) - B_a.res β k) (B_a.res β k)
    rw [show f64ValRat (rCur.getD k.val 0#64) - B_a.res β k + B_a.res β k =
      f64ValRat (rCur.getD k.val 0#64) by grind] at ht'
    have h1 := Rat.le_trans (hrDr k) hDrMax
    have h2 : (B_a.res β k).abs ≤ Rg.M_r := (regime_res_abs_le_Mr R_a hβBox k).2
    unfold l0CardMrHat; grind
  have hmrhNN : 0 ≤ l0CardMrHat Rg := Rat.le_trans (rat_abs_nonneg _) (hrHat ⟨0, P.hn.1⟩)
  have hXrLe : rangeSum 0 (i + 1) (fun k => (P.X k jFin * f64ValRat (rCur.getD k.val 0#64)).abs) ≤
      (P.n : Rat) * Rg.M_X * l0CardMrHat Rg := by
    have hc : (P.n : Rat) * Rg.M_X * l0CardMrHat Rg = (P.n : Rat) * (Rg.M_X * l0CardMrHat Rg) := by
      grind
    rw [hc, ← finSum_const (n := P.n)]; unfold rangeSum; refine finSum_le fun k => ?_
    split
    · dsimp only; rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX k jFin) (hrHat k)
    · exact Rat.mul_nonneg Rg.hMX hmrhNN
  have hXr636 : (P.n : Rat) * Rg.M_X * l0CardMrHat Rg ≤ pow2Z 636 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg Rg.hMX
      (maxDim_le_pow2Z20 Rg.hDims.2.1) Rg.hNoOverflow.1 (c := 220) (by omega)
    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMX) hmrhNN h1 hBds.2.2.1
      (c := 636) (by omega)
  have hS1 := rn_dot_step (x := fun k => P.X k jFin) (y := fun k => P.X k jFin)
    hiLt P.hn.2 (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _))
    (Rat.le_trans hBds.2.2.2.1 (pow2Z_le_of_le (by omega))) hX2Le hx2F
    (fun h => (h0Z h).1) hx2E hxF hxV hxF hxV hrX2p hrX2
  have hS2 := rn_dot_step (x := fun k => P.X k jFin)
    (y := fun k => f64ValRat (rCur.getD k.val 0#64)) hiLt P.hn.2
    (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rg.hMX) hmrhNN)
    (Rat.le_trans hXr636 (pow2Z_le_of_le (by omega))) hXrLe hxrF
    (fun h => (h0Z h).2) hxrE hxF hxV (by rw [hrEq]; exact hrF ⟨i, hiLt⟩) (by rw [hrEq]) hrXrp hrXr
  exact ⟨hS1.2.1, hS1.2.2.2 hx2NN (ratSq_nonneg _), hS2.2.1, hS1.2.2.1, hS2.2.2.1⟩

private c0_subexpr! propCCoordApplySub from propCCoordUpdSub at
  [to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]
private c0_subexpr! propCCoordClampSub from propCCoordUpdSub at
  [to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1, body 0]

private theorem propC_coord_clamp_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV xjPtr iDot curv boldW gW lpW lnW z1 : BitVec 64}
    {sBV : BitVec 8} {Jupd : Cont [i64, f64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws bJ tW rJ : List (BitVec 64)}
    {curBs : List (BitVec 8)} {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mJ : Mem 64}
    (hs2 : sBV = 2#8) (hjLo : jBV.toNat < pb.loWs.length) (hjHi : jBV.toNat < pb.hiWs.length)
    (hmCol : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bJ tW rJ R mJ)
    (hApply : ∀ z3 : BitVec 64,
      z3 = (if fcmpLeaf .gt .d
          (if fcmpLeaf .lt .d z1 (pb.loWs[jBV.toNat]'hjLo)
           then pb.loWs[jBV.toNat]'hjLo else z1)
          (pb.hiWs[jBV.toNat]'hjHi)
        then pb.hiWs[jBV.toNat]'hjHi
        else if fcmpLeaf .lt .d z1 (pb.loWs[jBV.toNat]'hjLo)
          then pb.loWs[jBV.toNat]'hjLo else z1) →
      wp Γ Q X (propCCoordApplySub stPtr nBV jBV maxDBV xjPtr iDot (Jupd, ()) boldW z3) mJ) :
    wp Γ Q X (propCCoordClampSub probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV sBV xjPtr iDot curv
      (Jupd, ()) boldW gW lpW lnW z1) mJ := by
  subst hs2
  unfold PropColMem at hmCol
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same (ts := [f64])
        (fun (z2, ()) => z2 = if fcmpLeaf .lt .d z1 (pb.loWs[jBV.toNat]'hjLo)
          then pb.loWs[jBV.toNat]'hjLo else z1)
        ?_ (fun Jz2 hJz2 => by
          clear hApply
          sym =>
            fsteps_nogrp
            · tactic =>
                rw [show fcmpLeaf .lt .d z1 (pb.loWs[jBV.toNat]'hjLo) = true from by assumption]
                rfl
            · tactic =>
                rw [show fcmpLeaf .lt .d z1 (pb.loWs[jBV.toNat]'hjLo) = false from by assumption]
                rfl)
      rintro _ ⟨z2, ⟨⟩⟩ hz2
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_same (ts := [f64])
            (fun (z3, ()) => z3 = if fcmpLeaf .gt .d z2 (pb.hiWs[jBV.toNat]'hjHi)
              then pb.hiWs[jBV.toNat]'hjHi else z2)
            ?_ (fun Jz3 hJz3 => by
              clear hApply hz2
              sym =>
                fsteps_nogrp
                · tactic =>
                    rw [show fcmpLeaf .gt .d z2 (pb.hiWs[jBV.toNat]'hjHi) = true
                      from by assumption]; rfl
                · tactic =>
                    rw [show fcmpLeaf .gt .d z2 (pb.hiWs[jBV.toNat]'hjHi) = false
                      from by assumption]; rfl)
          rintro _ ⟨z3, ⟨⟩⟩ hz3
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_same (ts := [f64]) (fun (bnew, ()) => bnew = z3)
                ?_ (fun Jbn hJbn => by
                  clear hApply hz2 hz3 hmCol
                  sym =>
                    fsteps_nogrp
                    · tactic => rfl
                    · tactic => rfl)
              rintro _ ⟨bnew, ⟨⟩⟩ hbn
              rw [hbn]
              exact hApply z3 (by rw [hz3, hz2])

private theorem propC_coord_apply_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV jBV maxDBV xjPtr iDot boldW bnewW : BitVec 64}
    {Jupd : Cont [i64, f64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {_Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {lam0Ws bJ tW rJ : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mJ : Mem 64} {epsC drift0 drift1 : Rat}
    (hnBV : nBV = ps.n) (hxjEq : xjPtr = ps.pX + jBV * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hjLt : jBV.toNat < P.p) (hDrMono : drift0 ≤ drift1)
    (hbJL : bJ.length = P.p) (hrJL : rJ.length = P.n)
    (hboldEq : boldW = bJ.getD jBV.toNat 0#64)
    (hbJF : ∀ q : Fin P.p, f64IsFinite (bJ.getD q.val 0#64) = true)
    (_hbJBox : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p curBs)).BoxFeas (fun q => f64ValRat (bJ.getD q.val 0#64)))
    (hrJF : ∀ k : Fin P.n, f64IsFinite (rJ.getD k.val 0#64) = true)
    (hrJDr : ∀ k : Fin P.n, (f64ValRat (rJ.getD k.val 0#64) -
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)).res (fun q => f64ValRat (bJ.getD q.val 0#64)) k).abs ≤
      drift0)
    (hmdF : f64IsFinite maxDBV = true) (hmdNN : 0 ≤ f64ValRat maxDBV)
    (hbnewF : f64IsFinite bnewW = true)
    (hbnewLo : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p curBs)).lo ⟨jBV.toNat, hjLt⟩ ≤ f64ValRat bnewW)
    (hbnewHi : f64ValRat bnewW ≤ (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p curBs)).hi ⟨jBV.toNat, hjLt⟩)
    (hbnewTarg : (f64ValRat bnewW - (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi
      hcurv) (decodeAssign P.p curBs)).coordTarget (fun q => f64ValRat (bJ.getD q.val 0#64))
      ⟨jBV.toNat, hjLt⟩).abs ≤ epsC)
    (hDelta : ∀ deltaW : BitVec 64,
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d boldW) (unpackFloat .d bnewW)) deltaW →
      f64IsFinite deltaW = true ∧
      f64IsFinite (deltaW &&& 0x7FFFFFFFFFFFFFFF#64) = true ∧
      (1 - u64) * (f64ValRat bnewW - f64ValRat boldW).abs ≤
        f64ValRat (deltaW &&& 0x7FFFFFFFFFFFFFFF#64))
    (hResAdd : ∀ (iFin : Fin P.n) {deltaW xW rW prodW rNewW : BitVec 64},
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)
      let β0 : RVec P.p := fun q => f64ValRat (bJ.getD q.val 0#64)
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d boldW) (unpackFloat .d bnewW)) deltaW →
      f64IsFinite deltaW = true →
      f64IsFinite xW = true → f64ValRat xW = B_a.X iFin ⟨jBV.toNat, hjLt⟩ →
      f64IsFinite rW = true → (f64ValRat rW - B_a.res β0 iFin).abs ≤ drift0 →
      floatResultRel .d (UnpackedFloat.mul .binary64
        (unpackFloat .d deltaW) (unpackFloat .d xW)) prodW →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d rW) (unpackFloat .d prodW)) rNewW →
      f64IsFinite prodW = true ∧ f64IsFinite rNewW = true ∧
      (f64ValRat rNewW - B_a.res (setCoord β0 ⟨jBV.toNat, hjLt⟩ (f64ValRat bnewW)) iFin).abs ≤
        drift1)
    (hmCol : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bJ tW rJ R mJ)
    (hC1 : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64)) (vNew : Rat) (mU : Mem 64),
      let a := decodeAssign P.p curBs
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a
      let β0 : RVec P.p := fun q => f64ValRat (bJ.getD q.val 0#64)
      let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
      bU.length = P.p → rU.length = P.n →
      (∀ q : Fin P.p, f64IsFinite (bU.getD q.val 0#64) = true) →
      (fun q : Fin P.p => f64ValRat (bU.getD q.val 0#64)) = setCoord β0 jF vNew →
      B_a.lo jF ≤ vNew → vNew ≤ B_a.hi jF →
      (vNew - B_a.coordTarget β0 jF).abs ≤ epsC →
      f64IsFinite mdN = true → f64ValRat maxDBV ≤ f64ValRat mdN →
      (1 - u64) * (vNew - β0 jF).abs ≤ f64ValRat mdN →
      (∀ k : Fin P.n, f64IsFinite (rU.getD k.val 0#64) = true ∧
        (f64ValRat (rU.getD k.val 0#64) - B_a.res (setCoord β0 jF vNew) k).abs ≤ drift1) →
      PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R mU →
      Jupd (iN, mdN, ()) mU) :
    wp Γ Q X (propCCoordApplySub stPtr nBV jBV maxDBV xjPtr iDot (Jupd, ()) boldW bnewW) mJ := by
  subst hnBV hxjEq
  let a := decodeAssign P.p curBs
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  let β0 : RVec P.p := fun q => f64ValRat (bJ.getD q.val 0#64)
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hxVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcolLen : ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take ps.n.toNat).length = P.n := by
    rw [hPn]; exact col_take_len hXLen hjLt
  have hboldF : f64IsFinite boldW = true := hboldEq ▸ hbJF jF
  have hboldV : f64ValRat boldW = β0 jF := by dsimp only [β0]; rw [hboldEq]
  have hz3NotBad : (bnewW &&& 0x7FF0000000000000#64) ≠ 0x7FF0000000000000#64 :=
    (f64IsFinite_iff_expMask bnewW).mp hbnewF
  unfold propCCoordApplySub; unfold PropColMem at hmCol
  sym =>
    fsteps_nogrp; fstep
    ftactic =>
      have hC2 : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64)) (mU : Mem 64),
          bU.length = P.p → rU.length = P.n →
          (∀ q : Fin P.p, f64IsFinite (bU.getD q.val 0#64) = true) →
          (fun q : Fin P.p => f64ValRat (bU.getD q.val 0#64)) = setCoord β0 jF (f64ValRat bnewW) →
          f64IsFinite mdN = true → f64ValRat maxDBV ≤ f64ValRat mdN →
          (1 - u64) * (f64ValRat bnewW - β0 jF).abs ≤ f64ValRat mdN →
          (∀ k : Fin P.n, f64IsFinite (rU.getD k.val 0#64) = true ∧
            (f64ValRat (rU.getD k.val 0#64) - B_a.res (setCoord β0 jF (f64ValRat bnewW)) k).abs ≤
              drift1) →
          PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R mU →
          J (iN, mdN, ()) mU := fun iN mdN bU rU mU h1 h2 h3 h4 h5 h6 h7 h8 hmU =>
        hJ (iN, mdN, ()) mU (by
          sym =>
            fsteps_nogrp
            tactic =>
              exact hC1 iN mdN bU rU (f64ValRat bnewW) mU h1 h2 h3 h4 hbnewLo hbnewHi hbnewTarg
                h5 h6 h7 h8 hmU)
      clear hJ
      sym =>
        fsteps_nogrp
        · fstep
          ftactic =>
            rename_i hdeltaRel; let deltaW := r
            have hdRes := hDelta deltaW hdeltaRel
            have hadNotBad :
                ((deltaW &&& 0x7FFFFFFFFFFFFFFF#64) &&& 0x7FF0000000000000#64) ≠
                  0x7FF0000000000000#64 := (f64IsFinite_iff_expMask _).mp hdRes.2.1
            have hJmd : ∀ mdN : BitVec 64, f64IsFinite mdN = true →
                f64ValRat maxDBV ≤ f64ValRat mdN →
                (1 - u64) * (f64ValRat bnewW - β0 jF).abs ≤ f64ValRat mdN →
                True ∧ J (mdN, ()) mJ := by
              intro mdN hmdNF hmdNGe hmdNAd
              refine ⟨trivial, hJ (mdN, ()) mJ ?_⟩; clear hJ
              sym =>
                fsteps_nogrp
                ftactic =>
                  let bJ' := bJ.set jBV.toNat bnewW
                  have hbJ'L : bJ'.length = P.p := by simp [bJ', hbJL]
                  have hbJ'F : ∀ q : Fin P.p, f64IsFinite (bJ'.getD q.val 0#64) = true := by
                    intro q; dsimp only [bJ']; by_cases hqj : q.val = jBV.toNat
                    · rw [hqj, getD_set_self bJ jBV.toNat bnewW 0#64 (by omega)]; exact hbnewF
                    · rw [getD_set_ne bJ jBV.toNat q.val bnewW 0#64 hqj]; exact hbJF q
                  have hbJ'Eq : (fun q : Fin P.p => f64ValRat (bJ'.getD q.val 0#64)) =
                      setCoord β0 jF (f64ValRat bnewW) :=
                    leaf_setCoord_of_getD_update bJ jF bnewW hbJL
                  refine wp_loop_inv (ts := [i64])
                    (fun (i, ()) mR =>
                      i.toNat ≤ P.n ∧ ∃ rU : List (BitVec 64), rU.length = P.n ∧
                        (∀ k : Fin P.n, f64IsFinite (rU.getD k.val 0#64) = true ∧
                          (k.val < i.toNat → (f64ValRat (rU.getD k.val 0#64) -
                            B_a.res (setCoord β0 jF (f64ValRat bnewW)) k).abs ≤ drift1) ∧
                          (i.toNat ≤ k.val → rU.getD k.val 0#64 = rJ.getD k.val 0#64)) ∧
                        PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bJ' tW rU R mR)
                    (fun (i, ()) _ => P.n - i.toNat)
                    (fun Jr hJr => by
                      sym =>
                        fsteps
                        tactic =>
                          refine ⟨Nat.zero_le _, rJ, hrJL,
                            fun k => ⟨hrJF k, fun h => by simp at h, fun _ => rfl⟩,
                            by unfold PropColMem; dsimp only [bJ']; framecalc⟩)
                    (fun Jr (i, ()) mR ⟨hiLeR, rU, hrUL, hrUOk, hmR⟩ ihR => ?_)
                  unfold PropColMem at hmR
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hiLt : i.toNat < P.n := by omega
                        have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                        rw [hi1]; omega
                    · tactic =>
                        have hiLt : i.toNat < P.n := by omega
                        have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                        let iFin : Fin P.n := ⟨i.toNat, hiLt⟩
                        have hrOldEq : rU[i.toNat]'(by omega) = rJ.getD i.toNat 0#64 := by
                          rw [getElem_eq_getD rU 0#64 (by omega) rfl]
                          exact (hrUOk iFin).2.2 (Nat.le_refl _)
                        have hAdd := hResAdd iFin hdeltaRel hdRes.1
                          (xW := ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take
                            ps.n.toNat)[i.toNat]'(by omega))
                          (rW := rU[i.toNat]'(by omega))
                          (by rw [getElem_eq_getD _ 0#64 (by omega) rfl, hPn, col_take_getD hiLt]
                              exact (hxVal iFin jF).1)
                          (by rw [getElem_eq_getD _ 0#64 (by omega) rfl, hPn, col_take_getD hiLt]
                              exact (hxVal iFin jF).2)
                          (hrOldEq ▸ hrJF iFin) (hrOldEq ▸ hrJDr iFin)
                          (by assumption) (by assumption)
                        refine ⟨by rw [hi1]; omega, rU.set i.toNat r, by simp [hrUL], fun k => ?_,
                          by unfold PropColMem; framecalc⟩
                        rw [hi1]; by_cases hki : k.val = i.toNat
                        · have hke : k = iFin := Fin.ext hki; subst hke
                          rw [getD_set_self rU i.toNat _ 0#64 (by omega)]
                          exact ⟨hAdd.2.1, fun _ => hAdd.2.2, fun h => by omega⟩
                        · rw [getD_set_ne rU i.toNat k.val _ 0#64 hki]
                          exact ⟨(hrUOk k).1, fun h => (hrUOk k).2.1 (by omega),
                            fun h => (hrUOk k).2.2 (by omega)⟩
                    · tactic =>
                        have hiEq : i.toNat = P.n := by omega
                        exact hC2 i mdN bJ' rU mR hbJ'L hrUL hbJ'F hbJ'Eq hmdNF hmdNGe hmdNAd
                          (fun k => ⟨(hrUOk k).1, (hrUOk k).2.1 (by omega)⟩) hmR
            clear hJ
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hgt := (fcmpLeaf_eq_rat_gt hdRes.2.1 hmdF).mp (by assumption)
                  exact (hJmd _ hdRes.2.1 (Rat.le_of_lt hgt)
                    (by rw [← hboldV]; exact hdRes.2.2)).2
              · tactic =>
                  have hle : f64ValRat (deltaW &&& 0x7FFFFFFFFFFFFFFF#64) ≤ f64ValRat maxDBV :=
                    Classical.byContradiction fun hc => Bool.noConfusion
                      (((fcmpLeaf_eq_rat_gt hdRes.2.1 hmdF).mpr (by grind)).symm.trans
                        (by assumption))
                  exact (hJmd maxDBV hmdF Rat.le_refl
                    (Rat.le_trans (by rw [← hboldV]; exact hdRes.2.2) hle)).2
        · tactic =>
            have heqV : f64ValRat bnewW = β0 jF := by
              have hnf : fcmpLeaf .ne .d bnewW boldW = false := by assumption
              rw [← hboldV]
              exact Classical.byContradiction fun hc =>
                Bool.noConfusion (((fcmpLeaf_eq_rat_ne hbnewF hboldF).mpr hc).symm.trans hnf)
            have hsetEq : setCoord β0 jF (f64ValRat bnewW) = β0 := by
              funext q; unfold setCoord; by_cases hqj : q = jF
              · subst hqj; simp [heqV]
              · simp [hqj]
            have hdiff0 : (1 - u64) * (f64ValRat bnewW - β0 jF).abs ≤ f64ValRat maxDBV := by
              rw [heqV, show β0 jF - β0 jF = 0 by grind, show (0 : Rat).abs = 0 by decide]; grind
            exact hC2 iDot maxDBV bJ rJ mJ hbJL hrJL hbJF (by rw [hsetEq]) hmdF Rat.le_refl
              hdiff0 (fun k => ⟨hrJF k, by
                rw [hsetEq]
                exact Rat.le_trans (hrJDr k) hDrMono⟩) hmCol

private theorem propC_coord_upd_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV xjPtr iDot x2 xr curv : BitVec 64}
    {sBV : BitVec 8} {Jiter : Cont [i64, f64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {lam0Ws bJ tW rJ : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mJ : Mem 64} {epsC drift0 drift1 : Rat}
    (hnBV : nBV = ps.n) (hxjEq : xjPtr = ps.pX + jBV * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hjLt : jBV.toNat < P.p) (hDrMono : drift0 ≤ drift1)
    (hs2 : sBV = 2#8) (hf1 : decodeAssign P.p curBs ⟨jBV.toNat, hjLt⟩ = .fixed1)
    (hbJL : bJ.length = P.p) (hrJL : rJ.length = P.n)
    (hbJF : ∀ q : Fin P.p, f64IsFinite (bJ.getD q.val 0#64) = true)
    (hbJBox : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p curBs)).BoxFeas (fun q => f64ValRat (bJ.getD q.val 0#64)))
    (hrJF : ∀ k : Fin P.n, f64IsFinite (rJ.getD k.val 0#64) = true)
    (hrJDr : ∀ k : Fin P.n, (f64ValRat (rJ.getD k.val 0#64) -
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)).res (fun q => f64ValRat (bJ.getD q.val 0#64)) k).abs ≤
      drift0)
    (hmdF : f64IsFinite maxDBV = true) (hmdNN : 0 ≤ f64ValRat maxDBV)
    (_hx2F : f64IsFinite x2 = true) (_hx2NN : 0 ≤ f64ValRat x2)
    (_hx2Err : (f64ValRat x2 - (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p curBs)).colSq ⟨jBV.toNat, hjLt⟩).abs ≤
      2 * (P.n : Rat) * u64 * finSum (fun i => (P.X i ⟨jBV.toNat, hjLt⟩ *
        P.X i ⟨jBV.toNat, hjLt⟩).abs) + 2 * (P.n : Rat) * eta64)
    (_hxrF : f64IsFinite xr = true)
    (_hxrErr : (f64ValRat xr - dot (fun i => P.X i ⟨jBV.toNat, hjLt⟩)
      (fun i => f64ValRat (rJ.getD i.val 0#64))).abs ≤
      2 * (P.n : Rat) * u64 * finSum (fun i => (P.X i ⟨jBV.toNat, hjLt⟩ *
        f64ValRat (rJ.getD i.val 0#64)).abs) + 2 * (P.n : Rat) * eta64)
    (_hcurvRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2) (unpackFloat .d (pb.rhoWs.getD jBV.toNat 0#64))) curv)
    (hProx : ∀ {boldW lpW lnW loW hiW x2bW gW : BitVec 64},
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)
      let β0 : RVec P.p := fun q => f64ValRat (bJ.getD q.val 0#64)
      let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
      f64IsFinite boldW = true → f64ValRat boldW = β0 jF →
      f64IsFinite lpW = true → f64ValRat lpW = B_a.lamPos jF →
      f64IsFinite lnW = true → f64ValRat lnW = B_a.lamNeg jF →
      f64IsFinite loW = true → f64ValRat loW = B_a.lo jF →
      f64IsFinite hiW = true → f64ValRat hiW = B_a.hi jF →
      floatResultRel .d (UnpackedFloat.mul .binary64
        (unpackFloat .d x2) (unpackFloat .d boldW)) x2bW →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d x2bW) (unpackFloat .d xr)) gW →
      (f64IsFinite curv = true ∧ 0 < f64ValRat curv) ∧
      f64IsFinite gW = true ∧
      (∀ (xuncW bnewW : BitVec 64),
        (f64ValRat lpW < f64ValRat gW → ∃ numW : BitVec 64,
          floatResultRel .d (UnpackedFloat.sub .binary64
            (unpackFloat .d gW) (unpackFloat .d lpW)) numW ∧
          floatResultRel .d (UnpackedFloat.div .binary64
            (unpackFloat .d numW) (unpackFloat .d curv)) xuncW) →
        (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW → ∃ numW : BitVec 64,
          floatResultRel .d (UnpackedFloat.add .binary64
            (unpackFloat .d gW) (unpackFloat .d lnW)) numW ∧
          floatResultRel .d (UnpackedFloat.div .binary64
            (unpackFloat .d numW) (unpackFloat .d curv)) xuncW) →
        (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) → xuncW = 0#64) →
        (bnewW = if fcmpLeaf .gt .d (if fcmpLeaf .lt .d xuncW loW then loW else xuncW) hiW
                 then hiW else (if fcmpLeaf .lt .d xuncW loW then loW else xuncW)) →
        f64IsFinite bnewW = true ∧ B_a.lo jF ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B_a.hi jF ∧
        (f64ValRat bnewW - B_a.coordTarget β0 jF).abs ≤ epsC ∧
        ∀ (deltaW : BitVec 64),
          floatResultRel .d (UnpackedFloat.sub .binary64
            (unpackFloat .d boldW) (unpackFloat .d bnewW)) deltaW →
          f64IsFinite deltaW = true ∧
          f64IsFinite (deltaW &&& 0x7FFFFFFFFFFFFFFF#64) = true ∧
          (1 - u64) * (f64ValRat bnewW - β0 jF).abs ≤
            f64ValRat (deltaW &&& 0x7FFFFFFFFFFFFFFF#64)))
    (hResAdd : ∀ (iFin : Fin P.n) {bnewW deltaW xW rW prodW rNewW : BitVec 64},
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)
      let β0 : RVec P.p := fun q => f64ValRat (bJ.getD q.val 0#64)
      let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
      f64IsFinite bnewW = true → B_a.lo jF ≤ f64ValRat bnewW → f64ValRat bnewW ≤ B_a.hi jF →
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d (bJ.getD jBV.toNat 0#64)) (unpackFloat .d bnewW)) deltaW →
      f64IsFinite deltaW = true →
      f64IsFinite xW = true → f64ValRat xW = B_a.X iFin jF →
      f64IsFinite rW = true → (f64ValRat rW - B_a.res β0 iFin).abs ≤ drift0 →
      floatResultRel .d (UnpackedFloat.mul .binary64
        (unpackFloat .d deltaW) (unpackFloat .d xW)) prodW →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d rW) (unpackFloat .d prodW)) rNewW →
      f64IsFinite prodW = true ∧ f64IsFinite rNewW = true ∧
      (f64ValRat rNewW - B_a.res (setCoord β0 jF (f64ValRat bnewW)) iFin).abs ≤ drift1)
    (hmCol : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bJ tW rJ R mJ)
    (hCont : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64)) (vNew : Rat) (mU : Mem 64),
      let a := decodeAssign P.p curBs
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a
      let β0 : RVec P.p := fun q => f64ValRat (bJ.getD q.val 0#64)
      let β1 := setCoord β0 ⟨jBV.toNat, hjLt⟩ vNew
      bU.length = P.p → rU.length = P.n →
      (∀ q : Fin P.p, f64IsFinite (bU.getD q.val 0#64) = true) →
      (fun q : Fin P.p => f64ValRat (bU.getD q.val 0#64)) = β1 →
      B_a.lo ⟨jBV.toNat, hjLt⟩ ≤ vNew → vNew ≤ B_a.hi ⟨jBV.toNat, hjLt⟩ →
      (vNew - B_a.coordTarget β0 ⟨jBV.toNat, hjLt⟩).abs ≤ epsC →
      f64IsFinite mdN = true → f64ValRat maxDBV ≤ f64ValRat mdN →
      (1 - u64) * (vNew - β0 ⟨jBV.toNat, hjLt⟩).abs ≤ f64ValRat mdN →
      (∀ k : Fin P.n, f64IsFinite (rU.getD k.val 0#64) = true ∧
        (f64ValRat (rU.getD k.val 0#64) - B_a.res β1 k).abs ≤ drift1) →
      PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R mU →
      Jiter (iN, mdN, ()) mU) :
    wp Γ Q X (propCCoordUpdSub probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV sBV (Jiter, ())
      xjPtr iDot x2 xr curv) mJ := by
  subst hnBV hxjEq hs2
  let a := decodeAssign P.p curBs
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  let β0 : RVec P.p := fun q => f64ValRat (bJ.getD q.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hLpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
  have hne0 : a jF ≠ .fixed0 := by dsimp only [a]; rw [hf1]; decide
  have hlpE : pb.lpWs[jBV.toNat]'(by omega) = pb.lpWs.getD jBV.toNat 0#64 :=
    getElem_eq_getD pb.lpWs 0#64 (by omega) rfl
  have hlnE : pb.lnWs[jBV.toNat]'(by omega) = pb.lnWs.getD jBV.toNat 0#64 :=
    getElem_eq_getD pb.lnWs 0#64 (by omega) rfl
  have hloE : pb.loWs[jBV.toNat]'(by omega) = pb.loWs.getD jBV.toNat 0#64 :=
    getElem_eq_getD pb.loWs 0#64 (by omega) rfl
  have hhiE : pb.hiWs[jBV.toNat]'(by omega) = pb.hiWs.getD jBV.toNat 0#64 :=
    getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
  have hbE : bJ[jBV.toNat]'(by omega) = bJ.getD jBV.toNat 0#64 :=
    getElem_eq_getD bJ 0#64 (by omega) rfl
  have hlpF : f64IsFinite (pb.lpWs[jBV.toNat]'(by omega)) = true := hlpE ▸ hCoord.1
  have hlpV : f64ValRat (pb.lpWs[jBV.toNat]'(by omega)) = B_a.lamPos jF := hlpE ▸ hCoord.2.1
  have hlnF : f64IsFinite (pb.lnWs[jBV.toNat]'(by omega)) = true := hlnE ▸ hCoord.2.2.1
  have hlnV : f64ValRat (pb.lnWs[jBV.toNat]'(by omega)) = B_a.lamNeg jF := hlnE ▸ hCoord.2.2.2.1
  have hloDec := hCoord.2.2.2.2.2.2.1; rw [hlo jF] at hloDec
  have hhiDec := hCoord.2.2.2.2.2.2.2; rw [hhi jF] at hhiDec
  have ⟨hloF0, hloV0⟩ := decodeLo_some_eq hloDec
  have ⟨hhiF0, hhiV0⟩ := decodeHi_some_eq hhiDec
  have hloF : f64IsFinite (pb.loWs[jBV.toNat]'(by omega)) = true := hloE ▸ hloF0
  have hloV : f64ValRat (pb.loWs[jBV.toNat]'(by omega)) = B_a.lo jF := by
    dsimp only [B_a, leafBwenProb]; rw [ite_eq_right hne0]; exact hloE ▸ hloV0
  have hhiF : f64IsFinite (pb.hiWs[jBV.toNat]'(by omega)) = true := hhiE ▸ hhiF0
  have hhiV : f64ValRat (pb.hiWs[jBV.toNat]'(by omega)) = B_a.hi jF := by
    dsimp only [B_a, leafBwenProb]; rw [ite_eq_right hne0]; exact hhiE ▸ hhiV0
  have hboldF : f64IsFinite (bJ[jBV.toNat]'(by omega)) = true := hbE ▸ hbJF jF
  have hboldV : f64ValRat (bJ[jBV.toNat]'(by omega)) = β0 jF := by dsimp only [β0]; rw [hbE]
  have hMath0 : ∀ (x2bW gW : BitVec 64),
      floatResultRel .d (UnpackedFloat.mul .binary64
        (unpackFloat .d x2) (unpackFloat .d (bJ[jBV.toNat]'(by omega)))) x2bW →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d x2bW) (unpackFloat .d xr)) gW →
      _ := fun x2bW gW hx2bRel hgRel =>
    hProx hboldF hboldV hlpF hlpV hlnF hlnV hloF hloV hhiF hhiV hx2bRel hgRel
  clear hProx
  have hCurvProps : f64IsFinite curv = true ∧ 0 < f64ValRat curv := by
    obtain ⟨m0, hm0⟩ := floatResultRel_exists_d (UnpackedFloat.mul .binary64
      (unpackFloat .d x2) (unpackFloat .d (bJ[jBV.toNat]'(by omega))))
    obtain ⟨g0, hg0⟩ := floatResultRel_exists_d (UnpackedFloat.add .binary64
      (unpackFloat .d m0) (unpackFloat .d xr))
    exact (hMath0 m0 g0 hm0 hg0).1
  have hCurvNotBad : (curv &&& 0x7FF0000000000000#64) ≠ 0x7FF0000000000000#64 :=
    (f64IsFinite_iff_expMask curv).mp hCurvProps.1
  have hCurvGt0 : fcmpLeaf .gt .d curv 0#64 = true :=
    (fcmpLeaf_eq_rat_gt hCurvProps.1 f64IsFinite_zero).mpr
      (by rw [f64ValRat_zero]; exact hCurvProps.2)
  unfold propCCoordUpdSub; unfold PropColMem at hmCol
  sym =>
    fstep
    ftactic =>
      have hC1 : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64)) (vNew : Rat) (mU : Mem 64),
          bU.length = P.p → rU.length = P.n →
          (∀ q : Fin P.p, f64IsFinite (bU.getD q.val 0#64) = true) →
          (fun q : Fin P.p => f64ValRat (bU.getD q.val 0#64)) = setCoord β0 jF vNew →
          B_a.lo jF ≤ vNew → vNew ≤ B_a.hi jF →
          (vNew - B_a.coordTarget β0 jF).abs ≤ epsC →
          f64IsFinite mdN = true → f64ValRat maxDBV ≤ f64ValRat mdN →
          (1 - u64) * (vNew - β0 jF).abs ≤ f64ValRat mdN →
          (∀ k : Fin P.n, f64IsFinite (rU.getD k.val 0#64) = true ∧
            (f64ValRat (rU.getD k.val 0#64) - B_a.res (setCoord β0 jF vNew) k).abs ≤ drift1) →
          PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bU tW rU R mU →
          J (iN, mdN, ()) mU := fun iN mdN bU rU vNew mU h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hmU =>
        hJ (iN, mdN, ()) mU (by
          clear hResAdd hMath0 hCurvProps hCurvNotBad hCurvGt0
            hlpF hlpV hlnF hlnV hloF hloV hhiF hhiV hboldF hboldV
            hlpE hlnE hloE hhiE hloF0 hloV0 hhiF0 hhiV0
          sym =>
            fsteps_nogrp
            tactic => exact hCont iN mdN bU rU vNew mU h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hmU)
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
            rename_i x2bW hx2bRel hgRel
            let gW := r
            have hgF : f64IsFinite gW = true := (hMath0 x2bW gW hx2bRel hgRel).2.1
            have hnegLnF : f64IsFinite
                ((pb.lnWs[jBV.toNat]'(by omega)) ^^^ 0x8000000000000000#64) = true := by
              rw [f64IsFinite_fneg]; exact hlnF
            have hnegLnV : f64ValRat
                ((pb.lnWs[jBV.toNat]'(by omega)) ^^^ 0x8000000000000000#64) =
                -f64ValRat (pb.lnWs[jBV.toNat]'(by omega)) := f64ValRat_neg _
            refine wp_join_same (ts := [f64])
              (fun (z1, ()) =>
                (f64ValRat (pb.lpWs[jBV.toNat]'(by omega)) < f64ValRat gW →
                  ∃ numW, floatResultRel .d (UnpackedFloat.sub .binary64
                      (unpackFloat .d gW) (unpackFloat .d (pb.lpWs[jBV.toNat]'(by omega)))) numW ∧
                    floatResultRel .d (UnpackedFloat.div .binary64
                      (unpackFloat .d numW) (unpackFloat .d curv)) z1) ∧
                (¬(f64ValRat (pb.lpWs[jBV.toNat]'(by omega)) < f64ValRat gW) →
                  f64ValRat gW < -f64ValRat (pb.lnWs[jBV.toNat]'(by omega)) →
                  ∃ numW, floatResultRel .d (UnpackedFloat.add .binary64
                      (unpackFloat .d gW) (unpackFloat .d (pb.lnWs[jBV.toNat]'(by omega)))) numW ∧
                    floatResultRel .d (UnpackedFloat.div .binary64
                      (unpackFloat .d numW) (unpackFloat .d curv)) z1) ∧
                (¬(f64ValRat (pb.lpWs[jBV.toNat]'(by omega)) < f64ValRat gW) →
                  ¬(f64ValRat gW < -f64ValRat (pb.lnWs[jBV.toNat]'(by omega))) →
                  z1 = 0#64))
              ?_ (fun Jz1 hJz1 => by
                clear hMath0 hResAdd hC1 hCurvProps hCurvNotBad hCurvGt0
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hgt := (fcmpLeaf_eq_rat_gt hgF hlpF).mp (by assumption)
                      exact ⟨fun _ => ⟨_, by assumption, by assumption⟩,
                        fun h => absurd hgt h, fun h => absurd hgt h⟩
                  · ftactic =>
                      have hng : ¬(f64ValRat (pb.lpWs[jBV.toNat]'(by omega)) < f64ValRat gW) :=
                        fun hc => Bool.noConfusion
                          (((fcmpLeaf_eq_rat_gt hgF hlpF).mpr hc).symm.trans (by assumption))
                      refine wp_join_same (ts := [f64])
                        (fun (z1, ()) =>
                          (f64ValRat gW < -f64ValRat (pb.lnWs[jBV.toNat]'(by omega)) →
                            ∃ numW, floatResultRel .d (UnpackedFloat.add .binary64
                                (unpackFloat .d gW)
                                (unpackFloat .d (pb.lnWs[jBV.toNat]'(by omega)))) numW ∧
                              floatResultRel .d (UnpackedFloat.div .binary64
                                (unpackFloat .d numW) (unpackFloat .d curv)) z1) ∧
                          (¬(f64ValRat gW < -f64ValRat (pb.lnWs[jBV.toNat]'(by omega))) →
                            z1 = 0#64))
                        (fun _ (z1, ()) ⟨hN, hZ⟩ =>
                          hJz1 (z1, ()) ⟨fun h => absurd h hng, fun _ => hN, fun _ => hZ⟩)
                        (fun Jz1b hJz1b => by
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hlt := (fcmpLeaf_eq_rat_lt hgF hnegLnF).mp (by assumption)
                                rw [hnegLnV] at hlt
                                exact ⟨fun _ => ⟨_, by assumption, by assumption⟩,
                                  fun h => absurd hlt h⟩
                            · tactic =>
                                have hnlt :
                                    ¬(f64ValRat gW < -f64ValRat (pb.lnWs[jBV.toNat]'(by omega))) :=
                                  fun hc => Bool.noConfusion
                                    (((fcmpLeaf_eq_rat_lt hgF hnegLnF).mpr
                                      (by rw [hnegLnV]; exact hc)).symm.trans (by assumption))
                                exact ⟨fun h => absurd h hnlt, fun _ => rfl⟩))
            rintro _ ⟨z1, ⟨⟩⟩ ⟨hP, hN, hZ⟩
            exact propC_coord_clamp_wp rfl (by omega) (by omega) hmCol fun z3 hz3 => by
              have hbRes := (hMath0 x2bW gW hx2bRel hgRel).2.2 z1 z3 hP hN hZ hz3
              exact propC_coord_apply_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi)
                (hcurv := hcurv) (_Rg := Rg) rfl rfl hVal hjLt hDrMono hbJL hrJL hbE
                hbJF hbJBox hrJF hrJDr hmdF hmdNN hbRes.1 hbRes.2.1 hbRes.2.2.1
                hbRes.2.2.2.1
                (fun deltaW hrel => by rw [hbE]; exact hbRes.2.2.2.2 deltaW hrel)
                (fun iFin {_ _ _ _ _} hdel hdelF hxF hxV hrF hrDr hpR hrR =>
                  hResAdd iFin hbRes.1 hbRes.2.1 hbRes.2.2.1 (hbE ▸ hdel) hdelF hxF hxV hrF hrDr
                    hpR hrR)
                hmCol hC1

private theorem propC_coord_dot_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV xjPtr : BitVec 64} {sBV : BitVec 8}
    {Jiter : Cont [i64, f64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {lam0Ws bJ tW rJ : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mJ : Mem 64} {drift0 : Rat}
    (hnBV : nBV = ps.n) (hxjEq : xjPtr = ps.pX + jBV * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hjLt : jBV.toNat < P.p)
    (hDrMax : drift0 ≤ l0CardDeltaRMax Rg)
    (hrJL : rJ.length = P.n)
    (hbJBox : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p curBs)).BoxFeas (fun q => f64ValRat (bJ.getD q.val 0#64)))
    (hrJF : ∀ k : Fin P.n, f64IsFinite (rJ.getD k.val 0#64) = true)
    (hrJDr : ∀ k : Fin P.n, (f64ValRat (rJ.getD k.val 0#64) -
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)).res (fun q => f64ValRat (bJ.getD q.val 0#64)) k).abs ≤
      drift0)
    (hmCol : PropColMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs jBV bJ tW rJ R mJ)
    (hUpd : ∀ (iDot x2 xr curv : BitVec 64),
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)
      let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
      f64IsFinite x2 = true → 0 ≤ f64ValRat x2 →
      (f64ValRat x2 - B_a.colSq jF).abs ≤
        2 * (P.n : Rat) * u64 * finSum (fun i => (P.X i jF * P.X i jF).abs) +
          2 * (P.n : Rat) * eta64 →
      f64IsFinite xr = true →
      (f64ValRat xr - dot (fun i => P.X i jF) (fun i => f64ValRat (rJ.getD i.val 0#64))).abs ≤
        2 * (P.n : Rat) * u64 * finSum (fun i => (P.X i jF * f64ValRat (rJ.getD i.val 0#64)).abs) +
          2 * (P.n : Rat) * eta64 →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d x2) (unpackFloat .d (pb.rhoWs.getD jBV.toNat 0#64))) curv →
      wp Γ Q X (propCCoordUpdSub probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV sBV (Jiter, ())
        xjPtr iDot x2 xr curv) mJ) :
    wp Γ Q X (propCCoordSub probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV sBV (Jiter, ()) xjPtr)
      mJ := by
  subst hnBV hxjEq
  let a := decodeAssign P.p curBs
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hRhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcolLen : ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take ps.n.toNat).length = P.n := by
    rw [hPn]; exact col_take_len hXLen hjLt
  unfold propCCoordSub; unfold PropColMem at hmCol
  refine wp_loop_inv_same (ts := [i64, f64, f64])
    (fun (i, x2, xr, ()) => i.toNat ≤ P.n ∧ f64IsFinite x2 = true ∧ 0 ≤ f64ValRat x2 ∧
      f64IsFinite xr = true ∧ (i.toNat = 0 → f64ValRat x2 = 0 ∧ f64ValRat xr = 0) ∧
      (f64ValRat x2 - rangeSum 0 i.toNat (fun k => P.X k jF * P.X k jF)).abs ≤
        (ratPow (1 + u64) i.toNat - 1) * rangeSum 0 i.toNat (fun k => (P.X k jF * P.X k jF).abs) +
          (i.toNat : Rat) * ratPow (1 + u64) i.toNat * eta64 ∧
      (f64ValRat xr -
          rangeSum 0 i.toNat (fun k => P.X k jF * f64ValRat (rJ.getD k.val 0#64))).abs ≤
        (ratPow (1 + u64) i.toNat - 1) *
          rangeSum 0 i.toNat (fun k => (P.X k jF * f64ValRat (rJ.getD k.val 0#64)).abs) +
          (i.toNat : Rat) * ratPow (1 + u64) i.toNat * eta64)
    (fun (i, _, _, ()) => P.n - i.toNat)
    (fun Ji hJi => ?_) (fun Ji (i, x2, xr, ()) hinvI ihI => ?_)
  · sym =>
      fsteps
      tactic =>
        have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
        refine ⟨Nat.zero_le _, f64IsFinite_zero, by rw [hz0]; exact Rat.le_refl,
          f64IsFinite_zero, fun _ => ⟨hz0, hz0⟩, ?_, ?_⟩
        · rw [show ((0 : BitVec 64)).toNat = 0 from rfl, rangeSum_zero_eq, rangeSum_zero_eq,
            hz0, ratPow_zero]; simp; grind
        · rw [show ((0 : BitVec 64)).toNat = 0 from rfl, rangeSum_zero_eq, rangeSum_zero_eq,
            hz0, ratPow_zero]; simp; grind
  · rcases hinvI with ⟨hiLe, hx2F, hx2NN, hxrF, h0Z, hx2E, hxrE⟩
    sym =>
      fsteps_nogrp
      · tactic =>
          have hiLt : i.toNat < P.n := by omega
          have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
          rw [hi1]; omega
      · tactic =>
          have hiLt : i.toNat < P.n := by omega
          have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
          have hSt := propC_ccd_dot_step (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
            (Rg := Rg) (a := a)
            (xW := ((pb.xWs.drop (jBV.toNat * ps.n.toNat)).take ps.n.toNat)[i.toNat]'(by omega))
            (rW := rJ[i.toNat]'(by omega)) hiLt jF hPpMax hDrMax hbJBox hrJF hrJDr
            hx2F hx2NN hxrF h0Z hx2E hxrE
            (by
              rw [getElem_eq_getD _ 0#64 (by omega) rfl, hPn, col_take_getD hiLt]
              exact (hxVal ⟨i.toNat, hiLt⟩ jF).1)
            (by
              rw [getElem_eq_getD _ 0#64 (by omega) rfl, hPn, col_take_getD hiLt]
              exact (hxVal ⟨i.toNat, hiLt⟩ jF).2)
            (getElem_eq_getD rJ 0#64 (by omega) rfl)
            (by assumption) (by assumption) (by assumption) (by assumption)
          rw [hi1]
          exact ⟨by omega, hSt.1, hSt.2.1, hSt.2.2.1, fun h => by omega, hSt.2.2.2.1, hSt.2.2.2.2⟩
      · tactic =>
          have hiEq : i.toNat = P.n := by omega
          rw [hiEq] at hx2E hxrE
          have hx2Fin := rn_dot_finish (x := fun k => P.X k jF) (y := fun k => P.X k jF)
            P.hn.2 hx2E
          have hxrFin := rn_dot_finish (x := fun k => P.X k jF)
            (y := fun k => f64ValRat (rJ.getD k.val 0#64)) P.hn.2 hxrE
          have hrhoE : pb.rhoWs[jBV.toNat]'(by omega) = pb.rhoWs.getD jBV.toNat 0#64 :=
            getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl
          exact hUpd i x2 xr _ hx2F hx2NN hx2Fin hxrF hxrFin (by rw [← hrhoE]; assumption)

public theorem propC_coord_gen_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV xjPtr : BitVec 64} {sBV : BitVec 8}
    {Jiter : Cont [i64, f64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {lam0Ws bJ tW rJ : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mJ : Mem 64} {epsC drift0 drift1 : Rat}
    (hnBV : nBV = ps.n) (hxjEq : xjPtr = ps.pX + jBV * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hjLt : jBV.toNat < P.p)
    (hDrMax : drift0 ≤ l0CardDeltaRMax Rg) (hDrMono : drift0 ≤ drift1)
    (hs2 : sBV = 2#8) (hf1 : decodeAssign P.p curBs ⟨jBV.toNat, hjLt⟩ = .fixed1)
    (hbJL : bJ.length = P.p) (hrJL : rJ.length = P.n)
    (hbJF : ∀ q : Fin P.p, f64IsFinite (bJ.getD q.val 0#64) = true)
    (hbJBox : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p curBs)).BoxFeas (fun q => f64ValRat (bJ.getD q.val 0#64)))
    (hrJF : ∀ k : Fin P.n, f64IsFinite (rJ.getD k.val 0#64) = true)
    (hrJDr : ∀ k : Fin P.n, (f64ValRat (rJ.getD k.val 0#64) -
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)).res (fun q => f64ValRat (bJ.getD q.val 0#64)) k).abs ≤
      drift0)
    (hmdF : f64IsFinite maxDBV = true) (hmdNN : 0 ≤ f64ValRat maxDBV)
    (hProx : ∀ {x2 xr curv boldW lpW lnW loW hiW x2bW gW : BitVec 64},
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)
      let β0 : RVec P.p := fun q => f64ValRat (bJ.getD q.val 0#64)
      let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
      f64IsFinite x2 = true → 0 ≤ f64ValRat x2 →
      (f64ValRat x2 - B_a.colSq jF).abs ≤
        2 * (P.n : Rat) * u64 * finSum (fun i => (P.X i jF * P.X i jF).abs) +
          2 * (P.n : Rat) * eta64 →
      f64IsFinite xr = true →
      (f64ValRat xr - dot (fun i => P.X i jF) (fun i => f64ValRat (rJ.getD i.val 0#64))).abs ≤
        2 * (P.n : Rat) * u64 * finSum (fun i => (P.X i jF * f64ValRat (rJ.getD i.val 0#64)).abs) +
          2 * (P.n : Rat) * eta64 →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d x2) (unpackFloat .d (pb.rhoWs.getD jBV.toNat 0#64))) curv →
      f64IsFinite boldW = true → f64ValRat boldW = β0 jF →
      f64IsFinite lpW = true → f64ValRat lpW = B_a.lamPos jF →
      f64IsFinite lnW = true → f64ValRat lnW = B_a.lamNeg jF →
      f64IsFinite loW = true → f64ValRat loW = B_a.lo jF →
      f64IsFinite hiW = true → f64ValRat hiW = B_a.hi jF →
      floatResultRel .d (UnpackedFloat.mul .binary64
        (unpackFloat .d x2) (unpackFloat .d boldW)) x2bW →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d x2bW) (unpackFloat .d xr)) gW →
      (f64IsFinite curv = true ∧ 0 < f64ValRat curv) ∧
      f64IsFinite gW = true ∧
      (∀ (xuncW bnewW : BitVec 64),
        (f64ValRat lpW < f64ValRat gW → ∃ numW : BitVec 64,
          floatResultRel .d (UnpackedFloat.sub .binary64
            (unpackFloat .d gW) (unpackFloat .d lpW)) numW ∧
          floatResultRel .d (UnpackedFloat.div .binary64
            (unpackFloat .d numW) (unpackFloat .d curv)) xuncW) →
        (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW → ∃ numW : BitVec 64,
          floatResultRel .d (UnpackedFloat.add .binary64
            (unpackFloat .d gW) (unpackFloat .d lnW)) numW ∧
          floatResultRel .d (UnpackedFloat.div .binary64
            (unpackFloat .d numW) (unpackFloat .d curv)) xuncW) →
        (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) → xuncW = 0#64) →
        (bnewW = if fcmpLeaf .gt .d (if fcmpLeaf .lt .d xuncW loW then loW else xuncW) hiW
                 then hiW else (if fcmpLeaf .lt .d xuncW loW then loW else xuncW)) →
        f64IsFinite bnewW = true ∧ B_a.lo jF ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B_a.hi jF ∧
        (f64ValRat bnewW - B_a.coordTarget β0 jF).abs ≤ epsC ∧
        ∀ (deltaW : BitVec 64),
          floatResultRel .d (UnpackedFloat.sub .binary64
            (unpackFloat .d boldW) (unpackFloat .d bnewW)) deltaW →
          f64IsFinite deltaW = true ∧
          f64IsFinite (deltaW &&& 0x7FFFFFFFFFFFFFFF#64) = true ∧
          (1 - u64) * (f64ValRat bnewW - β0 jF).abs ≤
            f64ValRat (deltaW &&& 0x7FFFFFFFFFFFFFFF#64)))
    (hResAdd : ∀ (iFin : Fin P.n) {bnewW deltaW xW rW prodW rNewW : BitVec 64},
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)
      let β0 : RVec P.p := fun q => f64ValRat (bJ.getD q.val 0#64)
      let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
      f64IsFinite bnewW = true → B_a.lo jF ≤ f64ValRat bnewW → f64ValRat bnewW ≤ B_a.hi jF →
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d (bJ.getD jBV.toNat 0#64)) (unpackFloat .d bnewW)) deltaW →
      f64IsFinite deltaW = true →
      f64IsFinite xW = true → f64ValRat xW = B_a.X iFin jF →
      f64IsFinite rW = true → (f64ValRat rW - B_a.res β0 iFin).abs ≤ drift0 →
      floatResultRel .d (UnpackedFloat.mul .binary64
        (unpackFloat .d deltaW) (unpackFloat .d xW)) prodW →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d rW) (unpackFloat .d prodW)) rNewW →
      f64IsFinite prodW = true ∧ f64IsFinite rNewW = true ∧
      (f64ValRat rNewW - B_a.res (setCoord β0 jF (f64ValRat bnewW)) iFin).abs ≤ drift1)
    (hmJ : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bJ tW rJ R mJ)
    (hCont : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64)) (vNew : Rat) (mU : Mem 64),
      let a := decodeAssign P.p curBs
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a
      let β0 : RVec P.p := fun q => f64ValRat (bJ.getD q.val 0#64)
      let β1 := setCoord β0 ⟨jBV.toNat, hjLt⟩ vNew
      bU.length = P.p → rU.length = P.n →
      (∀ q : Fin P.p, f64IsFinite (bU.getD q.val 0#64) = true) →
      (fun q : Fin P.p => f64ValRat (bU.getD q.val 0#64)) = β1 →
      B_a.lo ⟨jBV.toNat, hjLt⟩ ≤ vNew → vNew ≤ B_a.hi ⟨jBV.toNat, hjLt⟩ →
      (vNew - B_a.coordTarget β0 ⟨jBV.toNat, hjLt⟩).abs ≤ epsC →
      f64IsFinite mdN = true → f64ValRat maxDBV ≤ f64ValRat mdN →
      (1 - u64) * (vNew - β0 ⟨jBV.toNat, hjLt⟩).abs ≤ f64ValRat mdN →
      (∀ k : Fin P.n, f64IsFinite (rU.getD k.val 0#64) = true ∧
        (f64ValRat (rU.getD k.val 0#64) - B_a.res β1 k).abs ≤ drift1) →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tW rU R mU →
      Jiter (iN, mdN, ()) mU) :
    wp Γ Q X (propCCoordSub probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV sBV (Jiter, ()) xjPtr)
      mJ := by
  have hmCol := (propMem_iff_colMem bJ tW rJ mJ hVal hl0 hjLt).mp hmJ
  exact propC_coord_dot_loop_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv) (Rg := Rg)
    hnBV hxjEq hVal hjLt hDrMax hrJL hbJBox hrJF hrJDr hmCol
    fun iDot x2 xr curv hx2F hx2NN hx2Fin hxrF hxrFin hcurvR =>
      propC_coord_upd_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv) (Rg := Rg)
        hnBV hxjEq hVal hjLt hDrMono hs2 hf1 hbJL hrJL hbJF hbJBox hrJF hrJDr hmdF hmdNN
        hx2F hx2NN hx2Fin hxrF hxrFin hcurvR
        (fun hbF hbV hlpF hlpV hlnF hlnV hloF hloV hhiF hhiV hx2bR hgR =>
          hProx hx2F hx2NN hx2Fin hxrF hxrFin hcurvR hbF hbV hlpF hlpV hlnF hlnV hloF hloV
            hhiF hhiV hx2bR hgR)
        hResAdd hmCol
        fun iN mdN bU rU vNew mU h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hmU =>
          hCont iN mdN bU rU vNew mU h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
            ((propMem_iff_colMem bU tW rU mU hVal hl0 hjLt).mpr hmU)

public theorem propC_coord_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV xjPtr : BitVec 64} {sBV : BitVec 8}
    {Jiter : Cont [i64, f64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {lam0Ws bJ tW rJ : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {mJ : Mem 64} {t : Nat}
    (hnBV : nBV = ps.n) (hxjEq : xjPtr = ps.pX + jBV * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P)
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hjLt : jBV.toNat < P.p) (ht : t ≤ 3 * P.p)
    (hs2 : sBV = 2#8) (hf1 : decodeAssign P.p curBs ⟨jBV.toNat, hjLt⟩ = .fixed1)
    (hbJL : bJ.length = P.p) (hrJL : rJ.length = P.n)
    (hbJF : ∀ q : Fin P.p, f64IsFinite (bJ.getD q.val 0#64) = true)
    (hbJBox : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p curBs)).BoxFeas (fun q => f64ValRat (bJ.getD q.val 0#64)))
    (hrJF : ∀ k : Fin P.n, f64IsFinite (rJ.getD k.val 0#64) = true)
    (hrJDr : ∀ k : Fin P.n, (f64ValRat (rJ.getD k.val 0#64) -
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p curBs)).res (fun q => f64ValRat (bJ.getD q.val 0#64)) k).abs ≤
      l0CardDriftBound Rg t)
    (hmdF : f64IsFinite maxDBV = true) (hmdNN : 0 ≤ f64ValRat maxDBV)
    (hmJ : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bJ tW rJ R mJ)
    (hCont : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64)) (vNew : Rat) (mU : Mem 64),
      let a := decodeAssign P.p curBs
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a
      let β0 : RVec P.p := fun q => f64ValRat (bJ.getD q.val 0#64)
      let β1 := setCoord β0 ⟨jBV.toNat, hjLt⟩ vNew
      bU.length = P.p → rU.length = P.n →
      (∀ q : Fin P.p, f64IsFinite (bU.getD q.val 0#64) = true) →
      (fun q : Fin P.p => f64ValRat (bU.getD q.val 0#64)) = β1 →
      B_a.lo ⟨jBV.toNat, hjLt⟩ ≤ vNew → vNew ≤ B_a.hi ⟨jBV.toNat, hjLt⟩ →
      (vNew - B_a.coordTarget β0 ⟨jBV.toNat, hjLt⟩).abs ≤ l0CardEpsCoord Rg →
      f64IsFinite mdN = true → f64ValRat maxDBV ≤ f64ValRat mdN →
      (1 - u64) * (vNew - β0 ⟨jBV.toNat, hjLt⟩).abs ≤ f64ValRat mdN →
      (∀ k : Fin P.n, f64IsFinite (rU.getD k.val 0#64) = true ∧
        (f64ValRat (rU.getD k.val 0#64) - B_a.res β1 k).abs ≤ l0CardDriftBound Rg (t + 1)) →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tW rU R mU →
      Jiter (iN, mdN, ()) mU) :
    wp Γ Q X (propCCoordSub probPtr lam0Ptr stPtr nBV phaseBV jBV maxDBV sBV (Jiter, ()) xjPtr)
      mJ := by
  let a := decodeAssign P.p curBs
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let R_a := leafRegimeOf Pl0 Rg a
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
  exact propC_coord_gen_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv) (Rg := Rg)
    hnBV hxjEq hVal hjLt (l0CardDriftBound_le_max Rg hPpMax ht)
    (l0CardDriftBound_mono Rg (Nat.le_succ t)) hs2 hf1 hbJL hrJL hbJF hbJBox hrJF hrJDr
    hmdF hmdNN
    (fun {x2 xr curv boldW lpW lnW loW hiW x2bW gW} hx2F hx2NN hx2E hxrF hxrE hcurvR
        hbF hbV hlpF hlpV hlnF hlnV hloF hloV hhiF hhiV hx2bR hgR => by
      have h := l0_card_coord_curv_g_prox R_a hPpMax hReg.1 hReg.2.1 ht jF hbJBox hrJDr
        hx2F hx2NN hx2E hxrF hxrE hCoord.2.2.2.2.1 hCoord.2.2.2.2.2.1
        hbF hbV hlpF hlpV hlnF hlnV hloF hloV hhiF hhiV hcurvR hx2bR hgR
      exact ⟨⟨h.1.1, h.1.2.2.1⟩, h.2.1.2.1, fun xuncW bnewW h1 h2 h3 h4 =>
        let r := h.2.2 xuncW bnewW h1 h2 h3 h4
        ⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2⟩⟩)
    (fun iFin {bnewW deltaW xW rW prodW rNewW} hbnewF hbnewLo hbnewHi hdel hdelF
        hxF hxV hrF hrDr hpR hrR =>
      l0_card_res_add_step R_a hPpMax ht jF iFin hbJBox (hbJF jF) rfl hbnewF ⟨hbnewLo, hbnewHi⟩
        hdel hdelF hxF hxV hrF hrDr hpR hrR)
    hmJ hCont

#assert_std3 propC_coord_gen_wp
#assert_std3 propC_coord_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeCoordComp
