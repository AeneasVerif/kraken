/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedTreeCoercive
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedCoordMath
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedPolyKMath
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedRscMath
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualHalfCoordComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.RelaxedSpecs`: CR-3 Relaxed Completeness Contracts (`<= std3`)

Defines the CR-3 relaxed completeness regimes and additive `specOr` contracts for the 55-function
`Src.L0CardSolver.bwenL0CardSolverMod` (`39` relaxed checker specs + `16` relaxed solver specs):
1. **Regime 1 (`ρ > 0`, Support-`K` + Polynomial Tree Bound):** `l0CardPolyKFpFloor` (`p`-free for
   `.atMost K`), `l0CardPolyKIterBound`, `cardTreeBound p K = 2 * binomSum p K - 1 ≤ effMaxNodes`,
   `p ≤ 16384`, `leaf_iters ≤ 2^32`.
2. **Regime 2 (`ρ = 0` Pure BSS under `RestrictedStrongConvex P K μK`):** `∀ j, P.rho j = 0`,
   `pow2Z (-200) ≤ μK`, `L0CardRscTolOk`, logarithmic `l0CardRscIterBound` (`rscLogIterBound`),
   ZERO `1 / ρMin`, ZERO `βstar` existence!
3. **Closed 55-Function Table & Env (`bwenL0CardRelaxedSpecs`, `bwenL0CardRelaxedEnv`):** Upgrades
   `"bwen_coord_conj_hi_p"` with `bwenCoordConjHiPGenCompSpec` (supporting `ρ = 0` + support-`K`)
   and layers relaxed `*KCompSpec` contracts onto the 6 completeness-critical `bwen_l0_card_*` fns.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedSpecs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedTreeCoercive
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedCoordMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedPolyKMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedRscMath

@[expose] public section

/-! ## 1. Unified CR-3 Relaxed Leaf Regime & Byte-Level Preconditions -/

/-- Unified CR-3 relaxed leaf completeness regime (`M = 1`, BOTH `.atMost K` & `.exact K`):
either **Regime 1 (`ρ > 0` support-`K`)** OR **Regime 2 (`ρ = 0` Pure BSS RSC `μK > 0`)**. -/
def L0CardRelaxedLeafOk (P : UnifiedProb) (lam0 : RVec P.p) (hl0 : L0CardValidProb P lam0)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat)
    (K : Nat) (exactCard : Bool) (tol : Rat) (sweeps : Nat) : Prop :=
  0 ≤ M_lam0 ∧ M_lam0 ≤ pow2Z 200 ∧ (∀ j : Fin P.p, lam0 j ≤ M_lam0) ∧
  ((0 < Rg.ρMin ∧ Rg.cMin = Rg.ρMin ∧
    l0CardPolyKFpFloor Rg K M_lam0 exactCard < tol ∧
    l0CardPolyKIterBound Rg K M_lam0 tol exactCard ≤ sweeps) ∨
   (∃ μK : Rat,
    (∀ j : Fin P.p, P.rho j = 0) ∧
    pow2Z (-200) ≤ μK ∧
    RestrictedStrongConvex (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) K μK ∧
    L0CardRscTolOk Rg K μK M_lam0 tol exactCard ∧
    l0CardRscIterBound Rg K μK tol ≤ sweeps))

/-- Unified CR-3 leaf-CCD postcondition emitted by `bwen_l0_card_node_propose` at a complete leaf
(`u = 0, k1 ≤ K`) — discharges BOTH Regime 1 (`ρ > 0` support-`K`) and Regime 2 (`ρ = 0` RSC). -/
def L0CardRelaxedCcdPost {P : UnifiedProb} {lam0 : RVec P.p} {hl0 : L0CardValidProb P lam0}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    (M_lam0 : Rat) (K : Nat) (exactCard : Bool) (tol : Rat) (sweeps : Nat)
    (a : Fin P.p → NodeState) (β_ccd : RVec P.p) : Prop :=
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  (0 < Rg.ρMin ∧ Rg.cMin = Rg.ρMin ∧
    l0CardPolyKFpFloor Rg K M_lam0 exactCard < tol ∧
    l0CardPolyKIterBound Rg K M_lam0 tol exactCard ≤ sweeps ∧
    ((∀ γ : RVec P.p, B_a.BoxFeas γ →
      B_a.obj β_ccd - B_a.obj γ ≤
        ratPow (bwenCycleFactorQ K Rg.ρMin (l0LeafLipK P.n K Rg.M_X)) sweeps *
          l0LeafH0K P.n Rg.M_y +
        l0LeafECycK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin /
          (1 - bwenCycleFactorQ K Rg.ρMin (l0LeafLipK P.n K Rg.M_X))) ∨
    B_a.obj β_ccd - B_a.dualObj (B_a.res β_ccd) ≤
      l0CardStopGapK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin)) ∨
  (∃ μK : Rat, (∀ j : Fin P.p, P.rho j = 0) ∧ pow2Z (-200) ≤ μK ∧
    RestrictedStrongConvex Pl0 K μK ∧
    L0CardRscTolOk Rg K μK M_lam0 tol exactCard ∧
    l0CardRscIterBound Rg K μK tol ≤ sweeps ∧
    ((∀ γ : RVec P.p, B_a.BoxFeas γ →
      B_a.obj β_ccd - B_a.obj γ ≤
        ratPow (rscCycleFactorQ K μK (l0CardRscLMax P.n Rg.M_X)) sweeps * l0LeafH0K P.n Rg.M_y +
        l0CardRscECyc P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK /
          (1 - rscCycleFactorQ K μK (l0CardRscLMax P.n Rg.M_X))) ∨
    (∀ γ : RVec P.p, B_a.BoxFeas γ →
      B_a.obj β_ccd - B_a.obj γ ≤
        l0CardRscStopSubopt P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ μK)))

/-- **Byte-Level Unified CR-3 Relaxed Completeness Precondition (`BwenL0CardRelaxedPre`):**
Admits BOTH Regime 1 (`ρ > 0`, `p`-free support-`K` FP floor) AND Regime 2 (`ρ = 0` Pure BSS
under `RestrictedStrongConvex P K μK` with logarithmic `rscLogIterBound`), up to `P.p ≤ 16384`,
`leaf_iters ≤ 2^32`, and polynomial tree budget `2 * binomSum P.p K - 1 ≤ effMaxNodes`! -/
def BwenL0CardRelaxedPre (probBytes cfgBytes : List UInt8) (workLen : Nat) : Prop :=
  ∃ (pws cws : List (BitVec 64)) (P : UnifiedProb) (lam0 : RVec P.p)
    (hl0 : L0CardValidProb P lam0) (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat)
    (β_feas : RVec P.p),
    bytes64 pws = probBytes ∧ bytes64 cws = cfgBytes ∧
    decodeProbWords pws = some P ∧
    let tolBit := cws.getD 0 0#64
    let maxNodesBit := cws.getD 1 0#64
    let flagsBit := cws.getD 2 0#64
    let kBit := cws.getD 3 0#64
    let exactCard := ((flagsBit &&& 1#64) != 0#64)
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    (flagsBit &&& 8#64) = 0#64 ∧ ((flagsBit >>> 8) &&& 255#64).toNat = 1 ∧ kBit.toNat ≤ P.p ∧
    (if (flagsBit &&& 4#64) == 0#64 then cws.length = 4 + P.p
     else ∃ warmCnt : Nat, cws.getD (4 + P.p) 0#64 = BitVec.ofNat 64 warmCnt ∧
       warmCnt ≤ 1 ∧ cws.length = 5 + P.p + warmCnt * P.p) ∧
    (∀ j : Fin P.p, f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
    bwenL0CardWorkBytes P.n P.p 1 0 ≤ workLen ∧ workLen % 8 = 0 ∧
    2 * binomSum P.p kBit.toNat - 1 ≤ l0CardEffMaxNodes maxNodesBit ∧
    L0CardRelaxedLeafOk P lam0 hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 kBit.toNat exactCard
      (f64ValRat tolBit) (l0CardEffLeafIters flagsBit) ∧
    P.BoxFeas β_feas ∧ CardFeas (decodeCardMode flagsBit kBit.toNat) β_feas

/-- **Named Regime 1 (`ρ > 0` Support-`K` + Polynomial `(p + 1)^K` Budget) Precondition:** -/
def BwenL0CardPolyKPre (probBytes cfgBytes : List UInt8) (workLen : Nat) : Prop :=
  ∃ (pws cws : List (BitVec 64)) (P : UnifiedProb) (lam0 : RVec P.p)
    (_hl0 : L0CardValidProb P lam0) (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat)
    (β_feas : RVec P.p),
    bytes64 pws = probBytes ∧ bytes64 cws = cfgBytes ∧
    decodeProbWords pws = some P ∧
    0 < Rg.ρMin ∧ Rg.cMin = Rg.ρMin ∧
    0 ≤ M_lam0 ∧ M_lam0 ≤ pow2Z 200 ∧ (∀ j : Fin P.p, lam0 j ≤ M_lam0) ∧
    let tolBit := cws.getD 0 0#64
    let maxNodesBit := cws.getD 1 0#64
    let flagsBit := cws.getD 2 0#64
    let kBit := cws.getD 3 0#64
    let exactCard := ((flagsBit &&& 1#64) != 0#64)
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    (flagsBit &&& 8#64) = 0#64 ∧ ((flagsBit >>> 8) &&& 255#64).toNat = 1 ∧ kBit.toNat ≤ P.p ∧
    (if (flagsBit &&& 4#64) == 0#64 then cws.length = 4 + P.p
     else ∃ warmCnt : Nat, cws.getD (4 + P.p) 0#64 = BitVec.ofNat 64 warmCnt ∧
       warmCnt ≤ 1 ∧ cws.length = 5 + P.p + warmCnt * P.p) ∧
    (∀ j : Fin P.p, f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
    bwenL0CardWorkBytes P.n P.p 1 0 ≤ workLen ∧ workLen % 8 = 0 ∧
    2 * binomSum P.p kBit.toNat - 1 ≤ l0CardEffMaxNodes maxNodesBit ∧
    l0CardPolyKFpFloor Rg kBit.toNat M_lam0 exactCard < f64ValRat tolBit ∧
    l0CardPolyKIterBound Rg kBit.toNat M_lam0 (f64ValRat tolBit) exactCard ≤
      l0CardEffLeafIters flagsBit ∧
    P.BoxFeas β_feas ∧ CardFeas (decodeCardMode flagsBit kBit.toNat) β_feas

/-- **Named Regime 2 (`ρ = 0` Pure BSS under `RestrictedStrongConvex P K μK`) Precondition:** -/
def BwenL0CardRscPre (probBytes cfgBytes : List UInt8) (workLen : Nat) : Prop :=
  ∃ (pws cws : List (BitVec 64)) (P : UnifiedProb) (lam0 : RVec P.p)
    (hl0 : L0CardValidProb P lam0) (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 μK : Rat)
    (β_feas : RVec P.p),
    bytes64 pws = probBytes ∧ bytes64 cws = cfgBytes ∧
    decodeProbWords pws = some P ∧
    (∀ j : Fin P.p, P.rho j = 0) ∧
    pow2Z (-200) ≤ μK ∧
    0 ≤ M_lam0 ∧ M_lam0 ≤ pow2Z 200 ∧ (∀ j : Fin P.p, lam0 j ≤ M_lam0) ∧
    let tolBit := cws.getD 0 0#64
    let maxNodesBit := cws.getD 1 0#64
    let flagsBit := cws.getD 2 0#64
    let kBit := cws.getD 3 0#64
    let exactCard := ((flagsBit &&& 1#64) != 0#64)
    RestrictedStrongConvex (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) kBit.toNat μK ∧
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    (flagsBit &&& 8#64) = 0#64 ∧ ((flagsBit >>> 8) &&& 255#64).toNat = 1 ∧ kBit.toNat ≤ P.p ∧
    (if (flagsBit &&& 4#64) == 0#64 then cws.length = 4 + P.p
     else ∃ warmCnt : Nat, cws.getD (4 + P.p) 0#64 = BitVec.ofNat 64 warmCnt ∧
       warmCnt ≤ 1 ∧ cws.length = 5 + P.p + warmCnt * P.p) ∧
    (∀ j : Fin P.p, f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
    bwenL0CardWorkBytes P.n P.p 1 0 ≤ workLen ∧ workLen % 8 = 0 ∧
    2 * binomSum P.p kBit.toNat - 1 ≤ l0CardEffMaxNodes maxNodesBit ∧
    L0CardRscTolOk Rg kBit.toNat μK M_lam0 (f64ValRat tolBit) exactCard ∧
    l0CardRscIterBound Rg kBit.toNat μK (f64ValRat tolBit) ≤ l0CardEffLeafIters flagsBit ∧
    P.BoxFeas β_feas ∧ CardFeas (decodeCardMode flagsBit kBit.toNat) β_feas

/-! ## 2. Relaxed Additive Completeness Contracts (`*KCompSpec`, `*RelaxedCompSpec`) -/

def bwenL0CardPrimalUpperKCompSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, betaPtr, work2nPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat) (K : Nat)
      (lam0Ws betaWs w2nWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0CardValidProb P lam0 ∧
      K ≤ P.p ∧ 0 ≤ M_lam0 ∧ M_lam0 ≤ pow2Z 200 ∧ (∀ j : Fin P.p, lam0 j ≤ M_lam0) ∧
      lam0Ws.length = P.p ∧ betaWs.length = P.p ∧ w2nWs.length = 2 * P.n ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      B.BoxFeas β ∧ supportCount β ≤ K ∧
      ∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        w2nWs'.length = 2 * P.n →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        f64IsFinite out'.P_hi = true → P.BoxFeas β →
        unifiedL0Obj P lam0 β ≤ f64ValRat out'.P_hi →
        f64ValRat out'.P_hi ≤ pow2Z 890 →
        f64ValRat out'.P_hi ≤ unifiedL0Obj P lam0 β +
          l0LeafPrimalFpErrK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 →
        Q (true, ()) m'

def bwenL0CardComputeConjKCompSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, assignPtr, thetaPtr, cjPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (K : Nat)
      (thetaWs cjWs : List (BitVec 64)) (assignBs : List (BitVec 8))
      (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
        array64 thetaPtr thetaWs ⋆ array64 cjPtr cjWs ⋆
        BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0CardValidProb P lam0 ∧
      Rg.RhoWellSeparated ∧ K ≤ P.p ∧
      P.p ≤ assignBs.length ∧ assignBs.length < 2 ^ 58 ∧
      thetaWs.length = P.n ∧ cjWs.length = P.p ∧
      (∀ i : Fin P.n,
        f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
        (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      let assign := decodeAssign P.p assignBs
      ∀ (cjWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        cjWs'.length = P.p →
        (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
          array64 thetaPtr thetaWs ⋆ array64 cjPtr cjWs' ⋆
          BwenCertOutMem outPtr out' ⋆ R) m' →
        ConjBounds P assign θ cjWs' →
        (∀ j : Fin P.p, assign j ≠ .fixed0 →
          B.conjCoord j (B.xtVec θ j) ≤ f64ValRat (cjWs'.getD j.val 0#64) ∧
          f64ValRat (cjWs'.getD j.val 0#64) ≤ B.conjCoord j (B.xtVec θ j) +
            l0CardDualConjDeltaK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ) →
        Q (true, ()) m'

def bwenL0CardNodeDualLowerKCompSpec : Spec [i64, i64, i64, i64, f64] [.bool] :=
  fun (probPtr, lam0Ptr, stPtr, kBV, muBit, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (hl0 : L0CardValidProb P lam0) (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat)
      (lam0Ws thetaWs cjWs : List (BitVec 64)) (curBs : List (BitVec 8))
      (st0 : BwenL0CardStateStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        BwenL0CardStateMem stPtr st0 ⋆
        array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      0 ≤ M_lam0 ∧ M_lam0 ≤ pow2Z 200 ∧ (∀ j : Fin P.p, lam0 j ≤ M_lam0) ∧
      muBit = 0#64 ∧
      lam0Ws.length = P.p ∧ thetaWs.length = P.n ∧ cjWs.length = P.p ∧
      P.p ≤ curBs.length ∧ curBs.length < 2 ^ 58 ∧
      kBV.toNat ≤ P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      (∀ i : Fin P.n,
        f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
        (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤
          l0LeafMrHatK kBV.toNat Rg.M_y Rg.M_X Rg.M_β) ∧
      let a := decodeAssign P.p curBs
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
      let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
      (∀ j : Fin P.p, a j ≠ .undec) ∧
      nodeFixed1Count a ≤ kBV.toNat ∧
      ConjBounds P a θ cjWs ∧
      (∀ j : Fin P.p, a j = .fixed1 →
        Pl0.conjCoord j (Pl0.xtVec θ j) ≤ C j ∧
        C j ≤ Pl0.conjCoord j (Pl0.xtVec θ j) +
          l0CardDualConjDeltaK P.n kBV.toNat Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ) ∧
      ∀ (cert' : BwenCertOutStruct) (m' : Mem 64),
        let st' : BwenL0CardStateStruct := { st0 with cert := cert' }
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          BwenL0CardStateMem stPtr st' ⋆
          array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
          array (t := i8) st0.pCurAssign curBs ⋆ R) m' →
        f64IsFinite cert'.D_lo = true →
        L0CardNodeDualCert P lam0 a kBV.toNat θ 0 (f64ValRat cert'.D_lo) C →
        (f64ValRat cert'.D_lo).abs ≤ pow2Z 900 →
        Pl0.nodeDualObj a θ -
          l0CardDualFpErrK P.n kBV.toNat Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 ≤
          f64ValRat cert'.D_lo →
        Q (true, ()) m'

def bwenL0CardNodeProposeKCompSpec : Spec [i64, i64, i64, i64, i64, f64] [] :=
  fun (probPtr, lam0Ptr, stPtr, uBV, sweepsBV, tolBV, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (hl0 : L0CardValidProb P lam0) (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat) (K : Nat)
      (lam0Ws betaCandWs thetaCandWs rCandWs : List (BitVec 64)) (curBs : List (BitVec 8))
      (st0 : BwenL0CardStateStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        BwenL0CardStateMem stPtr st0 ⋆
        array64 st0.pBetaCand betaCandWs ⋆
        array64 st0.pThetaCand thetaCandWs ⋆
        array64 st0.pRCand rCandWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      K ≤ P.p ∧ uBV = 0#64 ∧ st0.poolM = 1#64 ∧
      let sweeps := (sweepsBV &&& l0CardSweepMask).toNat
      let exactCard := ((sweepsBV &&& l0CardSweepExact) != 0#64)
      1 ≤ sweeps ∧ sweeps ≤ l0CardMaxLeafIt ∧
      f64IsFinite tolBV = true ∧
      L0CardRelaxedLeafOk P lam0 hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 K exactCard
        (f64ValRat tolBV) sweeps ∧
      lam0Ws.length = P.p ∧ betaCandWs.length = P.p ∧
      thetaCandWs.length = P.n ∧ rCandWs.length = P.n ∧
      P.p ≤ curBs.length ∧ curBs.length < 2 ^ 58 ∧
      let a := decodeAssign P.p curBs
      let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
      let B_a := leafBwenProb Pl0 a
      (∀ j : Fin P.p, a j ≠ .undec) ∧
      nodeFixed1Count a ≤ K ∧
      (∀ j : Fin P.p, a j = .fixed1 → ¬(loVal j = 0 ∧ hiVal j = 0)) ∧
      ∀ (betaCandWs' thetaCandWs' rCandWs' : List (BitVec 64)) (m' : Mem 64),
        betaCandWs'.length = P.p → thetaCandWs'.length = P.n → rCandWs'.length = P.n →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          BwenL0CardStateMem stPtr st0 ⋆
          array64 st0.pBetaCand betaCandWs' ⋆
          array64 st0.pThetaCand thetaCandWs' ⋆
          array64 st0.pRCand rCandWs' ⋆
          array (t := i8) st0.pCurAssign curBs ⋆ R) m' →
        let β' : RVec P.p := fun j => f64ValRat (betaCandWs'.getD j.val 0#64)
        let θ' : RVec P.n := fun i => f64ValRat (thetaCandWs'.getD i.val 0#64)
        (∀ j : Fin P.p, f64IsFinite (betaCandWs'.getD j.val 0#64) = true) →
        (∀ i : Fin P.n, f64IsFinite (thetaCandWs'.getD i.val 0#64) = true) →
        B_a.BoxFeas β' →
        (exactCard = true → ∀ j : Fin P.p, a j = .fixed1 → β' j ≠ 0) →
        (∃ β_ccd : RVec P.p,
          B_a.BoxFeas β_ccd ∧
          (∀ i : Fin P.n, (θ' i - B_a.res β_ccd i).abs ≤
            l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β) ∧
          L0CardRelaxedCcdPost (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
            Rg M_lam0 K exactCard (f64ValRat tolBV) sweeps a β_ccd ∧
          B_a.obj β' - B_a.obj β_ccd ≤
            if exactCard then (3 / 8) * f64ValRat tolBV + l0CardNudgeErr Rg else 0) →
        Q () m'

def bwenL0CardDfsCoreRelaxedCompSpec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, stPtr, tolBit, maxNodes, flagsBit, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (hl0 : L0CardValidProb P lam0) (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat)
      (β_feas : RVec P.p)
      (lam0Ws : List (BitVec 64)) (st0 : BwenL0CardStateStruct) (sb0 : L0CardBufs)
      (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0CardStateMem stPtr st0 sb0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      st0.poolM = 1#64 ∧ st0.cardK.toNat ≤ P.p ∧ st0.poolLen.toNat ≤ 1 ∧
      L0CardBufsWf P.n P.p 1 sb0 ∧ lam0Ws.length = P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs ∧
      UnifiedTopMPoolValid P lam0 (decodeCardMode flagsBit st0.cardK.toNat) 1
        (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) ∧
      2 * binomSum P.p st0.cardK.toNat - 1 ≤ maxNodes.toNat ∧
      L0CardRelaxedLeafOk P lam0 hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 st0.cardK.toNat
        ((flagsBit &&& 1#64) != 0#64) (f64ValRat tolBit) (l0CardEffLeafIters flagsBit) ∧
      P.BoxFeas β_feas ∧ CardFeas (decodeCardMode flagsBit st0.cardK.toNat) β_feas ∧
      ∀ (st' : BwenL0CardStateStruct) (sb' : L0CardBufs) (m' : Mem 64),
        L0CardBufsWf P.n P.p 1 sb' → L0CardPtEq st' st0 →
        st'.poolLen = 1#64 → PoolWordsFinite P.p 1 sb'.poolPHiWs sb'.poolBetaWs →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0CardStateMem stPtr st' sb' ⋆ R) m' →
        f64IsFinite st'.minDLo = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flagsBit st0.cardK.toNat) 1
          (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs 1) (f64ValRat tolBit) [] →
        Q (true, ()) m'

def bwenL0CardSolveArenaRelaxedCompSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) m Q _ =>
    ∃ (pBs cBs wBs : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs ⋆ R) m ∧
      plen.toNat = pBs.length ∧ clen.toNat = cBs.length ∧ wlen.toNat = wBs.length ∧
      pBs.length < 2 ^ 60 ∧ cBs.length < 2 ^ 60 ∧ wBs.length < 2 ^ 60 ∧
      probPtr.toNat + pBs.length < 2 ^ 64 ∧
      cfgPtr.toNat + cBs.length < 2 ^ 64 ∧
      workPtr.toNat + wBs.length < 2 ^ 64 ∧
      ∀ (rc : BitVec 64) (wBs' : List UInt8) (m' : Mem 64),
        wBs'.length = wBs.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs' ⋆ R) m' →
        (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wBs') →
        (BwenL0CardRelaxedPre pBs cBs wBs.length → rc = 1#64) →
        Q (rc, ()) m'

/-! ## 3. Closed 55-Function Relaxed Table & Environment (`bwenL0CardRelaxedEnv`) -/

def l0CardRelaxedCheckerCoreSpecs : List SpecEntry :=
  [⟨"bwen_prob_bytes_size", [i64, i64, i64], [i64], bwenProbBytesSizeSpec, true⟩,
   ⟨"bwen_validate_prob", [i64], [.bool], bwenValidateProbSpec, true⟩,
   ⟨"bwen_half_conj_hi", [f64, f64, f64, f64], [f64],
     specOr bwenHalfConjHiSpec bwenHalfConjHiCompSpec, true⟩,
   ⟨"bwen_coord_conj_hi_p", [i64, i64, f64, f64], [f64],
     specOr bwenCoordConjHiPSpec (specOr bwenCoordConjHiPCompSpec bwenCoordConjHiPGenCompSpec),
     true⟩,
   ⟨"bwen_group_is_pure", [i64, i64, i64], [.bool], bwenGroupIsPureSpec, true⟩,
   ⟨"bwen_primal_upper", [i64, i64, i64, i64], [.bool],
     specOr bwenPrimalUpperSpec bwenPrimalUpperCompSpec, true⟩,
   ⟨"bwen_group_conj_hi", [i64, i64, i64, i64, i64, f64], [f64],
     specOr bwenGroupConjHiSpec bwenGroupConjHiCompSpec, true⟩,
   ⟨"bwen_dual_lower", [i64, i64, i64, i64], [.bool],
     specOr bwenDualLowerSpec bwenDualLowerCompSpec, true⟩]

def l0CardRelaxedCheckerSpecs : List SpecEntry :=
  dualGapIv64Specs ++ l0CardRelaxedCheckerCoreSpecs ++ dualGapCheckerEntrySpecs

def l0CardRelaxedSolverSpecs : List SpecEntry :=
  [⟨"bwen_l0_card_work_bytes", [i64, i64, i64, i64], [i64], bwenL0CardWorkBytesSpec, true⟩,
   ⟨"bwen_l0_card_validate_prob", [i64, i64], [.bool],
     specOr bwenL0CardValidateProbSpec bwenL0CardValidateProbCompSpec, true⟩,
   ⟨"bwen_l0_card_primal_upper", [i64, i64, i64, i64, i64], [.bool],
     specOr bwenL0CardPrimalUpperSpec bwenL0CardPrimalUpperKCompSpec, true⟩,
   ⟨"bwen_l0_card_pool_insert", [i64, i64, f64, i64, i64], [i64],
     specOr bwenL0CardPoolInsertSpec bwenL0CardPoolInsertM1CompSpec, true⟩,
   ⟨"bwen_l0_card_try_close_leaf", [i64, f64, f64, i64], [.bool], bwenL0CardTryCloseLeafSpec, true⟩,
   ⟨"bwen_l0_card_compute_conj", [i64, i64, i64, i64, i64], [.bool],
     specOr bwenL0CardComputeConjSpec bwenL0CardComputeConjKCompSpec, true⟩,
   ⟨"bwen_l0_card_select_mu", [i64, i64, i64, i64, i64, i64], [f64], bwenL0CardSelectMuSpec, true⟩,
   ⟨"bwen_l0_card_node_dual_lower", [i64, i64, i64, i64, f64], [.bool],
     specOr bwenL0CardNodeDualLowerSpec bwenL0CardNodeDualLowerKCompSpec, true⟩,
   ⟨"bwen_l0_card_screen_node", [i64, i64, i64, i64, f64, f64], [i64],
     bwenL0CardScreenNodeSpec, true⟩,
   ⟨"bwen_l0_card_node_propose", [i64, i64, i64, i64, i64, f64], [],
     specOr bwenL0CardNodeProposeSpec bwenL0CardNodeProposeKCompSpec, true⟩,
   ⟨"bwen_l0_card_dfs_core", [i64, i64, i64, f64, i64, i64], [.bool],
     specOr bwenL0CardDfsCoreSpec bwenL0CardDfsCoreRelaxedCompSpec, true⟩,
   ⟨"bwen_l0_card_parse_prob_arena", [i64, i64, i64], [.bool],
     bwenL0CardParseProbArenaSpec, true⟩,
   ⟨"bwen_l0_card_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
     specOr bwenL0CardSolveBytesSpec bwenL0CardSolveArenaRelaxedCompSpec, true⟩,
   ⟨"bwen_l0_card_solve_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenL0CardSolveBytesSpec, true⟩,
   ⟨"bwen_l0_card_path_arena", [i64, i64, i64, i64, i64, i64], [i64],
     bwenL0CardPathBytesSpec, true⟩,
   ⟨"bwen_l0_card_path_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenL0CardPathBytesSpec, true⟩]

def bwenL0CardRelaxedSpecs : List SpecEntry :=
  l0CardRelaxedCheckerSpecs ++ l0CardRelaxedSolverSpecs

def bwenL0CardRelaxedEnv : Env :=
  Env.ofTable bwenL0CardRelaxedSpecs

end

public section

/-! ## 4. Signature Alignment, Environment Helpers, & Regime Lemmas (`<= std3`) -/

theorem l0CardRelaxedCheckerCoreSpecs_sigs :
    l0CardRelaxedCheckerCoreSpecs.map SpecEntry.sig = checkerCoreFns.map Fn.sig := rfl

theorem l0CardRelaxedCheckerSpecs_sigs :
    l0CardRelaxedCheckerSpecs.map SpecEntry.sig = Src.Checker.bwenCheckerMod.fns.map Fn.sig := by
  rw [bwenCheckerFns_eq]
  simp only [l0CardRelaxedCheckerSpecs, List.map_append, dualGapIv64Specs_sigs,
    l0CardRelaxedCheckerCoreSpecs_sigs, dualGapCheckerEntrySpecs_sigs]

theorem l0CardRelaxedSolverSpecs_sigs :
    l0CardRelaxedSolverSpecs.map SpecEntry.sig = l0CardSolverFns.map Fn.sig := rfl

theorem bwenL0CardRelaxedSpecs_sigs :
    bwenL0CardRelaxedSpecs.map SpecEntry.sig =
      Src.L0CardSolver.bwenL0CardSolverMod.fns.map Fn.sig := by
  rw [bwenL0CardSolverFns_eq]
  simp only [bwenL0CardRelaxedSpecs, List.map_append, l0CardRelaxedCheckerSpecs_sigs,
    l0CardRelaxedSolverSpecs_sigs]

theorem bwenL0CardRelaxedSpecs_names :
    bwenL0CardRelaxedSpecs.map SpecEntry.name =
      Src.L0CardSolver.bwenL0CardSolverMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenL0CardRelaxedSpecs_sigs

theorem bwenL0CardRelaxedSpecs_nodup :
    (bwenL0CardRelaxedSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenL0CardSolverMod_checkAcyclicTrie
    bwenL0CardRelaxedSpecs_names

theorem bwenL0CardRelaxedEnv_sat :
    bwenL0CardRelaxedEnv.Sat bwenL0CardRelaxedSpecs :=
  Env.Sat.ofTable bwenL0CardRelaxedSpecs_nodup (fun _ h => h)

theorem bwenL0CardRelaxedEnv_has_solve_arena :
    bwenL0CardRelaxedEnv.Has "bwen_l0_card_solve_arena" bwenL0CardSolveArenaRelaxedCompSpec :=
  has_of_specOr_right (Env.Sat.has
    (e := ⟨"bwen_l0_card_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
      specOr bwenL0CardSolveBytesSpec bwenL0CardSolveArenaRelaxedCompSpec, true⟩)
    bwenL0CardRelaxedEnv_sat
    (by simp [bwenL0CardRelaxedSpecs, l0CardRelaxedSolverSpecs]) (by xfree))

theorem bwenL0CardPolyKPre_to_relaxed {pBs cBs : List UInt8} {wLen : Nat}
    (h : BwenL0CardPolyKPre pBs cBs wLen) : BwenL0CardRelaxedPre pBs cBs wLen := by
  rcases h with ⟨pws, cws, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, β_feas,
    hp, hc, hd, hρ, hcmin, hm0, hm200, hmbd, hf, hnn, hfp, hpm, hk, hsh, hlv, hw1, hw8, htr,
    hfl, hit, hbx, hcd⟩
  exact ⟨pws, cws, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, β_feas,
    hp, hc, hd, hf, hnn, hfp, hpm, hk, hsh, hlv, hw1, hw8, htr,
    ⟨hm0, hm200, hmbd, Or.inl ⟨hρ, hcmin, hfl, hit⟩⟩, hbx, hcd⟩

theorem bwenL0CardRscPre_to_relaxed {pBs cBs : List UInt8} {wLen : Nat}
    (h : BwenL0CardRscPre pBs cBs wLen) : BwenL0CardRelaxedPre pBs cBs wLen := by
  rcases h with ⟨pws, cws, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, μK, β_feas,
    hp, hc, hd, hρ0, hμ200, hm0, hm200, hmbd, hrsc, hf, hnn, hfp, hpm, hk, hsh, hlv, hw1, hw8,
    htr, htol, hit, hbx, hcd⟩
  exact ⟨pws, cws, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, β_feas,
    hp, hc, hd, hf, hnn, hfp, hpm, hk, hsh, hlv, hw1, hw8, htr,
    ⟨hm0, hm200, hmbd, Or.inr ⟨μK, hρ0, hμ200, hrsc, htol, hit⟩⟩, hbx, hcd⟩

theorem l0CardRelaxedLeafOk_rhoWellSep {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 tol : Rat}
    {K sweeps : Nat} {exactCard : Bool}
    (hOk : L0CardRelaxedLeafOk P lam0 hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 K exactCard tol
      sweeps) :
    Rg.RhoWellSeparated := by
  rcases hOk.2.2.2 with ⟨_, hcmin, _, _⟩ | ⟨_, hρ0, _, _, _, _⟩
  · intro j; exact Or.inr (Rat.le_trans (hcmin ▸ Rg.hNoOverflow.2.2.2.2.2.1) (Rg.hrhoLo j))
  · intro j; exact Or.inl (hρ0 j)

theorem l0CardRelaxedLeafOk_nudgeMinTol {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 tol : Rat}
    {K sweeps : Nat} {exactCard : Bool}
    (hOk : L0CardRelaxedLeafOk P lam0 hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 K exactCard tol
      sweeps) (hex : exactCard = true) :
    l0CardNudgeMinTol Rg < tol := by
  rcases hOk.2.2.2 with ⟨_, _, hfl, _⟩ | ⟨_, _, _, _, htol, _⟩
  · unfold l0CardPolyKFpFloor at hfl; simp only [hex, ↓reduceIte] at hfl
    have hle : l0CardNudgeMinTol Rg ≤ max (2 * l0CardPolyKBase Rg K M_lam0 true)
        (l0CardNudgeMinTol Rg) := by
      change _ ≤ if _ ≤ _ then _ else _; split <;> grind
    grind
  · exact htol.2.2.2 hex

/-- **Unified CR-3 Leaf Gap Closure (`<= std3`):** Closes `gap_hi ≤ tol` at any complete leaf
(`u = 0, k1 ≤ K`) for BOTH Regime 1 (`ρ > 0` support-`K`) AND Regime 2 (`ρ = 0` Pure BSS RSC)! -/
theorem l0_card_relaxed_leaf_gap_closes {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    {M_lam0 tol P_hi U1 D_lo gap_hi : Rat} {K sweeps : Nat} {exactCard : Bool}
    (hOk : L0CardRelaxedLeafOk P lam0 hl0 loVal hiVal hlo hhi hcurv Rg M_lam0 K exactCard tol
      sweeps)
    (a : Fin P.p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {β_ccd β' : RVec P.p} {θ' : RVec P.n}
    (hβccd : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).BoxFeas β_ccd)
    (hβ' : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).BoxFeas β')
    (hθErr : ∀ i : Fin P.n,
      (θ' i - (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).res β_ccd i).abs
        ≤ l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β)
    (hCcd : L0CardRelaxedCcdPost (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
      Rg M_lam0 K exactCard tol sweeps a β_ccd)
    (hNudge : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).obj β' -
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).obj β_ccd ≤
      (if exactCard then (3 / 8) * tol + l0CardNudgeErr Rg else 0))
    (hPHi : P_hi ≤ (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv).primalL0Obj β' +
      l0LeafPrimalFpErrK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0)
    (hU1Le : U1 ≤ P_hi)
    (hDLo : (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv).nodeDualObj a θ' -
      l0CardDualFpErrK P.n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 ≤ D_lo)
    (hGap : (U1 ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
      (D_lo < U1 → gap_hi ≤ (1 + 4 * u64) * (U1 - D_lo) + 4 * eta64)) :
    gap_hi ≤ tol := by
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  have hMl0NN : 0 ≤ M_lam0 := hOk.1
  rcases hCcd with ⟨hρPos, _, hFl, hSw, hC1⟩ | ⟨μK, _, _, hrsc, hTolOk, hSw, hC2⟩
  · exact l0_card_polyK_leaf_gap_closes (P := Pl0) Rg hρPos a hleaf hcard hMl0NN hβccd hβ' hθErr
      hC1 hNudge hPHi hU1Le hDLo hGap hFl hSw
  · exact l0_card_rsc_leaf_gap_closes (P := Pl0) Rg hrsc a hleaf hcard hMl0NN hβccd hβ' hθErr
      hC2 hNudge hPHi hU1Le hDLo hGap hTolOk hSw

#assert_std3 bwenL0CardRelaxedSpecs_sigs
#assert_std3 bwenL0CardRelaxedSpecs_names
#assert_std3 bwenL0CardRelaxedEnv_has_solve_arena
#assert_std3 bwenL0CardPolyKPre_to_relaxed
#assert_std3 bwenL0CardRscPre_to_relaxed
#assert_std3 l0CardRelaxedLeafOk_rhoWellSep
#assert_std3 l0CardRelaxedLeafOk_nudgeMinTol
#assert_std3 l0_card_relaxed_leaf_gap_closes

end
end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedSpecs
