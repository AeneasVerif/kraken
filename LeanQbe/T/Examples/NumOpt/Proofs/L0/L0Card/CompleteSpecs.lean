/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardCompleteness
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.CompleteSpecs`: Additive `specOr` Completeness Contracts (`<= std3`)

Layers finite-box strongly-convex completeness contracts (`*CompSpec`) via `specOr` onto the
55-function `Src.L0CardSolver.bwenL0CardSolverMod` (`39` `dualGapCheckerSpecs` + `16`
`l0CardCompleteSolverSpecs`) with ZERO edits to `L0CardSpecs.lean` or `CheckerSpecs.lean`:
1. Multi-sweep unrefreshed residual-drift & early-stop (`1e-13`) leaf error floor
   (`l0CardCompleteFpFloor`, `l0CardCompleteIterBound`) matching `bwen_l0_card_node_propose`.
2. Pure cardinality stack-potential & strict uncovered-set invariants (`StrictUncoveredInv`),
   plus `l0_card_leaf_gap_closes` closing `f64_sub_hi(U_1, D_lo) ≤ tol` at every complete leaf.
3. Additive `*CompSpec` contracts for the 8 completeness-critical `bwen_l0_card_*` functions and
   the closed 55-function `bwenL0CardCompleteSpecs` / `bwenL0CardCompleteEnv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath

@[expose] public section

/-! ## 1. Effective Decoders, Completeness Regime, & Multi-Sweep Leaf Bounds -/

/-- Sweep count mask (`63` bits) & exact-card flag bit (`bit 63`) for `sweeps_flags`. -/
def l0CardSweepMask : BitVec 64 := 0x7FFFFFFFFFFFFFFF#64
def l0CardSweepExact : BitVec 64 := 0x8000000000000000#64

/-- Effective node budget decoded from `cfg` word 1 (`0 => l0CardDefNodes = 65536`). -/
def l0CardEffMaxNodes (w : BitVec 64) : Nat :=
  if w = 0#64 then l0CardDefNodes else w.toNat

/-- Effective leaf CCD sweep cap from `(flags >> 16) & l0CardSweepMask` (`0 => 256`, capped
`l0CardMaxLeafIt = 2^32`). -/
def l0CardEffLeafIters (flags : BitVec 64) : Nat :=
  let raw := ((flags >>> 16) &&& l0CardSweepMask).toNat
  if raw = 0 then l0CardDefLeafIt else min raw l0CardMaxLeafIt

/-- Convert a finite-box `L0CardValidProb` `UnifiedProb` into an exact `L0BwenProb`. -/
def cardToL0Prob (P : UnifiedProb) (lam0 : RVec P.p) (hl0 : L0CardValidProb P lam0)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j) :
    L0BwenProb P.n P.p where
  toBwenProblem := P.toBwenProblem loVal hiVal hlo hhi hcurv
  lam0 := lam0
  hlam0 := fun j => (hl0.2.2.2 j).2.2
  hzero := fun j => by
    have ⟨h1, h2, _⟩ := hl0.2.2.2 j
    rw [hlo j] at h1; rw [hhi j] at h2
    exact ⟨h1, h2⟩

/-- Strongly-convex `L0Card` completeness regime predicate on `UnifiedProb` + `lam0`. -/
def L0CardCompleteRegime (P : UnifiedProb) (lam0 : RVec P.p) (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat) : Prop :=
  0 < R.ρMin ∧ R.cMin = R.ρMin ∧ 0 ≤ M_lam0 ∧ M_lam0 ≤ pow2Z 200 ∧
  ∀ j : Fin P.p, lam0 j ≤ M_lam0

/-- Multi-sweep residual drift after `t` scalar updates `r[i] += delta * xj[i]` from exact `y`. -/
def l0CardDriftBound {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) (t : Nat) : Rat :=
  ratPow (1 + u64) t * ((t : Rat) * (8 * u64 * R.M_r + 2 * eta64))

/-- Uniform upper bound on `l0CardDriftBound R t` across all `t ≤ 4096 * p` sweeps/coords. -/
def l0CardDeltaRMax {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  65536 * (p : Rat) * u64 * R.M_r + 16384 * (p : Rat) * eta64

def l0CardMrHat {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  R.M_r + l0CardDeltaRMax R

def l0CardDeltaDot {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  2 * (n : Rat) * (n : Rat) * u64 * R.M_X * l0CardMrHat R + 2 * (n : Rat) * eta64

def l0CardDeltaDrift {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (n : Rat) * R.M_X * l0CardDeltaRMax R

def l0CardDeltaC {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (1 + u64) * (l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag) + u64 * R.M_g

def l0CardEpsCoord {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  ((2 + u64) * u64 * (R.M_g + l0CardDeltaC R) + l0CardDeltaC R) / (R.ρMin / 2) +
  (R.M_g * R.δ_a) / ((R.ρMin / 2) * R.ρMin) + eta64

def l0CardDelta2 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (p : Rat) * ratSq (l0CardEpsCoord R)

def l0CardEStep {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (R.c_max / 2) * ratSq (l0CardEpsCoord R) + R.G_1 * l0CardEpsCoord R

def l0CardEPath {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (p : Rat) * ((4 / R.ρMin) * l0CardEStep R + 2 * ratSq (l0CardEpsCoord R))

def l0CardEw {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  ((p : Rat) * ((n : Rat) * (p : Rat) * ratSq R.M_X + R.M_ρ) / 2) * ratSq (l0CardEpsCoord R) +
  (p : Rat) * R.G_1 * l0CardEpsCoord R

def l0CardECyc {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (l0CardEw R + ((p : Rat) * ratSq R.L / R.ρMin) * (l0CardEPath R + 4 * l0CardDelta2 R)) /
    (1 + bwenCycleRatioC p R.ρMin R.L)

def l0CardCcdDualFloor {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (4 * (p : Rat) * R.c_max / R.ρMin) * (l0CardECyc R / (1 - bwenCycleFactorQ p R.ρMin R.L))

/-- Effective rational early-stop bound `2e-13 ≥ f64ValRat (1e-13) / (1 - u64)`. -/
def l0CardStopDeltaEff : Rat := 2 / 10000000000000

/-- Early-stop leaf KKT dual-gap bound (`l0CardEpsCoord` + `l0CardStopDeltaEff`). -/
def l0CardLeafStopGapEff {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  let εc := l0CardEpsCoord R
  let Δv := ((p + 1 : Nat) : Rat) * (n : Rat) * ratSq R.M_X * (l0CardStopDeltaEff + εc)
  let M_corr := (n : Rat) * R.M_X * R.M_r
  let L_pen := R.M_lam + R.M_ρ * R.M_β + M_corr
  (p : Rat) * (ratSq Δv / (2 * R.ρMin) + L_pen * εc)

/-- Dot-product correlation rounding perturbation in the exact-card leaf nudge `L_j`. -/
def l0CardNudgeErr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  ((p + 1 : Nat) : Rat) *
    (2 * (n : Rat) * (n : Rat) * u64 * R.M_X * l0LeafMrHat R + 2 * (n : Rat) * eta64 +
      (n : Rat) * R.M_X * l0LeafDeltaR0 R) * R.M_β

/-- Combined non-decaying leaf error floor base (multi-sweep CCD, early-stop, refresh, outward
primal/dual, and exact-card nudge correlation rounding). -/
def l0CardCompleteBase {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 : Rat) : Rat :=
  (1 + 4 * u64) *
    (l0CardCcdDualFloor R + l0CardLeafStopGapEff R + l0LeafDualThetaErr R +
      l0CardPrimalFpErr R M_lam0 + l0CardDualFpErr R M_lam0 + l0CardNudgeErr R) +
  4 * eta64

/-- **Computable `L0Card` Complete Leaf Error Floor (`l0CardCompleteFpFloor`):**
Any `tol > l0CardCompleteFpFloor R M_lam0` strictly exceeds all finite-precision leaf CCD
(including `4096`-sweep unrefreshed residual drift), early-stop (`1e-13`), exact-card nudge,
residual refresh, and outward-rounded primal/dual error floors! -/
def l0CardCompleteFpFloor {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 : Rat) : Rat :=
  max (2 * l0CardCompleteBase R M_lam0) (l0CardNudgeMinTol R)

/-- **Computable `L0Card` Complete Leaf Sweep Budget (`l0CardCompleteIterBound`):**
Running `K ≥ l0CardCompleteIterBound R M_lam0 tol` sweeps in `bwen_l0_card_node_propose`
guarantees every complete leaf closes `f64_sub_hi(U_1, D_lo) ≤ tol` (for BOTH `.atMost K` and
`.exact K`)! -/
def l0CardCompleteIterBound {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 tol : Rat) : Nat :=
  let c := bwenCycleRatioC p R.ρMin R.L
  let base := l0CardCompleteBase R M_lam0
  let scale := (1 + 4 * u64) * (4 * (p : Rat) * R.c_max / R.ρMin)
  let margin := (tol / 2 - base) / scale
  if margin ≤ 0 || l0LeafH0 R ≤ margin then 1
  else max 1 (ratCeilNat (c * (l0LeafH0 R / margin)))

/-- Strict uncovered-set invariant maintained while `min_D_lo` has not yet become finite:
every feasible vector `β` at least as good as the current incumbent `pool_pHi[0]` (when
`poolLen = 1`) is still consistent with some node on the open DFS stack! -/
def StrictUncoveredInv (P : UnifiedProb) (lam0 : RVec P.p) (mode : CardMode)
    (poolLen : Nat) (u1 : Rat) (stack : List (Fin P.p → NodeState)) : Prop :=
  ∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β →
    (poolLen = 1 → unifiedL0Obj P lam0 β ≤ u1) →
    ∃ ν ∈ stack, Consistent ν β

/-- **Byte-Level Completeness Precondition (`BwenL0CardCompletePre`) for
`bwen_l0_card_solve_arena` (`M = 1`, BOTH `.atMost K` AND `.exact K`):** -/
def BwenL0CardCompletePre (probBytes cfgBytes : List UInt8) (workLen : Nat) : Prop :=
  ∃ (pws cws : List (BitVec 64)) (P : UnifiedProb) (lam0 loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat)
    (β_feas : RVec P.p),
    bytes64 pws = probBytes ∧ bytes64 cws = cfgBytes ∧
    decodeProbWords pws = some P ∧ L0CardValidProb P lam0 ∧
    L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0 ∧
    let tolBit := cws.getD 0 0#64
    let maxNodesBit := cws.getD 1 0#64
    let flagsBit := cws.getD 2 0#64
    let kBit := cws.getD 3 0#64
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    (flagsBit &&& 8#64) = 0#64 ∧ ((flagsBit >>> 8) &&& 255#64).toNat = 1 ∧ kBit.toNat ≤ P.p ∧
    (if (flagsBit &&& 4#64) == 0#64 then cws.length = 4 + P.p
     else ∃ warmCnt : Nat, cws.getD (4 + P.p) 0#64 = BitVec.ofNat 64 warmCnt ∧
       warmCnt ≤ 1 ∧ cws.length = 5 + P.p + warmCnt * P.p) ∧
    (∀ j : Fin P.p, f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
    bwenL0CardWorkBytes P.n P.p 1 0 ≤ workLen ∧ workLen % 8 = 0 ∧
    cardTreeBound P.p kBit.toNat ≤ l0CardEffMaxNodes maxNodesBit ∧
    l0CardCompleteFpFloor R M_lam0 < f64ValRat tolBit ∧
    l0CardCompleteIterBound R M_lam0 (f64ValRat tolBit) ≤ l0CardEffLeafIters flagsBit ∧
    P.BoxFeas β_feas ∧ CardFeas (decodeCardMode flagsBit kBit.toNat) β_feas

/-! ## 2. Additive Completeness Contracts (`*CompSpec`) for `bwen_l0_card_solver.h` -/

def bwenL0CardValidateProbCompSpec : Spec [i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (lam0Ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ R) m ∧
      probPtr ≠ 0#64 ∧ lam0Ptr ≠ 0#64 ∧
      ValidatedProb ps pb P ∧ L0CardValidProb P lam0 ∧
      lam0Ws.length = P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      Q (true, ()) m

def bwenL0CardPrimalUpperCompSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, betaPtr, work2nPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat)
      (lam0Ws betaWs w2nWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0CardValidProb P lam0 ∧
      L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
      lam0Ws.length = P.p ∧ betaWs.length = P.p ∧ w2nWs.length = 2 * P.n ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      B.BoxFeas β ∧
      ∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        w2nWs'.length = 2 * P.n →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        f64IsFinite out'.P_hi = true →
        P.BoxFeas β →
        unifiedL0Obj P lam0 β ≤ f64ValRat out'.P_hi →
        f64ValRat out'.P_hi ≤ unifiedL0Obj P lam0 β + l0CardPrimalFpErr Rg M_lam0 →
        f64ValRat out'.P_hi ≤ pow2Z 890 →
        Q (true, ()) m'

def bwenL0CardPoolInsertM1CompSpec : Spec [i64, i64, f64, i64, i64] [i64] :=
  fun (stPtr, betaPtr, pHiBit, pBV, mBV, ()) m Q _ =>
    ∃ (st0 : BwenL0CardStateStruct) (pHiWs pBetaWs candWs : List (BitVec 64))
      (R : Mem 64 → Prop),
      (BwenL0CardStateMem stPtr st0 ⋆
        array64 st0.pPoolPHi pHiWs ⋆ array64 st0.pPoolBeta pBetaWs ⋆
        array64 betaPtr candWs ⋆ R) m ∧
      1 ≤ pBV.toNat ∧ pBV.toNat ≤ l0CardMaxP ∧ mBV = 1#64 ∧ st0.poolLen.toNat ≤ 1 ∧
      pHiWs.length = 1 ∧ pBetaWs.length = pBV.toNat ∧ candWs.length = pBV.toNat ∧
      PoolWordsFinite pBV.toNat st0.poolLen.toNat pHiWs pBetaWs ∧ f64IsFinite pHiBit = true ∧
      (∀ j : Fin pBV.toNat, f64IsFinite (candWs.getD j.val 0#64) = true) ∧
      ∀ (pHiWs' pBetaWs' : List (BitVec 64)) (m' : Mem 64),
        let p := pBV.toNat; let len0 := st0.poolLen.toNat
        let st' : BwenL0CardStateStruct := { st0 with poolLen := 1#64 }
        let pool0 := decodePool p pHiWs pBetaWs len0; let pool' := decodePool p pHiWs' pBetaWs' 1
        let cand : TopMEntry p :=
          ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
        pHiWs'.length = 1 → pBetaWs'.length = p → PoolWordsFinite p 1 pHiWs' pBetaWs' →
        f64ValRat (pHiWs'.getD 0 0#64) ≤ f64ValRat pHiBit →
        (len0 = 1 → f64ValRat (pHiWs'.getD 0 0#64) ≤ f64ValRat (pHiWs.getD 0 0#64)) →
        (BwenL0CardStateMem stPtr st' ⋆
          array64 st0.pPoolPHi pHiWs' ⋆ array64 st0.pPoolBeta pBetaWs' ⋆
          array64 betaPtr candWs ⋆ R) m' →
        ((∀ a b : Nat, a ≤ b → b < len0 → pool0.pHi a ≤ pool0.pHi b) →
         (∀ a b : Nat, a < len0 → b < len0 → a ≠ b → ¬ suppEq (pool0.beta a) (pool0.beta b)) →
         pool' = pool0 ∨
         (∃ idx : Nat, idx < len0 ∧ suppEq cand.beta (pool0.beta idx) ∧
            cand.pHi ≤ pool0.pHi idx ∧ pool' = poolUpdateSameSupp pool0 idx cand) ∨
         ((∀ a : Nat, a < len0 → ¬ suppEq cand.beta (pool0.beta a)) ∧
            (len0 < 1 ∨ (len0 = 1 ∧ cand.pHi ≤ pool0.pHi 0)) ∧
            pool' = poolInsertDistinct 1 pool0 cand)) →
        Q (1#64, ()) m'

def bwenL0CardComputeConjCompSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, assignPtr, thetaPtr, cjPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat)
      (thetaWs cjWs : List (BitVec 64)) (assignBs : List (BitVec 8))
      (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
        array64 thetaPtr thetaWs ⋆ array64 cjPtr cjWs ⋆
        BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0CardValidProb P lam0 ∧
      L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
      P.p ≤ assignBs.length ∧ assignBs.length < 2 ^ 58 ∧
      thetaWs.length = P.n ∧ cjWs.length = P.p ∧
      (∀ i : Fin P.n,
        f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
        (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ Rg.M_rHat) ∧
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
          f64ValRat (cjWs'.getD j.val 0#64) ≤ B.conjCoord j (B.xtVec θ j) + Rg.δ_conj) →
        Q (true, ()) m'

def bwenL0CardNodeDualLowerLeafCompSpec : Spec [i64, i64, i64, i64, f64] [.bool] :=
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
      L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
      muBit = 0#64 ∧
      lam0Ws.length = P.p ∧ thetaWs.length = P.n ∧ cjWs.length = P.p ∧
      P.p ≤ curBs.length ∧ curBs.length < 2 ^ 58 ∧
      kBV.toNat ≤ P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      (∀ i : Fin P.n,
        f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
        (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ Rg.M_rHat) ∧
      let a := decodeAssign P.p curBs
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
      let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
      (∀ j : Fin P.p, a j ≠ .undec) ∧
      nodeFixed1Count a ≤ kBV.toNat ∧
      ConjBounds P a θ cjWs ∧
      (∀ j : Fin P.p, a j = .fixed1 →
        Pl0.conjCoord j (Pl0.xtVec θ j) ≤ C j ∧ C j ≤ Pl0.conjCoord j (Pl0.xtVec θ j) + Rg.δ_conj) ∧
      ∀ (cert' : BwenCertOutStruct) (m' : Mem 64),
        let st' : BwenL0CardStateStruct := { st0 with cert := cert' }
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          BwenL0CardStateMem stPtr st' ⋆
          array64 st0.pThetaCand thetaWs ⋆ array64 st0.pCjBuf cjWs ⋆
          array (t := i8) st0.pCurAssign curBs ⋆ R) m' →
        f64IsFinite cert'.D_lo = true →
        L0CardNodeDualCert P lam0 a kBV.toNat θ 0 (f64ValRat cert'.D_lo) C →
        (f64ValRat cert'.D_lo).abs ≤ pow2Z 900 →
        Pl0.nodeDualObj a θ - l0CardDualFpErr Rg M_lam0 ≤ f64ValRat cert'.D_lo →
        Q (true, ()) m'

def bwenL0CardNodeProposeCompSpec : Spec [i64, i64, i64, i64, i64, f64] [] :=
  fun (probPtr, lam0Ptr, stPtr, uBV, sweepsBV, tolBV, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (hl0 : L0CardValidProb P lam0) (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat)
      (lam0Ws betaCandWs thetaCandWs rCandWs : List (BitVec 64)) (curBs : List (BitVec 8))
      (st0 : BwenL0CardStateStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        BwenL0CardStateMem stPtr st0 ⋆
        array64 st0.pBetaCand betaCandWs ⋆
        array64 st0.pThetaCand thetaCandWs ⋆
        array64 st0.pRCand rCandWs ⋆
        array (t := i8) st0.pCurAssign curBs ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
      uBV = 0#64 ∧
      st0.poolM = 1#64 ∧
      let sweeps := (sweepsBV &&& l0CardSweepMask).toNat
      let exactCard := ((sweepsBV &&& l0CardSweepExact) != 0#64)
      1 ≤ sweeps ∧ sweeps ≤ l0CardMaxLeafIt ∧
      f64IsFinite tolBV = true ∧ l0CardCompleteFpFloor Rg M_lam0 < f64ValRat tolBV ∧
      lam0Ws.length = P.p ∧ betaCandWs.length = P.p ∧
      thetaCandWs.length = P.n ∧ rCandWs.length = P.n ∧
      P.p ≤ curBs.length ∧ curBs.length < 2 ^ 58 ∧
      let a := decodeAssign P.p curBs
      let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
      let B_a := leafBwenProb Pl0 a
      (∀ j : Fin P.p, a j ≠ .undec) ∧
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
          (∀ i : Fin P.n, (θ' i - B_a.res β_ccd i).abs ≤ l0LeafDeltaR0 Rg) ∧
          ((∀ γ : RVec P.p, B_a.BoxFeas γ →
              B_a.obj β_ccd - B_a.obj γ ≤
                ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) sweeps * l0LeafH0 Rg +
                  l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∨
            B_a.obj β_ccd - B_a.dualObj (B_a.res β_ccd) ≤ l0CardLeafStopGapEff Rg) ∧
          B_a.obj β' - B_a.obj β_ccd ≤
            if exactCard then (3 / 8) * f64ValRat tolBV + l0CardNudgeErr Rg else 0) →
        Q () m'

def bwenL0CardDfsCoreCompSpec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, stPtr, tolBit, maxNodes, flagsBit, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat)
      (β_feas : RVec P.p)
      (lam0Ws : List (BitVec 64)) (st0 : BwenL0CardStateStruct) (sb0 : L0CardBufs)
      (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0CardStateMem stPtr st0 sb0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0CardValidProb P lam0 ∧
      L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
      st0.poolM = 1#64 ∧
      st0.cardK.toNat ≤ P.p ∧
      st0.poolLen.toNat ≤ 1 ∧
      L0CardBufsWf P.n P.p 1 sb0 ∧
      lam0Ws.length = P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs ∧
      UnifiedTopMPoolValid P lam0 (decodeCardMode flagsBit st0.cardK.toNat) 1
        (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) ∧
      cardTreeBound P.p st0.cardK.toNat ≤ maxNodes.toNat ∧
      l0CardCompleteFpFloor Rg M_lam0 < f64ValRat tolBit ∧
      l0CardCompleteIterBound Rg M_lam0 (f64ValRat tolBit) ≤ l0CardEffLeafIters flagsBit ∧
      P.BoxFeas β_feas ∧ CardFeas (decodeCardMode flagsBit st0.cardK.toNat) β_feas ∧
      ∀ (st' : BwenL0CardStateStruct) (sb' : L0CardBufs) (m' : Mem 64),
        L0CardBufsWf P.n P.p 1 sb' → L0CardPtEq st' st0 →
        st'.poolLen = 1#64 → PoolWordsFinite P.p 1 sb'.poolPHiWs sb'.poolBetaWs →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0CardStateMem stPtr st' sb' ⋆ R) m' →
        f64IsFinite st'.minDLo = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flagsBit st0.cardK.toNat) 1
          (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs 1) (f64ValRat tolBit) [] →
        Q (true, ()) m'

def bwenL0CardSolveArenaCompSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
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
        (BwenL0CardCompletePre pBs cBs wBs.length → rc = 1#64) →
        Q (rc, ()) m'

/-! ## 3. Combined 55-Function Completeness Table & Environment -/

def l0CardCompleteSolverSpecs : List SpecEntry :=
  [⟨"bwen_l0_card_work_bytes", [i64, i64, i64, i64], [i64], bwenL0CardWorkBytesSpec, true⟩,
   ⟨"bwen_l0_card_validate_prob", [i64, i64], [.bool],
     specOr bwenL0CardValidateProbSpec bwenL0CardValidateProbCompSpec, true⟩,
   ⟨"bwen_l0_card_primal_upper", [i64, i64, i64, i64, i64], [.bool],
     specOr bwenL0CardPrimalUpperSpec bwenL0CardPrimalUpperCompSpec, true⟩,
   ⟨"bwen_l0_card_pool_insert", [i64, i64, f64, i64, i64], [i64],
     specOr bwenL0CardPoolInsertSpec bwenL0CardPoolInsertM1CompSpec, true⟩,
   ⟨"bwen_l0_card_try_close_leaf", [i64, f64, f64, i64], [.bool], bwenL0CardTryCloseLeafSpec, true⟩,
   ⟨"bwen_l0_card_compute_conj", [i64, i64, i64, i64, i64], [.bool],
     specOr bwenL0CardComputeConjSpec bwenL0CardComputeConjCompSpec, true⟩,
   ⟨"bwen_l0_card_select_mu", [i64, i64, i64, i64, i64, i64], [f64], bwenL0CardSelectMuSpec, true⟩,
   ⟨"bwen_l0_card_node_dual_lower", [i64, i64, i64, i64, f64], [.bool],
     specOr bwenL0CardNodeDualLowerSpec bwenL0CardNodeDualLowerLeafCompSpec, true⟩,
   ⟨"bwen_l0_card_screen_node", [i64, i64, i64, i64, f64, f64], [i64],
     bwenL0CardScreenNodeSpec, true⟩,
   ⟨"bwen_l0_card_node_propose", [i64, i64, i64, i64, i64, f64], [],
     specOr bwenL0CardNodeProposeSpec bwenL0CardNodeProposeCompSpec, true⟩,
   ⟨"bwen_l0_card_dfs_core", [i64, i64, i64, f64, i64, i64], [.bool],
     specOr bwenL0CardDfsCoreSpec bwenL0CardDfsCoreCompSpec, true⟩,
   ⟨"bwen_l0_card_parse_prob_arena", [i64, i64, i64], [.bool],
     bwenL0CardParseProbArenaSpec, true⟩,
   ⟨"bwen_l0_card_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
     specOr bwenL0CardSolveBytesSpec bwenL0CardSolveArenaCompSpec, true⟩,
   ⟨"bwen_l0_card_solve_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenL0CardSolveBytesSpec, true⟩,
   ⟨"bwen_l0_card_path_arena", [i64, i64, i64, i64, i64, i64], [i64],
     bwenL0CardPathBytesSpec, true⟩,
   ⟨"bwen_l0_card_path_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenL0CardPathBytesSpec, true⟩]

def bwenL0CardCompleteSpecs : List SpecEntry :=
  dualGapCheckerSpecs ++ l0CardCompleteSolverSpecs

def bwenL0CardCompleteEnv : Env :=
  Env.ofTable bwenL0CardCompleteSpecs

end

public section

theorem l0CardCompleteSolverSpecs_sigs :
    l0CardCompleteSolverSpecs.map SpecEntry.sig = l0CardSolverFns.map Fn.sig := rfl

theorem bwenL0CardCompleteSpecs_sigs :
    bwenL0CardCompleteSpecs.map SpecEntry.sig =
      Src.L0CardSolver.bwenL0CardSolverMod.fns.map Fn.sig := by
  rw [bwenL0CardSolverFns_eq]
  simp only [bwenL0CardCompleteSpecs, List.map_append, dualGapCheckerSpecs_sigs,
    l0CardCompleteSolverSpecs_sigs]

theorem bwenL0CardCompleteSpecs_names :
    bwenL0CardCompleteSpecs.map SpecEntry.name =
      Src.L0CardSolver.bwenL0CardSolverMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenL0CardCompleteSpecs_sigs

theorem bwenL0CardCompleteSpecs_nodup :
    (bwenL0CardCompleteSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenL0CardSolverMod_checkAcyclicTrie
    bwenL0CardCompleteSpecs_names

theorem bwenL0CardCompleteEnv_sat :
    bwenL0CardCompleteEnv.Sat bwenL0CardCompleteSpecs :=
  Env.Sat.ofTable bwenL0CardCompleteSpecs_nodup (fun _ h => h)

theorem bwenL0CardCompleteEnv_has_solve_arena :
    bwenL0CardCompleteEnv.Has "bwen_l0_card_solve_arena" bwenL0CardSolveArenaCompSpec :=
  has_of_specOr_right (Env.Sat.has
    (e := ⟨"bwen_l0_card_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
      specOr bwenL0CardSolveBytesSpec bwenL0CardSolveArenaCompSpec, true⟩)
    bwenL0CardCompleteEnv_sat
    (by simp [bwenL0CardCompleteSpecs, l0CardCompleteSolverSpecs]) (by xfree))

/-! ## 4. Pure Completeness Math Glue (`<= std3`) -/

theorem l0CardCompleteRegime_rhoWellSep {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0) :
    R.RhoWellSeparated := fun j =>
  Or.inr (Rat.le_trans (hReg.2.1 ▸ R.hNoOverflow.2.2.2.2.2.1) (R.hrhoLo j))

theorem l0CardCompleteRegime_cMax_pos {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0) :
    0 < R.c_max := by
  have h1 : R.ρMin ≤ R.M_ρ :=
    Rat.le_trans (R.hrhoLo ⟨0, R.hDims.2.2.1⟩) (R.hrhoHi ⟨0, R.hDims.2.2.1⟩)
  have h2 : 0 ≤ (P.n : Rat) * ratSq R.M_X :=
    Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg R.M_X)
  unfold BwenBoxRegime.c_max; have := hReg.1; grind

/-- Cardinality stack potential drops by at least `1` across screening + 2-child branch,
even when screening raises `nodeFixed1Count a'` all the way to `K`! -/
theorem cardStackPotential_screen_branch_le_any {p : Nat} (K : Nat) {a a' : Fin p → NodeState}
    {j : Fin p}
    (h0 : ∀ k : Fin p, a k = .fixed0 → a' k = .fixed0)
    (h1 : ∀ k : Fin p, a k = .fixed1 → a' k = .fixed1)
    (hu : 1 ≤ undecCount a) (hkA : nodeFixed1Count a < K)
    (hj : a' j = .undec) (hk' : nodeFixed1Count a' ≤ K)
    (rest : List (Fin p → NodeState)) :
    1 + cardStackPotential K (setAssign a' j .fixed0 :: setAssign a' j .fixed1 :: rest) ≤
      cardStackPotential K (a :: rest) := by
  by_cases hlt : nodeFixed1Count a' < K
  · exact cardStackPotential_screen_branch_le K h0 h1 hj hlt rest
  · have heq : nodeFixed1Count a' = K := by omega
    have hf0 : nodeFixed1Count (setAssign a' j .fixed0) = K := by
      rw [nodeFixed1Count_setAssign_fixed0 a' j (by rw [hj]), heq]
    have hf1 : nodeFixed1Count (setAssign a' j .fixed1) = K + 1 := by
      rw [nodeFixed1Count_setAssign_fixed1 a' j (by rw [hj]), heq]
    have hpot0 : cardNodePotential K (setAssign a' j .fixed0) = 1 := by
      unfold cardNodePotential; rw [hf0, Nat.sub_self]
      cases undecCount (setAssign a' j .fixed0) <;> simp [cardTreeBound]
    have hpot1 : cardNodePotential K (setAssign a' j .fixed1) = 1 := by
      unfold cardNodePotential; rw [hf1, show K - (K + 1) = 0 by omega]
      cases undecCount (setAssign a' j .fixed1) <;> simp [cardTreeBound]
    have hpotA : 3 ≤ cardNodePotential K a := by
      unfold cardNodePotential
      cases huA : undecCount a with
      | zero => omega
      | succ u' =>
        cases hrA : K - nodeFixed1Count a with
        | zero => omega
        | succ r' =>
          simp only [cardTreeBound]
          have g1 := cardTreeBound_ge_one u' (r' + 1)
          have g2 := cardTreeBound_ge_one u' r'
          omega
    simp only [cardStackPotential, hpot0, hpot1]; omega

theorem l0CardCompleteIterBound_hit {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (hρPos : 0 < R.ρMin) (hcMaxPos : 0 < R.c_max)
    {M_lam0 tol : Rat} {K : Nat}
    (hFloor : l0CardCompleteFpFloor R M_lam0 < tol)
    (hK : l0CardCompleteIterBound R M_lam0 tol ≤ K) :
    let scale := (1 + 4 * u64) * (4 * (p : Rat) * R.c_max / R.ρMin)
    scale * (ratPow (bwenCycleFactorQ p R.ρMin R.L) K * l0LeafH0 R) +
      l0CardCompleteBase R M_lam0 ≤ tol / 2 := by
  intro scale
  let base := l0CardCompleteBase R M_lam0
  have h2base : 2 * base < tol := by
    unfold l0CardCompleteFpFloor at hFloor
    have : 2 * base ≤ max (2 * base) (l0CardNudgeMinTol R) := by
      change 2 * base ≤ if 2 * base ≤ l0CardNudgeMinTol R then l0CardNudgeMinTol R else 2 * base
      split <;> grind
    grind
  have hpPos : (0 : Rat) < (p : Rat) := Rat.natCast_pos.mpr (by have := R.hDims; omega)
  have h1uPos : (0 : Rat) < 1 + 4 * u64 := by have := u64_pos; grind
  have hscalePos : 0 < scale :=
    rat_mul_pos h1uPos (rat_div_pos (rat_mul_pos (rat_mul_pos (by decide) hpPos) hcMaxPos) hρPos)
  let c := bwenCycleRatioC p R.ρMin R.L
  let q := bwenCycleFactorQ p R.ρMin R.L
  let margin := (tol / 2 - base) / scale
  have hMarginPos : 0 < margin := rat_div_pos (by grind) hscalePos
  have hH0nn := l0LeafH0_nonneg R
  have hcNN : 0 ≤ c := by
    dsimp only [c, bwenCycleRatioC]
    exact rat_div_nonneg
      (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind) (ratSq_nonneg R.L))
      (rat_mul_pos hρPos hρPos)
  have h1cPos : 0 < 1 + c := by grind
  have hq0 : 0 ≤ q := rat_div_nonneg hcNN h1cPos
  have hq1 : q < 1 := by
    dsimp only [q, bwenCycleFactorQ]
    have hdiv := rat_div_le_div_of_nonneg_right (show c ≤ 1 + c by grind) h1cPos
    have hne : c / (1 + c) ≠ 1 := fun h => by
      have := congrArg (· * (1 + c)) h; grind
    have h1 : (1 + c) / (1 + c) = 1 := by grind
    rw [h1] at hdiv; grind
  have hpowLe : ratPow q K * l0LeafH0 R ≤ margin := by
    by_cases hH0le : l0LeafH0 R ≤ margin
    · have h1 := Rat.mul_le_mul_of_nonneg_right (ratPow_le_one hq0 (Rat.le_of_lt hq1) K) hH0nn
      grind
    · have hKge : max 1 (ratCeilNat (c * (l0LeafH0 R / margin))) ≤ K := by
        unfold l0CardCompleteIterBound at hK
        have hnot1 : ¬(margin ≤ 0) := by grind
        have hnot2 : ¬(l0LeafH0 R ≤ margin) := hH0le
        change (if decide (margin ≤ 0) || decide (l0LeafH0 R ≤ margin) then 1
          else max 1 (ratCeilNat (c * (l0LeafH0 R / margin)))) ≤ K at hK
        simp only [decide_eq_false hnot1, decide_eq_false hnot2, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte] at hK
        exact hK
      by_cases hc0 : c = 0
      · have hq0' : q = 0 := by
          have hqe : q = c / (1 + c) := rfl
          rw [hqe, hc0]; grind
        cases K with
        | zero => omega
        | succ K' =>
          rw [hq0', ratPow_succ, show (0 : Rat) * ratPow 0 K' = 0 by grind,
            show (0 : Rat) * l0LeafH0 R = 0 by grind]
          exact Rat.le_of_lt hMarginPos
      · have hcPos : 0 < c := by grind
        have hqPos : 0 < q := rat_div_pos hcPos h1cPos
        have hBern := ratPow_le_inv_bernoulli hqPos hq1 K
        have h1q_q : (1 - q) / q = 1 / c := by
          dsimp only [q, bwenCycleFactorQ]; grind
        rw [h1q_q] at hBern
        have hKrat : c * (l0LeafH0 R / margin) ≤ (K : Rat) :=
          Rat.le_trans (rat_le_ratCeilNat _)
            (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_right _ _) hKge))
        have hdenGe : l0LeafH0 R / margin ≤ 1 + (K : Rat) * (1 / c) := by
          have h1 := rat_div_le_div_of_nonneg_right hKrat hcPos
          have heq1 : c * (l0LeafH0 R / margin) / c = l0LeafH0 R / margin := by grind
          have heq2 : (K : Rat) / c = (K : Rat) * (1 / c) := by grind
          rw [heq1, heq2] at h1; grind
        have hinv := rat_one_div_le_one_div (rat_div_pos (by grind) hMarginPos) hdenGe
        have hinvEq : 1 / (l0LeafH0 R / margin) = margin / l0LeafH0 R := by grind
        rw [hinvEq] at hinv
        have hqLe : ratPow q K ≤ margin / l0LeafH0 R := Rat.le_trans hBern hinv
        have hmul := Rat.mul_le_mul_of_nonneg_right hqLe hH0nn
        have hne : l0LeafH0 R ≠ 0 := by grind
        grind
  have hmul := Rat.mul_le_mul_of_nonneg_left hpowLe (Rat.le_of_lt hscalePos)
  have hcancel : scale * margin = tol / 2 - base := by
    dsimp only [margin]; grind
  grind

theorem l0CardEpsCoord_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) : 0 ≤ l0CardEpsCoord R := by
  have hpNN : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have hnNN : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hδrmNN : 0 ≤ l0CardDeltaRMax R := by
    unfold l0CardDeltaRMax
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 65536 * (p : Rat)) huNN) R.M_r_nonneg
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 16384 * (p : Rat)) heNN; grind
  have hmrhNN : 0 ≤ l0CardMrHat R := by unfold l0CardMrHat; have := R.M_r_nonneg; grind
  have hddNN : 0 ≤ l0CardDeltaDot R := by
    unfold l0CardDeltaDot
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (by grind : 0 ≤ 2 * (n : Rat)) hnNN) huNN) R.hMX) hmrhNN
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 2 * (n : Rat)) heNN; grind
  have hdrNN : 0 ≤ l0CardDeltaDrift R := Rat.mul_nonneg (Rat.mul_nonneg hnNN R.hMX) hδrmNN
  have hδdgNN : 0 ≤ R.δ_diag := by
    unfold BwenBoxRegime.δ_diag
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 1 + u64) R.δ_col_nonneg) R.hMβ
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg huNN hnNN)
      (ratSq_nonneg R.M_X)) R.hMβ
    grind
  have hdcNN : 0 ≤ l0CardDeltaC R := by
    unfold l0CardDeltaC
    have h1 := Rat.mul_nonneg (by grind : 0 ≤ 1 + u64) (by grind : 0 ≤ l0CardDeltaDot R +
      l0CardDeltaDrift R + R.δ_diag)
    have h2 := Rat.mul_nonneg huNN R.M_g_nonneg; grind
  unfold l0CardEpsCoord
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 2 + u64) huNN)
    (by have := R.M_g_nonneg; grind : 0 ≤ R.M_g + l0CardDeltaC R)
  have h2 := rat_div_nonneg (by grind : 0 ≤ (2 + u64) * u64 * (R.M_g + l0CardDeltaC R) +
    l0CardDeltaC R) (rat_div_pos hρPos (by decide : (0 : Rat) < 2))
  have h3 := rat_div_nonneg (Rat.mul_nonneg R.M_g_nonneg R.δ_a_nonneg)
    (rat_mul_pos (rat_div_pos hρPos (by decide : (0 : Rat) < 2)) hρPos)
  grind

theorem l0CardCcdDualFloor_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) : 0 ≤ l0CardCcdDualFloor R := by
  have hpNN : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have hnNN : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have hepsNN := l0CardEpsCoord_nonneg R hρPos
  have hstepNN : 0 ≤ l0CardEStep R := by
    unfold l0CardEStep
    have h1 := Rat.mul_nonneg (rat_div_nonneg R.c_max_nonneg (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (l0CardEpsCoord R))
    have h2 := Rat.mul_nonneg R.G_1_nonneg hepsNN; grind
  have hpathNN : 0 ≤ l0CardEPath R := by
    unfold l0CardEPath
    have h1 := Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρPos) hstepNN
    have h2 := Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (ratSq_nonneg (l0CardEpsCoord R))
    exact Rat.mul_nonneg hpNN (by grind)
  have hΔ2NN : 0 ≤ l0CardDelta2 R := Rat.mul_nonneg hpNN (ratSq_nonneg _)
  have hewNN : 0 ≤ l0CardEw R := by
    unfold l0CardEw
    have h1 : 0 ≤ (n : Rat) * (p : Rat) * ratSq R.M_X + R.M_ρ := by
      have ha := Rat.mul_nonneg (Rat.mul_nonneg hnNN hpNN) (ratSq_nonneg R.M_X)
      have := R.hMρ; grind
    have h2 := Rat.mul_nonneg (rat_div_nonneg (Rat.mul_nonneg hpNN h1)
      (by decide : (0 : Rat) < 2)) (ratSq_nonneg (l0CardEpsCoord R))
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg hpNN R.G_1_nonneg) hepsNN; grind
  have hcNN : 0 ≤ bwenCycleRatioC p R.ρMin R.L := by
    unfold bwenCycleRatioC
    exact rat_div_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 4 * (p : Rat)) (ratSq_nonneg R.L))
      (rat_mul_pos hρPos hρPos)
  have hEcycNN : 0 ≤ l0CardECyc R := by
    unfold l0CardECyc
    have hcoef := rat_div_nonneg (Rat.mul_nonneg hpNN (ratSq_nonneg R.L)) hρPos
    have hmul := Rat.mul_nonneg hcoef (by grind : 0 ≤ l0CardEPath R + 4 * l0CardDelta2 R)
    exact rat_div_nonneg (by grind) (by grind)
  have h1qPos : 0 < 1 - bwenCycleFactorQ p R.ρMin R.L := by
    unfold bwenCycleFactorQ
    have h1cPos : 0 < 1 + bwenCycleRatioC p R.ρMin R.L := by grind
    have h1 : (1 + bwenCycleRatioC p R.ρMin R.L) / (1 + bwenCycleRatioC p R.ρMin R.L) = 1 := by
      grind
    have hd := rat_div_le_div_of_nonneg_right
      (show bwenCycleRatioC p R.ρMin R.L ≤ 1 + bwenCycleRatioC p R.ρMin R.L by grind) h1cPos
    have hne : bwenCycleRatioC p R.ρMin R.L / (1 + bwenCycleRatioC p R.ρMin R.L) ≠ 1 := fun h => by
      have := congrArg (· * (1 + bwenCycleRatioC p R.ρMin R.L)) h; grind
    rw [h1] at hd; grind
  unfold l0CardCcdDualFloor
  exact Rat.mul_nonneg
    (rat_div_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 4 * (p : Rat)) R.c_max_nonneg) hρPos)
    (rat_div_nonneg hEcycNN h1qPos)

theorem l0CardLeafStopGapEff_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) : 0 ≤ l0CardLeafStopGapEff R := by
  have hpNN : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have hnNN : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have hepsNN := l0CardEpsCoord_nonneg R hρPos
  have hMrNN := R.M_r_nonneg
  have hLpenNN : 0 ≤ R.M_lam + R.M_ρ * R.M_β + (n : Rat) * R.M_X * R.M_r := by
    have h1 := Rat.mul_nonneg R.hMρ R.hMβ
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg hnNN R.hMX) hMrNN
    have := R.hMlam; grind
  unfold l0CardLeafStopGapEff
  have h1 : 0 ≤ ratSq (((p + 1 : Nat) : Rat) * (n : Rat) * ratSq R.M_X *
      (l0CardStopDeltaEff + l0CardEpsCoord R)) / (2 * R.ρMin) :=
    rat_div_nonneg (ratSq_nonneg _) (by grind : (0 : Rat) < 2 * R.ρMin)
  have h2 := Rat.mul_nonneg hLpenNN hepsNN
  exact Rat.mul_nonneg hpNN (by grind)

theorem l0CardNudgeErr_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ l0CardNudgeErr R := by
  have hpNN : (0 : Rat) ≤ ((p + 1 : Nat) : Rat) := Rat.natCast_nonneg
  have hp0NN : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have hnNN : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hδ0NN : 0 ≤ l0LeafDeltaR0 R := by
    unfold l0LeafDeltaR0
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 4 * (p : Rat)) huNN) R.M_r_nonneg
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 4 * (p : Rat)) heNN; grind
  unfold l0CardNudgeErr
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (by grind : 0 ≤ 2 * (n : Rat)) hnNN) huNN) R.hMX) (l0LeafMrHat_nonneg R)
  have h2 := Rat.mul_nonneg (by grind : 0 ≤ 2 * (n : Rat)) heNN
  have h3 := Rat.mul_nonneg (Rat.mul_nonneg hnNN R.hMX) hδ0NN
  exact Rat.mul_nonneg (Rat.mul_nonneg hpNN (by grind)) R.hMβ

private theorem l0CardCompleteBase_ge_four_eta {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (hρPos : 0 < R.ρMin) {M_lam0 : Rat} (hMlam0 : 0 ≤ M_lam0) :
    4 * eta64 ≤ l0CardCompleteBase R M_lam0 := by
  have hpNN : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have hnNN : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have h1 := l0CardCcdDualFloor_nonneg R hρPos
  have h2 := l0CardLeafStopGapEff_nonneg R hρPos
  have h3 : 0 ≤ l0LeafDualThetaErr R := by
    unfold l0LeafDualThetaErr l0LeafDeltaR0
    have ha := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 4 * (p : Rat)) huNN) R.M_r_nonneg
    have hb := Rat.mul_nonneg (by grind : 0 ≤ 4 * (p : Rat)) heNN
    exact Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 2 * (n : Rat)) (l0LeafMrHat_nonneg R))
      (by grind)
  have hM_l0 : 0 ≤ (p : Rat) * M_lam0 := Rat.mul_nonneg hpNN hMlam0
  have hlamErr : 0 ≤ (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) :=
    Rat.mul_nonneg hpNN (by have := Rat.mul_nonneg (by grind : 0 ≤ 8 * u64) hM_l0; grind)
  have h4 : 0 ≤ l0CardPrimalFpErr R M_lam0 := by
    unfold l0CardPrimalFpErr
    have hMtot : 0 ≤ R.M_fit + R.M_reg + R.E_primal_hi + (p : Rat) * M_lam0 +
        (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) := by
      have := R.M_fit_nonneg; have := R.M_reg_nonneg; have := R.E_primal_hi_nonneg; grind
    have := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64) hMtot; have := R.E_primal_hi_nonneg; grind
  have h5 : 0 ≤ l0CardDualFpErr R M_lam0 := by
    unfold l0CardDualFpErr
    have hMb : 0 ≤ R.M_dfit + R.E_dual_lo + (p : Rat) * M_lam0 +
        (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) := by
      have := R.M_dfit_nonneg; have := R.E_dual_lo_nonneg; grind
    have := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64) hMb
    have := R.E_dual_lo_nonneg; have := l0LeafDualFpErr_nonneg R hρPos hMlam0; grind
  have h6 := l0CardNudgeErr_nonneg R
  unfold l0CardCompleteBase
  have hsum : 0 ≤ l0CardCcdDualFloor R + l0CardLeafStopGapEff R + l0LeafDualThetaErr R +
      l0CardPrimalFpErr R M_lam0 + l0CardDualFpErr R M_lam0 + l0CardNudgeErr R := by grind
  have h1u : (0 : Rat) ≤ 1 + 4 * u64 := by have := u64_pos; grind
  have hmul := Rat.mul_nonneg h1u hsum
  grind

theorem l0CardCompleteBase_pos {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) {M_lam0 : Rat} (hMlam0 : 0 ≤ M_lam0) :
    0 < l0CardCompleteBase R M_lam0 := by
  have := l0CardCompleteBase_ge_four_eta R hρPos hMlam0; have := eta64_pos; grind

/-- **Master Pure Leaf Gap-Closure Theorem (`l0_card_leaf_gap_closes`, `<= std3`):**
Combines either geometric CCD contraction (`sweeps ≥ l0CardCompleteIterBound`) OR early-stop KKT
closure (`l0CardLeafStopGapEff`), plus optional exact-card nudge (`≤ tol / 4 + l0CardNudgeErr`),
refreshed dual `θ` Lipschitz bound, outward primal/dual bounds, and `f64_sub_hi(U_1, D_lo)`
(with `U_1 ≤ P_hi`) to guarantee `f64ValRat gapHi ≤ tol`! -/
theorem l0_card_leaf_gap_closes {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    (hl0 : L0CardValidProb P lam0)
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {a : Fin P.p → NodeState} (hleaf : ∀ j : Fin P.p, a j ≠ .undec)
    {β' β_ccd : RVec P.p} {θ : RVec P.n} {exactCard : Bool}
    {sweeps : Nat} {tol U1 P_hi D_lo gapHi : Rat}
    (hFloor : l0CardCompleteFpFloor R M_lam0 < tol)
    (hSweeps : l0CardCompleteIterBound R M_lam0 tol ≤ sweeps)
    (hβ'Box : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).BoxFeas β')
    (hβccdBox : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).BoxFeas β_ccd)
    (hθClose : ∀ i : Fin P.n,
      (θ i - (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).res β_ccd i).abs ≤
        l0LeafDeltaR0 R)
    (hCcdOrStop :
      (∀ γ : RVec P.p,
        (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).BoxFeas γ →
        (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).obj β_ccd -
          (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).obj γ ≤
          ratPow (bwenCycleFactorQ P.p R.ρMin R.L) sweeps * l0LeafH0 R +
            l0CardECyc R / (1 - bwenCycleFactorQ P.p R.ρMin R.L)) ∨
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).obj β_ccd -
        (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).dualObj
          ((leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).res β_ccd) ≤
        l0CardLeafStopGapEff R)
    (hNudge :
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).obj β' -
        (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a).obj β_ccd ≤
        if exactCard then (3 / 8) * tol + l0CardNudgeErr R else 0)
    (hU1Le : U1 ≤ P_hi)
    (hPHiUb : P_hi ≤ unifiedL0Obj P lam0 β' + l0CardPrimalFpErr R M_lam0)
    (hDLoLb : (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv).nodeDualObj a θ -
        l0CardDualFpErr R M_lam0 ≤ D_lo)
    (hGapUb : gapHi ≤ (U1 - D_lo) + 4 * u64 * (U1 - D_lo).abs + 4 * eta64) :
    gapHi ≤ tol := by
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  let R_a := leafRegimeOf Pl0 R a
  have hρPos : 0 < R.ρMin := hReg.1
  have hcMaxPos : 0 < R.c_max := l0CardCompleteRegime_cMax_pos hReg
  have hBasePos := l0CardCompleteBase_pos R hρPos hReg.2.2.1
  have htolPos : 0 < tol := by
    have h2 : 2 * l0CardCompleteBase R M_lam0 < tol := by
      unfold l0CardCompleteFpFloor at hFloor
      have hm : 2 * l0CardCompleteBase R M_lam0 ≤
          max (2 * l0CardCompleteBase R M_lam0) (l0CardNudgeMinTol R) := by
        change _ ≤ if 2 * l0CardCompleteBase R M_lam0 ≤ l0CardNudgeMinTol R
          then l0CardNudgeMinTol R else 2 * l0CardCompleteBase R M_lam0
        split <;> grind
      grind
    grind
  -- Step 1: Bound `B_a.obj β_ccd - B_a.dualObj (B_a.res β_ccd)`
  have hResGap : B_a.obj β_ccd - B_a.dualObj (B_a.res β_ccd) ≤
      (4 * (P.p : Rat) * R.c_max / R.ρMin) *
        (ratPow (bwenCycleFactorQ P.p R.ρMin R.L) sweeps * l0LeafH0 R) +
      l0CardCcdDualFloor R + l0CardLeafStopGapEff R := by
    rcases hCcdOrStop with hCcd | hStop
    · have hcurvUb : ∀ j : Fin P.p, B_a.curv j ≤ R.c_max := fun j => by
        have hcol : B_a.colSq j ≤ (P.n : Rat) * ratSq R.M_X := by
          unfold BwenProblem.colSq normSq BwenProblem.col
          rw [← finSum_const (n := P.n)]
          refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
          rw [rat_abs_eq R.M_X, ite_eq_left R.hMX]; exact R.hX i j
        have hrhoJ : B_a.rho j ≤ R.M_ρ := R.hrhoHi j
        unfold BwenProblem.curv BwenBoxRegime.c_max; grind
      have hdg := bwen_primal_subopt_to_dual_gap B_a R.hlamNN hρPos R.hrhoLo hcurvUb hβccdBox hCcd
      have hStopNN := l0CardLeafStopGapEff_nonneg R hρPos
      unfold l0CardCcdDualFloor; grind
    · have hFloorNN := l0CardCcdDualFloor_nonneg R hρPos
      have hcoefNN : 0 ≤ 4 * (P.p : Rat) * R.c_max / R.ρMin :=
        rat_div_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := P.p); grind)
          R.c_max_nonneg) hρPos
      have hcNN : 0 ≤ bwenCycleRatioC P.p R.ρMin R.L := by
        unfold bwenCycleRatioC
        exact rat_div_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := P.p); grind)
          (ratSq_nonneg R.L)) (rat_mul_pos hρPos hρPos)
      have hqNN : 0 ≤ bwenCycleFactorQ P.p R.ρMin R.L :=
        rat_div_nonneg hcNN (by grind)
      have hqPowNN : 0 ≤ ratPow (bwenCycleFactorQ P.p R.ρMin R.L) sweeps :=
        ratPow_nonneg hqNN sweeps
      have htermNN := Rat.mul_nonneg hcoefNN (Rat.mul_nonneg hqPowNN (l0LeafH0_nonneg R))
      grind
  -- Step 2: Dual Lipschitz perturbation `B_a.dualObj (B_a.res β_ccd) - B_a.dualObj θ`
  have hθErr : B_a.dualObj (B_a.res β_ccd) - B_a.dualObj θ ≤ l0LeafDualThetaErr R := by
    have hδr0NN : 0 ≤ l0LeafDeltaR0 R := Rat.le_trans (rat_abs_nonneg _) (hθClose ⟨0, R.hDims.1⟩)
    have hδr0Le : l0LeafDeltaR0 R ≤ l0LeafDeltaRMax R := by
      unfold l0LeafDeltaR0 l0LeafDeltaRMax
      have ha := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
        (Rat.le_of_lt u64_pos)) R.M_r_nonneg
      have hb := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos); grind
    have hMrLe : R_a.M_r + l0LeafDeltaR0 R ≤ l0LeafMrHat R := by
      change R.M_r + l0LeafDeltaR0 R ≤ R.M_r + l0LeafDeltaRMax R; grind
    exact bwen_dualObj_sub_le_of_res_err R_a hρPos hβccdBox hδr0NN hMrLe hθClose
  -- Step 3: Bridge `unifiedL0Obj P lam0 β' - Pl0.nodeDualObj a θ ≤ B_a.obj β' - B_a.dualObj θ`
  have hPrimalEq : unifiedL0Obj P lam0 β' = Pl0.primalL0Obj β' := rfl
  have hLeafComp := l0_leaf_complete_of_bwen_subproblem Pl0 a hleaf β' θ
    (B_a.obj β' - B_a.dualObj θ) hβ'Box Rat.le_refl
  -- Step 4: Combine everything!
  have hNudgeLe : B_a.obj β' - B_a.obj β_ccd ≤ (3 / 8) * tol + l0CardNudgeErr R := by
    have hNnn := l0CardNudgeErr_nonneg R
    cases exactCard <;> simp at hNudge <;> grind
  have hHit := l0CardCompleteIterBound_hit R hρPos hcMaxPos hFloor hSweeps
  by_cases hNeg : U1 - D_lo ≤ 0
  · have habs : (U1 - D_lo).abs = -(U1 - D_lo) := by
      rw [rat_abs_eq (U1 - D_lo)]
      by_cases h0 : 0 ≤ U1 - D_lo
      · have hz : U1 - D_lo = 0 := by grind
        rw [hz]; simp
      · simp [h0]
    rw [habs] at hGapUb
    have hu4 : 4 * u64 ≤ 1 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
    have h1 : (1 - 4 * u64) * (U1 - D_lo) ≤ 0 := by
      have := Rat.mul_nonneg (by grind : 0 ≤ 1 - 4 * u64) (by grind : 0 ≤ -(U1 - D_lo)); grind
    have h4e := l0CardCompleteBase_ge_four_eta R hρPos hReg.2.2.1
    have h2b : 2 * l0CardCompleteBase R M_lam0 < tol := by
      unfold l0CardCompleteFpFloor at hFloor
      have hm : 2 * l0CardCompleteBase R M_lam0 ≤
          max (2 * l0CardCompleteBase R M_lam0) (l0CardNudgeMinTol R) := by
        change _ ≤ if 2 * l0CardCompleteBase R M_lam0 ≤ l0CardNudgeMinTol R
          then l0CardNudgeMinTol R else 2 * l0CardCompleteBase R M_lam0
        split <;> grind
      grind
    grind
  · have hPos : 0 ≤ U1 - D_lo := by grind
    have habs : (U1 - D_lo).abs = U1 - D_lo := by rw [rat_abs_eq]; simp [hPos]
    rw [habs] at hGapUb
    have hDiffLe : U1 - D_lo ≤
        (4 * (P.p : Rat) * R.c_max / R.ρMin) *
          (ratPow (bwenCycleFactorQ P.p R.ρMin R.L) sweeps * l0LeafH0 R) +
        (l0CardCcdDualFloor R + l0CardLeafStopGapEff R + l0LeafDualThetaErr R +
          l0CardPrimalFpErr R M_lam0 + l0CardDualFpErr R M_lam0 + l0CardNudgeErr R) +
        (3 / 8) * tol := by
      have h3 := hLeafComp.2.2
      rw [← hPrimalEq] at h3
      dsimp only [B_a, Pl0] at h3 hResGap hθErr hNudgeLe
      grind
    have h1uNN : 0 ≤ 1 + 4 * u64 := by have := u64_pos; grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hDiffLe h1uNN
    have h1uTol : (1 + 4 * u64) * ((3 / 8) * tol) ≤ tol / 2 := by
      have hu4 : 4 * u64 ≤ 1 / 3 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
      have := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ (3 / 8) * tol); grind
    unfold l0CardCompleteBase at hHit
    grind

/-- `StrictUncoveredInv` is preserved across simultaneous `FIXED0`/`FIXED1` screening! -/
theorem strictUncoveredInv_screen {P : UnifiedProb} {lam0 : RVec P.p} {mode : CardMode}
    {a a' : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    {θ : RVec P.n} {μ D_lo U1 G : Rat} {C : Fin P.p → Rat}
    (hcert : L0CardNodeDualCert P lam0 a mode.cap θ μ D_lo C)
    (hG : U1 - D_lo ≤ G)
    (hscr : ∀ j : Fin P.p,
      a' j = a j ∨
      (a j = .undec ∧ a' j = .fixed0 ∧ C j + G < lam0 j + μ) ∨
      (a j = .undec ∧ a' j = .fixed1 ∧ lam0 j + μ + G < C j))
    (hInv : StrictUncoveredInv P lam0 mode 1 U1 (a :: rest)) :
    StrictUncoveredInv P lam0 mode 1 U1 (a' :: rest) := by
  intro β hBox hCard hLe
  rcases hInv β hBox hCard hLe with ⟨ν, hmem, hcons⟩
  rcases List.mem_cons.mp hmem with rfl | hrest
  · refine ⟨a', List.mem_cons_self, fun j => ?_⟩
    have hcardLe : supportCount β ≤ mode.cap := by
      cases mode with
      | atMost K => exact hCard
      | exact K => unfold CardFeas at hCard; simp [CardMode.cap]; omega
    rcases hscr j with heq | ⟨hu, hf0, hlt⟩ | ⟨hu, hf1, hlt⟩
    · rw [heq]; exact hcons j
    · rw [hf0]
      exact ⟨fun _ =>
        unifiedL0_card_screen_fix0_sound hcert hBox hcons hcardLe (hLe rfl) hG j hu hlt,
        (fun h => nomatch h)⟩
    · rw [hf1]
      exact ⟨(fun h => nomatch h),
        fun _ => unifiedL0_card_screen_fix1_sound hcert hBox hcons hcardLe (hLe rfl) hG j hu hlt⟩
  · exact ⟨ν, List.mem_cons_of_mem a' hrest, hcons⟩

/-- Contradiction when `StrictUncoveredInv` holds on an empty stack (`[]`) with a feasible witness
(for `poolLen = 0`) or a valid singleton pool (for `poolLen = 1`). -/
theorem strictUncoveredInv_empty_false {P : UnifiedProb} {lam0 : RVec P.p} {mode : CardMode}
    {poolLen : Nat} {u1 : Rat} {pool : TopMPool P.p} {β_feas : RVec P.p}
    (hLenLe : poolLen ≤ 1) (hPoolLen : pool.len = poolLen)
    (hValid : UnifiedTopMPoolValid P lam0 mode 1 pool)
    (hU1 : poolLen = 1 → pool.pHi 0 = u1)
    (hFeasBox : P.BoxFeas β_feas) (hFeasCard : CardFeas mode β_feas)
    (hStrict : StrictUncoveredInv P lam0 mode poolLen u1 []) : False := by
  by_cases h0 : poolLen = 0
  · subst h0
    obtain ⟨ν, hmem, _⟩ := hStrict β_feas hFeasBox hFeasCard (fun h => by omega)
    cases hmem
  · have h1 : poolLen = 1 := by omega
    have h0lt : 0 < pool.len := by omega
    obtain ⟨hBox0, hCard0, hObj0⟩ := hValid.2.1 0 h0lt
    obtain ⟨ν, hmem, _⟩ := hStrict (pool.beta 0) hBox0 hCard0
      (fun _ => by rw [← hU1 h1]; exact hObj0)
    cases hmem

/-- Every finite `f64` is strictly less than `+∞` (`ivPInfBits`). -/
theorem fcmpLeaf_lt_pinf_of_finite {x : BitVec 64} (hx : f64IsFinite x = true) :
    fcmpLeaf .lt .d x ivPInfBits = true := by
  have hfx : (unpackFloat .d x).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hinf : unpackFloat .d ivPInfBits = .infinity .positive := by rfl
  unfold fcmpLeaf
  rw [hinf]
  cases hu : unpackFloat .d x with
  | notANumber | infinity _ => rw [hu] at hfx; cases hfx
  | zero s => rfl
  | finite s e m => rfl

#assert_std3 l0CardCompleteIterBound_hit
#assert_std3 cardStackPotential_screen_branch_le_any
#assert_std3 l0_card_leaf_gap_closes
#assert_std3 strictUncoveredInv_screen
#assert_std3 strictUncoveredInv_empty_false
#assert_std3 bwenL0CardCompleteSpecs_sigs

end

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
