/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0BnbDuality
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0Completeness
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
public import LeanQbe.T.Examples.NumOpt.Src.L0.L0VerifiedSolver
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
public import Init.Data.Rat.Lemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# `NumOpt.Proofs.L0VerifiedSolverSpecs`: Canonical Specs for Direct Verified `ℓ₀` BnB Solver

Decouples the parallel `Proofs/L0Solver/*` leaves and reuses the entire 39-function `CheckerSpecs`
prefix verbatim via `bwenL0VerifiedSolverFns_eq`:
1. `BwenL0VsolvStateStruct/Mem` (`160` B), `L0VsolvBufs`, `L0VsolvBufsWf`, `L0VsolvStateMem`.
2. Pure `UnifiedProb` `ℓ₀` objective, node assignment/stack decoding, `L0OpenStackInv`, and
   `BwenL0VsolvBytesWitness`.
3. All `8` canonical `Spec` definitions (`bwenL0VsolvWorkBytesSpec` ..
   `bwenL0VsolvSolveAndCheckBytesSpec`).
4. `l0VerifiedSolverFns/Specs`, `bwenL0VerifiedSolverSpecs/Env`, signature/acyclic/nodup/sat proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs

@[expose] public section

/-! ## 1. Constants, `ℓ₀` Semantics on `UnifiedProb`, & Stack Decoding -/

def l0VsolvMaxP : Nat := 4096
def l0VsolvCfgHdrBytes : Nat := 24
def l0VsolvDefNodes : Nat := 65536
def l0VsolvDefLeafIters : Nat := 256
def l0VsolvMaxLeafIters : Nat := 4294967296

/-- Effective node budget decoded from `cfg` word 1 (`0 => l0VsolvDefNodes`). -/
def l0VsolvEffMaxNodes (w : BitVec 64) : Nat :=
  if w = 0#64 then l0VsolvDefNodes else w.toNat

/-- Effective leaf CCD sweep cap decoded from `flags >> 16` (`0 => 256`, capped at `2^32`). -/
def l0VsolvEffLeafIters (flags : BitVec 64) : Nat :=
  if (flags >>> 16) = 0#64 then l0VsolvDefLeafIters
  else min (flags >>> 16).toNat l0VsolvMaxLeafIters

/-- Finite-box `ℓ₀` base regime predicate (permits `ρ = 0`!). -/
def L0BoxBaseRegime (P : UnifiedProb) (lam0 : RVec P.p) (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (_R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat) : Prop :=
  0 ≤ M_lam0 ∧ M_lam0 ≤ pow2Z 200 ∧ ∀ j : Fin P.p, lam0 j ≤ M_lam0

/-- Strongly-convex `L0L2` completeness regime predicate on `UnifiedProb` + `lam0`. -/
def L0CompleteRegime (P : UnifiedProb) (lam0 : RVec P.p) (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat) : Prop :=
  0 < R.ρMin ∧ R.cMin = R.ρMin ∧ 0 ≤ M_lam0 ∧ M_lam0 ≤ pow2Z 200 ∧
  ∀ j : Fin P.p, lam0 j ≤ M_lam0

/-- Existence of a rational box-feasible minimizer on every leaf support subproblem. -/
def L0LeafMinExists {m p : Nat} (Pl0 : L0BwenProb m p) : Prop :=
  ∀ a : Fin p → NodeState, (∀ j : Fin p, a j ≠ .undec) →
    ∃ βstar : RVec p,
      (leafBwenProb Pl0 a).BoxFeas βstar ∧
      ∀ γ : RVec p, (leafBwenProb Pl0 a).BoxFeas γ →
        (leafBwenProb Pl0 a).obj βstar ≤ (leafBwenProb Pl0 a).obj γ

/-- `cMin`-based coordinate rounding error for `leaf_ccd` (valid even at `ρ = 0`!). -/
def l0LeafEpsCoordCMin {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  ((2 + u64) * u64 * (R.M_g + l0LeafDeltaC R) + l0LeafDeltaC R) / (R.cMin / 4) +
  (R.M_g * R.δ_a) / ((R.cMin / 4) * R.cMin) + eta64

def l0LeafDelta2CMin {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (p : Rat) * ratSq (l0LeafEpsCoordCMin R)

def l0LeafEStepCMin {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (R.c_max / 2) * ratSq (l0LeafEpsCoordCMin R) + R.G_1 * l0LeafEpsCoordCMin R

def l0LeafEPathCMin {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (p : Rat) * ((4 / R.cMin) * l0LeafEStepCMin R + 2 * ratSq (l0LeafEpsCoordCMin R))

def l0LeafEwCMin {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  ((p : Rat) * ((n : Rat) * (p : Rat) * ratSq R.M_X + R.M_ρ) / 2) *
    ratSq (l0LeafEpsCoordCMin R) + (p : Rat) * R.G_1 * l0LeafEpsCoordCMin R

def l0LeafEFloorRho0 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (R.cMin / 4) * (l0LeafEPathCMin R + 2 * l0LeafDelta2CMin R)

def l0LeafEPathRsc {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) (μK : Rat) : Rat :=
  (p : Rat) * ((4 / μK) * l0LeafEStepCMin R + 2 * ratSq (l0LeafEpsCoordCMin R))

def l0LeafECycRsc {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (K : Nat) (μK L_max : Rat) : Rat :=
  (l0LeafEwCMin R +
    ((K : Rat) * (K : Rat) * ratSq L_max / μK) *
      (l0LeafEPathRsc R μK + 4 * l0LeafDelta2CMin R)) /
    (1 + rscCycleRatioC K μK L_max)

/-- Outward-rounding excess of `leaf_dual_lower` at the empty-support leaf (`∀ j, a j = .fixed0`,
zero `1 / ρMin` division!). -/
def l0EmptyLeafDualFpErr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  let M_rh := l0LeafMrHat R
  let M_yt := (n : Rat) * R.M_y * M_rh
  let ytErr := (n : Rat) * (20 * u64 * M_yt + 20 * eta64)
  let M_tt := (n : Rat) * ratSq M_rh
  let ttErr := (n : Rat) * (20 * u64 * M_tt + 20 * eta64)
  let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
  let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
  let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
  let M_base := M_df + dualFitErr
  let baseErr := dualFitErr + 4 * u64 * M_base + 4 * eta64
  let M_D := M_base + baseErr
  baseErr + 4 * u64 * M_D + 4 * eta64

/-- Outward-rounding excess of `bwen_l0_vsolv_node_dual_lower` at any leaf (`ρ = 0` safe!). -/
def l0NodeDualFpErr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 : Rat) : Rat :=
  let M_l0s := (p : Rat) * M_lam0
  R.E_dual_lo + l0EmptyLeafDualFpErr R +
    32 * ((p : Rat) + 1) * u64 * M_l0s + 32 * ((p : Rat) + 1) * eta64

/-- Base certification FP error floor for `ρ = 0` leaf dual-gap closure. -/
def l0RelaxedCertBase {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 : Rat) : Rat :=
  (1 + 4 * u64) * (l0LeafPrimalFpErr R M_lam0 + l0NodeDualFpErr R M_lam0) + 4 * eta64

/-- Remaining exact primal-dual gap margin after outward-rounding certification error. -/
def l0RelaxedDualMargin {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 tol : Rat) : Rat :=
  (tol - l0RelaxedCertBase R M_lam0) / (1 + 4 * u64)

/-- Squared residual refresh error bound `n * (l0LeafDeltaR0 R)^2`. -/
def l0LeafResErrSq {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (n : Rat) * ratSq (l0LeafDeltaR0 R)

/-- Computable primal suboptimality target for `ρ = 0` finite-box `O(1/K)` leaf closure. -/
def l0BoxPrimalTarget {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 tol : Rat) : Rat :=
  let η := l0RelaxedDualMargin R M_lam0 tol
  ((3 / 4) * η - (1 + 2 * R.D_box2 * R.F_X2 / η) * l0LeafResErrSq R) /
    (3 + 4 * R.D_box2 * R.F_X2 / η)

/-- Computable primal suboptimality target for `ρ = 0` Pure BSS RSC(`K`, `μK`, `L_max`). -/
def l0RscPrimalTarget {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (K : Nat) (L_max M_lam0 tol : Rat) : Rat :=
  let η := l0RelaxedDualMargin R M_lam0 tol
  ((3 / 4) * η - (1 + 2 * R.D_box2 * ((K : Rat) * L_max) / η) * l0LeafResErrSq R) /
    (3 + 4 * R.D_box2 * ((K : Rat) * L_max) / η)

/-- Computable `O(log(1/tol))` sweep bound for `ρ = 0` Pure BSS RSC leaf closure. -/
def l0RscIterBound {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (K : Nat) (μK L_max M_lam0 tol : Rat) : Nat :=
  let eps := l0RscPrimalTarget R K L_max M_lam0 tol
  let fl := l0LeafECycRsc R K μK L_max / (1 - rscCycleFactorQ K μK L_max)
  rscLogIterBound K μK L_max (l0LeafH0 R) (eps - fl)

/-- Exact 1D half-line Fenchel conjugate on `[0, b]` for `rho > 0`. -/
def l0HalfConjExact (c rho b : Rat) : Rat :=
  if c ≤ 0 ∨ b = 0 then 0
  else if rho * b ≤ c then c * b - (rho / 2) * ratSq b
  else ratSq c / (2 * rho)

/-- Valid `ℓ₀`-BWEN problem predicate on `UnifiedProb` (`ng = 0`, all blocks `.bwen`, `p ≤ 4096`,
`0 ∈ [lo, hi]`, `lam0 ≥ 0`). -/
def L0ValidProb (P : UnifiedProb) (lam0 : RVec P.p) : Prop :=
  P.ng = 0 ∧ (∀ g : Fin P.effNg, P.gKind g = .bwen) ∧ P.p ≤ l0VsolvMaxP ∧
  ∀ j : Fin P.p, loSat (P.lo j) 0 ∧ hiSat (P.hi j) 0 ∧ 0 ≤ lam0 j

/-- Convert a finite-box `L0ValidProb` `UnifiedProb` into an exact `L0BwenProb`. -/
def toL0BwenProb (P : UnifiedProb) (lam0 : RVec P.p) (hl0 : L0ValidProb P lam0)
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

/-- `ℓ₀ + BWEN` primal objective on `UnifiedProb` (when `P.ng = 0`). -/
def unifiedL0Obj (P : UnifiedProb) (lam0 : RVec P.p) (β : RVec P.p) : Rat :=
  (1 / 2) * normSq (P.res β) +
    finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j))

/-- Decode a C0 `u8` node state (`1#8 = fixed0`, `2#8 = fixed1`, else `undec`). -/
def decodeNodeState (b : BitVec 8) : NodeState :=
  if b = 1#8 then .fixed0
  else if b = 2#8 then .fixed1
  else .undec

/-- Decode an assignment array `bs[0..p)` into `Fin p → NodeState`. -/
def decodeAssign (p : Nat) (bs : List (BitVec 8)) : Fin p → NodeState :=
  fun j => decodeNodeState (bs.getD j.val 0#8)

/-- Decode slot `k` (`stack_buf[k*stride .. k*stride+p)`) into `Fin p → NodeState`. -/
def decodeStackSlot (p stride : Nat) (sbs : List (BitVec 8)) (k : Nat) : Fin p → NodeState :=
  fun j => decodeNodeState (sbs.getD (k * stride + j.val) 0#8)

/-- Decode the top `sp` open DFS nodes (top-of-stack = head of list). -/
def decodeStack (p stride : Nat) (sbs : List (BitVec 8)) : Nat → List (Fin p → NodeState)
  | 0 => []
  | sp + 1 => decodeStackSlot p stride sbs sp :: decodeStack p stride sbs sp

/-- Direct verified DFS open-stack partition invariant over `UnifiedProb`. -/
def UnifiedL0OpenStackInv (P : UnifiedProb) (lam0 : RVec P.p)
    (β_best : RVec P.p) (P_hi tol : Rat) (stack : List (Fin P.p → NodeState)) : Prop :=
  P.BoxFeas β_best ∧
  unifiedL0Obj P lam0 β_best ≤ P_hi ∧
  ∀ β : RVec P.p, P.BoxFeas β →
    (∃ a ∈ stack, Consistent a β) ∨ P_hi - unifiedL0Obj P lam0 β ≤ tol

/-- Certified node dual lower bound predicate for `(P, lam0, assign, θ, D_lo)`:
carries per-coordinate Fenchel upper bounds `C_j` so BOTH weak duality AND simultaneous
screening follow directly! -/
def L0NodeDualCert (P : UnifiedProb) (lam0 : RVec P.p)
    (assign : Fin P.p → NodeState) (θ : RVec P.n) (D_lo : Rat) : Prop :=
  ∃ C : Fin P.p → Rat,
    (∀ j : Fin P.p, assign j ≠ .fixed0 →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        P.xtVec θ j * z ≤ P.penCoord j z + C j) ∧
    D_lo ≤ dot P.y θ - (1 / 2) * normSq θ +
      finSum (fun j : Fin P.p => if assign j = .fixed1 then lam0 j else 0) -
      finSum (fun j : Fin P.p =>
        match assign j with
        | .fixed0 => 0
        | .fixed1 => C j
        | .undec => max 0 (C j - lam0 j))

/-! ## 2. `BwenL0VsolvState` Struct Model & Scratch Sizing -/

/-- Pure 20-word (`160`-byte) model of `BwenL0VsolvState`. -/
structure BwenL0VsolvStateStruct where
  cert : BwenCertOutStruct
  pBetaBest : BitVec 64
  pBetaCand : BitVec 64
  pThetaCand : BitVec 64
  pRCand : BitVec 64
  pWork2n : BitVec 64
  pCurAssign : BitVec 64
  pStackBuf : BitVec 64
  bestPHi : BitVec 64
  minDLo : BitVec 64
  maxGapHi : BitVec 64
  nodesExplored : BitVec 64
  deriving DecidableEq, Repr

def BwenL0VsolvStateStruct.toWords (st : BwenL0VsolvStateStruct) : List (BitVec 64) :=
  st.cert.toWords ++
  [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
   st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi, st.nodesExplored]

def BwenL0VsolvStateMem (addr : BitVec 64) (st : BwenL0VsolvStateStruct) : Mem 64 → Prop :=
  array64 addr st.toWords

theorem bwenL0VsolvStateStruct_toWords_length (st : BwenL0VsolvStateStruct) :
    st.toWords.length = 20 := rfl

/-- All 7 fixed-size backing buffers owned by `BwenL0VsolvState`. -/
structure L0VsolvBufs where
  betaBestWs : List (BitVec 64)
  betaCandWs : List (BitVec 64)
  thetaCandWs : List (BitVec 64)
  rCandWs : List (BitVec 64)
  w2nWs : List (BitVec 64)
  curAssignBs : List (BitVec 8)
  stackBs : List (BitVec 8)

/-- Exact length invariants for `L0VsolvBufs`. -/
def L0VsolvBufsWf (n p : Nat) (sb : L0VsolvBufs) : Prop :=
  let stride := bwenAlign8 p
  sb.betaBestWs.length = p ∧
  sb.betaCandWs.length = p ∧
  sb.thetaCandWs.length = n ∧
  sb.rCandWs.length = n ∧
  sb.w2nWs.length = 2 * n ∧
  sb.curAssignBs.length = stride ∧
  sb.stackBs.length = (p + 2) * stride

/-- Disjoint separation-logic heap ownership of `BwenL0VsolvState` and its 7 backing arrays. -/
def L0VsolvStateMem (stPtr : BitVec 64) (st : BwenL0VsolvStateStruct) (sb : L0VsolvBufs) :
    Mem 64 → Prop :=
  BwenL0VsolvStateMem stPtr st ⋆
  array64 st.pBetaBest sb.betaBestWs ⋆
  array64 st.pBetaCand sb.betaCandWs ⋆
  array64 st.pThetaCand sb.thetaCandWs ⋆
  array64 st.pRCand sb.rCandWs ⋆
  array64 st.pWork2n sb.w2nWs ⋆
  array (t := i8) st.pCurAssign sb.curAssignBs ⋆
  array (t := i8) st.pStackBuf sb.stackBs

/-- Exact scratch sizing formula matching `bwen_l0_vsolv_work_bytes`. -/
def bwenL0VsolvWorkBytes (n p : Nat) : Nat :=
  if n == 0 || p == 0 || n > bwenMaxDim || p > l0VsolvMaxP then 0
  else
    let stride := bwenAlign8 p
    bwenOutHdrBytes + p * 8 + bwenAlign8 104 + bwenAlign8 160 +
    2 * n * 8 + p * 8 + n * 8 + n * 8 + stride + (p + 2) * stride

/-- Byte-level certified global `ℓ₀`-optimality witness for
`bwen_l0_vsolv_solve_and_check_bytes`. -/
def BwenL0VsolvBytesWitness (probBytes cfgBytes workOut : List UInt8) : Prop :=
  ∃ (pws cws ows betaWs : List (BitVec 64)) (P : UnifiedProb) (lam0 : RVec P.p)
    (tolBit pHiBit : BitVec 64),
    bytes64 pws = probBytes ∧
    bytes64 cws = cfgBytes ∧
    bytes64 ows = workOut.take bwenOutHdrBytes ∧
    bytes64 betaWs = (workOut.drop bwenOutHdrBytes).take (8 * P.p) ∧
    decodeProbWords pws = some P ∧
    L0ValidProb P lam0 ∧
    cws.length = 3 + P.p ∧
    cws.getD 0 0#64 = tolBit ∧
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    (∀ j : Fin P.p,
      f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j) ∧
    ows.length = 8 ∧
    ows.getD 0 0#64 = 1#64 ∧
    ows.getD 2 0#64 = pHiBit ∧
    f64IsFinite pHiBit = true ∧
    betaWs.length = P.p ∧
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
    let β_best : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    P.BoxFeas β_best ∧
    unifiedL0Obj P lam0 β_best ≤ f64ValRat pHiBit ∧
    ∀ β : RVec P.p, P.BoxFeas β →
      unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit

/-- Sufficient byte-level completeness precondition for `bwen_l0_vsolv_solve_and_check_bytes`:
valid strongly-convex `L0L2` problem under `L0CompleteRegime`, sufficient work slab, node budget
`2^(P.p + 1) - 1 ≤ l0VsolvEffMaxNodes cws[1]` (which requires `P.p ≤ 63` for 64-bit `maxNodes`,
and `P.p ≤ 15` under default `maxNodes = 0#64`, i.e., `65536` nodes), tolerance `> l0LeafFpFloor`,
and leaf sweeps `≤ l0VsolvEffLeafIters cws[2] ≤ 4096`. -/
def BwenL0VsolvCompletePre (probBytes cfgBytes : List UInt8) (workLen : Nat) : Prop :=
  ∃ (pws cws : List (BitVec 64)) (P : UnifiedProb) (lam0 loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    bytes64 pws = probBytes ∧
    bytes64 cws = cfgBytes ∧
    decodeProbWords pws = some P ∧
    L0ValidProb P lam0 ∧
    L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0 ∧
    cws.length = 3 + P.p ∧
    f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64) ∧
    (∀ j : Fin P.p,
      f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j) ∧
    bwenL0VsolvWorkBytes P.n P.p ≤ workLen ∧ workLen % 8 = 0 ∧
    2 ^ (P.p + 1) - 1 ≤ l0VsolvEffMaxNodes (cws.getD 1 0#64) ∧
    l0LeafFpFloor R M_lam0 < f64ValRat (cws.getD 0 0#64) ∧
    l0LeafIterBound R M_lam0 (f64ValRat (cws.getD 0 0#64)) ≤
      l0VsolvEffLeafIters (cws.getD 2 0#64)

/-- Original strongly-convex `L0L2` leaf completeness precondition. -/
def L0RhoPosLeafPre (P : UnifiedProb) (lam0 : RVec P.p) (tol : Rat) (leafIters : Nat) : Prop :=
  ∃ (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
    l0LeafFpFloor Rg M_lam0 < tol ∧
    l0LeafIterBound Rg M_lam0 tol ≤ leafIters

/-- `ρ = 0` finite-box `O(1/K)` leaf completeness precondition (`DualGapTermination` Regime B). -/
def L0Rho0BoxLeafPre (P : UnifiedProb) (lam0 : RVec P.p) (hl0 : L0ValidProb P lam0)
    (tol : Rat) (leafIters : Nat) : Prop :=
  ∃ (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    (∀ j : Fin P.p, P.rho j = 0) ∧
    L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
    L0LeafMinExists (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) ∧
    0 < Rg.D_box2 ∧ 0 < Rg.L ∧
    l0RelaxedCertBase Rg M_lam0 < tol ∧
    0 < l0BoxPrimalTarget Rg M_lam0 tol ∧
    4 * l0LeafEwCMin Rg ≤ l0BoxPrimalTarget Rg M_lam0 tol ∧
    4 * l0LeafEFloorRho0 Rg ≤ Rg.a_ccd * ratSq (l0BoxPrimalTarget Rg M_lam0 tol) ∧
    bwenCodeIterBoundRho0 Rg (l0LeafH0 Rg + 1) (l0BoxPrimalTarget Rg M_lam0 tol) ≤ leafIters

/-- `ρ = 0` Pure BSS Restricted Strong Convexity (`RSC(K, μK)`) geometric `O(log(1/tol))`
leaf completeness precondition (`Spec.L0RscAndCoercive`). -/
def L0RscLeafPre (P : UnifiedProb) (lam0 : RVec P.p) (hl0 : L0ValidProb P lam0)
    (tol : Rat) (leafIters : Nat) : Prop :=
  ∃ (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    (K : Nat) (μK L_max M_lam0 : Rat),
    let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
    (∀ j : Fin P.p, P.rho j = 0) ∧
    L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
    L0LeafMinExists Pl0 ∧
    1 ≤ K ∧ P.p ≤ K ∧
    RestrictedStrongConvex Pl0 K μK ∧
    0 ≤ L_max ∧ (∀ j : Fin P.p, Pl0.colSq j ≤ L_max) ∧
    l0RelaxedCertBase Rg M_lam0 < tol ∧
    l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max) <
      l0RscPrimalTarget Rg K L_max M_lam0 tol ∧
    l0RscIterBound Rg K μK L_max M_lam0 tol ≤ leafIters

/-- Unified leaf completeness precondition covering ALL 3 finite-box regimes:
(1) strongly-convex `ρ > 0` (`L0CompleteRegime`), (2) `ρ = 0` finite-box `O(1/K)`,
and (3) `ρ = 0` Pure BSS RSC `O(log(1/tol))`. -/
def L0LeafAnyCompletePre (P : UnifiedProb) (lam0 : RVec P.p) (hl0 : L0ValidProb P lam0)
    (tol : Rat) (leafIters : Nat) : Prop :=
  L0RhoPosLeafPre P lam0 tol leafIters ∨
  L0Rho0BoxLeafPre P lam0 hl0 tol leafIters ∨
  L0RscLeafPre P lam0 hl0 tol leafIters

/-- Byte-level `ρ = 0` finite-box `O(1/K)` global exact `ℓ₀` completeness precondition. -/
def BwenL0VsolvRho0BoxCompletePre (probBytes cfgBytes : List UInt8) (workLen : Nat) : Prop :=
  ∃ (pws cws : List (BitVec 64)) (P : UnifiedProb) (lam0 : RVec P.p) (hl0 : L0ValidProb P lam0),
    bytes64 pws = probBytes ∧
    bytes64 cws = cfgBytes ∧
    decodeProbWords pws = some P ∧
    cws.length = 3 + P.p ∧
    f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64) ∧
    (∀ j : Fin P.p,
      f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j) ∧
    bwenL0VsolvWorkBytes P.n P.p ≤ workLen ∧ workLen % 8 = 0 ∧
    2 ^ (P.p + 1) - 1 ≤ l0VsolvEffMaxNodes (cws.getD 1 0#64) ∧
    L0Rho0BoxLeafPre P lam0 hl0 (f64ValRat (cws.getD 0 0#64))
      (l0VsolvEffLeafIters (cws.getD 2 0#64))

/-- Byte-level `ρ = 0` Pure BSS RSC `O(log(1/tol))` global exact `ℓ₀` completeness precondition. -/
def BwenL0VsolvRscCompletePre (probBytes cfgBytes : List UInt8) (workLen : Nat) : Prop :=
  ∃ (pws cws : List (BitVec 64)) (P : UnifiedProb) (lam0 : RVec P.p) (hl0 : L0ValidProb P lam0),
    bytes64 pws = probBytes ∧
    bytes64 cws = cfgBytes ∧
    decodeProbWords pws = some P ∧
    cws.length = 3 + P.p ∧
    f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64) ∧
    (∀ j : Fin P.p,
      f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j) ∧
    bwenL0VsolvWorkBytes P.n P.p ≤ workLen ∧ workLen % 8 = 0 ∧
    2 ^ (P.p + 1) - 1 ≤ l0VsolvEffMaxNodes (cws.getD 1 0#64) ∧
    L0RscLeafPre P lam0 hl0 (f64ValRat (cws.getD 0 0#64))
      (l0VsolvEffLeafIters (cws.getD 2 0#64))

/-- Unified relaxed byte-level completeness precondition covering ALL 3 finite-box regimes:
(1) original `ρ > 0` (`BwenL0VsolvCompletePre`), (2) `ρ = 0` finite-box `O(1/K)`, and
(3) `ρ = 0` Pure BSS RSC `O(log(1/tol))`. -/
def BwenL0VsolvRelaxedCompletePre (probBytes cfgBytes : List UInt8) (workLen : Nat) : Prop :=
  BwenL0VsolvCompletePre probBytes cfgBytes workLen ∨
  BwenL0VsolvRho0BoxCompletePre probBytes cfgBytes workLen ∨
  BwenL0VsolvRscCompletePre probBytes cfgBytes workLen

/-- Coercive sublevel-box condition enabling unbounded `[-∞, +∞]^p` global exact `ℓ₀` optimality
over ANY `[ArchimedeanField R]` (`L2`, `L1` at `ρ = 0`, or Pure-BSS `RSC` at `ρ = 0`). -/
def L0CoerciveBox {m p : Nat} (Pl0 : L0BwenProb m p) (B : Rat) : Prop :=
  0 ≤ B ∧
  (∀ j : Fin p, Pl0.lo j ≤ -B ∧ B ≤ Pl0.hi j) ∧
  ((∃ ρMin : Rat, 0 < ρMin ∧ (∀ j, ρMin ≤ Pl0.rho j) ∧ normSq Pl0.y / ρMin ≤ ratSq B) ∨
   (∃ lamMin : Rat, 0 < lamMin ∧ (∀ j, lamMin ≤ Pl0.lamPos j ∧ lamMin ≤ Pl0.lamNeg j) ∧
      normSq Pl0.y / (2 * lamMin) ≤ B) ∨
   (∃ (K : Nat) (μK : Rat), p ≤ K ∧ RestrictedStrongConvex Pl0 K μK ∧
      4 * normSq Pl0.y / μK ≤ ratSq B))

/-! ## 3. Canonical Contracts for All 14 `bwen_l0_verified_solver.h` Functions -/

def bwenL0VsolvWorkBytesSpec : Spec [i64, i64] [i64] :=
  fun (n, p, ()) m Q _ =>
    Q (BitVec.ofNat 64 (bwenL0VsolvWorkBytes n.toNat p.toNat), ()) m

def bwenL0VsolvValidateProbSpec : Spec [i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ R) m ∧
      (ps.n.toNat ≤ bwenMaxDim → ps.p.toNat ≤ bwenMaxDim →
        pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
        pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
        pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
        pb.hiWs.length = ps.p.toNat ∧
        lam0Ws.length = ps.p.toNat ∧
        (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
          pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
          pb.gKindWs.length = ps.nGroups.toNat ∧
          pb.gWws.length = ps.nGroups.toNat)) ∧
      ∀ ok : Bool,
        (probPtr ≠ 0#64 → lam0Ptr ≠ 0#64 →
          (∃ (P : UnifiedProb) (lam0 : RVec P.p),
            ValidatedProb ps pb P ∧ L0ValidProb P lam0 ∧
            ∀ j : Fin P.p,
              f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
              f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) →
          ok = true) →
        (ok = true →
          ∃ (P : UnifiedProb) (lam0 : RVec P.p),
            ValidatedProb ps pb P ∧ L0ValidProb P lam0 ∧
            ∀ j : Fin P.p,
              f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
              f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) →
        Q (ok, ()) m

def bwenL0VsolvPrimalUpperSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, betaPtr, work2nPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (lam0Ws betaWs w2nWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0ValidProb P lam0 ∧
      lam0Ws.length = P.p ∧ betaWs.length = P.p ∧ w2nWs.length = 2 * P.n ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      ∀ (ok : Bool) (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        w2nWs'.length = 2 * P.n →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        (ok = true →
          f64IsFinite out'.P_hi = true ∧
          (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
          let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
          P.BoxFeas β ∧
          unifiedL0Obj P lam0 β ≤ f64ValRat out'.P_hi) →
        Q (ok, ()) m'

def bwenL0VsolvNodeDualLowerSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, assignPtr, thetaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (lam0Ws thetaWs : List (BitVec 64)) (assignBs : List (BitVec 8))
      (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0ValidProb P lam0 ∧
      lam0Ws.length = P.p ∧ P.p ≤ assignBs.length ∧ assignBs.length < 2 ^ 58 ∧
      thetaWs.length = P.n ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
          BwenCertOutMem outPtr out' ⋆ R) m' →
        (ok = true →
          f64IsFinite out'.D_lo = true ∧
          (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
          L0NodeDualCert P lam0 (decodeAssign P.p assignBs) θ (f64ValRat out'.D_lo)) →
        Q (ok, ()) m'

def bwenL0VsolvNodeDualLowerCompSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, assignPtr, thetaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat)
      (lam0Ws thetaWs : List (BitVec 64)) (assignBs : List (BitVec 8))
      (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
      Rg.RhoWellSeparated ∧
      lam0Ws.length = P.p ∧ P.p ≤ assignBs.length ∧ assignBs.length < 2 ^ 58 ∧
      thetaWs.length = P.n ∧
      (∀ j : Fin P.p, decodeAssign P.p assignBs j ≠ .undec) ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      (∀ i : Fin P.n,
        f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
        (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ Rg.M_rHat) ∧
      ∀ (out' : BwenCertOutStruct) (m' : Mem 64),
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
          BwenCertOutMem outPtr out' ⋆ R) m' →
        f64IsFinite out'.D_lo = true →
        (f64ValRat out'.D_lo).abs ≤ pow2Z 1018 →
        (let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
         let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
         L0NodeDualCert P lam0 (decodeAssign P.p assignBs) θ (f64ValRat out'.D_lo) ∧
         Pl0.nodeDualObj (decodeAssign P.p assignBs) θ - l0NodeDualFpErr Rg M_lam0 ≤
           f64ValRat out'.D_lo) →
        Q (true, ()) m'

def bwenL0VsolvScreenNodeSpec : Spec [i64, i64, i64, i64, f64, i64] [i64] :=
  fun (probPtr, lam0Ptr, assignPtr, thetaPtr, gapHi, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (lam0Ws thetaWs : List (BitVec 64)) (assignBs : List (BitVec 8))
      (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0ValidProb P lam0 ∧
      lam0Ws.length = P.p ∧ P.p ≤ assignBs.length ∧ assignBs.length < 2 ^ 58 ∧
      thetaWs.length = P.n ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      ∀ (cnt : BitVec 64) (assignBs' : List (BitVec 8))
        (out' : BwenCertOutStruct) (m' : Mem 64),
        assignBs'.length = assignBs.length →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          array (t := i8) assignPtr assignBs' ⋆ array64 thetaPtr thetaWs ⋆
          BwenCertOutMem outPtr out' ⋆ R) m' →
        (let a := decodeAssign P.p assignBs
         let a' := decodeAssign P.p assignBs'
         let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
         (∀ j : Fin P.p,
           assignBs'.getD j.val 0#8 = assignBs.getD j.val 0#8 ∨
           assignBs'.getD j.val 0#8 = 1#8) ∧
         ∀ j : Fin P.p,
           a' j = a j ∨
           (a j = .undec ∧ a' j = .fixed0 ∧
            f64IsFinite gapHi = true ∧ 0 ≤ f64ValRat gapHi ∧
            ∃ cj : Rat,
              (∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
                P.xtVec θ j * z ≤ P.penCoord j z + cj) ∧
              cj + f64ValRat gapHi < lam0 j)) →
        Q (cnt, ()) m'

/-- Memory-safety-only WP spec for the untrusted bounded-fuel node-relaxation proposal helper. -/
def bwenL0VsolvNodeProposeSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (probPtr, lam0Ptr, assignPtr, betaPtr, thetaPtr, rPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (lam0Ws betaWs thetaWs rWs : List (BitVec 64)) (assignBs : List (BitVec 8))
      (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆
        array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr rWs ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0ValidProb P lam0 ∧
      lam0Ws.length = P.p ∧ P.p ≤ assignBs.length ∧ assignBs.length < 2 ^ 58 ∧
      betaWs.length = P.p ∧ thetaWs.length = P.n ∧ rWs.length = P.n ∧
      ∀ (betaWs' thetaWs' rWs' : List (BitVec 64)) (m' : Mem 64),
        betaWs'.length = P.p → thetaWs'.length = P.n → rWs'.length = P.n →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          array (t := i8) assignPtr assignBs ⋆
          array64 betaPtr betaWs' ⋆ array64 thetaPtr thetaWs' ⋆ array64 rPtr rWs' ⋆ R) m' →
        Q () m'

def bwenL0VsolvHalfConjHiSpec : Spec [f64, f64, f64] [f64] :=
  fun (barC, rhoJ, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      (f64IsFinite r = true →
        f64IsFinite barC = true ∧ f64IsFinite rhoJ = true ∧ 0 < f64ValRat rhoJ ∧
        f64IsFinite b = true ∧ 0 ≤ f64ValRat b ∧
        ∀ c x : Rat, c ≤ f64ValRat barC → 0 ≤ x → x ≤ f64ValRat b →
          c * x - (f64ValRat rhoJ / 2) * ratSq x ≤ f64ValRat r) →
      (∀ (ρMin M_ρ M_β M_bar : Rat),
        f64IsFinite barC = true → f64IsFinite rhoJ = true → f64IsFinite b = true →
        0 < ρMin → pow2Z (-200) ≤ ρMin → ρMin ≤ f64ValRat rhoJ →
        f64ValRat rhoJ ≤ M_ρ → M_ρ ≤ pow2Z 200 →
        0 ≤ f64ValRat b → f64ValRat b ≤ M_β → M_β ≤ pow2Z 200 →
        (f64ValRat barC).abs ≤ M_bar → M_bar ≤ pow2Z 645 →
        let M_rb := M_ρ * M_β
        let bdyErr := ratSq (4 * u64 * M_rb + 4 * eta64) / (2 * ρMin)
        let M_lin := M_bar * M_β + (1 / 2) * M_ρ * ratSq M_β
        let endErr := 32 * u64 * M_lin + (32 + 4 * M_ρ) * eta64
        let M_int := ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / ρMin
        let intErr := 32 * u64 * M_int + (32 + 4 / ρMin) * eta64
        f64IsFinite r = true ∧ 0 ≤ f64ValRat r ∧
        f64ValRat r ≤
          l0HalfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat b) +
            bdyErr + endErr + intErr) →
      Q (r, ()) m

def bwenL0VsolvLeafPrimalUpperSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, betaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (lam0Ws betaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0ValidProb P lam0 ∧
      lam0Ws.length = P.p ∧ betaWs.length = P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
          BwenCertOutMem outPtr out' ⋆ R) m' →
        (ok = true →
          f64IsFinite out'.P_hi = true ∧
          (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
          let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
          P.BoxFeas β ∧
          unifiedL0Obj P lam0 β ≤ f64ValRat out'.P_hi) →
        (∀ (loVal hiVal : RVec P.p)
          (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
          (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
          (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
          L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
          (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) →
          let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
          P.BoxFeas β →
          ok = true ∧
          f64ValRat out'.P_hi ≤ unifiedL0Obj P lam0 β + l0LeafPrimalFpErr Rg M_lam0) →
        Q (ok, ()) m'

def bwenL0VsolvLeafDualLowerSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, assignPtr, thetaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (lam0Ws thetaWs : List (BitVec 64)) (assignBs : List (BitVec 8))
      (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0ValidProb P lam0 ∧
      lam0Ws.length = P.p ∧ P.p ≤ assignBs.length ∧ assignBs.length < 2 ^ 58 ∧
      thetaWs.length = P.n ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          array (t := i8) assignPtr assignBs ⋆ array64 thetaPtr thetaWs ⋆
          BwenCertOutMem outPtr out' ⋆ R) m' →
        (ok = true →
          f64IsFinite out'.D_lo = true ∧
          (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
          (∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed1 → 0 < P.rho j) ∧
          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
          L0NodeDualCert P lam0 (decodeAssign P.p assignBs) θ (f64ValRat out'.D_lo)) →
        (∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
          (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
          (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
          (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
          L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
          (∀ j : Fin P.p, decodeAssign P.p assignBs j ≠ .undec) →
          (∀ i : Fin P.n,
            f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
            (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ l0LeafMrHat Rg) →
          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
          let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
          ok = true ∧
          (f64ValRat out'.D_lo).abs ≤ pow2Z 1018 ∧
          Pl0.nodeDualObj (decodeAssign P.p assignBs) θ - l0LeafDualFpErr Rg M_lam0 ≤
            f64ValRat out'.D_lo) →
        (∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
          (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
          (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
          (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
          L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
          (∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed0) →
          (∀ i : Fin P.n,
            f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
            (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ l0LeafMrHat Rg) →
          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
          let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
          ok = true ∧
          (f64ValRat out'.D_lo).abs ≤ pow2Z 1018 ∧
          Pl0.nodeDualObj (decodeAssign P.p assignBs) θ - l0EmptyLeafDualFpErr Rg ≤
            f64ValRat out'.D_lo) →
        Q (ok, ()) m'

def bwenL0VsolvRefreshResSpec : Spec [i64, i64, i64] [] :=
  fun (probPtr, betaPtr, rPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (betaWs rWs : List (BitVec 64)) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆ R) m ∧
      ValidatedProb ps pb P ∧ P.p ≤ l0VsolvMaxP ∧
      betaWs.length = P.p ∧ rWs.length = P.n ∧
      ∀ (rWs' : List (BitVec 64)) (m' : Mem 64),
        rWs'.length = P.n →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 rPtr rWs' ⋆ R) m' →
        (∀ (loVal hiVal : RVec P.p)
          (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
          (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
          (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)),
          let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
          let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
          (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) →
          B.BoxFeas β →
          ∀ i : Fin P.n,
            f64IsFinite (rWs'.getD i.val 0#64) = true ∧
            (f64ValRat (rWs'.getD i.val 0#64) - B.res β i).abs ≤ l0LeafDeltaR0 Rg) →
        Q () m'

def bwenL0VsolvLeafCcdSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (probPtr, assignPtr, betaPtr, thetaPtr, rPtr, maxIters, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (betaWs thetaWs rWs : List (BitVec 64)) (assignBs : List (BitVec 8))
      (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
        array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆ array64 rPtr rWs ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0ValidProb P lam0 ∧
      P.p ≤ assignBs.length ∧ assignBs.length < 2 ^ 58 ∧
      betaWs.length = P.p ∧ thetaWs.length = P.n ∧ rWs.length = P.n ∧
      ∀ (betaWs' thetaWs' rWs' : List (BitVec 64)) (m' : Mem 64),
        betaWs'.length = P.p → thetaWs'.length = P.n → rWs'.length = P.n →
        (ProbMem probPtr ps pb ⋆ array (t := i8) assignPtr assignBs ⋆
          array64 betaPtr betaWs' ⋆ array64 thetaPtr thetaWs' ⋆ array64 rPtr rWs' ⋆ R) m' →
        (∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
          (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
          (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
          (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
          L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
          (∀ j : Fin P.p, decodeAssign P.p assignBs j ≠ .undec) →
          let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
          let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
          let β' : RVec P.p := fun j => f64ValRat (betaWs'.getD j.val 0#64)
          (∀ j : Fin P.p, f64IsFinite (betaWs'.getD j.val 0#64) = true) ∧
          B_a.BoxFeas β' ∧
          (0 < Rg.ρMin → Rg.cMin = Rg.ρMin →
            ∀ γ : RVec P.p, B_a.BoxFeas γ →
              B_a.obj β' - B_a.obj γ ≤
                ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) maxIters.toNat * l0LeafH0 Rg +
                  l0LeafECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∧
          (∀ (βstar : RVec P.p) (H0 eps : Rat),
            B_a.BoxFeas βstar → (∀ γ, B_a.BoxFeas γ → B_a.obj βstar ≤ B_a.obj γ) →
            0 < Rg.D_box2 → 0 < Rg.L → 0 < H0 → 0 < eps →
            l0LeafH0 Rg ≤ H0 →
            4 * l0LeafEwCMin Rg ≤ eps →
            4 * l0LeafEFloorRho0 Rg ≤ Rg.a_ccd * ratSq eps →
            bwenCodeIterBoundRho0 Rg H0 eps ≤ maxIters.toNat →
            B_a.obj β' - B_a.obj βstar ≤ eps) ∧
          (∀ (K : Nat) (μK L_max : Rat) (βstar : RVec P.p),
            1 ≤ K → nodeFixed1Count (decodeAssign P.p assignBs) ≤ K →
            RestrictedStrongConvex Pl0 K μK →
            0 ≤ L_max →
            (∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed1 → Pl0.colSq j ≤ L_max) →
            B_a.BoxFeas βstar → (∀ γ, B_a.BoxFeas γ → B_a.obj βstar ≤ B_a.obj γ) →
            B_a.obj β' - B_a.obj βstar ≤
              ratPow (rscCycleFactorQ K μK L_max) maxIters.toNat * l0LeafH0 Rg +
                l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max)) ∧
          (∀ i : Fin P.n,
            f64IsFinite (thetaWs'.getD i.val 0#64) = true ∧
            (f64ValRat (thetaWs'.getD i.val 0#64) - B_a.res β' i).abs ≤ l0LeafDeltaR0 Rg)) →
        Q () m'

def bwenL0VsolvLeafCertifySpec : Spec [i64, i64, i64, f64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, stPtr, tol, leafIters, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (lam0Ws : List (BitVec 64)) (st0 : BwenL0VsolvStateStruct) (sb0 : L0VsolvBufs)
      (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0VsolvStateMem stPtr st0 sb0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0ValidProb P lam0 ∧
      L0VsolvBufsWf P.n P.p sb0 ∧
      lam0Ws.length = P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      f64IsFinite tol = true ∧ 0 ≤ f64ValRat tol ∧
      f64IsFinite st0.bestPHi = true ∧
      (∀ j : Fin P.p, f64IsFinite (sb0.betaBestWs.getD j.val 0#64) = true) ∧
      let β0 : RVec P.p := fun j => f64ValRat (sb0.betaBestWs.getD j.val 0#64)
      P.BoxFeas β0 ∧ unifiedL0Obj P lam0 β0 ≤ f64ValRat st0.bestPHi ∧
      ∀ (ok : Bool) (st' : BwenL0VsolvStateStruct) (sb' : L0VsolvBufs) (m' : Mem 64),
        L0VsolvBufsWf P.n P.p sb' →
        st'.pBetaBest = st0.pBetaBest ∧ st'.pBetaCand = st0.pBetaCand ∧
        st'.pThetaCand = st0.pThetaCand ∧ st'.pRCand = st0.pRCand ∧
        st'.pWork2n = st0.pWork2n ∧ st'.pCurAssign = st0.pCurAssign ∧
        st'.pStackBuf = st0.pStackBuf ∧ st'.nodesExplored = st0.nodesExplored →
        sb'.curAssignBs = sb0.curAssignBs ∧ sb'.stackBs = sb0.stackBs →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0VsolvStateMem stPtr st' sb' ⋆ R) m' →
        f64IsFinite st'.bestPHi = true →
        f64ValRat st'.bestPHi ≤ f64ValRat st0.bestPHi →
        (∀ j : Fin P.p, f64IsFinite (sb'.betaBestWs.getD j.val 0#64) = true) →
        (let β' : RVec P.p := fun j => f64ValRat (sb'.betaBestWs.getD j.val 0#64)
         P.BoxFeas β' ∧ unifiedL0Obj P lam0 β' ≤ f64ValRat st'.bestPHi) →
        (ok = true →
          ∃ (θ : RVec P.n) (D_lo : Rat),
            L0NodeDualCert P lam0 (decodeAssign P.p sb0.curAssignBs) θ D_lo ∧
            f64ValRat st'.bestPHi - D_lo ≤ f64ValRat tol) →
        (∀ (hl0 : L0ValidProb P lam0),
          (∀ j : Fin P.p, decodeAssign P.p sb0.curAssignBs j ≠ .undec) →
          L0LeafAnyCompletePre P lam0 hl0 (f64ValRat tol) leafIters.toNat →
          ok = true) →
        Q (ok, ()) m'

def bwenL0VsolvDfsCoreSpec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (probPtr, lam0Ptr, stPtr, tol, maxNodes, flags, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (lam0Ws : List (BitVec 64)) (st0 : BwenL0VsolvStateStruct) (sb0 : L0VsolvBufs)
      (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0VsolvStateMem stPtr st0 sb0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ L0ValidProb P lam0 ∧
      L0VsolvBufsWf P.n P.p sb0 ∧
      lam0Ws.length = P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
        f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
      f64IsFinite tol = true ∧ 0 ≤ f64ValRat tol ∧
      ∀ (ok : Bool) (st' : BwenL0VsolvStateStruct) (sb' : L0VsolvBufs) (m' : Mem 64),
        L0VsolvBufsWf P.n P.p sb' →
        st'.pBetaBest = st0.pBetaBest ∧ st'.pBetaCand = st0.pBetaCand ∧
        st'.pThetaCand = st0.pThetaCand ∧ st'.pRCand = st0.pRCand ∧
        st'.pWork2n = st0.pWork2n ∧ st'.pCurAssign = st0.pCurAssign ∧
        st'.pStackBuf = st0.pStackBuf →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0VsolvStateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          f64IsFinite st'.bestPHi = true ∧
          (∀ j : Fin P.p, f64IsFinite (sb'.betaBestWs.getD j.val 0#64) = true) ∧
          let β_best : RVec P.p := fun j => f64ValRat (sb'.betaBestWs.getD j.val 0#64)
          P.BoxFeas β_best ∧
          unifiedL0Obj P lam0 β_best ≤ f64ValRat st'.bestPHi ∧
          ∀ β : RVec P.p, P.BoxFeas β →
            unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tol) →
        (∀ (hl0 : L0ValidProb P lam0),
          2 ^ (P.p + 1) - 1 ≤ maxNodes.toNat →
          L0LeafAnyCompletePre P lam0 hl0 (f64ValRat tol) (l0VsolvEffLeafIters flags) →
          ok = true) →
        Q (ok, ()) m'

def bwenL0ParseProbArenaSpec : Spec [i64, i64, i64] [.bool] :=
  fun (bufPtr, blen, probOutPtr, ()) m Q _ =>
    ∃ (pBs : List UInt8) (ps0 : BwenProbStruct) (R : Mem 64 → Prop),
      (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps0 ⋆ R) m ∧
      blen.toNat = pBs.length ∧ pBs.length < 2 ^ 60 ∧
      ∀ (ok : Bool) (ps' : BwenProbStruct) (m' : Mem 64),
        (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m' →
        (probOutPtr ≠ 0#64 → (blen &&& 7#64) = 0#64 →
          (∃ pws P, bytes64 pws = pBs ∧ decodeProbWords pws = some P) → ok = true) →
        (ok = true →
          probOutPtr ≠ 0#64 ∧
          ∃ (pws : List (BitVec 64)) (pb : ProbBufs) (Rtail : Mem 64 → Prop),
            bytes64 pws = pBs ∧
            ParsedProbLayout bufPtr pws ps' pb ∧
            (∀ m0, (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m0 →
              (ProbMem probOutPtr ps' pb ⋆ Rtail) m0) ∧
            (∀ m0, (ProbMem probOutPtr ps' pb ⋆ Rtail) m0 →
              (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m0)) →
        Q (ok, ()) m'

def bwenL0VerifiedSolveArenaSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) m Q _ =>
    ∃ (pBs cBs wBs : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs ⋆ R) m ∧
      plen.toNat = pBs.length ∧ clen.toNat = cBs.length ∧ wlen.toNat = wBs.length ∧
      pBs.length < 2 ^ 60 ∧ cBs.length < 2 ^ 60 ∧ wBs.length < 2 ^ 60 ∧
      probPtr.toNat + pBs.length < 2 ^ 64 ∧
      workPtr.toNat + wBs.length < 2 ^ 64 ∧
      cfgPtr.toNat + cBs.length < 2 ^ 64 ∧
      ∀ (rc : BitVec 64) (wBs' : List UInt8) (m' : Mem 64),
        wBs'.length = wBs.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs' ⋆ R) m' →
        (rc = 1#64 → BwenL0VsolvBytesWitness pBs cBs wBs') →
        (BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length → rc = 1#64) →
        Q (rc, ()) m'

def bwenL0VsolvSolveAndCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) m Q _ =>
    ∃ (pBs cBs wBs : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs ⋆ R) m ∧
      plen.toNat = pBs.length ∧ clen.toNat = cBs.length ∧ wlen.toNat = wBs.length ∧
      pBs.length < 2 ^ 60 ∧ cBs.length < 2 ^ 60 ∧ wBs.length < 2 ^ 60 ∧
      probPtr.toNat + pBs.length < 2 ^ 64 ∧
      workPtr.toNat + wBs.length < 2 ^ 64 ∧
      cfgPtr.toNat + cBs.length < 2 ^ 64 ∧
      ∀ (rc : BitVec 64) (wBs' : List UInt8) (m' : Mem 64),
        wBs'.length = wBs.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs' ⋆ R) m' →
        (rc = 1#64 → BwenL0VsolvBytesWitness pBs cBs wBs') →
        (probPtr ≠ 0#64 → cfgPtr ≠ 0#64 → workPtr ≠ 0#64 →
          ((probPtr ||| plen) &&& 7#64) = 0#64 →
          ((cfgPtr ||| clen) &&& 7#64) = 0#64 →
          ((workPtr ||| wlen) &&& 7#64) = 0#64 →
          BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length → rc = 1#64) →
        ((∃ ows : List (BitVec 64),
            bytes64 ows = wBs'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64) →
          wBs = List.replicate wBs.length 0 →
          BwenL0VsolvRelaxedCompletePre pBs cBs wBs.length → rc = 1#64) →
        Q (rc, ()) m'

/-! ## 4. Segment & Module Table Assembly -/

def l0VerifiedSolverFns : List Fn :=
  [bwen_l0_vsolv_work_bytes, bwen_l0_vsolv_validate_prob,
   bwen_l0_vsolv_primal_upper, bwen_l0_vsolv_node_dual_lower,
   bwen_l0_vsolv_screen_node, bwen_l0_vsolv_node_propose,
   bwen_l0_vsolv_half_conj_hi, bwen_l0_vsolv_leaf_primal_upper,
   bwen_l0_vsolv_leaf_dual_lower, bwen_l0_vsolv_refresh_res,
   bwen_l0_vsolv_leaf_ccd, bwen_l0_vsolv_leaf_certify,
   bwen_l0_vsolv_dfs_core, bwen_l0_parse_prob_arena,
   bwen_l0_verified_solve_arena, bwen_l0_vsolv_solve_and_check_bytes]

def l0VerifiedSolverSpecs : List SpecEntry :=
  [⟨"bwen_l0_vsolv_work_bytes", [i64, i64], [i64], bwenL0VsolvWorkBytesSpec, true⟩,
   ⟨"bwen_l0_vsolv_validate_prob", [i64, i64], [.bool], bwenL0VsolvValidateProbSpec, true⟩,
   ⟨"bwen_l0_vsolv_primal_upper", [i64, i64, i64, i64, i64], [.bool],
     bwenL0VsolvPrimalUpperSpec, true⟩,
   ⟨"bwen_l0_vsolv_node_dual_lower", [i64, i64, i64, i64, i64], [.bool],
     specOr bwenL0VsolvNodeDualLowerSpec bwenL0VsolvNodeDualLowerCompSpec, true⟩,
   ⟨"bwen_l0_vsolv_screen_node", [i64, i64, i64, i64, f64, i64], [i64],
     bwenL0VsolvScreenNodeSpec, true⟩,
   ⟨"bwen_l0_vsolv_node_propose", [i64, i64, i64, i64, i64, i64], [],
     bwenL0VsolvNodeProposeSpec, true⟩,
   ⟨"bwen_l0_vsolv_half_conj_hi", [f64, f64, f64], [f64],
     bwenL0VsolvHalfConjHiSpec, true⟩,
   ⟨"bwen_l0_vsolv_leaf_primal_upper", [i64, i64, i64, i64], [.bool],
     bwenL0VsolvLeafPrimalUpperSpec, true⟩,
   ⟨"bwen_l0_vsolv_leaf_dual_lower", [i64, i64, i64, i64, i64], [.bool],
     bwenL0VsolvLeafDualLowerSpec, true⟩,
   ⟨"bwen_l0_vsolv_refresh_res", [i64, i64, i64], [],
     bwenL0VsolvRefreshResSpec, true⟩,
   ⟨"bwen_l0_vsolv_leaf_ccd", [i64, i64, i64, i64, i64, i64], [],
     bwenL0VsolvLeafCcdSpec, true⟩,
   ⟨"bwen_l0_vsolv_leaf_certify", [i64, i64, i64, f64, i64], [.bool],
     bwenL0VsolvLeafCertifySpec, true⟩,
   ⟨"bwen_l0_vsolv_dfs_core", [i64, i64, i64, f64, i64, i64], [.bool],
     bwenL0VsolvDfsCoreSpec, true⟩,
   ⟨"bwen_l0_parse_prob_arena", [i64, i64, i64], [.bool],
     bwenL0ParseProbArenaSpec, true⟩,
   ⟨"bwen_l0_verified_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
     bwenL0VerifiedSolveArenaSpec, true⟩,
   ⟨"bwen_l0_vsolv_solve_and_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenL0VsolvSolveAndCheckBytesSpec, true⟩]

def bwenL0VerifiedSolverSpecs : List SpecEntry :=
  dualGapCheckerSpecs ++ l0VerifiedSolverSpecs

def bwenL0VerifiedSolverEnv : Env :=
  Env.ofTable bwenL0VerifiedSolverSpecs

end

public theorem l0VerifiedSolverSpecs_sigs :
    l0VerifiedSolverSpecs.map SpecEntry.sig = l0VerifiedSolverFns.map Fn.sig := rfl

public theorem bwenL0VerifiedSolverFns_eq :
    Src.L0VerifiedSolver.bwenL0VerifiedSolverMod.fns =
      Src.Checker.bwenCheckerMod.fns ++ l0VerifiedSolverFns := by
  c0_kernel_rfl

public theorem bwenL0VerifiedSolverSpecs_sigs :
    bwenL0VerifiedSolverSpecs.map SpecEntry.sig =
      Src.L0VerifiedSolver.bwenL0VerifiedSolverMod.fns.map Fn.sig := by
  rw [bwenL0VerifiedSolverFns_eq]
  simp only [bwenL0VerifiedSolverSpecs, List.map_append, dualGapCheckerSpecs_sigs,
    l0VerifiedSolverSpecs_sigs]

public theorem bwenL0VerifiedSolverSpecs_names :
    bwenL0VerifiedSolverSpecs.map SpecEntry.name =
      Src.L0VerifiedSolver.bwenL0VerifiedSolverMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenL0VerifiedSolverSpecs_sigs

public theorem bwenL0VerifiedSolverMod_checkAcyclicTrie :
    Src.L0VerifiedSolver.bwenL0VerifiedSolverMod.checkAcyclicTrie = true := by
  t_kernel_rfl

public theorem bwenL0VerifiedSolverMod_allWf :
    AllFns Fn.Wf Src.L0VerifiedSolver.bwenL0VerifiedSolverMod.fns :=
  allFns_of_mem Src.L0VerifiedSolver.fns_wf

public theorem bwenL0VerifiedSolverSpecs_nodup :
    (bwenL0VerifiedSolverSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenL0VerifiedSolverMod_checkAcyclicTrie
    bwenL0VerifiedSolverSpecs_names

public theorem bwenL0VerifiedSolverEnv_sat :
    bwenL0VerifiedSolverEnv.Sat bwenL0VerifiedSolverSpecs :=
  Env.Sat.ofTable bwenL0VerifiedSolverSpecs_nodup (fun _ h => h)

public theorem bwenL0VerifiedSolverEnv_has_verified_solve_arena :
    bwenL0VerifiedSolverEnv.Has "bwen_l0_verified_solve_arena"
      bwenL0VerifiedSolveArenaSpec :=
  Env.Sat.has
    (e := ⟨"bwen_l0_verified_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
      bwenL0VerifiedSolveArenaSpec, true⟩)
    bwenL0VerifiedSolverEnv_sat
    (by simp [bwenL0VerifiedSolverSpecs, l0VerifiedSolverSpecs]) (by xfree)

public theorem bwenL0VerifiedSolverEnv_has_solve_and_check_bytes :
    bwenL0VerifiedSolverEnv.Has "bwen_l0_vsolv_solve_and_check_bytes"
      bwenL0VsolvSolveAndCheckBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_l0_vsolv_solve_and_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenL0VsolvSolveAndCheckBytesSpec, true⟩)
    bwenL0VerifiedSolverEnv_sat
    (by simp [bwenL0VerifiedSolverSpecs, l0VerifiedSolverSpecs]) (by xfree)

end LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
