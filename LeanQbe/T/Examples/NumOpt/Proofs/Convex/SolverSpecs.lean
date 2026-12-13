/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Src.Convex.VerifiedSolver
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# `NumOpt.Proofs.SolverSpecs`: Hoisted Canonical Specs for All 16 VerifiedSolver Functions

Decouples all 10 parallel `Proofs/Solver/*` leaves from each other and reuses the entire 39-fn
`CheckerSpecs` prefix verbatim via `bwenVerifiedSolverFns_eq`:
1. Struct & heap models: `BwenVsolvCfgStruct/Mem` (`32` B), `BwenVsolvStateStruct/Mem` (`168` B),
   `VsolvBufs`, `VsolvBufsWf`, `VsolvStateMem` (zero `extra_pool`, zero `ws_list`!).
2. Pure helpers: `bwenVsolvWorkBytes`, `bwenZeroClamp`, `bwenVsolvMaxItersEff`, `ColNorm2Ok`,
   `VsolvInitLayout`, `BwenVsolvBytesWitness`, `BwenVsolvConvergeWitness`.
3. All `16` canonical `Spec` definitions (`bwenVsolvWorkBytesSpec` ..
   `bwenVsolvSolveAndCheckBytesSpec`), carrying BOTH certified Fenchel duality AND genuine
   code-level Tier-1 convergence (`ρMin > 0` geometric + `ρ = 0` reciprocal `O(1/K)`).
4. `verifiedSolverFns/Specs`, `bwenVerifiedSolverSpecs/Env`, signature/acyclic/nodup/sat proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs

@[expose] public section

/-! ## 1. Verified Solver Struct Models & Heap Separation Predicates -/

/-- Pure 4-word (`32`-byte) model of `BwenVsolvCfg` (`bwen_verified_solver.h:25-32`). -/
structure BwenVsolvCfgStruct where
  tol : BitVec 64
  maxIters : BitVec 64
  enableScreen : BitVec 32
  checkFreq : BitVec 32
  warmStart : BitVec 32
  reserved : BitVec 32
  deriving DecidableEq, Repr

def BwenVsolvCfgStruct.toWords (c : BwenVsolvCfgStruct) : List (BitVec 64) :=
  [c.tol, c.maxIters,
   u32PairToU64 c.enableScreen c.checkFreq,
   u32PairToU64 c.warmStart c.reserved]

def BwenVsolvCfgMem (addr : BitVec 64) (c : BwenVsolvCfgStruct) : Mem 64 → Prop :=
  array64 addr c.toWords

/-- Pure 21-word (`168`-byte) model of `BwenVsolvState` (`bwen_verified_solver.h:34-48`). -/
structure BwenVsolvStateStruct where
  cert : BwenCertOutStruct
  pBeta : BitVec 64
  pTheta : BitVec 64
  pScreen : BitVec 64
  pColNorm2 : BitVec 64
  pColNormHi : BitVec 64
  pGrpFrob : BitVec 64
  pR : BitVec 64
  pWork2n : BitVec 64
  pBetaPrev : BitVec 64
  pBetaTmp : BitVec 64
  pRTmp : BitVec 64
  iters : BitVec 64
  deriving DecidableEq, Repr

def BwenVsolvStateStruct.toWords (st : BwenVsolvStateStruct) : List (BitVec 64) :=
  st.cert.toWords ++
  [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
   st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters]

def BwenVsolvStateMem (addr : BitVec 64) (st : BwenVsolvStateStruct) : Mem 64 → Prop :=
  array64 addr st.toWords

theorem bwenVsolvCfgStruct_toWords_length (c : BwenVsolvCfgStruct) : c.toWords.length = 4 := rfl
theorem bwenVsolvStateStruct_toWords_length (st : BwenVsolvStateStruct) :
    st.toWords.length = 21 := rfl

/-- All 11 fixed-size backing buffers owned by `BwenVsolvState` (zero dynamic pools!). -/
structure VsolvBufs where
  betaWs : List (BitVec 64)
  thetaWs : List (BitVec 64)
  scrBs : List (BitVec 8)
  cn2Ws : List (BitVec 64)
  cnhWs : List (BitVec 64)
  gfrobWs : List (BitVec 64)
  rWs : List (BitVec 64)
  w2nWs : List (BitVec 64)
  betaPrevWs : List (BitVec 64)
  betaTmpWs : List (BitVec 64)
  rTmpWs : List (BitVec 64)

/-- Exact length invariants for `VsolvBufs`. -/
def VsolvBufsWf (n p ng : Nat) (_st : BwenVsolvStateStruct) (sb : VsolvBufs) : Prop :=
  let effNg := if ng == 0 then 1 else ng
  sb.betaWs.length = p ∧ sb.thetaWs.length = n ∧ sb.scrBs.length = p ∧
  sb.cn2Ws.length = p ∧ sb.cnhWs.length = p ∧ sb.gfrobWs.length = effNg ∧
  sb.rWs.length = n ∧ sb.w2nWs.length = 2 * n ∧
  sb.betaPrevWs.length = p ∧ sb.betaTmpWs.length = p ∧ sb.rTmpWs.length = n

/-- Disjoint separation-logic heap ownership of `BwenVsolvState` and all 11 backing arrays. -/
def VsolvStateMem (stPtr : BitVec 64) (st : BwenVsolvStateStruct) (sb : VsolvBufs) :
    Mem 64 → Prop :=
  BwenVsolvStateMem stPtr st ⋆
  array64 st.pBeta sb.betaWs ⋆
  array64 st.pTheta sb.thetaWs ⋆
  array (t := i8) st.pScreen sb.scrBs ⋆
  array64 st.pColNorm2 sb.cn2Ws ⋆
  array64 st.pColNormHi sb.cnhWs ⋆
  array64 st.pGrpFrob sb.gfrobWs ⋆
  array64 st.pR sb.rWs ⋆
  array64 st.pWork2n sb.w2nWs ⋆
  array64 st.pBetaPrev sb.betaPrevWs ⋆
  array64 st.pBetaTmp sb.betaTmpWs ⋆
  array64 st.pRTmp sb.rTmpWs

/-- Exact scratch sizing formula matching `bwen_vsolv_work_bytes` (`bwen_verified_solver.h:66`). -/
def bwenVsolvWorkBytes (n p ng : Nat) : Nat :=
  if n == 0 || p == 0 || n > bwenMaxDim || p > bwenMaxDim || ng > p then 0
  else
    let effNg := if ng == 0 then 1 else ng
    bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p +
    bwenAlign8 104 + bwenAlign8 32 + bwenAlign8 168 +
    p * 8 + p * 8 + effNg * 8 + n * 8 + 2 * n * 8 + p * 8 + p * 8 + n * 8

/-- Exact pointer-offset layout written by `bwen_vsolv_init_state` into `*st`. -/
def VsolvInitLayout (workPtr : BitVec 64) (ps : BwenProbStruct)
    (st : BwenVsolvStateStruct) : Prop :=
  let n := ps.n.toNat; let p := ps.p.toNat
  let ng := if ps.nGroups.toNat == 0 then 1 else ps.nGroups.toNat
  let oBeta := bwenOutHdrBytes
  let oTheta := oBeta + p * 8
  let oScreen := oTheta + n * 8
  let oProb := oScreen + bwenAlign8 p
  let oCfg := oProb + bwenAlign8 104
  let oSt := oCfg + bwenAlign8 32
  let oCn2 := oSt + bwenAlign8 168
  let oCnh := oCn2 + p * 8
  let oGfrob := oCnh + p * 8
  let oR := oGfrob + ng * 8
  let oW2n := oR + n * 8
  let oBPrev := oW2n + 2 * n * 8
  let oBTmp := oBPrev + p * 8
  let oRTmp := oBTmp + p * 8
  st.pBeta = workPtr + BitVec.ofNat 64 oBeta ∧
  st.pTheta = workPtr + BitVec.ofNat 64 oTheta ∧
  st.pScreen = workPtr + BitVec.ofNat 64 oScreen ∧
  st.pColNorm2 = workPtr + BitVec.ofNat 64 oCn2 ∧
  st.pColNormHi = workPtr + BitVec.ofNat 64 oCnh ∧
  st.pGrpFrob = workPtr + BitVec.ofNat 64 oGfrob ∧
  st.pR = workPtr + BitVec.ofNat 64 oR ∧
  st.pWork2n = workPtr + BitVec.ofNat 64 oW2n ∧
  st.pBetaPrev = workPtr + BitVec.ofNat 64 oBPrev ∧
  st.pBetaTmp = workPtr + BitVec.ofNat 64 oBTmp ∧
  st.pRTmp = workPtr + BitVec.ofNat 64 oRTmp ∧
  st.iters = 0#64

/-- Zero-clamped baseline box-feasible starting point `clamp(0, lo[j], hi[j])`. -/
def bwenZeroClamp {n p : Nat} (B : BwenProblem n p) : RVec p :=
  fun j => ratClamp (B.lo j) (B.hi j) 0

/-- Effective iteration cap matching `bwen_vsolv_solve_core` (`0 => 5000`). -/
def bwenVsolvMaxItersEff (cfg : BwenVsolvCfgStruct) : Nat :=
  if cfg.maxIters = 0#64 then 5000 else cfg.maxIters.toNat

/-- IEEE-754 binary64 encoding of default tolerance `1e-10` (`bwen_verified_solver.h:970`). -/
def vsolvDefaultTolBits : BitVec 64 := 0x3ddb7cdfd9d7bdbb#64

/-- Effective tolerance bits decoded from `aux_buf` words `aws`. -/
def vsolvEffTolBits (aws : List (BitVec 64)) : BitVec 64 :=
  if 1 ≤ aws.length then aws.getD 0 0#64 else vsolvDefaultTolBits

/-- Effective max-iters decoded from `aux_buf` words `aws`. -/
def vsolvEffMaxIters (aws : List (BitVec 64)) : Nat :=
  if 2 ≤ aws.length then
    if aws.getD 1 0#64 = 0#64 then 5000 else (aws.getD 1 0#64).toNat
  else 5000

/-- Accuracy predicate for `st->col_norm2[0..p)` discharged by `bwen_vsolv_precompute_norms`. -/
def ColNorm2Ok {n p : Nat} (B : BwenProblem n p) (cn2Ws : List (BitVec 64)) : Prop :=
  cn2Ws.length = p ∧
  ∀ j : Fin p,
    let w := cn2Ws.getD j.val 0#64
    f64IsFinite w = true ∧ 0 ≤ f64ValRat w ∧
    (f64ValRat w - B.colSq j).abs ≤ 2 * (n : Rat) * u64 * B.colSq j + 2 * (n : Rat) * eta64

/-- Certified upper-bound predicate for finite entries of `st->col_norm_hi[0..p)`. -/
def ColNormHiOk (P : UnifiedProb) (cnhWs : List (BitVec 64)) : Prop :=
  cnhWs.length = P.p ∧
  ∀ j : Fin P.p,
    let w := cnhWs.getD j.val 0#64
    f64IsFinite w = true →
      0 ≤ f64ValRat w ∧
      finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq (f64ValRat w)

/-- Shared one-cycle Tier-1 convergence property for `bwen_vsolv_monotone_ccd_cycle` and
`bwen_vsolv_monotone_block_cycle` (`P.ng = 0`). -/
def Tier1CycleProgress (P : UnifiedProb) (cn2Ws betaWs betaWs' : List (BitVec 64)) : Prop :=
  ∀ (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)),
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let β0 : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    let β' : RVec P.p := fun j => f64ValRat (betaWs'.getD j.val 0#64)
    ColNorm2Ok B cn2Ws →
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) →
    B.BoxFeas β0 →
    (∀ j : Fin P.p, f64IsFinite (betaWs'.getD j.val 0#64) = true) ∧
    B.BoxFeas β' ∧
    ∀ βstar : RVec P.p, B.BoxFeas βstar →
      (0 < R.ρMin → R.ρMin ≤ R.cMin →
        B.obj β' - B.obj βstar ≤
          bwenCycleFactorQCurv P.p R.ρMin R.cMin R.L * (B.obj β0 - B.obj βstar) + R.E_cyc_curv) ∧
      (0 < finSum (fun j : Fin P.p => ratSq (hiVal j - loVal j)) → 0 < R.L →
        let h0 := B.obj β0 - B.obj βstar
        let h1 := B.obj β' - B.obj βstar
        (R.E_w < h1 → h1 ≤ h0 - R.a_ccd * ratSq (h1 - R.E_w) + R.E_floor_rho0) ∧
        h1 ≤ h0 + R.E_floor_rho0)

/-- Shared unconditional Tier-1 convergence postcondition for `bwen_vsolv_solve_core` and
`bwen_vsolv_solve_and_check_bytes` (covers BOTH `ρMin > 0` geometric AND `ρ = 0` `O(1/K)`!). -/
def Tier1SolveConverges (P : UnifiedProb) (tolBits : BitVec 64) (maxItersEff : Nat)
    (betaWs' : List (BitVec 64)) : Prop :=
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
    let βOut : RVec P.p := fun j => f64ValRat (betaWs'.getD j.val 0#64)
    B.BoxFeas βstar →
    B.obj (bwenZeroClamp B) - B.obj βstar ≤ H0 →
    0 ≤ H0 →
    ((0 < R.ρMin ∧ R.ρMin ≤ R.cMin ∧
        R.E_cyc / (1 - bwenCycleFactorQ P.p R.ρMin R.L) < f64ValRat tolBits ∧
        bwenCodeIterBound P.p R.ρMin R.L R.E_cyc H0 (f64ValRat tolBits) ≤ maxItersEff) ∨
     (0 < finSum (fun j : Fin P.p => ratSq (hiVal j - loVal j)) ∧ 0 < R.L ∧
        0 < H0 ∧ 0 < f64ValRat tolBits ∧
        4 * R.E_w ≤ f64ValRat tolBits ∧
        4 * R.E_floor_rho0 ≤ R.a_ccd * ratSq (f64ValRat tolBits) ∧
        bwenCodeIterBoundRho0 R H0 (f64ValRat tolBits) ≤ maxItersEff)) →
    (∀ j : Fin P.p, f64IsFinite (betaWs'.getD j.val 0#64) = true) ∧
    B.BoxFeas βOut ∧
    B.obj βOut - B.obj βstar ≤ f64ValRat tolBits

/-! ## 2. Canonical Contracts (`Spec`) for All 16 `bwen_verified_solver.h` Functions -/

def bwenVsolvWorkBytesSpec : Spec [i64, i64, i64] [i64] :=
  fun (n, p, ng, ()) m Q _ =>
    Q (BitVec.ofNat 64 (bwenVsolvWorkBytes n.toNat p.toNat ng.toNat), ()) m

def bwenVsolvDotSpec : Spec [i64, i64, i64] [f64] :=
  fun (aPtr, bPtr, n, ()) m Q _ =>
    ∃ (as bs : List (BitVec 64)) (R : Mem 64 → Prop),
      R m ∧
      (∀ mR, R mR → (∃ Ra, (array64 aPtr as ⋆ Ra) mR) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mR)) ∧
      as.length = n.toNat ∧ bs.length = n.toNat ∧ n.toNat < 2 ^ 58 ∧
      ∀ r : BitVec 64,
        (n.toNat ≤ bwenMaxDim →
          (∀ i : Fin n.toNat,
            f64IsFinite (as.getD i.val 0#64) = true ∧
            f64IsFinite (bs.getD i.val 0#64) = true) →
          let aVec : RVec n.toNat := fun i => f64ValRat (as.getD i.val 0#64)
          let bVec : RVec n.toNat := fun i => f64ValRat (bs.getD i.val 0#64)
          let absDot := finSum (fun i : Fin n.toNat => (aVec i * bVec i).abs)
          2 * absDot + 2 * (n.toNat : Rat) * eta64 < pow2Z 900 →
          f64IsFinite r = true ∧
          (f64ValRat r - dot aVec bVec).abs ≤
            2 * (n.toNat : Rat) * u64 * absDot + 2 * (n.toNat : Rat) * eta64 ∧
          ((∀ i : Fin n.toNat, 0 ≤ aVec i * bVec i) → 0 ≤ f64ValRat r)) →
        (f64IsFinite r = true →
          (∀ i : Fin n.toNat,
            f64IsFinite (as.getD i.val 0#64) = true ∧
            f64IsFinite (bs.getD i.val 0#64) = true) ∧
          let aVec : RVec n.toNat := fun i => f64ValRat (as.getD i.val 0#64)
          let bVec : RVec n.toNat := fun i => f64ValRat (bs.getD i.val 0#64)
          ∃ d c_eta, d ≤ n.toNat ∧ c_eta ≤ (n.toNat : Rat) * ratPow (1 + u64) d ∧
            (f64ValRat r - dot aVec bVec).abs ≤
              (ratPow (1 + u64) d - 1) * finSum (fun i => (aVec i * bVec i).abs) +
                c_eta * eta64) →
        Q (r, ()) m

def bwenVsolvAxpySpec : Spec [i64, i64, f64, i64] [] :=
  fun (dstPtr, srcPtr, scale, n, ()) m Q _ =>
    ∃ (dstWs srcWs : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 dstPtr dstWs ⋆ array64 srcPtr srcWs ⋆ R) m ∧
      dstWs.length = n.toNat ∧ srcWs.length = n.toNat ∧ n.toNat < 2 ^ 58 ∧
      ∀ (dstWs' : List (BitVec 64)) (m' : Mem 64),
        dstWs'.length = n.toNat →
        (array64 dstPtr dstWs' ⋆ array64 srcPtr srcWs ⋆ R) m' →
        (∀ i : Fin n.toNat,
          f64IsFinite scale = true →
          f64IsFinite (srcWs.getD i.val 0#64) = true →
          f64IsFinite (dstWs.getD i.val 0#64) = true →
          dstWs'.getD i.val 0#64 =
            f64Fma scale (srcWs.getD i.val 0#64) (dstWs.getD i.val 0#64)) →
        Q () m'

def bwenVsolvRefreshResidualSpec : Spec [i64, i64, i64] [] :=
  fun (probPtr, betaPtr, rPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (betaWs rWs : List (BitVec 64)) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      betaWs.length = P.p ∧ rWs.length = P.n ∧
      ∀ (rWs' : List (BitVec 64)) (m' : Mem 64),
        rWs'.length = P.n →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 rPtr rWs' ⋆ R) m' →
        (∀ (Mr : Rat),
          0 ≤ Mr →
          (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) →
          let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
          (∀ i : Fin P.n, (P.y i).abs + finSum (fun j : Fin P.p => (P.X i j * β j).abs) ≤ Mr) →
          2 * Mr + 2 * (P.p : Rat) * eta64 < pow2Z 900 →
          ∀ i : Fin P.n,
            f64IsFinite (rWs'.getD i.val 0#64) = true ∧
            (f64ValRat (rWs'.getD i.val 0#64) - P.res β i).abs ≤
              2 * (P.p : Rat) * u64 * Mr + 2 * (P.p : Rat) * eta64) →
        Q () m'

def bwenVsolvPrimalLowerSpec : Spec [i64, i64, i64] [f64] :=
  fun (probPtr, betaPtr, work2nPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (betaWs w2nWs : List (BitVec 64)) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 work2nPtr w2nWs ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      betaWs.length = P.p ∧ w2nWs.length = 2 * P.n ∧
      ∀ (pLo : BitVec 64) (w2nWs' : List (BitVec 64)) (m' : Mem 64),
        w2nWs'.length = 2 * P.n →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 work2nPtr w2nWs' ⋆ R) m' →
        (f64IsFinite pLo = true →
          (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
          let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
          P.BoxFeas β ∧
          ∀ sβ : Fin P.effNg → Rat, P.NormBounds β sβ →
            f64ValRat pLo ≤ P.unifiedObj β sβ) →
        Q (pLo, ()) m'

def bwenVsolvPrecomputeNormsSpec : Spec [i64, i64] [.bool] :=
  fun (probPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
        st'.pBeta = st.pBeta → st'.pTheta = st.pTheta → st'.pScreen = st.pScreen →
        st'.pColNorm2 = st.pColNorm2 → st'.pColNormHi = st.pColNormHi →
        st'.pGrpFrob = st.pGrpFrob → st'.pR = st.pR → st'.pWork2n = st.pWork2n →
        st'.pBetaPrev = st.pBetaPrev → st'.pBetaTmp = st.pBetaTmp →
        st'.pRTmp = st.pRTmp → st'.iters = st.iters →
        st'.cert.D_lo = st.cert.D_lo → st'.cert.P_hi = st.cert.P_hi →
        st'.cert.gap_hi = st.cert.gap_hi → st'.cert.rad_hi = st.cert.rad_hi →
        sb'.betaWs = sb.betaWs → sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs →
        sb'.rWs = sb.rWs → sb'.w2nWs = sb.w2nWs → sb'.betaPrevWs = sb.betaPrevWs →
        sb'.betaTmpWs = sb.betaTmpWs → sb'.rTmpWs = sb.rTmpWs →
        VsolvBufsWf P.n P.p P.ng st' sb' →
        (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st' sb' ⋆ R) m' →
        ((∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) → ok = true) →
        (ok = true →
          ColNormHiOk P sb'.cnhWs ∧
          ∀ (loVal hiVal : RVec P.p)
            (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
            (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j),
            (∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) →
            ColNorm2Ok (P.toBwenProblem loVal hiVal hlo hhi hcurv) sb'.cn2Ws) →
        Q (ok, ()) m'

def bwenVsolvMonotoneCcdCycleSpec : Spec [i64, i64, i64, i64] [f64] :=
  fun (probPtr, betaPtr, rPtr, cn2Ptr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (betaWs rWs cn2Ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆
        array64 cn2Ptr cn2Ws ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      betaWs.length = P.p ∧ rWs.length = P.n ∧ cn2Ws.length = P.p ∧
      ∀ (md : BitVec 64) (betaWs' rWs' : List (BitVec 64)) (m' : Mem 64),
        betaWs'.length = P.p → rWs'.length = P.n →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs' ⋆ array64 rPtr rWs' ⋆
          array64 cn2Ptr cn2Ws ⋆ R) m' →
        Tier1CycleProgress P cn2Ws betaWs betaWs' →
        Q (md, ()) m'

def bwenVsolvUpdateGroupElitistSpec : Spec [i64, i64, i64] [f64] :=
  fun (probPtr, stPtr, g, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧ g.toNat < P.effNg ∧
      ∀ (md : BitVec 64) (sb' : VsolvBufs) (m' : Mem 64),
        sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws →
        sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs → sb'.w2nWs = sb.w2nWs →
        sb'.betaPrevWs = sb.betaPrevWs → sb'.betaTmpWs = sb.betaTmpWs →
        sb'.rTmpWs = sb.rTmpWs →
        VsolvBufsWf P.n P.p P.ng st sb' →
        (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb' ⋆ R) m' →
        Q (md, ()) m'

def bwenVsolvSglBisectTSpec : Spec [i64, i64, i64, f64, f64] [f64] :=
  fun (probPtr, stPtr, g, _lg, _tHi, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧ g.toNat < P.effNg ∧
      ∀ tStar : BitVec 64, Q (tStar, ()) m

def bwenVsolvUpdateGroupSglSpec : Spec [i64, i64, i64] [f64] :=
  fun (probPtr, stPtr, g, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧ g.toNat < P.effNg ∧
      ∀ (md : BitVec 64) (sb' : VsolvBufs) (m' : Mem 64),
        sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws →
        sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs → sb'.w2nWs = sb.w2nWs →
        sb'.betaPrevWs = sb.betaPrevWs → sb'.rTmpWs = sb.rTmpWs →
        VsolvBufsWf P.n P.p P.ng st sb' →
        (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb' ⋆ R) m' →
        Q (md, ()) m'

def bwenVsolvMonotoneBlockCycleSpec : Spec [i64, i64] [f64] :=
  fun (probPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      ∀ (md : BitVec 64) (sb' : VsolvBufs) (m' : Mem 64),
        sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws →
        sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs → sb'.w2nWs = sb.w2nWs →
        sb'.betaPrevWs = sb.betaPrevWs → sb'.rTmpWs = sb.rTmpWs →
        VsolvBufsWf P.n P.p P.ng st sb' →
        (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb' ⋆ R) m' →
        (P.ng = 0 → Tier1CycleProgress P sb.cn2Ws sb.betaWs sb'.betaWs) →
        Q (md, ()) m'

def bwenVsolvApplyScreenPinsSpec : Spec [i64, i64] [.bool] :=
  fun (probPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      ∀ (changed : Bool) (sb' : VsolvBufs) (m' : Mem 64),
        sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws →
        sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs → sb'.w2nWs = sb.w2nWs →
        sb'.betaPrevWs = sb.betaPrevWs → sb'.betaTmpWs = sb.betaTmpWs →
        sb'.rTmpWs = sb.rTmpWs →
        (changed = false → sb'.betaWs = sb.betaWs) →
        VsolvBufsWf P.n P.p P.ng st sb' →
        (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb' ⋆ R) m' →
        Q (changed, ()) m'

def bwenVsolvInitStateSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (probPtr, workPtr, wlen, stPtr, ()) m Q _ =>
    (probPtr = 0#64 ∨ workPtr = 0#64 ∨ stPtr = 0#64 → Q (false, ()) m) ∧
    (probPtr ≠ 0#64 → workPtr ≠ 0#64 → stPtr ≠ 0#64 →
      ∃ (ps : BwenProbStruct) (st0 : BwenVsolvStateStruct) (R : Mem 64 → Prop),
        (BwenProbMem probPtr ps ⋆ BwenVsolvStateMem stPtr st0 ⋆ R) m ∧
        ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (m' : Mem 64),
          (BwenProbMem probPtr ps ⋆ BwenVsolvStateMem stPtr st' ⋆ R) m' →
          (((workPtr ||| wlen) &&& 7#64) = 0#64 →
            1 ≤ ps.n.toNat → ps.n.toNat ≤ bwenMaxDim →
            1 ≤ ps.p.toNat → ps.p.toNat ≤ bwenMaxDim →
            ps.nGroups.toNat ≤ ps.p.toNat →
            bwenVsolvWorkBytes ps.n.toNat ps.p.toNat ps.nGroups.toNat ≤ wlen.toNat →
            ok = true) →
          (ok = true →
            ((workPtr ||| wlen) &&& 7#64) = 0#64 ∧
            1 ≤ ps.n.toNat ∧ ps.n.toNat ≤ bwenMaxDim ∧
            1 ≤ ps.p.toNat ∧ ps.p.toNat ≤ bwenMaxDim ∧
            ps.nGroups.toNat ≤ ps.p.toNat ∧
            bwenVsolvWorkBytes ps.n.toNat ps.p.toNat ps.nGroups.toNat ≤ wlen.toNat ∧
            VsolvInitLayout workPtr ps st') →
          Q (ok, ()) m')

def bwenVsolvSafeguardedStartSpec : Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, cfgPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (cfg : BwenVsolvCfgStruct) (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
        st'.pBeta = st.pBeta → st'.pTheta = st.pTheta → st'.pScreen = st.pScreen →
        st'.pColNorm2 = st.pColNorm2 → st'.pColNormHi = st.pColNormHi →
        st'.pGrpFrob = st.pGrpFrob → st'.pR = st.pR → st'.pWork2n = st.pWork2n →
        st'.pBetaPrev = st.pBetaPrev → st'.pBetaTmp = st.pBetaTmp →
        st'.pRTmp = st.pRTmp → st'.iters = st.iters →
        sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws → sb'.cnhWs = sb.cnhWs →
        sb'.gfrobWs = sb.gfrobWs → sb'.betaTmpWs = sb.betaTmpWs → sb'.rTmpWs = sb.rTmpWs →
        VsolvBufsWf P.n P.p P.ng st' sb' →
        (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆
          VsolvStateMem stPtr st' sb' ⋆ R) m' →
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
          UnifiedCertWitness P sb'.betaWs cfg.tol
            st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi) →
        (ok = false →
          ∀ (loVal hiVal : RVec P.p)
            (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
            (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j),
            let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
            let β' : RVec P.p := fun j => f64ValRat (sb'.betaWs.getD j.val 0#64)
            (∀ j : Fin P.p, f64IsFinite (sb'.betaWs.getD j.val 0#64) = true) ∧
            B.BoxFeas β' ∧
            (P.ng = 0 → B.obj β' ≤ B.obj (bwenZeroClamp B))) →
        Q (ok, ()) m'

def bwenVsolvSolveCoreSpec : Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, cfgPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs)
      (cfg : BwenVsolvCfgStruct) (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      probPtr ≠ 0#64 ∧ stPtr ≠ 0#64 ∧
      (ps.n.toNat ≤ bwenMaxDim → ps.p.toNat ≤ bwenMaxDim →
        pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
        pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
        pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
        pb.hiWs.length = ps.p.toNat ∧
        (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
          pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
          pb.gKindWs.length = ps.nGroups.toNat ∧
          pb.gWws.length = ps.nGroups.toNat)) ∧
      VsolvBufsWf ps.n.toNat ps.p.toNat ps.nGroups.toNat st sb ∧
      ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
        st'.pBeta = st.pBeta → st'.pTheta = st.pTheta → st'.pScreen = st.pScreen →
        st'.pColNorm2 = st.pColNorm2 → st'.pColNormHi = st.pColNormHi →
        st'.pGrpFrob = st.pGrpFrob → st'.pR = st.pR → st'.pWork2n = st.pWork2n →
        st'.pBetaPrev = st.pBetaPrev → st'.pBetaTmp = st.pBetaTmp →
        st'.pRTmp = st.pRTmp →
        VsolvBufsWf ps.n.toNat ps.p.toNat ps.nGroups.toNat st' sb' →
        (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆
          VsolvStateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          ∃ P : UnifiedProb, ValidatedProb ps pb P ∧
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
        (cfgPtr ≠ 0#64 → ∀ P : UnifiedProb, ValidatedProb ps pb P →
          Tier1SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs) →
        Q (ok, ()) m'

/-- **Master Byte-Level Certified Optimality Witness for `bwen_vsolv_solve_and_check_bytes`:** -/
def BwenVsolvBytesWitness (pb ab wb' : List UInt8) : Prop :=
  ∃ (pws aws ows betaWs : List (BitVec 64)) (P : UnifiedProb) (hdr : OutHdr),
    bytes64 pws = pb ∧
    decodeProbWords pws = some P ∧
    bytes64 aws = ab ∧
    bytes64 ows = wb'.take bwenOutHdrBytes ∧
    decodeOutHdr ows = some hdr ∧
    hdr.status = 1#64 ∧ hdr.n.toNat = P.n ∧ hdr.p.toNat = P.p ∧
    betaWs.length = P.p ∧
    bytes64 betaWs = (wb'.drop bwenOutHdrBytes).take (8 * P.p) ∧
    UnifiedCertWitness P betaWs (vsolvEffTolBits aws) hdr.D_lo hdr.P_hi hdr.gap_hi

/-- **Master Byte-Level Code-Level Convergence Witness for `bwen_vsolv_solve_and_check_bytes`:**
Holds UNCONDITIONALLY (both `rc = 1#64` early-certified AND `rc = 0#64` max-iters exit!) whenever
the solver accepted aligned non-null buffers and ran to completion (`hdr.n ≠ 0#64`)! -/
def BwenVsolvConvergeWitness (pb ab wb' : List UInt8) : Prop :=
  ∀ (pws aws : List (BitVec 64)) (P : UnifiedProb),
    bytes64 pws = pb → decodeProbWords pws = some P → bytes64 aws = ab →
    ∃ betaWs : List (BitVec 64),
      betaWs.length = P.p ∧
      bytes64 betaWs = (wb'.drop bwenOutHdrBytes).take (8 * P.p) ∧
      Tier1SolveConverges P (vsolvEffTolBits aws) (vsolvEffMaxIters aws) betaWs

def bwenVsolvParseProbArenaSpec : Spec [i64, i64, i64] [.bool] :=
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

def bwenVsolvInitStateArenaSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (probPtr, workPtr, wlen, stPtr, ()) m Q _ =>
    ((probPtr = 0#64 ∨ stPtr = 0#64) → Q (false, ()) m) ∧
    (probPtr ≠ 0#64 → stPtr ≠ 0#64 →
      ∃ (ps : BwenProbStruct) (st0 : BwenVsolvStateStruct) (R : Mem 64 → Prop),
        (BwenProbMem probPtr ps ⋆ BwenVsolvStateMem stPtr st0 ⋆ R) m ∧
        ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (m' : Mem 64),
          (BwenProbMem probPtr ps ⋆ BwenVsolvStateMem stPtr st' ⋆ R) m' →
          ((wlen &&& 7#64) = 0#64 →
            1 ≤ ps.n.toNat → ps.n.toNat ≤ bwenMaxDim →
            1 ≤ ps.p.toNat → ps.p.toNat ≤ bwenMaxDim →
            ps.nGroups.toNat ≤ ps.p.toNat →
            bwenVsolvWorkBytes ps.n.toNat ps.p.toNat ps.nGroups.toNat ≤ wlen.toNat →
            ok = true) →
          (ok = true →
            (wlen &&& 7#64) = 0#64 ∧
            1 ≤ ps.n.toNat ∧ ps.n.toNat ≤ bwenMaxDim ∧
            1 ≤ ps.p.toNat ∧ ps.p.toNat ≤ bwenMaxDim ∧
            ps.nGroups.toNat ≤ ps.p.toNat ∧
            bwenVsolvWorkBytes ps.n.toNat ps.p.toNat ps.nGroups.toNat ≤ wlen.toNat ∧
            VsolvInitLayout workPtr ps st') →
          Q (ok, ()) m')

def bwenVerifiedSolveArenaSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb ab wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ alen.toNat = ab.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ ab.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenVsolvBytesWitness pb ab wb') →
        ((∃ ows : List (BitVec 64),
            bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64) →
          wb = List.replicate wb.length 0 →
          workPtr.toNat + wb.length < 2 ^ 64 →
          probPtr.toNat + pb.length < 2 ^ 64 →
          BwenVsolvConvergeWitness pb ab wb') →
        (workPtr.toNat + wb.length < 2 ^ 64 →
          probPtr.toNat + pb.length < 2 ^ 64 →
          (wlen &&& 7#64) = 0#64 →
          (plen &&& 7#64) = 0#64 →
          (alen ≠ 0#64 → (alen &&& 7#64) = 0#64) →
          ∀ (pws : List (BitVec 64)) (P : UnifiedProb),
            bytes64 pws = pb → decodeProbWords pws = some P →
            bwenVsolvWorkBytes P.n P.p P.ng ≤ wb.length →
            ∃ ows : List (BitVec 64),
              bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 = BitVec.ofNat 64 P.n) →
        Q (rc, ()) m'

def bwenVsolvSolveAndCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb ab wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ alen.toNat = ab.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ ab.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenVsolvBytesWitness pb ab wb') →
        ((∃ ows : List (BitVec 64),
            bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64) →
          wb = List.replicate wb.length 0 →
          workPtr.toNat + wb.length < 2 ^ 64 →
          probPtr.toNat + pb.length < 2 ^ 64 →
          BwenVsolvConvergeWitness pb ab wb') →
        (workPtr ≠ 0#64 → probPtr ≠ 0#64 →
          workPtr.toNat + wb.length < 2 ^ 64 →
          probPtr.toNat + pb.length < 2 ^ 64 →
          ((workPtr ||| wlen) &&& 7#64) = 0#64 →
          ((probPtr ||| plen) &&& 7#64) = 0#64 →
          (alen ≠ 0#64 → auxPtr ≠ 0#64 ∧ ((auxPtr ||| alen) &&& 7#64) = 0#64) →
          ∀ (pws : List (BitVec 64)) (P : UnifiedProb),
            bytes64 pws = pb → decodeProbWords pws = some P →
            bwenVsolvWorkBytes P.n P.p P.ng ≤ wb.length →
            ∃ ows : List (BitVec 64),
              bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 = BitVec.ofNat 64 P.n) →
        Q (rc, ()) m'

/-! ## 3. Canonical Segment Lists, Environment, & Prefix Sharing (`58` Functions) -/

def verifiedSolverFns : List Fn :=
  [bwen_vsolv_work_bytes, bwen_vsolv_dot, bwen_vsolv_axpy,
   bwen_vsolv_refresh_residual, bwen_vsolv_primal_lower,
   bwen_vsolv_precompute_norms, bwen_vsolv_monotone_ccd_cycle,
   bwen_vsolv_update_group_elitist, bwen_vsolv_sgl_bisect_t,
   bwen_vsolv_update_group_sgl, bwen_vsolv_monotone_block_cycle,
   bwen_vsolv_apply_screen_pins, bwen_vsolv_init_state,
   bwen_vsolv_safeguarded_start, bwen_vsolv_solve_core,
   bwen_vsolv_parse_prob_arena, bwen_vsolv_init_state_arena,
   bwen_verified_solve_arena, bwen_vsolv_solve_and_check_bytes]

def verifiedSolverSpecs : List SpecEntry :=
  [⟨"bwen_vsolv_work_bytes", [i64, i64, i64], [i64], bwenVsolvWorkBytesSpec, true⟩,
   ⟨"bwen_vsolv_dot", [i64, i64, i64], [f64], bwenVsolvDotSpec, true⟩,
   ⟨"bwen_vsolv_axpy", [i64, i64, f64, i64], [], bwenVsolvAxpySpec, true⟩,
   ⟨"bwen_vsolv_refresh_residual", [i64, i64, i64], [], bwenVsolvRefreshResidualSpec, true⟩,
   ⟨"bwen_vsolv_primal_lower", [i64, i64, i64], [f64], bwenVsolvPrimalLowerSpec, true⟩,
   ⟨"bwen_vsolv_precompute_norms", [i64, i64], [.bool], bwenVsolvPrecomputeNormsSpec, true⟩,
   ⟨"bwen_vsolv_monotone_ccd_cycle", [i64, i64, i64, i64], [f64],
     bwenVsolvMonotoneCcdCycleSpec, true⟩,
   ⟨"bwen_vsolv_update_group_elitist", [i64, i64, i64], [f64],
     bwenVsolvUpdateGroupElitistSpec, true⟩,
   ⟨"bwen_vsolv_sgl_bisect_t", [i64, i64, i64, f64, f64], [f64],
     bwenVsolvSglBisectTSpec, true⟩,
   ⟨"bwen_vsolv_update_group_sgl", [i64, i64, i64], [f64],
     bwenVsolvUpdateGroupSglSpec, true⟩,
   ⟨"bwen_vsolv_monotone_block_cycle", [i64, i64], [f64],
     bwenVsolvMonotoneBlockCycleSpec, true⟩,
   ⟨"bwen_vsolv_apply_screen_pins", [i64, i64], [.bool],
     bwenVsolvApplyScreenPinsSpec, true⟩,
   ⟨"bwen_vsolv_init_state", [i64, i64, i64, i64], [.bool],
     bwenVsolvInitStateSpec, true⟩,
   ⟨"bwen_vsolv_safeguarded_start", [i64, i64, i64], [.bool],
     bwenVsolvSafeguardedStartSpec, true⟩,
   ⟨"bwen_vsolv_solve_core", [i64, i64, i64], [.bool], bwenVsolvSolveCoreSpec, true⟩,
   ⟨"bwen_vsolv_parse_prob_arena", [i64, i64, i64], [.bool],
     bwenVsolvParseProbArenaSpec, true⟩,
   ⟨"bwen_vsolv_init_state_arena", [i64, i64, i64, i64], [.bool],
     bwenVsolvInitStateArenaSpec, true⟩,
   ⟨"bwen_verified_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
     bwenVerifiedSolveArenaSpec, true⟩,
   ⟨"bwen_vsolv_solve_and_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenVsolvSolveAndCheckBytesSpec, true⟩]

def bwenVerifiedSolverSpecs : List SpecEntry :=
  bwenCheckerSpecs ++ verifiedSolverSpecs

def bwenVerifiedSolverEnv : Env :=
  Env.ofTable bwenVerifiedSolverSpecs

end

public theorem verifiedSolverSpecs_sigs :
    verifiedSolverSpecs.map SpecEntry.sig = verifiedSolverFns.map Fn.sig := rfl

public theorem bwenVerifiedSolverFns_eq :
    Src.VerifiedSolver.bwenVerifiedSolverMod.fns =
      Src.Checker.bwenCheckerMod.fns ++ verifiedSolverFns := by
  c0_kernel_rfl

public theorem bwenVerifiedSolverSpecs_sigs :
    bwenVerifiedSolverSpecs.map SpecEntry.sig =
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns.map Fn.sig := by
  rw [bwenVerifiedSolverFns_eq]
  simp only [bwenVerifiedSolverSpecs, List.map_append, bwenCheckerSpecs_sigs,
    verifiedSolverSpecs_sigs]

public theorem bwenVerifiedSolverSpecs_names :
    bwenVerifiedSolverSpecs.map SpecEntry.name =
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenVerifiedSolverSpecs_sigs

public theorem bwenVerifiedSolverMod_checkAcyclicTrie :
    Src.VerifiedSolver.bwenVerifiedSolverMod.checkAcyclicTrie = true := by
  t_kernel_rfl

public theorem bwenVerifiedSolverMod_allWf :
    AllFns Fn.Wf Src.VerifiedSolver.bwenVerifiedSolverMod.fns :=
  allFns_of_mem Src.VerifiedSolver.fns_wf

public theorem bwenVerifiedSolverSpecs_nodup :
    (bwenVerifiedSolverSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenVerifiedSolverMod_checkAcyclicTrie bwenVerifiedSolverSpecs_names

public theorem bwenVerifiedSolverEnv_sat :
    bwenVerifiedSolverEnv.Sat bwenVerifiedSolverSpecs :=
  Env.Sat.ofTable bwenVerifiedSolverSpecs_nodup (fun _ h => h)

public theorem bwenVerifiedSolverEnv_has_verified_solve_arena :
    bwenVerifiedSolverEnv.Has "bwen_verified_solve_arena"
      bwenVerifiedSolveArenaSpec :=
  Env.Sat.has
    (e := ⟨"bwen_verified_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
      bwenVerifiedSolveArenaSpec, true⟩)
    bwenVerifiedSolverEnv_sat (by simp [bwenVerifiedSolverSpecs, verifiedSolverSpecs]) (by xfree)

public theorem bwenVerifiedSolverEnv_has_solve_and_check_bytes :
    bwenVerifiedSolverEnv.Has "bwen_vsolv_solve_and_check_bytes"
      bwenVsolvSolveAndCheckBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_vsolv_solve_and_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenVsolvSolveAndCheckBytesSpec, true⟩)
    bwenVerifiedSolverEnv_sat (by simp [bwenVerifiedSolverSpecs, verifiedSolverSpecs]) (by xfree)

end LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
