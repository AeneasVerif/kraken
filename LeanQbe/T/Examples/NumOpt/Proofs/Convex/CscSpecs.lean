/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Src.Convex.CscChecker
public import LeanQbe.T.Examples.NumOpt.Spec.WireCsc
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# `NumOpt.Proofs.CscSpecs`: Hoisted Canonical Specs for `bwen_csc_checker.h` (`33` Fns)

Decouples all parallel `Proofs/Csc/*` leaves from each other by hosting:
1. Exact SysV LP64 struct layout (`BwenCscProbStruct`, `CscProbBufs`, `CscProbMem`),
   `ValidatedCscProb`, `ParsedCscProbLayout`, `CscDotDenomCtx`, and `BwenCscCheckBytesWitness`.
2. Canonical `Spec` definitions for all `15` CSC functions on top of `iv64Specs` (`18` fns).
3. `bwenCscCheckerSpecs`, `bwenCscCheckerEnv`, `bwenCscCheckerFns_eq` (via `c0_kernel_rfl`),
   acyclicity, well-formedness, and `O(1)` capability extractors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.CscChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs

@[expose] public section

/-! ## 1. LP64 Struct Layout, Validated CSC State, & Wire Predicates -/

/-- Exact SysV LP64 layout of `BwenCscProb` (`bwen_csc_checker.h`, `16 × 8 = 128` bytes). -/
structure BwenCscProbStruct where
  n : BitVec 64
  p : BitVec 64
  nGroups : BitVec 64
  nnz : BitVec 64
  pColPtr : BitVec 64
  pRowIdx : BitVec 64
  pVals : BitVec 64
  pY : BitVec 64
  pLamPos : BitVec 64
  pLamNeg : BitVec 64
  pRho : BitVec 64
  pLo : BitVec 64
  pHi : BitVec 64
  pGroupPtr : BitVec 64
  pGroupKind : BitVec 64
  pGroupW : BitVec 64

def BwenCscProbStruct.toWords (s : BwenCscProbStruct) : List (BitVec 64) :=
  [s.n, s.p, s.nGroups, s.nnz, s.pColPtr, s.pRowIdx, s.pVals, s.pY,
   s.pLamPos, s.pLamNeg, s.pRho, s.pLo, s.pHi, s.pGroupPtr, s.pGroupKind, s.pGroupW]

def BwenCscProbMem (p : BitVec 64) (s : BwenCscProbStruct) : Mem 64 → Prop :=
  array64 p s.toWords

/-- Backing array contents pointed to by a `BwenCscProbStruct`. -/
structure CscProbBufs where
  colPtrWs : List (BitVec 64)
  rowIdxWs : List (BitVec 32)
  valsWs : List (BitVec 64)
  yWs : List (BitVec 64)
  lpWs : List (BitVec 64)
  lnWs : List (BitVec 64)
  rhoWs : List (BitVec 64)
  loWs : List (BitVec 64)
  hiWs : List (BitVec 64)
  gPtrWs : List (BitVec 32)
  gKindWs : List (BitVec 32)
  gWws : List (BitVec 64)

/-- Full separating-conjunction memory footprint of a `BwenCscProb` and its backing arrays. -/
def CscProbMem (probPtr : BitVec 64) (s : BwenCscProbStruct) (b : CscProbBufs) : Mem 64 → Prop :=
  BwenCscProbMem probPtr s ⋆
  array64 s.pColPtr b.colPtrWs ⋆
  array (t := i32) s.pRowIdx b.rowIdxWs ⋆
  array64 s.pVals b.valsWs ⋆
  array64 s.pY b.yWs ⋆
  array64 s.pLamPos b.lpWs ⋆
  array64 s.pLamNeg b.lnWs ⋆
  array64 s.pRho b.rhoWs ⋆
  array64 s.pLo b.loWs ⋆
  array64 s.pHi b.hiWs ⋆
  (if s.nGroups = 0#64 then emp
   else array (t := i32) s.pGroupPtr b.gPtrWs ⋆
        array (t := i32) s.pGroupKind b.gKindWs ⋆
        array64 s.pGroupW b.gWws)

/-- Validated `BwenCscProb` tied to BOTH a valid `CscMat` `M` AND its dense-equivalent
`UnifiedProb` `P` (`P.X i j = cscEntry M i j`). -/
structure ValidatedCscProb (s : BwenCscProbStruct) (b : CscProbBufs)
    (M : CscMat) (P : UnifiedProb) : Prop where
  hn : s.n.toNat = P.n
  hp : s.p.toNat = P.p
  hng : s.nGroups.toNat = P.ng
  hnnz : s.nnz.toNat = M.nnz
  hMn : M.n = P.n
  hMp : M.p = P.p
  hnnzLe : M.nnz ≤ P.n * P.p
  hMval : CscMatValid M
  hpColNe : s.pColPtr ≠ 0#64
  hpRowNe : s.pRowIdx ≠ 0#64
  hpValNe : s.pVals ≠ 0#64
  hpYNe : s.pY ≠ 0#64
  hpLpNe : s.pLamPos ≠ 0#64
  hpLnNe : s.pLamNeg ≠ 0#64
  hpRhoNe : s.pRho ≠ 0#64
  hpLoNe : s.pLo ≠ 0#64
  hpHiNe : s.pHi ≠ 0#64
  hpGrpNe : P.ng > 0 → s.pGroupPtr ≠ 0#64 ∧ s.pGroupKind ≠ 0#64 ∧ s.pGroupW ≠ 0#64
  hcolL : b.colPtrWs.length = P.p + 1
  hrowL : b.rowIdxWs.length = M.nnz
  hvalL : b.valsWs.length = M.nnz
  hyL : b.yWs.length = P.n
  hlpL : b.lpWs.length = P.p
  hlnL : b.lnWs.length = P.p
  hrhoL : b.rhoWs.length = P.p
  hloL : b.loWs.length = P.p
  hhiL : b.hiWs.length = P.p
  hgL : P.ng > 0 → b.gPtrWs.length = P.ng + 1 ∧ b.gKindWs.length = P.ng ∧ b.gWws.length = P.ng
  hColEq : ∀ j : Fin (M.p + 1), (b.colPtrWs.getD j.val 0#64).toNat = M.colPtr j
  hRowValEq : ∀ k : Fin M.nnz, (b.rowIdxWs.getD k.val 0#32).toNat = M.rowIdx k ∧
    b.valsWs.getD k.val 0#64 = M.valsBits k
  hX : ∀ (i : Fin P.n) (j : Fin P.p) (hi : i.val < M.n) (hj : j.val < M.p),
    P.X i j = cscEntry M ⟨i.val, hi⟩ ⟨j.val, hj⟩
  hY : ∀ i : Fin P.n,
    f64IsFinite (b.yWs.getD i.val 0#64) = true ∧ f64ValRat (b.yWs.getD i.val 0#64) = P.y i
  hC : ∀ j : Fin P.p,
    f64IsFinite (b.lpWs.getD j.val 0#64) = true ∧ f64ValRat (b.lpWs.getD j.val 0#64) = P.lamPos j ∧
    f64IsFinite (b.lnWs.getD j.val 0#64) = true ∧ f64ValRat (b.lnWs.getD j.val 0#64) = P.lamNeg j ∧
    f64IsFinite (b.rhoWs.getD j.val 0#64) = true ∧ f64ValRat (b.rhoWs.getD j.val 0#64) = P.rho j ∧
    decodeLoBound (b.loWs.getD j.val 0#64) = some (P.lo j) ∧
    decodeHiBound (b.hiWs.getD j.val 0#64) = some (P.hi j)
  hGpos : P.ng > 0 →
    (∀ k : Fin (P.effNg + 1), (b.gPtrWs.getD k.val 0#32).toNat = P.gPtr k) ∧
    (∀ g : Fin P.effNg,
      decodeBlockKind (b.gKindWs.getD g.val 0#32).toNat = some (P.gKind g) ∧
      f64IsFinite (b.gWws.getD g.val 0#64) = true ∧
      f64ValRat (b.gWws.getD g.val 0#64) = P.gWeight g)
  hGzero : P.ng = 0 →
    P.gPtr ⟨0, Nat.zero_lt_succ _⟩ = 0 ∧
    P.gPtr ⟨P.effNg, Nat.lt_succ_self _⟩ = P.p ∧
    ∀ g : Fin P.effNg, P.gKind g = .bwen ∧ P.gWeight g = 0

/-- Exact `BWN2` wire-buffer slice layout matching `bwen_csc_parse_prob_bytes` and
`Spec.WireCsc.decodeBwn2ProbWords`. -/
def ParsedCscProbLayout (bufPtr : BitVec 64) (pws : List (BitVec 64))
    (ps : BwenCscProbStruct) (pb : CscProbBufs) : Prop :=
  8 ≤ pws.length ∧
  pws.getD 0 0#64 = bwen2WireMagic ∧
  pws.getD 1 0#64 = bwen2WireVersion ∧
  pws.getD 6 0#64 = 0#64 ∧
  ps.n = pws.getD 2 0#64 ∧ ps.p = pws.getD 3 0#64 ∧
  ps.nGroups = pws.getD 4 0#64 ∧ ps.nnz = pws.getD 5 0#64 ∧
  1 ≤ ps.n.toNat ∧ ps.n.toNat ≤ bwenMaxDim ∧
  1 ≤ ps.p.toNat ∧ ps.p.toNat ≤ bwenMaxDim ∧
  ps.nGroups.toNat ≤ ps.p.toNat ∧ ps.nnz.toNat ≤ ps.n.toNat * ps.p.toNat ∧
  bwen2ProbBytesSize ps.n.toNat ps.p.toNat ps.nGroups.toNat ps.nnz.toNat = pws.length * 8 ∧
  (pws.getD 7 0#64).toNat = pws.length * 8 ∧
  let n := ps.n.toNat; let p := ps.p.toNat
  let ng := ps.nGroups.toNat; let nnz := ps.nnz.toNat
  let offCol := 8
  let offRow := offCol + (p + 1)
  let offVal := offRow + bwenAlign8 (nnz * 4) / 8
  let offY := offVal + nnz
  let offLp := offY + n
  let offLn := offLp + p
  let offRho := offLn + p
  let offLo := offRho + p
  let offHi := offLo + p
  let offGPtr := offHi + p
  let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
  let offGW := offGKind + bwenAlign8 (ng * 4) / 8
  ps.pColPtr = bufPtr + BitVec.ofNat 64 (8 * offCol) ∧
  ps.pRowIdx = bufPtr + BitVec.ofNat 64 (8 * offRow) ∧
  ps.pVals = bufPtr + BitVec.ofNat 64 (8 * offVal) ∧
  ps.pY = bufPtr + BitVec.ofNat 64 (8 * offY) ∧
  ps.pLamPos = bufPtr + BitVec.ofNat 64 (8 * offLp) ∧
  ps.pLamNeg = bufPtr + BitVec.ofNat 64 (8 * offLn) ∧
  ps.pRho = bufPtr + BitVec.ofNat 64 (8 * offRho) ∧
  ps.pLo = bufPtr + BitVec.ofNat 64 (8 * offLo) ∧
  ps.pHi = bufPtr + BitVec.ofNat 64 (8 * offHi) ∧
  pb.colPtrWs = (pws.drop offCol).take (p + 1) ∧
  pb.rowIdxWs = (unpackU64ToU32
    ((pws.drop offRow).take (bwenAlign8 (nnz * 4) / 8))).take nnz ∧
  pb.valsWs = (pws.drop offVal).take nnz ∧
  pb.yWs = (pws.drop offY).take n ∧
  pb.lpWs = (pws.drop offLp).take p ∧
  pb.lnWs = (pws.drop offLn).take p ∧
  pb.rhoWs = (pws.drop offRho).take p ∧
  pb.loWs = (pws.drop offLo).take p ∧
  pb.hiWs = (pws.drop offHi).take p ∧
  (ng > 0 →
    ps.pGroupPtr = bufPtr + BitVec.ofNat 64 (8 * offGPtr) ∧
    ps.pGroupKind = bufPtr + BitVec.ofNat 64 (8 * offGKind) ∧
    ps.pGroupW = bufPtr + BitVec.ofNat 64 (8 * offGW) ∧
    pb.gPtrWs = (unpackU64ToU32
      ((pws.drop offGPtr).take (bwenAlign8 ((ng + 1) * 4) / 8))).take (ng + 1) ∧
    pb.gKindWs = (unpackU64ToU32
      ((pws.drop offGKind).take (bwenAlign8 (ng * 4) / 8))).take ng ∧
    pb.gWws = (pws.drop offGW).take ng) ∧
  (ng = 0 → ps.pGroupPtr = 0#64 ∧ ps.pGroupKind = 0#64 ∧ ps.pGroupW = 0#64)

/-- Precomputed per-`n` Rump denominator context `uOverDenHi >= u / (1 - 2*(n+1)*u)` for
division-free tight per-column sparse dot products `bwen_csc_dot_col`. -/
def CscDotDenomCtx (n : Nat) (uOverDenHi : BitVec 64) : Prop :=
  ∃ kuHi twoKuHi denomLo : BitVec 64,
    0 < f64ValRat denomLo ∧
    ((n + 1 : Nat) : Rat) * u64 ≤ f64ValRat kuHi ∧
    2 * f64ValRat kuHi ≤ f64ValRat twoKuHi ∧
    f64ValRat denomLo ≤ 1 - f64ValRat twoKuHi ∧
    f64IsFinite uOverDenHi = true ∧
    u64 / f64ValRat denomLo ≤ f64ValRat uOverDenHi

/-! ## 2. Canonical Contracts for All `15` CSC Checker Functions -/

def bwenCscProbBytesSizeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (n, p, ng, nnz, ()) m Q _ =>
    Q (BitVec.ofNat 64 (bwen2ProbBytesSize n.toNat p.toNat ng.toNat nnz.toNat), ()) m

def bwenCscValidateProbSpec : Spec [i64] [.bool] :=
  fun (probPtr, ()) m Q _ =>
    (probPtr = 0#64 → Q (false, ()) m) ∧
    (probPtr ≠ 0#64 →
      ∃ (ps : BwenCscProbStruct) (pb : CscProbBufs) (R : Mem 64 → Prop),
        (CscProbMem probPtr ps pb ⋆ R) m ∧
        (ps.n.toNat ≤ bwenMaxDim → ps.p.toNat ≤ bwenMaxDim →
          ps.nnz.toNat ≤ ps.n.toNat * ps.p.toNat →
          pb.colPtrWs.length = ps.p.toNat + 1 ∧
          pb.rowIdxWs.length = ps.nnz.toNat ∧
          pb.valsWs.length = ps.nnz.toNat ∧
          pb.yWs.length = ps.n.toNat ∧
          pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
          pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
          pb.hiWs.length = ps.p.toNat ∧
          (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
            pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
            pb.gKindWs.length = ps.nGroups.toNat ∧
            pb.gWws.length = ps.nGroups.toNat)) ∧
        ∀ ok : Bool,
          (ok = true → ∃ (M : CscMat) (P : UnifiedProb), ValidatedCscProb ps pb M P) →
          Q (ok, ()) m)

def bwenCscCoordConjHiSpec : Spec [i64, i64, f64, f64] [f64] :=
  fun (probPtr, j, vLo, vHi, ()) m Q _ =>
    ∃ (ps : BwenCscProbStruct) (pb : CscProbBufs) (M : CscMat) (P : UnifiedProb)
      (R : Mem 64 → Prop),
      (CscProbMem probPtr ps pb ⋆ R) m ∧
      ValidatedCscProb ps pb M P ∧
      ∃ hj : j.toNat < P.p,
      ∀ r : BitVec 64,
        (f64IsFinite r = true →
          f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
          ∀ v z : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
            loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
            v * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat r) →
        Q (r, ()) m

def bwenCscGroupIsPureSpec : Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, g0, g1, ()) m Q _ =>
    ∃ (ps : BwenCscProbStruct) (pb : CscProbBufs) (M : CscMat) (P : UnifiedProb)
      (R : Mem 64 → Prop),
      (CscProbMem probPtr ps pb ⋆ R) m ∧
      ValidatedCscProb ps pb M P ∧
      g0.toNat ≤ g1.toNat ∧ g1.toNat ≤ P.p ∧
      ∀ ok : Bool,
        (ok = true → ∀ j : Fin P.p, g0.toNat ≤ j.val → j.val < g1.toNat →
          P.rho j = 0 ∧ P.lo j = none ∧ P.hi j = none) →
        Q (ok, ()) m

def bwenCscDotColSpec : Spec [i64, i64, i64, f64, i64] [.bool] :=
  fun (probPtr, j, vPtr, uOverDenHi, outPtr, ()) m Q _ =>
    ∃ (ps : BwenCscProbStruct) (pb : CscProbBufs) (M : CscMat) (P : UnifiedProb)
      (vWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (CscProbMem probPtr ps pb ⋆ array64 vPtr vWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedCscProb ps pb M P ∧
      vWs.length = P.n ∧
      ∃ hj : j.toNat < P.p,
      ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
        out'.D_lo = out0.D_lo ∧ out'.P_hi = out0.P_hi ∧ out'.gap_hi = out0.gap_hi ∧
        out'.rad_hi = out0.rad_hi ∧ out'.certified = out0.certified ∧
        out'.screenedCount = out0.screenedCount ∧ out'.errCode = out0.errCode ∧
        (CscProbMem probPtr ps pb ⋆ array64 vPtr vWs ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        (ok = true →
          f64IsFinite out'.tmp_lo = true ∧ f64IsFinite out'.tmp_hi = true ∧
          (CscDotDenomCtx P.n uOverDenHi →
            let vVec : RVec P.n := fun i => f64ValRat (vWs.getD i.val 0#64)
            f64ValRat out'.tmp_lo ≤ P.xtVec vVec ⟨j.toNat, hj⟩ ∧
            P.xtVec vVec ⟨j.toNat, hj⟩ ≤ f64ValRat out'.tmp_hi)) →
        Q (ok, ()) m'

def bwenCscPrimalUpperSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, work2nPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenCscProbStruct) (pb : CscProbBufs) (M : CscMat) (P : UnifiedProb)
      (betaWs w2nWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (CscProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedCscProb ps pb M P ∧
      betaWs.length = P.p ∧ w2nWs.length = 2 * P.n ∧
      ∀ (ok : Bool) (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        w2nWs'.length = 2 * P.n →
        (CscProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        (ok = true →
          f64IsFinite out'.P_hi = true ∧
          (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
          let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
          P.BoxFeas β ∧
          ∃ sβ : Fin P.effNg → Rat,
            P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat out'.P_hi) →
        Q (ok, ()) m'

def bwenCscGroupConjHiSpec : Spec [i64, i64, i64, i64, i64] [f64] :=
  fun (probPtr, g, betaPtr, thetaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenCscProbStruct) (pb : CscProbBufs) (M : CscMat) (P : UnifiedProb)
      (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (CscProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedCscProb ps pb M P ∧
      (betaPtr ≠ 0#64 → betaWs.length = P.p) ∧
      thetaWs.length = P.n ∧
      ∃ hg : g.toNat < P.effNg,
      ∀ (r : BitVec 64) (out' : BwenCertOutStruct) (m' : Mem 64),
        out'.D_lo = out0.D_lo ∧ out'.P_hi = out0.P_hi ∧ out'.gap_hi = out0.gap_hi ∧
        out'.rad_hi = out0.rad_hi ∧ out'.certified = out0.certified ∧
        out'.screenedCount = out0.screenedCount ∧ out'.errCode = out0.errCode ∧
        (CscProbMem probPtr ps pb ⋆
          (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
          array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        (f64IsFinite r = true →
          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
          P.BlockConjBound ⟨g.toNat, hg⟩ (P.xtVec θ) (f64ValRat r)) →
        Q (r, ()) m'

def bwenCscDualLowerSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, thetaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenCscProbStruct) (pb : CscProbBufs) (M : CscMat) (P : UnifiedProb)
      (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (CscProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedCscProb ps pb M P ∧
      (betaPtr ≠ 0#64 → betaWs.length = P.p) ∧
      thetaWs.length = P.n ∧
      ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
        out'.P_hi = out0.P_hi ∧ out'.gap_hi = out0.gap_hi ∧ out'.rad_hi = out0.rad_hi ∧
        out'.certified = out0.certified ∧ out'.screenedCount = out0.screenedCount ∧
        (CscProbMem probPtr ps pb ⋆
          (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
          array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        (ok = true →
          f64IsFinite out'.D_lo = true ∧
          (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
          ∃ C : Fin P.effNg → Rat,
            f64ValRat out'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
            ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) →
        Q (ok, ()) m'

def bwenCscSglBisectAlphaSpec : Spec [i64, i64, i64, f64, i64] [f64] :=
  fun (probPtr, g, thetaPtr, _curAlpha, outPtr, ()) m Q _ =>
    ∃ (ps : BwenCscProbStruct) (pb : CscProbBufs) (M : CscMat) (P : UnifiedProb)
      (thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (CscProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedCscProb ps pb M P ∧
      g.toNat < P.effNg ∧ thetaWs.length = P.n ∧
      ∀ (aOut : BitVec 64) (out' : BwenCertOutStruct) (m' : Mem 64),
        (CscProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
          BwenCertOutMem outPtr out' ⋆ R) m' →
        Q (aOut, ()) m'

def bwenCscRescaleDualSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, rPtr, thetaOutPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenCscProbStruct) (pb : CscProbBufs) (M : CscMat) (P : UnifiedProb)
      (betaWs rWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (CscProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedCscProb ps pb M P ∧
      (betaPtr ≠ 0#64 → betaWs.length = P.p) ∧
      rWs.length = P.n ∧ thetaWs.length = P.n ∧
      ∀ (ok : Bool) (thetaWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        thetaWs'.length = P.n →
        (CscProbMem probPtr ps pb ⋆
          (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
          array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        (ok = true →
          f64IsFinite out'.D_lo = true ∧
          (∀ i : Fin P.n, f64IsFinite (thetaWs'.getD i.val 0#64) = true) ∧
          let θ : RVec P.n := fun i => f64ValRat (thetaWs'.getD i.val 0#64)
          ∃ C : Fin P.effNg → Rat,
            f64ValRat out'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
            ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) →
        Q (ok, ()) m'

def bwenCscParseProbBytesSpec : Spec [i64, i64, i64] [.bool] :=
  fun (bufPtr, blen, probOutPtr, ()) m Q _ =>
    ∃ (pBs : List UInt8) (ps0 : BwenCscProbStruct) (R : Mem 64 → Prop),
      (bytes bufPtr pBs ⋆ BwenCscProbMem probOutPtr ps0 ⋆ R) m ∧
      blen.toNat = pBs.length ∧ pBs.length < 2 ^ 60 ∧
      ∀ (ok : Bool) (ps' : BwenCscProbStruct) (m' : Mem 64),
        (bytes bufPtr pBs ⋆ BwenCscProbMem probOutPtr ps' ⋆ R) m' →
        (ok = true →
          bufPtr ≠ 0#64 ∧ probOutPtr ≠ 0#64 ∧
          ∃ (pws : List (BitVec 64)) (pb : CscProbBufs) (Rtail : Mem 64 → Prop),
            bytes64 pws = pBs ∧
            ParsedCscProbLayout bufPtr pws ps' pb ∧
            (∀ m0, (bytes bufPtr pBs ⋆ BwenCscProbMem probOutPtr ps' ⋆ R) m0 →
              (CscProbMem probOutPtr ps' pb ⋆ Rtail) m0) ∧
            (∀ m0, (CscProbMem probOutPtr ps' pb ⋆ Rtail) m0 →
              (bytes bufPtr pBs ⋆ BwenCscProbMem probOutPtr ps' ⋆ R) m0)) →
        Q (ok, ()) m'

def bwenCscCheckWorkBytesSpec : Spec [i64] [i64] :=
  fun (n, ()) m Q _ =>
    Q (BitVec.ofNat 64 (64 + 128 + 72 + 24 * n.toNat), ()) m

def BwenCscCheckBytesWitness (pb cb wb' : List UInt8) : Prop :=
  ∃ (pws cws ows : List (BitVec 64)) (P : UnifiedProb) (ci : CertInput) (hdr : OutHdr),
    bytes64 pws = pb ∧
    decodeBwn2ProbWords pws = some P ∧
    bytes64 cws = cb ∧
    decodeCertWords P.n P.p cws = some ci ∧
    bytes64 ows = wb'.take bwenOutHdrBytes ∧
    decodeOutHdr ows = some hdr ∧
    hdr.status = 1#64 ∧ hdr.errCode = bwenErrOk ∧
    hdr.n.toNat = P.n ∧ hdr.p.toNat = P.p ∧
    UnifiedCertWitness P ci.betaBits ci.tolBits hdr.D_lo hdr.P_hi hdr.gap_hi

def bwenCscCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, certPtr, clen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ clen.toNat = cb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenCscCheckBytesWitness pb cb wb') →
        Q (rc, ()) m'

/-! ## 3. Canonical Segment Lists, Environment, & `O(1)` Capability Extractors -/

def cscCheckerFns : List Fn :=
  [bwen_csc_prob_bytes_size, bwen_csc_validate_prob, bwen_csc_half_conj_hi,
   bwen_csc_coord_conj_hi, bwen_csc_group_is_pure, bwen_csc_dot_col,
   bwen_csc_primal_upper, bwen_csc_group_conj_hi, bwen_csc_dual_lower,
   bwen_csc_sgl_bisect_alpha, bwen_csc_rescale_dual, bwen_csc_parse_prob_bytes,
   bwen_csc_check_work_bytes, bwen_csc_finalize_gap, bwen_csc_check_bytes]

def cscCheckerSpecs : List SpecEntry :=
  [⟨"bwen_csc_prob_bytes_size", [i64, i64, i64, i64], [i64], bwenCscProbBytesSizeSpec, true⟩,
   ⟨"bwen_csc_validate_prob", [i64], [.bool], bwenCscValidateProbSpec, true⟩,
   ⟨"bwen_csc_half_conj_hi", [f64, f64, f64, f64], [f64], bwenHalfConjHiSpec, true⟩,
   ⟨"bwen_csc_coord_conj_hi", [i64, i64, f64, f64], [f64], bwenCscCoordConjHiSpec, true⟩,
   ⟨"bwen_csc_group_is_pure", [i64, i64, i64], [.bool], bwenCscGroupIsPureSpec, true⟩,
   ⟨"bwen_csc_dot_col", [i64, i64, i64, f64, i64], [.bool], bwenCscDotColSpec, true⟩,
   ⟨"bwen_csc_primal_upper", [i64, i64, i64, i64], [.bool], bwenCscPrimalUpperSpec, true⟩,
   ⟨"bwen_csc_group_conj_hi", [i64, i64, i64, i64, i64], [f64], bwenCscGroupConjHiSpec, true⟩,
   ⟨"bwen_csc_dual_lower", [i64, i64, i64, i64], [.bool], bwenCscDualLowerSpec, true⟩,
   ⟨"bwen_csc_sgl_bisect_alpha", [i64, i64, i64, f64, i64], [f64],
     bwenCscSglBisectAlphaSpec, true⟩,
   ⟨"bwen_csc_rescale_dual", [i64, i64, i64, i64, i64], [.bool], bwenCscRescaleDualSpec, true⟩,
   ⟨"bwen_csc_parse_prob_bytes", [i64, i64, i64], [.bool], bwenCscParseProbBytesSpec, true⟩,
   ⟨"bwen_csc_check_work_bytes", [i64], [i64], bwenCscCheckWorkBytesSpec, true⟩,
   ⟨"bwen_csc_finalize_gap", [f64, f64, i64], [.bool], bwenFinalizeGapSpec, true⟩,
   ⟨"bwen_csc_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], bwenCscCheckBytesSpec, true⟩]

def bwenCscCheckerSpecs : List SpecEntry :=
  iv64Specs ++ cscCheckerSpecs

def bwenCscCheckerEnv : Env :=
  Env.ofTable bwenCscCheckerSpecs

end

public theorem cscCheckerSpecs_sigs :
    cscCheckerSpecs.map SpecEntry.sig = cscCheckerFns.map Fn.sig := rfl

public theorem bwenCscCheckerFns_eq :
    Src.CscChecker.bwenCscCheckerMod.fns = iv64Fns ++ cscCheckerFns := by
  c0_kernel_rfl

public theorem bwenCscCheckerSpecs_sigs :
    bwenCscCheckerSpecs.map SpecEntry.sig =
      Src.CscChecker.bwenCscCheckerMod.fns.map Fn.sig := by
  rw [bwenCscCheckerFns_eq]
  simp only [bwenCscCheckerSpecs, List.map_append, iv64Specs_sigs, cscCheckerSpecs_sigs]

public theorem bwenCscCheckerSpecs_names :
    bwenCscCheckerSpecs.map SpecEntry.name =
      Src.CscChecker.bwenCscCheckerMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenCscCheckerSpecs_sigs

public theorem bwenCscCheckerMod_checkAcyclicTrie :
    Src.CscChecker.bwenCscCheckerMod.checkAcyclicTrie = true := by
  t_kernel_rfl

public theorem bwenCscCheckerMod_allWf :
    AllFns Fn.Wf Src.CscChecker.bwenCscCheckerMod.fns :=
  allFns_of_mem Src.CscChecker.fns_wf

public theorem bwenCscCheckerSpecs_nodup :
    (bwenCscCheckerSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenCscCheckerMod_checkAcyclicTrie bwenCscCheckerSpecs_names

public theorem bwenCscCheckerEnv_sat :
    bwenCscCheckerEnv.Sat bwenCscCheckerSpecs :=
  Env.Sat.ofTable bwenCscCheckerSpecs_nodup (fun _ h => h)

public theorem bwenCscCheckerEnv_has_check_bytes :
    bwenCscCheckerEnv.Has "bwen_csc_check_bytes" bwenCscCheckBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_csc_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenCscCheckBytesSpec, true⟩)
    bwenCscCheckerEnv_sat (by simp [bwenCscCheckerSpecs, cscCheckerSpecs]) (by xfree)

end LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs
