/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Src.Convex.Checker
public import LeanQbe.T.Examples.NumOpt.Proofs.Common
public import LeanQbe.T.Examples.NumOpt.Interval.Float64ModelBridge3
public import LeanQbe.T.Frontend.C0.Layout
import LeanQbe.T.FlatLemmas

/-!
# `NumOpt.Proofs.CheckerSpecs`: Hoisted Canonical Specs for All 39 Checker Functions

Decouples all 11 parallel Checker proof leaves (`Iv64`, `Checker/*`) from each other by hosting:
1. All `39` canonical `Spec` definitions (`f64NextUpSpec` .. `bwenCheckBytesSpec`), including:
   - Soundness + completeness converses on `bwenValidateProbSpec` and `bwenParseProbBytesSpec`.
   - Tier-1 Gap-Safe screening soundness (`ScreenFlagsSound`) on `bwenCertScreenSpec`.
   - Unified Tier-1 + Tier-2 optimality gap & dual-sphere witness (`BwenCheckBytesWitness`).
2. `iv64Fns`/`Specs`, `checkerCoreFns`/`Specs`, `checkerEntryFns`/`Specs`, `bwenCheckerSpecs`,
   `bwenCheckerEnv`, signature/name/nodup proofs, and `O(1)` `Env.Sat` capability extractors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs

@[expose] public section

/-! ## 1. `iv64.h` Canonical Contracts (`18` Functions) -/

def f64NextUpSpec : Spec [f64] [f64] :=
  fun (x, ()) m Q _ => Q (ivNextUp x, ()) m

def f64NextDnSpec : Spec [f64] [f64] :=
  fun (x, ()) m Q _ => Q (ivNextDn x, ()) m

def f64AddLoSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      (f64IsFinite r = true →
        f64IsFinite a = true ∧ f64IsFinite b = true ∧
        f64ValRat r ≤ f64ValRat a + f64ValRat b) →
      Q (r, ()) m

def f64AddHiSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      (f64IsFinite r = true →
        f64IsFinite a = true ∧ f64IsFinite b = true ∧
        f64ValRat a + f64ValRat b ≤ f64ValRat r) →
      Q (r, ()) m

def f64SubLoSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      (f64IsFinite r = true →
        f64IsFinite a = true ∧ f64IsFinite b = true ∧
        f64ValRat r ≤ f64ValRat a - f64ValRat b) →
      Q (r, ()) m

def f64SubHiSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      (f64IsFinite r = true →
        f64IsFinite a = true ∧ f64IsFinite b = true ∧
        f64ValRat a - f64ValRat b ≤ f64ValRat r) →
      Q (r, ()) m

def f64MulLoSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      (f64IsFinite r = true →
        f64IsFinite a = true ∧ f64IsFinite b = true ∧
        f64ValRat r ≤ f64ValRat a * f64ValRat b) →
      Q (r, ()) m

def f64MulHiSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      (f64IsFinite r = true →
        f64IsFinite a = true ∧ f64IsFinite b = true ∧
        f64ValRat a * f64ValRat b ≤ f64ValRat r) →
      Q (r, ()) m

def f64DivLoSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      (f64IsFinite r = true →
        f64IsFinite a = true ∧ f64IsFinite b = true ∧ f64ValRat b ≠ 0 ∧
        f64ValRat r ≤ f64ValRat a / f64ValRat b) →
      Q (r, ()) m

def f64DivHiSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      (f64IsFinite r = true →
        f64IsFinite a = true ∧ f64IsFinite b = true ∧ f64ValRat b ≠ 0 ∧
        f64ValRat a / f64ValRat b ≤ f64ValRat r) →
      Q (r, ()) m

def f64SqrtLoSpec : Spec [f64] [f64] :=
  fun (x, ()) m Q _ =>
    ∀ r : BitVec 64,
      (f64IsFinite r = true →
        f64IsFinite x = true ∧ 0 ≤ f64ValRat x ∧ 0 ≤ f64ValRat r ∧
        ratSq (f64ValRat r) ≤ f64ValRat x) →
      Q (r, ()) m

def f64SqrtHiSpec : Spec [f64] [f64] :=
  fun (x, ()) m Q _ =>
    ∀ r : BitVec 64,
      (f64IsFinite r = true →
        f64IsFinite x = true ∧ 0 ≤ f64ValRat x ∧ 0 ≤ f64ValRat r ∧
        f64ValRat x ≤ ratSq (f64ValRat r)) →
      Q (r, ()) m

def ivDotF64Spec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (aPtr, bPtr, n, loPtr, hiPtr, ()) m Q _ =>
    ∃ (as bs : List (BitVec 64)) (lo0 hi0 : BitVec 64) (R : Mem 64 → Prop),
      (cell64 loPtr lo0 ⋆ cell64 hiPtr hi0 ⋆ R) m ∧
      (∀ mR, R mR → (∃ Ra, (array64 aPtr as ⋆ Ra) mR) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mR)) ∧
      as.length = n.toNat ∧ bs.length = n.toNat ∧ n.toNat < 2 ^ 58 ∧
      ∀ (ok : Bool) (lo' hi' : BitVec 64) (m' : Mem 64),
        (cell64 loPtr lo' ⋆ cell64 hiPtr hi' ⋆ R) m' →
        (ok = true →
          f64IsFinite lo' = true ∧ f64IsFinite hi' = true ∧
          (∀ i : Fin n.toNat,
            f64IsFinite (as.getD i.val 0#64) = true ∧
            f64IsFinite (bs.getD i.val 0#64) = true) ∧
          let aVec : RVec n.toNat := fun i => f64ValRat (as.getD i.val 0#64)
          let bVec : RVec n.toNat := fun i => f64ValRat (bs.getD i.val 0#64)
          f64ValRat lo' ≤ dot aVec bVec ∧ dot aVec bVec ≤ f64ValRat hi') →
        Q (ok, ()) m'

def ivNorm2SqF64Spec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (aPtr, n, loPtr, hiPtr, ()) m Q _ =>
    ∃ (as : List (BitVec 64)) (lo0 hi0 : BitVec 64) (R : Mem 64 → Prop),
      (cell64 loPtr lo0 ⋆ cell64 hiPtr hi0 ⋆ array64 aPtr as ⋆ R) m ∧
      as.length = n.toNat ∧ n.toNat < 2 ^ 58 ∧
      ∀ (ok : Bool) (lo' hi' : BitVec 64) (m' : Mem 64),
        (cell64 loPtr lo' ⋆ cell64 hiPtr hi' ⋆ array64 aPtr as ⋆ R) m' →
        (ok = true →
          f64IsFinite lo' = true ∧ f64IsFinite hi' = true ∧
          0 ≤ f64ValRat lo' ∧
          (∀ i : Fin n.toNat, f64IsFinite (as.getD i.val 0#64) = true) ∧
          let aVec : RVec n.toNat := fun i => f64ValRat (as.getD i.val 0#64)
          f64ValRat lo' ≤ normSq aVec ∧ normSq aVec ≤ f64ValRat hi') →
        Q (ok, ()) m'

def ivDotNormF64Spec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (aPtr, bPtr, n, errHi, loPtr, hiPtr, ()) m Q _ =>
    ∃ (as bs : List (BitVec 64)) (lo0 hi0 : BitVec 64) (R : Mem 64 → Prop),
      (cell64 loPtr lo0 ⋆ cell64 hiPtr hi0 ⋆ R) m ∧
      (∀ mR, R mR → (∃ Ra, (array64 aPtr as ⋆ Ra) mR) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mR)) ∧
      as.length = n.toNat ∧ bs.length = n.toNat ∧ n.toNat < 2 ^ 58 ∧
      ∀ (ok : Bool) (lo' hi' : BitVec 64) (m' : Mem 64),
        (cell64 loPtr lo' ⋆ cell64 hiPtr hi' ⋆ R) m' →
        (ok = true →
          f64IsFinite lo' = true ∧ f64IsFinite hi' = true ∧
          (∀ i : Fin n.toNat,
            f64IsFinite (as.getD i.val 0#64) = true ∧
            f64IsFinite (bs.getD i.val 0#64) = true) ∧
          let aVec : RVec n.toNat := fun i => f64ValRat (as.getD i.val 0#64)
          let bVec : RVec n.toNat := fun i => f64ValRat (bs.getD i.val 0#64)
          (n.toNat = 0 → f64ValRat lo' = 0 ∧ f64ValRat hi' = 0) ∧
          (1 ≤ n.toNat →
            ∀ (ca cb nu_hi denom_lo coeff_hi eta_n : BitVec 64),
              0 ≤ f64ValRat ca → 0 ≤ f64ValRat cb →
              normSq aVec ≤ ratSq (f64ValRat ca) → normSq bVec ≤ ratSq (f64ValRat cb) →
              (n.toNat : Rat) * u64 ≤ f64ValRat nu_hi →
              f64ValRat denom_lo ≤ 1 - f64ValRat nu_hi →
              0 < f64ValRat denom_lo →
              f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi →
              ((n.toNat : Rat) * eta64) / f64ValRat denom_lo ≤ f64ValRat eta_n →
              f64ValRat coeff_hi * (f64ValRat ca * f64ValRat cb) + f64ValRat eta_n ≤
                f64ValRat errHi →
              f64ValRat lo' ≤ dot aVec bVec ∧ dot aVec bVec ≤ f64ValRat hi')) →
        Q (ok, ()) m'

def ivDotAndNormF64Spec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (aPtr, bPtr, n, sPtr, a2Ptr, ()) m Q _ =>
    ∃ (as bs : List (BitVec 64)) (s0 a20 : BitVec 64) (R : Mem 64 → Prop),
      (cell64 sPtr s0 ⋆ cell64 a2Ptr a20 ⋆ R) m ∧
      (∀ mR, R mR → (∃ Ra, (array64 aPtr as ⋆ Ra) mR) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mR)) ∧
      as.length = n.toNat ∧ bs.length = n.toNat ∧ n.toNat < 2 ^ 58 ∧
      ∀ (ok : Bool) (s' a2' : BitVec 64) (m' : Mem 64),
        (cell64 sPtr s' ⋆ cell64 a2Ptr a2' ⋆ R) m' →
        (ok = true →
          f64IsFinite s' = true ∧ f64IsFinite a2' = true ∧ 0 ≤ f64ValRat a2' ∧
          (∀ i : Fin n.toNat,
            f64IsFinite (as.getD i.val 0#64) = true ∧
            f64IsFinite (bs.getD i.val 0#64) = true) ∧
          let aVec : RVec n.toNat := fun i => f64ValRat (as.getD i.val 0#64)
          let bVec : RVec n.toNat := fun i => f64ValRat (bs.getD i.val 0#64)
          (∃ d c_eta, d ≤ n.toNat ∧ c_eta ≤ (n.toNat : Rat) * ratPow (1 + u64) d ∧
            (f64ValRat s' - dot aVec bVec).abs ≤
              (ratPow (1 + u64) d - 1) * finSum (fun i => (aVec i * bVec i).abs) +
                c_eta * eta64) ∧
          (∃ d c_eta, d ≤ n.toNat ∧ c_eta ≤ (n.toNat : Rat) * ratPow (1 + u64) d ∧
            (f64ValRat a2' - normSq aVec).abs ≤
              (ratPow (1 + u64) d - 1) * normSq aVec + c_eta * eta64)) →
        Q (ok, ()) m'

def ivNormDotErrHiSpec : Spec [f64, f64, f64, f64] [f64] :=
  fun (a2, inv1mcHi, ctHi, etaN, ()) m Q _ =>
    ∀ r : BitVec 64,
      (f64IsFinite r = true →
        0 ≤ f64ValRat inv1mcHi → 0 ≤ f64ValRat ctHi →
        ∃ ca : BitVec 64,
          f64IsFinite ca = true ∧ 0 ≤ f64ValRat ca ∧
          f64ValRat inv1mcHi * (f64ValRat a2 + f64ValRat etaN) ≤ ratSq (f64ValRat ca) ∧
          f64ValRat ctHi * f64ValRat ca + f64ValRat etaN ≤ f64ValRat r) →
      Q (r, ()) m

def ivNormEnclosePairSpec : Spec [f64, f64, f64, i64, i64] [.bool] :=
  fun (inv1mcHi, ctHi, etaN, loPtr, hiPtr, ()) m Q _ =>
    ∃ (s0 a20 : BitVec 64) (R : Mem 64 → Prop),
      (cell64 loPtr s0 ⋆ cell64 hiPtr a20 ⋆ R) m ∧
      ∀ (ok : Bool) (lo' hi' : BitVec 64) (m' : Mem 64),
        (cell64 loPtr lo' ⋆ cell64 hiPtr hi' ⋆ R) m' →
        (ok = true →
          f64IsFinite lo' = true ∧ f64IsFinite hi' = true ∧
          (0 ≤ f64ValRat inv1mcHi → 0 ≤ f64ValRat ctHi →
            ∃ errHi ca : BitVec 64,
              f64IsFinite errHi = true ∧ f64IsFinite ca = true ∧ 0 ≤ f64ValRat ca ∧
              f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq (f64ValRat ca) ∧
              f64ValRat ctHi * f64ValRat ca + f64ValRat etaN ≤ f64ValRat errHi ∧
              f64ValRat lo' ≤ f64ValRat s0 - f64ValRat errHi ∧
              f64ValRat s0 + f64ValRat errHi ≤ f64ValRat hi')) →
        Q (ok, ()) m'

/-! ## 2. `bwen_checker.h` Core Contracts (`8` Functions) -/

def bwenProbBytesSizeSpec : Spec [i64, i64, i64] [i64] :=
  fun (n, p, ng, ()) m Q _ =>
    Q (BitVec.ofNat 64 (bwenProbBytesSize n.toNat p.toNat ng.toNat), ()) m

def bwenValidateProbSpec : Spec [i64] [.bool] :=
  fun (probPtr, ()) m Q _ =>
    (probPtr = 0#64 → Q (false, ()) m) ∧
    (probPtr ≠ 0#64 →
      ∃ (ps : BwenProbStruct) (pb : ProbBufs) (R : Mem 64 → Prop),
        (ProbMem probPtr ps pb ⋆ R) m ∧
        (ps.n.toNat ≤ bwenMaxDim → ps.p.toNat ≤ bwenMaxDim →
          pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
          pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
          pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
          pb.hiWs.length = ps.p.toNat ∧
          (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
            pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
            pb.gKindWs.length = ps.nGroups.toNat ∧
            pb.gWws.length = ps.nGroups.toNat)) ∧
        ∀ ok : Bool,
          (ok = true ↔ ∃ P : UnifiedProb, ValidatedProb ps pb P) →
          Q (ok, ()) m)

def bwenHalfConjHiSpec : Spec [f64, f64, f64, f64] [f64] :=
  fun (barC, rhoJ, a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      (f64IsFinite r = true →
        f64IsFinite barC = true ∧ f64IsFinite rhoJ = true ∧ 0 ≤ f64ValRat rhoJ ∧
        f64IsFinite a = true ∧ 0 ≤ f64ValRat a ∧
        ∃ bOpt : Option Rat, decodeHiBound b = some bOpt ∧
        ∀ c x : Rat, c ≤ f64ValRat barC → f64ValRat a ≤ x → hiSat bOpt x →
          c * x - (f64ValRat rhoJ / 2) * ratSq x ≤ f64ValRat r) →
      Q (r, ()) m

def bwenCoordConjHiPSpec : Spec [i64, i64, f64, f64] [f64] :=
  fun (probPtr, j, vLo, vHi, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      ∃ hj : j.toNat < P.p,
      ∀ r : BitVec 64,
        (f64IsFinite r = true →
          f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
          ∀ v z : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
            loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
            v * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat r) →
        Q (r, ()) m

def bwenGroupIsPureSpec : Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, g0, g1, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      g0.toNat ≤ g1.toNat ∧ g1.toNat ≤ P.p ∧
      ∀ ok : Bool,
        (ok = true → ∀ j : Fin P.p, g0.toNat ≤ j.val → j.val < g1.toNat →
          P.rho j = 0 ∧ P.lo j = none ∧ P.hi j = none) →
        Q (ok, ()) m

def bwenPrimalUpperSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, work2nPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (betaWs w2nWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      betaWs.length = P.p ∧ w2nWs.length = 2 * P.n ∧
      ∀ (ok : Bool) (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        w2nWs'.length = 2 * P.n →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        (ok = true →
          f64IsFinite out'.P_hi = true ∧
          (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
          let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
          P.BoxFeas β ∧
          ∃ sβ : Fin P.effNg → Rat,
            P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat out'.P_hi) →
        Q (ok, ()) m'

def bwenGroupConjHiSpec : Spec [i64, i64, i64, i64, i64, f64] [f64] :=
  fun (probPtr, g, betaPtr, thetaPtr, outPtr, tauHi, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      (betaPtr ≠ 0#64 → betaWs.length = P.p) ∧
      thetaWs.length = P.n ∧
      (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
      f64IsFinite tauHi = true ∧ 0 ≤ f64ValRat tauHi ∧
      normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) ≤ ratSq (f64ValRat tauHi) ∧
      ∃ hg : g.toNat < P.effNg,
      ∀ (r : BitVec 64) (out' : BwenCertOutStruct) (m' : Mem 64),
        out'.D_lo = out0.D_lo ∧ out'.P_hi = out0.P_hi ∧ out'.gap_hi = out0.gap_hi ∧
        out'.rad_hi = out0.rad_hi ∧ out'.certified = out0.certified ∧
        out'.screenedCount = out0.screenedCount ∧ out'.errCode = out0.errCode ∧
        (ProbMem probPtr ps pb ⋆
          (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
          array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        (f64IsFinite r = true →
          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
          P.BlockConjBound ⟨g.toNat, hg⟩ (P.xtVec θ) (f64ValRat r)) →
        Q (r, ()) m'

def bwenDualLowerSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, thetaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      (betaPtr ≠ 0#64 → betaWs.length = P.p) ∧
      thetaWs.length = P.n ∧
      ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
        out'.P_hi = out0.P_hi ∧ out'.gap_hi = out0.gap_hi ∧ out'.rad_hi = out0.rad_hi ∧
        out'.certified = out0.certified ∧ out'.screenedCount = out0.screenedCount ∧
        (ProbMem probPtr ps pb ⋆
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

/-! ## 3. `bwen_checker.h` Entry, Witness-Gen & Screening Contracts (`9` Functions) -/

/-- Exact `BWN1` wire-buffer slice layout matching `bwen_parse_prob_bytes`. -/
def ParsedProbLayout (bufPtr : BitVec 64) (pws : List (BitVec 64))
    (ps : BwenProbStruct) (pb : ProbBufs) : Prop :=
  8 ≤ pws.length ∧
  pws.getD 0 0#64 = bwenWireMagic ∧
  pws.getD 1 0#64 = bwenWireVersion ∧
  pws.getD 5 0#64 = 0#64 ∧
  ps.n = pws.getD 2 0#64 ∧ ps.p = pws.getD 3 0#64 ∧ ps.nGroups = pws.getD 4 0#64 ∧
  1 ≤ ps.n.toNat ∧ ps.n.toNat ≤ bwenMaxDim ∧
  1 ≤ ps.p.toNat ∧ ps.p.toNat ≤ bwenMaxDim ∧
  ps.nGroups.toNat ≤ ps.p.toNat ∧
  bwenProbBytesSize ps.n.toNat ps.p.toNat ps.nGroups.toNat = pws.length * 8 ∧
  (pws.getD 7 0#64).toNat = pws.length * 8 ∧
  let n := ps.n.toNat; let p := ps.p.toNat; let ng := ps.nGroups.toNat
  let offX := 8; let offY := offX + n * p; let offLp := offY + n
  let offLn := offLp + p; let offRho := offLn + p
  let offLo := offRho + p; let offHi := offLo + p
  let offGPtr := offHi + p
  let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
  let offGW := offGKind + bwenAlign8 (ng * 4) / 8
  ps.pX = bufPtr + BitVec.ofNat 64 (8 * offX) ∧
  ps.pY = bufPtr + BitVec.ofNat 64 (8 * offY) ∧
  ps.pLamPos = bufPtr + BitVec.ofNat 64 (8 * offLp) ∧
  ps.pLamNeg = bufPtr + BitVec.ofNat 64 (8 * offLn) ∧
  ps.pRho = bufPtr + BitVec.ofNat 64 (8 * offRho) ∧
  ps.pLo = bufPtr + BitVec.ofNat 64 (8 * offLo) ∧
  ps.pHi = bufPtr + BitVec.ofNat 64 (8 * offHi) ∧
  pb.xWs = (pws.drop offX).take (n * p) ∧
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

/-- Screening code constants matching `bwen_checker.h:39-42`. -/
def bwenScreenActive : BitVec 8 := 0#8
def bwenScreenZero   : BitVec 8 := 1#8
def bwenScreenLo     : BitVec 8 := 2#8
def bwenScreenHi     : BitVec 8 := 3#8

/-- Tier-1 Gap-Safe screening soundness invariant for `screen[0..p)` relative to any Tier-1
`BwenProblem` minimizer `βstar`. -/
def ScreenFlagsSound {n p : Nat} (B : BwenProblem n p) (βstar : RVec p)
    (scrBs : List (BitVec 8)) : Prop :=
  ∀ j : Fin p,
    (scrBs.getD j.val 0#8 = bwenScreenZero → βstar j = 0) ∧
    (scrBs.getD j.val 0#8 = bwenScreenLo → βstar j = B.lo j) ∧
    (scrBs.getD j.val 0#8 = bwenScreenHi → βstar j = B.hi j)

def bwenSglTermSqSpec : Spec [f64, f64, f64, f64, f64] [f64] :=
  fun (_a, _vlo, _vhi, _lp, _ln, ()) m Q _ => ∀ r : BitVec 64, Q (r, ()) m

def bwenSglBisectAlphaSpec : Spec [i64, i64, i64, f64, i64] [f64] :=
  fun (probPtr, g, thetaPtr, _curAlpha, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      g.toNat < P.effNg ∧ thetaWs.length = P.n ∧
      ∀ (aOut : BitVec 64) (out' : BwenCertOutStruct) (m' : Mem 64),
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        Q (aOut, ()) m'

def bwenRescaleKaczmarzProjectSpec : Spec [i64, i64, i64] [] :=
  fun (probPtr, thetaOutPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      thetaWs.length = P.n ∧
      ∀ (thetaWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        thetaWs'.length = P.n →
        (ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        Q () m'

def bwenRescaleComputeAlphaSpec : Spec [i64, i64, i64] [f64] :=
  fun (probPtr, thetaOutPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      thetaWs.length = P.n ∧
      ∀ (alpha : BitVec 64) (out' : BwenCertOutStruct) (m' : Mem 64),
        (ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        Q (alpha, ()) m'

def bwenRescaleDualForBetaSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, rPtr, thetaOutPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (betaWs rWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      (betaPtr ≠ 0#64 → betaWs.length = P.p) ∧
      rWs.length = P.n ∧ thetaWs.length = P.n ∧
      ∀ (ok : Bool) (thetaWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        thetaWs'.length = P.n →
        (ProbMem probPtr ps pb ⋆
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

def bwenRescaleDualSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (probPtr, rPtr, thetaOutPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (rWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 rPtr rWs ⋆
        array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      rWs.length = P.n ∧ thetaWs.length = P.n ∧
      ∀ (ok : Bool) (thetaWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        thetaWs'.length = P.n →
        (ProbMem probPtr ps pb ⋆ array64 rPtr rWs ⋆
          array64 thetaOutPtr thetaWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        Q (ok, ()) m'

def bwenCheckCertValidatedSpec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, thetaPtr, tol, work2nPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (betaWs thetaWs w2nWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      betaWs.length = P.p ∧ thetaWs.length = P.n ∧ w2nWs.length = 2 * P.n ∧
      ∀ (ok : Bool) (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        w2nWs'.length = 2 * P.n →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        (ok = true →
          out'.certified = 1#64 ∧ out'.errCode = bwenErrOk ∧
          (f64IsFinite out'.rad_hi = true →
            0 ≤ f64ValRat out'.rad_hi ∧
            2 * f64ValRat out'.gap_hi ≤ ratSq (f64ValRat out'.rad_hi)) ∧
          (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
          (let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
           ∃ C : Fin P.effNg → Rat,
             f64ValRat out'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
             ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) ∧
          UnifiedCertWitness P betaWs tol out'.D_lo out'.P_hi out'.gap_hi) →
        Q (ok, ()) m'

def bwenCheckCertSpec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, thetaPtr, tol, work2nPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs)
      (betaWs thetaWs w2nWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      probPtr ≠ 0#64 ∧
      (ps.n.toNat ≤ bwenMaxDim → ps.p.toNat ≤ bwenMaxDim →
        pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
        pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
        pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
        pb.hiWs.length = ps.p.toNat ∧
        betaWs.length = ps.p.toNat ∧ thetaWs.length = ps.n.toNat ∧
        w2nWs.length = 2 * ps.n.toNat ∧
        (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
          pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
          pb.gKindWs.length = ps.nGroups.toNat ∧
          pb.gWws.length = ps.nGroups.toNat)) ∧
      ∀ (ok : Bool) (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        w2nWs'.length = w2nWs.length →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        (ok = true →
          out'.certified = 1#64 ∧ out'.errCode = bwenErrOk ∧
          ∃ P : UnifiedProb, ValidatedProb ps pb P ∧
            UnifiedCertWitness P betaWs tol out'.D_lo out'.P_hi out'.gap_hi) →
        Q (ok, ()) m'

/-- Certified Gap-Safe screening contract for `bwen_cert_screen` (memory-safety + termination for
all problems, PLUS full Tier-1 Gap-Safe zero/lower/upper-saturation soundness!). -/
def bwenCertScreenSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, thetaPtr, colNormPtr, screenPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (thetaWs colNormWs : List (BitVec 64)) (scrBs : List (BitVec 8))
      (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
        array (t := i8) screenPtr scrBs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧
      thetaWs.length = P.n ∧ colNormWs.length = P.p ∧ scrBs.length = P.p ∧
      ∀ (cnt : BitVec 64) (scrBs' : List (BitVec 8)) (out' : BwenCertOutStruct) (m' : Mem 64),
        scrBs'.length = P.p →
        out'.D_lo = out0.D_lo → out'.P_hi = out0.P_hi → out'.gap_hi = out0.gap_hi →
        out'.rad_hi = out0.rad_hi → out'.certified = out0.certified →
        out'.errCode = out0.errCode → out'.screenedCount = cnt →
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
          array (t := i8) screenPtr scrBs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        (∀ (loVal hiVal : RVec P.p)
          (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
          (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
          (_hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
          (βstar : RVec P.p),
          let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
          B.BoxFeas βstar → (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
          (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) →
          f64IsFinite out0.rad_hi = true → 0 ≤ f64ValRat out0.rad_hi →
          normSq (vecSub (B.res βstar) θ) ≤ ratSq (f64ValRat out0.rad_hi) →
          (∀ j : Fin P.p,
            f64IsFinite (colNormWs.getD j.val 0#64) = true ∧
            0 ≤ f64ValRat (colNormWs.getD j.val 0#64) ∧
            B.colSq j ≤ ratSq (f64ValRat (colNormWs.getD j.val 0#64))) →
          ScreenFlagsSound B βstar scrBs →
          ScreenFlagsSound B βstar scrBs') →
        Q (cnt, ()) m'

def bwenParseProbBytesSpec : Spec [i64, i64, i64] [.bool] :=
  fun (bufPtr, blen, probOutPtr, ()) m Q _ =>
    ∃ (pBs : List UInt8) (ps0 : BwenProbStruct) (R : Mem 64 → Prop),
      (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps0 ⋆ R) m ∧
      blen.toNat = pBs.length ∧ pBs.length < 2 ^ 60 ∧
      ∀ (ok : Bool) (ps' : BwenProbStruct) (m' : Mem 64),
        (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m' →
        (bufPtr ≠ 0#64 → probOutPtr ≠ 0#64 → ((bufPtr ||| blen) &&& 7#64) = 0#64 →
          (∃ pws P, bytes64 pws = pBs ∧ decodeProbWords pws = some P) → ok = true) →
        (ok = true →
          bufPtr ≠ 0#64 ∧ probOutPtr ≠ 0#64 ∧
          ∃ (pws : List (BitVec 64)) (pb : ProbBufs) (Rtail : Mem 64 → Prop),
            bytes64 pws = pBs ∧
            ParsedProbLayout bufPtr pws ps' pb ∧
            (∀ m0, (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m0 →
              (ProbMem probOutPtr ps' pb ⋆ Rtail) m0) ∧
            (∀ m0, (ProbMem probOutPtr ps' pb ⋆ Rtail) m0 →
              (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m0)) →
        Q (ok, ()) m'

def bwenCheckWorkBytesSpec : Spec [i64] [i64] :=
  fun (n, ()) m Q _ =>
    Q (BitVec.ofNat 64 (64 + 104 + 72 + 24 * n.toNat), ()) m

def bwenFinalizeGapSpec : Spec [f64, f64, i64] [.bool] :=
  fun (pHi, tol, outPtr, ()) m Q _ =>
    ∃ (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
        (BwenCertOutMem outPtr out' ⋆ R) m' →
        (ok = true →
          out'.P_hi = pHi ∧ out'.D_lo = out0.D_lo ∧
          out'.certified = 1#64 ∧ out'.errCode = bwenErrOk ∧
          f64IsFinite out'.gap_hi = true ∧ 0 ≤ f64ValRat out'.gap_hi ∧
          f64IsFinite pHi = true ∧ f64IsFinite out0.D_lo = true ∧
          f64ValRat pHi - f64ValRat out0.D_lo ≤ f64ValRat out'.gap_hi ∧
          (f64IsFinite tol = true → f64ValRat out'.gap_hi ≤ f64ValRat tol)) →
        Q (ok, ()) m'

def BwenCheckBytesWitness (pb cb wb' : List UInt8) : Prop :=
  ∃ (pws cws ows : List (BitVec 64)) (P : UnifiedProb) (ci : CertInput) (hdr : OutHdr),
    bytes64 pws = pb ∧
    decodeProbWords pws = some P ∧
    bytes64 cws = cb ∧
    decodeCertWords P.n P.p cws = some ci ∧
    bytes64 ows = wb'.take bwenOutHdrBytes ∧
    decodeOutHdr ows = some hdr ∧
    hdr.status = 1#64 ∧ hdr.errCode = bwenErrOk ∧
    hdr.n.toNat = P.n ∧ hdr.p.toNat = P.p ∧
    UnifiedCertWitness P ci.betaBits ci.tolBits hdr.D_lo hdr.P_hi hdr.gap_hi

def bwenCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, certPtr, clen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ clen.toNat = cb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenCheckBytesWitness pb cb wb') →
        Q (rc, ()) m'

/-! ## 4. Canonical Segment Lists, Environment, & `O(1)` Capability Extractors -/

def iv64Fns : List Fn :=
  [f64_next_up, f64_next_dn, f64_add_lo, f64_add_hi, f64_sub_lo, f64_sub_hi,
   f64_mul_lo, f64_mul_hi, f64_div_lo, f64_div_hi, f64_sqrt_lo, f64_sqrt_hi,
   iv_dot_f64, iv_norm2_sq_f64, iv_dot_norm_f64, iv_dot_and_norm_f64,
   iv_norm_dot_err_hi, iv_norm_enclose_pair]

def iv64Specs : List SpecEntry :=
  [⟨"f64_next_up", [f64], [f64], f64NextUpSpec, true⟩,
   ⟨"f64_next_dn", [f64], [f64], f64NextDnSpec, true⟩,
   ⟨"f64_add_lo", [f64, f64], [f64], f64AddLoSpec, true⟩,
   ⟨"f64_add_hi", [f64, f64], [f64], f64AddHiSpec, true⟩,
   ⟨"f64_sub_lo", [f64, f64], [f64], f64SubLoSpec, true⟩,
   ⟨"f64_sub_hi", [f64, f64], [f64], f64SubHiSpec, true⟩,
   ⟨"f64_mul_lo", [f64, f64], [f64], f64MulLoSpec, true⟩,
   ⟨"f64_mul_hi", [f64, f64], [f64], f64MulHiSpec, true⟩,
   ⟨"f64_div_lo", [f64, f64], [f64], f64DivLoSpec, true⟩,
   ⟨"f64_div_hi", [f64, f64], [f64], f64DivHiSpec, true⟩,
   ⟨"f64_sqrt_lo", [f64], [f64], f64SqrtLoSpec, true⟩,
   ⟨"f64_sqrt_hi", [f64], [f64], f64SqrtHiSpec, true⟩,
   ⟨"iv_dot_f64", [i64, i64, i64, i64, i64], [.bool], ivDotF64Spec, true⟩,
   ⟨"iv_norm2_sq_f64", [i64, i64, i64, i64], [.bool], ivNorm2SqF64Spec, true⟩,
   ⟨"iv_dot_norm_f64", [i64, i64, i64, f64, i64, i64], [.bool], ivDotNormF64Spec, true⟩,
   ⟨"iv_dot_and_norm_f64", [i64, i64, i64, i64, i64], [.bool], ivDotAndNormF64Spec, true⟩,
   ⟨"iv_norm_dot_err_hi", [f64, f64, f64, f64], [f64], ivNormDotErrHiSpec, true⟩,
   ⟨"iv_norm_enclose_pair", [f64, f64, f64, i64, i64], [.bool], ivNormEnclosePairSpec, true⟩]

def checkerCoreFns : List Fn :=
  [bwen_prob_bytes_size, bwen_validate_prob, bwen_half_conj_hi, bwen_coord_conj_hi_p,
   bwen_group_is_pure, bwen_primal_upper, bwen_group_conj_hi, bwen_dual_lower]

def checkerCoreSpecs : List SpecEntry :=
  [⟨"bwen_prob_bytes_size", [i64, i64, i64], [i64], bwenProbBytesSizeSpec, true⟩,
   ⟨"bwen_validate_prob", [i64], [.bool], bwenValidateProbSpec, true⟩,
   ⟨"bwen_half_conj_hi", [f64, f64, f64, f64], [f64], bwenHalfConjHiSpec, true⟩,
   ⟨"bwen_coord_conj_hi_p", [i64, i64, f64, f64], [f64], bwenCoordConjHiPSpec, true⟩,
   ⟨"bwen_group_is_pure", [i64, i64, i64], [.bool], bwenGroupIsPureSpec, true⟩,
   ⟨"bwen_primal_upper", [i64, i64, i64, i64], [.bool], bwenPrimalUpperSpec, true⟩,
   ⟨"bwen_group_conj_hi", [i64, i64, i64, i64, i64, f64], [f64], bwenGroupConjHiSpec, true⟩,
   ⟨"bwen_dual_lower", [i64, i64, i64, i64], [.bool], bwenDualLowerSpec, true⟩]

def checkerEntryFns : List Fn :=
  [bwen_sgl_term_sq, bwen_sgl_bisect_alpha,
   bwen_rescale_kaczmarz_project, bwen_rescale_compute_alpha,
   bwen_rescale_dual_for_beta, bwen_rescale_dual,
   bwen_check_cert_validated, bwen_check_cert, bwen_cert_screen,
   bwen_parse_prob_bytes, bwen_check_work_bytes, bwen_finalize_gap, bwen_check_bytes]

def checkerEntrySpecs : List SpecEntry :=
  [⟨"bwen_sgl_term_sq", [f64, f64, f64, f64, f64], [f64], bwenSglTermSqSpec, true⟩,
   ⟨"bwen_sgl_bisect_alpha", [i64, i64, i64, f64, i64], [f64], bwenSglBisectAlphaSpec, true⟩,
   ⟨"bwen_rescale_kaczmarz_project", [i64, i64, i64], [], bwenRescaleKaczmarzProjectSpec, true⟩,
   ⟨"bwen_rescale_compute_alpha", [i64, i64, i64], [f64], bwenRescaleComputeAlphaSpec, true⟩,
   ⟨"bwen_rescale_dual_for_beta", [i64, i64, i64, i64, i64], [.bool],
     bwenRescaleDualForBetaSpec, true⟩,
   ⟨"bwen_rescale_dual", [i64, i64, i64, i64], [.bool], bwenRescaleDualSpec, true⟩,
   ⟨"bwen_check_cert_validated", [i64, i64, i64, f64, i64, i64], [.bool],
     bwenCheckCertValidatedSpec, true⟩,
   ⟨"bwen_check_cert", [i64, i64, i64, f64, i64, i64], [.bool], bwenCheckCertSpec, true⟩,
   ⟨"bwen_cert_screen", [i64, i64, i64, i64, i64], [i64], bwenCertScreenSpec, true⟩,
   ⟨"bwen_parse_prob_bytes", [i64, i64, i64], [.bool], bwenParseProbBytesSpec, true⟩,
   ⟨"bwen_check_work_bytes", [i64], [i64], bwenCheckWorkBytesSpec, true⟩,
   ⟨"bwen_finalize_gap", [f64, f64, i64], [.bool], bwenFinalizeGapSpec, true⟩,
   ⟨"bwen_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], bwenCheckBytesSpec, true⟩]

def bwenCheckerSpecs : List SpecEntry :=
  iv64Specs ++ checkerCoreSpecs ++ checkerEntrySpecs

def bwenCheckerEnv : Env :=
  Env.ofTable bwenCheckerSpecs

end

public theorem iv64Specs_sigs : iv64Specs.map SpecEntry.sig = iv64Fns.map Fn.sig := rfl
public theorem checkerCoreSpecs_sigs :
    checkerCoreSpecs.map SpecEntry.sig = checkerCoreFns.map Fn.sig := rfl
public theorem checkerEntrySpecs_sigs :
    checkerEntrySpecs.map SpecEntry.sig = checkerEntryFns.map Fn.sig := rfl

public theorem bwenCheckerFns_eq :
    Src.Checker.bwenCheckerMod.fns = iv64Fns ++ checkerCoreFns ++ checkerEntryFns := rfl

public theorem bwenCheckerSpecs_sigs :
    bwenCheckerSpecs.map SpecEntry.sig = Src.Checker.bwenCheckerMod.fns.map Fn.sig := by
  rw [bwenCheckerFns_eq]
  simp only [bwenCheckerSpecs, List.map_append, iv64Specs_sigs, checkerCoreSpecs_sigs,
    checkerEntrySpecs_sigs]

public theorem bwenCheckerSpecs_names :
    bwenCheckerSpecs.map SpecEntry.name = Src.Checker.bwenCheckerMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenCheckerSpecs_sigs

public theorem bwenCheckerMod_checkAcyclicTrie :
    Src.Checker.bwenCheckerMod.checkAcyclicTrie = true := by
  t_kernel_rfl

public theorem bwenCheckerMod_allWf : AllFns Fn.Wf Src.Checker.bwenCheckerMod.fns :=
  allFns_of_mem Src.Checker.fns_wf

public theorem bwenCheckerSpecs_nodup : (bwenCheckerSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenCheckerMod_checkAcyclicTrie bwenCheckerSpecs_names

public theorem bwenCheckerEnv_sat : bwenCheckerEnv.Sat bwenCheckerSpecs :=
  Env.Sat.ofTable bwenCheckerSpecs_nodup (fun _ h => h)

public theorem bwenCheckerEnv_has_check_bytes :
    bwenCheckerEnv.Has "bwen_check_bytes" bwenCheckBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], bwenCheckBytesSpec, true⟩)
    bwenCheckerEnv_sat (by simp [bwenCheckerSpecs, checkerEntrySpecs]) (by xfree)

end LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
