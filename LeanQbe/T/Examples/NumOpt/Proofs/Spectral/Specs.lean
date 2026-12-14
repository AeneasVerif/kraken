/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Spectral.SpectralCond
public import LeanQbe.T.Examples.NumOpt.Src.Spectral.SpectralCond
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.Specs`: Hoisted Canonical Specs for `bwen_spectral_cond.h` (`40` Fns)

Decouples all parallel `Proofs/Spectral/*` leaves by hosting:
1. `BwenSpectralApplyWitness` and `BwenSpectralCondWitness`: exact byte-level witnesses tying
   input `BWN1` `P`, operator `SPC1` `(L, w, M)`, certified `iv64.h` error bounds (`chol_err_hi`,
   `apply_x_err_hi`, `apply_y_err_hi`, `max_row_err_hi`), and emitted `BWN1` `Ptilde`
   (`SameRegAndBox`).
2. Canonical `Spec` definitions for all `22` `bwen_spectral_cond.h` functions on top of `iv64Specs`
   (`18` fns, `40` total).
3. `spectralCondFns`, `spectralCondSpecs`, `bwenSpectralCondSpecs`, `bwenSpectralCondEnv`,
   `bwenSpectralCondFns_eq`, `checkAcyclicTrie`, `allWf`, and `O(1)` capability extractors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Src.Spectral
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs

public section

/-! ## 1. Pure Helpers & Byte-Level Certified Witnesses -/

@[expose] public def scBuildScrF64s (n p m : Nat) : Nat :=
  let mc := min 32 (m + 8)
  let w := 2 * mc + 1
  4096 + 3 * n * w + 8 * n + 2 * p + 256

@[expose] public def scSpc1MaxBytes (n b : Nat) : Nat :=
  let bc := min spcMaxBw b
  spc1HdrBytes + 2 * (bc + 1) * n * 8 + n * 8

@[expose] public def scCondWorkBytes (plen n p m : Nat) : Nat :=
  let mc := min 32 m
  let bMax := min spcMaxBw (2 * mc + 16)
  spcOutHdrBytes + plen + 8 + scSpc1MaxBytes n bMax + scBuildScrF64s n p mc * 8

@[expose] public def scEffCapBits (b : BitVec 64) : BitVec 64 :=
  if fcmpLeaf .eq .d b 0#64 then 0x4004000000000000#64 else b

/-- Exact byte-level mathematical certificate produced by `bwen_spectral_apply_banded_bytes`
on return code `1#64`:
- `pb` decodes to a valid `BWN1` `UnifiedProb` `P`,
- `cb` decodes to a valid `SPC1` operator `(L, w, M)` (`b ≤ 64`, `b < P.n`, all entries finite),
- `w` satisfies `WeightsCapValid` (non-negative + outward-certified `cap_ratio` dynamic range),
- if `HAS_NORMAL`, `‖L L^T - M‖_F^2 ≤ chol_err_hi^2` (and `≤ tol_chol` if `tol_chol > 0`),
- `wb'.drop 64` (first `pb.length` bytes) decodes to a valid `BWN1` `UnifiedProb` `Ptilde` with
  `SameRegAndBox P Ptilde` and `Ptilde.n = P.n`,
- `‖X̃ - L^T diag(w) X‖_F^2 ≤ apply_x_err_hi^2`, `‖ỹ - L^T diag(w) y‖_2^2 ≤ apply_y_err_hi^2`,
  and every entrywise error `≤ max_row_err_hi`! -/
@[expose] public def BwenSpectralApplyWitness (pb cb wb' : List UInt8) : Prop :=
  ∃ (pws cws ows outPws : List (BitVec 64)) (P Ptilde : UnifiedProb)
    (hN : Ptilde.n = P.n) (hsame : SameRegAndBox P Ptilde)
    (b : Nat) (cflags capBit tolBit cholHiBit axHiBit ayHiBit maxRowBit : BitVec 64)
    (lws wws mws : List (BitVec 64)),
    bytes64 pws = pb ∧
    bytes64 cws = cb ∧
    bytes64 ows = wb'.take spcOutHdrBytes ∧
    bytes64 outPws = (wb'.drop spcOutHdrBytes).take pb.length ∧
    spcOutHdrBytes + pb.length ≤ wb'.length ∧
    decodeProbWords pws = some P ∧
    decodeProbWords outPws = some Ptilde ∧
    8 ≤ cws.length ∧
    cws.getD 0 0#64 = spc1WireMagic ∧
    cws.getD 1 0#64 = spc1WireVersion ∧
    (cws.getD 2 0#64).toNat = P.n ∧
    (cws.getD 3 0#64).toNat = b ∧
    b ≤ spcMaxBw ∧ b < P.n ∧
    cws.getD 4 0#64 = cflags ∧
    cws.getD 5 0#64 = capBit ∧
    cws.getD 6 0#64 = tolBit ∧
    spc1CondBytesSize P.n b cflags = cb.length ∧
    (cws.getD 7 0#64).toNat = cb.length ∧
    lws = (cws.drop 8).take ((b + 1) * P.n) ∧
    lws.length = (b + 1) * P.n ∧
    (∀ k : Fin ((b + 1) * P.n), f64IsFinite (lws.getD k.val 0#64) = true) ∧
    (spcHasWeights cflags = true →
      wws = (cws.drop (8 + (b + 1) * P.n)).take P.n ∧ wws.length = P.n ∧
      (∀ i : Fin P.n, f64IsFinite (wws.getD i.val 0#64) = true)) ∧
    (spcHasWeights cflags = false → spcHasCheckCap cflags = false) ∧
    (spcHasNormalM cflags = true →
      let offM := 8 + (b + 1) * P.n + if spcHasWeights cflags then P.n else 0
      mws = (cws.drop offM).take ((b + 1) * P.n) ∧ mws.length = (b + 1) * P.n ∧
      (∀ k : Fin ((b + 1) * P.n), f64IsFinite (mws.getD k.val 0#64) = true)) ∧
    ows.length = 8 ∧
    ows.getD 0 0#64 = 1#64 ∧
    ows.getD 1 0#64 = cholHiBit ∧
    ows.getD 2 0#64 = axHiBit ∧
    ows.getD 3 0#64 = ayHiBit ∧
    ows.getD 4 0#64 = 0#64 ∧
    ows.getD 5 0#64 = BitVec.ofNat 64 spcOutHdrBytes ∧
    ows.getD 6 0#64 = BitVec.ofNat 64 pb.length ∧
    ows.getD 7 0#64 = maxRowBit ∧
    f64IsFinite cholHiBit = true ∧ 0 ≤ f64ValRat cholHiBit ∧
    f64IsFinite axHiBit = true ∧ 0 ≤ f64ValRat axHiBit ∧
    f64IsFinite ayHiBit = true ∧ 0 ≤ f64ValRat ayHiBit ∧
    f64IsFinite maxRowBit = true ∧ 0 ≤ f64ValRat maxRowBit ∧
    let L := decodeLowerBand P.n b lws
    let w := decodeDiagWeights P.n (spcHasWeights cflags) wws
    let M := decodeSymBandMat P.n b mws
    WeightsCapValid w (spcHasCheckCap cflags) (f64ValRat (scEffCapBits capBit)) ∧
    (spcHasNormalM cflags = true →
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (∀ j : Fin P.n, 0 ≤ L.band 0 j.val) ∧
      frobSq (matSub L.gram M) ≤ ratSq (f64ValRat cholHiBit) ∧
      (0 < f64ValRat tolBit → f64ValRat cholHiBit ≤ f64ValRat tolBit)) ∧
    (let Xtilde : Mat P.n P.p := fun i j =>
        Ptilde.X ⟨i.val, by omega⟩ ⟨j.val, by have := hsame.hp; omega⟩
     let ytilde : RVec P.n := fun i => Ptilde.y ⟨i.val, by omega⟩
     let exactX : Mat P.n P.p := matMul (matTranspose L.toMat) (matMul (diagMat w) P.X)
     let exactY : RVec P.n := L.applyLTDiag w P.y
     frobSq (matSub Xtilde exactX) ≤ ratSq (f64ValRat axHiBit) ∧
     normSq (vecSub ytilde exactY) ≤ ratSq (f64ValRat ayHiBit) ∧
     (∀ (i : Fin P.n) (j : Fin P.p), (Xtilde i j - exactX i j).abs ≤ f64ValRat maxRowBit) ∧
     (∀ i : Fin P.n, (ytilde i - exactY i).abs ≤ f64ValRat maxRowBit))

/-- Non-vacuous EXPORT 2 witness (`bwen_spectral_cond_apply_bytes`): concretely binds the
emitted `SPC1` byte length `lenWord` (at `work + 64 + pb.length`) and `SPC1` operator bytes
`spc1Bs` (at `work + 64 + pb.length + 8`) directly inside `wb'`, together with the full verified
`BwenSpectralApplyWitness pb spc1Bs (wb'.take (64 + pb.length))`! -/
@[expose] public def BwenSpectralCondWitness (pb wb' : List UInt8) : Prop :=
  let outBytes := spcOutHdrBytes + pb.length
  ∃ (lenWord : BitVec 64) (spc1Bs : List UInt8),
    outBytes + 8 + lenWord.toNat ≤ wb'.length ∧
    bytes64 [lenWord] = (wb'.drop outBytes).take 8 ∧
    spc1Bs = (wb'.drop (outBytes + 8)).take lenWord.toNat ∧
    BwenSpectralApplyWitness pb spc1Bs (wb'.take outBytes)

/-- Negative non-vacuity audit theorem 1: an empty `BWN1` problem buffer can NEVER satisfy
`BwenSpectralApplyWitness` or `BwenSpectralCondWitness` (`<= std3`). -/
public theorem spectral_cond_empty_prob_impossible (cb wb' : List UInt8) :
    ¬ BwenSpectralApplyWitness [] cb wb' ∧ ¬ BwenSpectralCondWitness [] wb' := by
  have hApply : ∀ c w, ¬ BwenSpectralApplyWitness [] c w := by
    rintro c w ⟨pws, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hpB, _, _, _, _, hdecP, _⟩
    have hlen : pws.length = 0 := by
      have h := congrArg List.length hpB
      rw [bytes64_length] at h; simp at h; omega
    have hnil : pws = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hnil] at hdecP
    simp [decodeProbWords] at hdecP
  exact ⟨hApply cb wb', fun ⟨_, spc1Bs, _, _, _, hw⟩ => hApply spc1Bs _ hw⟩

/-- Negative non-vacuity audit theorem 2: an empty output work buffer can NEVER satisfy
`BwenSpectralApplyWitness` or `BwenSpectralCondWitness` (`<= std3`). -/
public theorem spectral_cond_empty_out_impossible (pb cb : List UInt8) :
    ¬ BwenSpectralApplyWitness pb cb [] ∧ ¬ BwenSpectralCondWitness pb [] := by
  have hApply : ∀ c, ¬ BwenSpectralApplyWitness pb c [] := by
    rintro c ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hfit, _⟩
    unfold spcOutHdrBytes at hfit; simp at hfit
  exact ⟨hApply cb, fun ⟨_, _, hfit, _⟩ => by unfold spcOutHdrBytes at hfit; simp at hfit⟩

#assert_std3 spectral_cond_empty_prob_impossible
#assert_std3 spectral_cond_empty_out_impossible

/-! ## 2. Canonical Contracts for Part A (Verified Certifier & Emitter, `7` Fns) -/

@[expose] public def bwenScProbBytesSizeSpec : Spec [i64, i64, i64] [i64] :=
  fun (n, p, ng, ()) m Q _ =>
    Q (BitVec.ofNat 64 (bwenProbBytesSize n.toNat p.toNat ng.toNat), ()) m

@[expose] public def bwenScCondBytesSizeSpec : Spec [i64, i64, i64] [i64] :=
  fun (n, b, flags, ()) m Q _ =>
    Q (BitVec.ofNat 64 (spc1CondBytesSize n.toNat b.toNat flags), ()) m

@[expose] public def bwenScValidateWeightsSpec : Spec [i64, i64, i64, f64] [.bool] :=
  fun (wPtr, n, flags, capRatio, ()) m Q _ =>
    (wPtr = 0#64 ∨ n = 0#64 ∨ bwenMaxDim < n.toNat → Q (false, ()) m) ∧
    (wPtr ≠ 0#64 → 1 ≤ n.toNat → n.toNat ≤ bwenMaxDim →
      ∃ (wws : List (BitVec 64)) (R : Mem 64 → Prop),
        (array64 wPtr wws ⋆ R) m ∧ wws.length = n.toNat ∧
        ∀ ok : Bool,
          (ok = true →
            (∀ i : Fin n.toNat, f64IsFinite (wws.getD i.val 0#64) = true) ∧
            WeightsCapValid (fun i : Fin n.toNat => f64ValRat (wws.getD i.val 0#64))
              (spcHasCheckCap flags) (f64ValRat capRatio)) →
          Q (ok, ()) m)

@[expose] public def bwenScCheckCholBandedSpec : Spec [i64, i64, i64, f64, i64] [.bool] :=
  fun (lPtr, mPtr, nAndB, tolChol, errPtr, ()) m Q _ =>
    let n := (nAndB &&& 0xFFFFFFFF#64).toNat
    let b := (nAndB >>> 32#64).toNat
    (lPtr = 0#64 ∨ mPtr = 0#64 ∨ errPtr = 0#64 ∨ n = 0 ∨ bwenMaxDim < n ∨
        spcMaxBw < b ∨ n ≤ b → Q (false, ()) m) ∧
    (lPtr ≠ 0#64 → mPtr ≠ 0#64 → errPtr ≠ 0#64 →
      1 ≤ n → n ≤ bwenMaxDim → b ≤ spcMaxBw → b < n →
      ∃ (lws mws : List (BitVec 64)) (err0 : BitVec 64) (R : Mem 64 → Prop),
        (cell64 errPtr err0 ⋆ array64 lPtr lws ⋆ array64 mPtr mws ⋆ R) m ∧
        lws.length = (b + 1) * n ∧ mws.length = (b + 1) * n ∧
        ∀ (ok : Bool) (err' : BitVec 64) (m' : Mem 64),
          (cell64 errPtr err' ⋆ array64 lPtr lws ⋆ array64 mPtr mws ⋆ R) m' →
          (ok = true →
            f64IsFinite tolChol = true ∧ 0 ≤ f64ValRat tolChol ∧
            f64IsFinite err' = true ∧ 0 ≤ f64ValRat err' ∧
            (∀ k : Fin ((b + 1) * n),
              f64IsFinite (lws.getD k.val 0#64) = true ∧
              f64IsFinite (mws.getD k.val 0#64) = true) ∧
            (∀ j : Fin n, 0 ≤ (decodeLowerBand n b lws).band 0 j.val) ∧
            frobSq (matSub (decodeLowerBand n b lws).gram (decodeSymBandMat n b mws)) ≤
              ratSq (f64ValRat err') ∧
            (0 < f64ValRat tolChol → f64ValRat err' ≤ f64ValRat tolChol)) →
          Q (ok, ()) m')

@[expose] public def bwenScApplyVecBandedSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (lPtr, wPtr, srcPtr, dstPtr, nAndB, errPairPtr, ()) m Q _ =>
    let n := (nAndB &&& 0xFFFFFFFF#64).toNat
    let b := (nAndB >>> 32#64).toNat
    (lPtr = 0#64 ∨ srcPtr = 0#64 ∨ dstPtr = 0#64 ∨ errPairPtr = 0#64 ∨
        n = 0 ∨ bwenMaxDim < n ∨ spcMaxBw < b ∨ n ≤ b → Q (false, ()) m) ∧
    (lPtr ≠ 0#64 → srcPtr ≠ 0#64 → dstPtr ≠ 0#64 → errPairPtr ≠ 0#64 →
      1 ≤ n → n ≤ bwenMaxDim → b ≤ spcMaxBw → b < n →
      ∃ (lws wws srcWs dstWs : List (BitVec 64)) (e0 e1 : BitVec 64) (R : Mem 64 → Prop),
        (array64 dstPtr dstWs ⋆ cell64 errPairPtr e0 ⋆ cell64 (errPairPtr + 8#64) e1 ⋆
          array64 lPtr lws ⋆ array64 srcPtr srcWs ⋆
          (if wPtr = 0#64 then emp else array64 wPtr wws) ⋆ R) m ∧
        lws.length = (b + 1) * n ∧ srcWs.length = n ∧ dstWs.length = n ∧
        (wPtr ≠ 0#64 → wws.length = n ∧
          ∀ i : Fin n, f64IsFinite (wws.getD i.val 0#64) = true) ∧
        (∀ k : Fin ((b + 1) * n), f64IsFinite (lws.getD k.val 0#64) = true) ∧
        ∀ (ok : Bool) (dstWs' : List (BitVec 64)) (e0' e1' : BitVec 64) (m' : Mem 64),
          dstWs'.length = n →
          (array64 dstPtr dstWs' ⋆ cell64 errPairPtr e0' ⋆ cell64 (errPairPtr + 8#64) e1' ⋆
            array64 lPtr lws ⋆ array64 srcPtr srcWs ⋆
            (if wPtr = 0#64 then emp else array64 wPtr wws) ⋆ R) m' →
          (ok = true →
            f64IsFinite e0 = true ∧ 0 ≤ f64ValRat e0 ∧
            f64IsFinite e1 = true ∧ 0 ≤ f64ValRat e1 ∧
            f64IsFinite e0' = true ∧ 0 ≤ f64ValRat e0' ∧
            f64IsFinite e1' = true ∧ f64ValRat e1 ≤ f64ValRat e1' ∧
            (∀ i : Fin n, f64IsFinite (srcWs.getD i.val 0#64) = true ∧
              f64IsFinite (dstWs'.getD i.val 0#64) = true) ∧
            let L := decodeLowerBand n b lws
            let w := decodeDiagWeights n (wPtr != 0#64) wws
            let sVec : RVec n := fun i => f64ValRat (srcWs.getD i.val 0#64)
            let dVec : RVec n := fun i => f64ValRat (dstWs'.getD i.val 0#64)
            let exVec : RVec n := L.applyLTDiag w sVec
            f64ValRat e0 + normSq (vecSub dVec exVec) ≤ f64ValRat e0' ∧
            (∀ i : Fin n, (dVec i - exVec i).abs ≤ f64ValRat e1')) →
          Q (ok, ()) m')

@[expose] public def bwenScValidateAndCopyTailSpec :
    Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, outPtr, n, p, ng, plen, ()) m Q _ =>
    (probPtr = 0#64 ∨ outPtr = 0#64 → Q (false, ()) m) ∧
    (probPtr ≠ 0#64 → outPtr ≠ 0#64 →
      1 ≤ n.toNat ∧ n.toNat ≤ bwenMaxDim ∧
      1 ≤ p.toNat ∧ p.toNat ≤ bwenMaxDim ∧ ng.toNat ≤ p.toNat ∧
      plen.toNat = bwenProbBytesSize n.toNat p.toNat ng.toNat ∧
      ∃ (pws ows : List (BitVec 64)) (R : Mem 64 → Prop),
        (array64 probPtr pws ⋆ array64 outPtr ows ⋆ R) m ∧
        pws.length * 8 = plen.toNat ∧ ows.length = pws.length ∧
        ∀ (ok : Bool) (ows' : List (BitVec 64)) (m' : Mem 64),
          ows'.length = pws.length →
          (array64 probPtr pws ⋆ array64 outPtr ows' ⋆ R) m' →
          (ok = true →
            let offLp := 8 + n.toNat * p.toNat + n.toNat
            let offLn := offLp + p.toNat
            let offRho := offLn + p.toNat
            let offLo := offRho + p.toNat
            let offHi := offLo + p.toNat
            let offGp := offHi + p.toNat
            let offGk := offGp + bwenAlign8 ((ng.toNat + 1) * 4) / 8
            let offGw := offGk + bwenAlign8 (ng.toNat * 4) / 8
            probNonnegVecOk pws p.toNat offLp = true ∧
            probNonnegVecOk pws p.toNat offLn = true ∧
            probNonnegVecOk pws p.toNat offRho = true ∧
            probBoxOk pws p.toNat offLo offHi = true ∧
            probGrpOk pws p.toNat ng.toNat offGp offGk offGw = true ∧
            ows'.take 8 = pws.take 8 ∧
            ows'.drop offLp = pws.drop offLp) →
          Q (ok, ()) m')

@[expose] public def bwenSpectralApplyBandedBytesSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, condPtr, clen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes condPtr cb ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ clen.toNat = cb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes condPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenSpectralApplyWitness pb cb wb') →
        Q (rc, ()) m'

/-! ## 3. Canonical Contracts for Part B (Zero-`malloc` C0 Builder Helper, `15` Fns) -/

@[expose] public def bwenScExpSpec : Spec [f64] [f64] :=
  fun (_, ()) m Q _ => ∀ r : BitVec 64, Q (r, ()) m

@[expose] public def bwenScSinCosSpec : Spec [f64, i64] [f64] :=
  fun (_, _, ()) m Q _ => ∀ r : BitVec 64, Q (r, ()) m

@[expose] public def bwenScSortF64Spec : Spec [i64, i64] [] :=
  fun (arrPtr, n, ()) m Q _ =>
    (arrPtr = 0#64 ∨ n.toNat ≤ 1 → Q () m) ∧
    (arrPtr ≠ 0#64 → 1 < n.toNat →
      n.toNat ≤ bwenMaxDim ∧
      ∃ (ws : List (BitVec 64)) (R : Mem 64 → Prop),
        (array64 arrPtr ws ⋆ R) m ∧ ws.length = n.toNat ∧
        ∀ (ws' : List (BitVec 64)) (m' : Mem 64),
          ws'.length = n.toNat → (array64 arrPtr ws' ⋆ R) m' → Q () m')

@[expose] public def bwenScMsSmoothKernelSpec : Spec [i64, i64, f64, i64, i64, i64] [.bool] :=
  fun (mW, _, _, _, outPtr, scrPtr, ()) m Q _ =>
    (outPtr = 0#64 ∨ scrPtr = 0#64 ∨ 32 < mW.toNat → Q (false, ()) m) ∧
    (outPtr ≠ 0#64 → scrPtr ≠ 0#64 → mW.toNat ≤ 32 →
      ∃ (ows sws : List (BitVec 64)) (R : Mem 64 → Prop),
        (array64 outPtr ows ⋆ array64 scrPtr sws ⋆ R) m ∧
        2 * mW.toNat + 1 ≤ ows.length ∧ 600 ≤ sws.length ∧
        ∀ (ok : Bool) (ows' sws' : List (BitVec 64)) (m' : Mem 64),
          ows'.length = ows.length → sws'.length = sws.length →
          (array64 outPtr ows' ⋆ array64 scrPtr sws' ⋆ R) m' → Q (ok, ()) m')

@[expose] public def bwenScMsDerivKernelsSpec : Spec [i64, f64, f64, i64, i64] [.bool] :=
  fun (mdm, _, _, outPtr, scrPtr, ()) m Q _ =>
    let mv := (mdm &&& 255#64).toNat
    (outPtr = 0#64 ∨ scrPtr = 0#64 ∨ mv = 0 ∨ 32 < mv → Q (false, ()) m) ∧
    (outPtr ≠ 0#64 → scrPtr ≠ 0#64 → 1 ≤ mv → mv ≤ 32 →
      ∃ (ows sws : List (BitVec 64)) (R : Mem 64 → Prop),
        (array64 outPtr ows ⋆ array64 scrPtr sws ⋆ R) m ∧
        3 * (2 * mv + 1) ≤ ows.length ∧ 1024 ≤ sws.length ∧
        ∀ (ok : Bool) (ows' sws' : List (BitVec 64)) (m' : Mem 64),
          ows'.length = ows.length → sws'.length = sws.length →
          (array64 outPtr ows' ⋆ array64 scrPtr sws' ⋆ R) m' → Q (ok, ()) m')

@[expose] public def bwenScBuildEdgeExtrapSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (gridPtr, n, mv, outPtr, scrPtr, ()) m Q _ =>
    (outPtr = 0#64 ∨ scrPtr = 0#64 ∨ n = 0#64 ∨ 32 < mv.toNat → Q (false, ()) m) ∧
    (outPtr ≠ 0#64 → scrPtr ≠ 0#64 → 1 ≤ n.toNat → mv.toNat ≤ 32 →
      n.toNat ≤ bwenMaxDim ∧
      ∃ (gws ows sws : List (BitVec 64)) (R : Mem 64 → Prop),
        (array64 outPtr ows ⋆ array64 scrPtr sws ⋆
          (if gridPtr = 0#64 then emp else array64 gridPtr gws) ⋆ R) m ∧
        (gridPtr ≠ 0#64 → gws.length = n.toNat) ∧
        2 * mv.toNat * min n.toNat (max (mv.toNat + 1) 2) ≤ ows.length ∧
        256 ≤ sws.length ∧
        ∀ (ok : Bool) (ows' sws' : List (BitVec 64)) (m' : Mem 64),
          ows'.length = ows.length → sws'.length = sws.length →
          (array64 outPtr ows' ⋆ array64 scrPtr sws' ⋆
            (if gridPtr = 0#64 then emp else array64 gridPtr gws) ⋆ R) m' →
          Q (ok, ()) m')

@[expose] public def bwenScComposeFilterSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (kerPtr, extPtr, n, mv, outPtr, ()) m Q _ =>
    (kerPtr = 0#64 ∨ outPtr = 0#64 ∨ n = 0#64 ∨ 32 < mv.toNat → Q (false, ()) m) ∧
    (kerPtr ≠ 0#64 → outPtr ≠ 0#64 → 1 ≤ n.toNat → mv.toNat ≤ 32 →
      n.toNat ≤ bwenMaxDim ∧
      ∃ (kws ews ows : List (BitVec 64)) (R : Mem 64 → Prop),
        (array64 outPtr ows ⋆ array64 kerPtr kws ⋆
          (if extPtr = 0#64 then emp else array64 extPtr ews) ⋆ R) m ∧
        2 * mv.toNat + 1 ≤ kws.length ∧
        (extPtr ≠ 0#64 → 2 * mv.toNat * min n.toNat (max (mv.toNat + 1) 2) ≤ ews.length) ∧
        n.toNat * (2 * mv.toNat + 1) ≤ ows.length ∧
        ∀ (ok : Bool) (ows' : List (BitVec 64)) (m' : Mem 64),
          ows'.length = ows.length →
          (array64 outPtr ows' ⋆ array64 kerPtr kws ⋆
            (if extPtr = 0#64 then emp else array64 extPtr ews) ⋆ R) m' →
          Q (ok, ()) m')

@[expose] public def bwenScColoredVarBandedSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (fPtr, sigPtr, rnPtr, nAndM, vPtr, tmpPtr, ()) m Q _ =>
    let n := (nAndM &&& 0xFFFFFFFF#64).toNat
    let mv := (nAndM >>> 32#64).toNat
    (fPtr = 0#64 ∨ sigPtr = 0#64 ∨ rnPtr = 0#64 ∨ vPtr = 0#64 ∨ tmpPtr = 0#64 ∨
        n = 0 ∨ 32 < mv → Q (false, ()) m) ∧
    (fPtr ≠ 0#64 → sigPtr ≠ 0#64 → rnPtr ≠ 0#64 → vPtr ≠ 0#64 → tmpPtr ≠ 0#64 →
      1 ≤ n → mv ≤ 32 →
      n ≤ bwenMaxDim ∧
      ∃ (fws sws rws vws tws : List (BitVec 64)) (R : Mem 64 → Prop),
        (array64 vPtr vws ⋆ array64 tmpPtr tws ⋆ array64 fPtr fws ⋆
          array64 sigPtr sws ⋆ array64 rnPtr rws ⋆ R) m ∧
        n * (2 * mv + 1) ≤ fws.length ∧ n ≤ sws.length ∧ n ≤ rws.length ∧
        n ≤ vws.length ∧ 2 * mv + 1 ≤ tws.length ∧
        ∀ (ok : Bool) (vws' tws' : List (BitVec 64)) (m' : Mem 64),
          vws'.length = vws.length → tws'.length = tws.length →
          (array64 vPtr vws' ⋆ array64 tmpPtr tws' ⋆ array64 fPtr fws ⋆
            array64 sigPtr sws ⋆ array64 rnPtr rws ⋆ R) m' →
          Q (ok, ()) m')

@[expose] public def bwenScArLevinsonDurbinSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (rnPtr, q, aPtr, ivPtr, ()) m Q _ =>
    (rnPtr = 0#64 ∨ aPtr = 0#64 ∨ ivPtr = 0#64 ∨ 8 < q.toNat → Q (false, ()) m) ∧
    (rnPtr ≠ 0#64 → aPtr ≠ 0#64 → ivPtr ≠ 0#64 → q.toNat ≤ 8 →
      ∃ (rws aws ivws : List (BitVec 64)) (R : Mem 64 → Prop),
        (array64 aPtr aws ⋆ array64 ivPtr ivws ⋆ array64 rnPtr rws ⋆ R) m ∧
        q.toNat + 1 ≤ rws.length ∧ (q.toNat + 1) * 8 ≤ aws.length ∧ q.toNat + 1 ≤ ivws.length ∧
        ∀ (ok : Bool) (aws' ivws' : List (BitVec 64)) (m' : Mem 64),
          aws'.length = aws.length → ivws'.length = ivws.length →
          (array64 aPtr aws' ⋆ array64 ivPtr ivws' ⋆ array64 rnPtr rws ⋆ R) m' →
          Q (ok, ()) m')

@[expose] public def bwenScCapSigmaAndSpikesSpec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (yPtr, sigPtr, nFlags, _, outPtr, scrPtr, ()) m Q _ =>
    let n := (nFlags &&& 0xFFFFFFFF#64).toNat
    (yPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64 ∨ n = 0 ∨ bwenMaxDim < n → Q (false, ()) m) ∧
    (yPtr ≠ 0#64 → outPtr ≠ 0#64 → scrPtr ≠ 0#64 → 1 ≤ n → n ≤ bwenMaxDim →
      ∃ (yws sigWs ows sws : List (BitVec 64)) (R : Mem 64 → Prop),
        (array64 outPtr ows ⋆ array64 scrPtr sws ⋆ array64 yPtr yws ⋆
          (if sigPtr = 0#64 then emp else array64 sigPtr sigWs) ⋆ R) m ∧
        n ≤ yws.length ∧ (sigPtr ≠ 0#64 → n ≤ sigWs.length) ∧
        2 * n ≤ ows.length ∧ 3 * n ≤ sws.length ∧
        ∀ (ok : Bool) (ows' sws' : List (BitVec 64)) (m' : Mem 64),
          ows'.length = ows.length → sws'.length = sws.length →
          (array64 outPtr ows' ⋆ array64 scrPtr sws' ⋆ array64 yPtr yws ⋆
            (if sigPtr = 0#64 then emp else array64 sigPtr sigWs) ⋆ R) m' →
          Q (ok, ()) m')

@[expose] public def bwenScFormNormalAndCholSpec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (fPtr, wPtr, nmn, _, mPtr, lPtr, ()) m Q _ =>
    let n := (nmn &&& 0xFFFFFFFF#64).toNat
    let mv := ((nmn >>> 32#64) &&& 255#64).toNat
    let nblk := ((nmn >>> 40#64) &&& 255#64).toNat
    (fPtr = 0#64 ∨ wPtr = 0#64 ∨ mPtr = 0#64 ∨ lPtr = 0#64 ∨
        n = 0 ∨ bwenMaxDim < n ∨ 32 < mv ∨ nblk = 0 ∨ 3 < nblk → Q (false, ()) m) ∧
    (fPtr ≠ 0#64 → wPtr ≠ 0#64 → mPtr ≠ 0#64 → lPtr ≠ 0#64 →
      1 ≤ n → n ≤ bwenMaxDim → mv ≤ 32 → 1 ≤ nblk → nblk ≤ 3 →
      let b := min (n - 1) (2 * mv)
      ∃ (fws wws mws lws : List (BitVec 64)) (R : Mem 64 → Prop),
        (array64 mPtr mws ⋆ array64 lPtr lws ⋆ array64 fPtr fws ⋆ array64 wPtr wws ⋆ R) m ∧
        nblk * (n * (2 * mv + 1)) ≤ fws.length ∧ nblk * n ≤ wws.length ∧
        (b + 1) * n ≤ mws.length ∧ (b + 1) * n ≤ lws.length ∧
        ∀ (ok : Bool) (mws' lws' : List (BitVec 64)) (m' : Mem 64),
          mws'.length = mws.length → lws'.length = lws.length →
          (array64 mPtr mws' ⋆ array64 lPtr lws' ⋆ array64 fPtr fws ⋆ array64 wPtr wws ⋆ R) m' →
          Q (ok, ()) m')

@[expose] public def bwenScSharpAndPsdSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (xPtr, n, p, sxPtr, ()) m Q _ =>
    (xPtr = 0#64 ∨ sxPtr = 0#64 ∨ n = 0#64 ∨ p = 0#64 → Q (0#64, ()) m) ∧
    (xPtr ≠ 0#64 → sxPtr ≠ 0#64 → 1 ≤ n.toNat → 1 ≤ p.toNat →
      n.toNat ≤ bwenMaxDim ∧ p.toNat ≤ bwenMaxDim ∧
      ∃ (xws sxws : List (BitVec 64)) (R : Mem 64 → Prop),
        (array64 sxPtr sxws ⋆ array64 xPtr xws ⋆ R) m ∧
        n.toNat * p.toNat ≤ xws.length ∧ 32 ≤ sxws.length ∧
        ∀ (rc : BitVec 64) (sxws' : List (BitVec 64)) (m' : Mem 64),
          sxws'.length = sxws.length →
          (array64 sxPtr sxws' ⋆ array64 xPtr xws ⋆ R) m' → Q (rc, ()) m')

@[expose] public def bwenScDarkCovSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (darkPtr, n, nDark, _, sigPtr, rnPtr, ()) m Q _ =>
    (darkPtr = 0#64 ∨ sigPtr = 0#64 ∨ rnPtr = 0#64 ∨ n = 0#64 ∨ nDark.toNat < 2 → Q () m) ∧
    (darkPtr ≠ 0#64 → sigPtr ≠ 0#64 → rnPtr ≠ 0#64 →
      1 ≤ n.toNat → 2 ≤ nDark.toNat →
      n.toNat ≤ bwenMaxDim ∧ nDark.toNat ≤ 65535 ∧
      ∃ (dws sws rws : List (BitVec 64)) (R : Mem 64 → Prop),
        (array64 sigPtr sws ⋆ array64 rnPtr rws ⋆ array64 darkPtr dws ⋆ R) m ∧
        n.toNat * nDark.toNat ≤ dws.length ∧ n.toNat ≤ sws.length ∧ n.toNat ≤ rws.length ∧
        ∀ (sws' rws' : List (BitVec 64)) (m' : Mem 64),
          sws'.length = sws.length → rws'.length = rws.length →
          (array64 sigPtr sws' ⋆ array64 rnPtr rws' ⋆ array64 darkPtr dws ⋆ R) m' → Q () m')

/-- Memory-safety spec for `bwen_spectral_build_banded_L`: preserves read-only `prob_buf` &
`cfg_buf`, mutates only `spc1_out`, `spc1_len_out`, and `scr` cleanly within their validated bounds,
and returns `true` only with a valid byte-length in `spc1_len_out`! -/
@[expose] public def bwenSpectralBuildBandedLSpec :
    Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, cfgPtr, spc1Ptr, spc1LenPtr, scrPtr, scrCap, ()) m Q _ =>
    (probPtr = 0#64 ∨ cfgPtr = 0#64 ∨ spc1Ptr = 0#64 ∨ spc1LenPtr = 0#64 ∨ scrPtr = 0#64 →
      Q (false, ()) m) ∧
    (probPtr ≠ 0#64 → cfgPtr ≠ 0#64 → spc1Ptr ≠ 0#64 → spc1LenPtr ≠ 0#64 → scrPtr ≠ 0#64 →
      ∃ (pws cws spc1Ws scrWs : List (BitVec 64)) (len0 : BitVec 64) (R : Mem 64 → Prop),
        (array64 probPtr pws ⋆ array64 cfgPtr cws ⋆ cell64 spc1LenPtr len0 ⋆
          array64 spc1Ptr spc1Ws ⋆ array64 scrPtr scrWs ⋆ R) m ∧
        8 ≤ pws.length ∧ 8 ≤ cws.length ∧ scrWs.length = scrCap.toNat ∧
        (let n := (pws.getD 2 0#64).toNat
         let p := (pws.getD 3 0#64).toNat
         let mflags := cws.getD 2 0#64
         let mdq := cws.getD 3 0#64
         let mv := (mdq &&& 255#64).toNat
         let nDark := ((mdq >>> 24#64) &&& 65535#64).toNat
         let rLen := ((mdq >>> 40#64) &&& 65535#64).toNat
         let mCap := if mv = 0 then min (if n > 1 then n - 1 else 0) 8
                     else min (if n > 1 then n - 1 else 0) mv
         let bMax := min spcMaxBw (2 * mCap + 16)
         1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ bwenMaxDim ∧
         8 + n * p + n ≤ pws.length ∧
         8 + (if (mflags &&& 16#64) != 0#64 then n else 0) +
             (if (mflags &&& 32#64) != 0#64 then rLen else 0) +
             (if (mflags &&& 64#64) != 0#64 then n * nDark else 0) +
             (if (mflags &&& 1024#64) != 0#64 then n else 0) ≤ cws.length ∧
         scSpc1MaxBytes n bMax ≤ spc1Ws.length * 8) ∧
        ∀ (ok : Bool) (len' : BitVec 64) (spc1Ws' scrWs' : List (BitVec 64)) (m' : Mem 64),
          spc1Ws'.length = spc1Ws.length → scrWs'.length = scrWs.length →
          (array64 probPtr pws ⋆ array64 cfgPtr cws ⋆ cell64 spc1LenPtr len' ⋆
            array64 spc1Ptr spc1Ws' ⋆ array64 scrPtr scrWs' ⋆ R) m' →
          Q (ok, ()) m')

@[expose] public def bwenSpectralCondApplyBytesSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes cfgPtr cb ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ clen.toNat = cb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes cfgPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenSpectralCondWitness pb wb') →
        Q (rc, ()) m'

/-! ## 4. Canonical Segment Lists, Environment, & `O(1)` Capability Extractors -/

@[expose] public def spectralCondFns : List Fn :=
  [bwen_sc_prob_bytes_size, bwen_sc_cond_bytes_size, bwen_sc_validate_weights,
   bwen_sc_check_chol_banded, bwen_sc_apply_vec_banded, bwen_sc_validate_and_copy_tail,
   bwen_spectral_apply_banded_bytes,
   bwen_sc_exp, bwen_sc_sin_cos, bwen_sc_sort_f64,
   bwen_sc_ms_smooth_kernel, bwen_sc_ms_deriv_kernels, bwen_sc_build_edge_extrap,
   bwen_sc_compose_filter, bwen_sc_colored_var_banded, bwen_sc_ar_levinson_durbin,
   bwen_sc_cap_sigma_and_spikes, bwen_sc_form_normal_and_chol, bwen_sc_sharp_and_psd,
   bwen_sc_dark_cov, bwen_spectral_build_banded_L, bwen_spectral_cond_apply_bytes]

@[expose] public def spectralCondSpecs : List SpecEntry :=
  [⟨"bwen_sc_prob_bytes_size", [i64, i64, i64], [i64], bwenScProbBytesSizeSpec, true⟩,
   ⟨"bwen_sc_cond_bytes_size", [i64, i64, i64], [i64], bwenScCondBytesSizeSpec, true⟩,
   ⟨"bwen_sc_validate_weights", [i64, i64, i64, f64], [.bool], bwenScValidateWeightsSpec, true⟩,
   ⟨"bwen_sc_check_chol_banded", [i64, i64, i64, f64, i64], [.bool],
     bwenScCheckCholBandedSpec, true⟩,
   ⟨"bwen_sc_apply_vec_banded", [i64, i64, i64, i64, i64, i64], [.bool],
     bwenScApplyVecBandedSpec, true⟩,
   ⟨"bwen_sc_validate_and_copy_tail", [i64, i64, i64, i64, i64, i64], [.bool],
     bwenScValidateAndCopyTailSpec, true⟩,
   ⟨"bwen_spectral_apply_banded_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenSpectralApplyBandedBytesSpec, true⟩,
   ⟨"bwen_sc_exp", [f64], [f64], bwenScExpSpec, true⟩,
   ⟨"bwen_sc_sin_cos", [f64, i64], [f64], bwenScSinCosSpec, true⟩,
   ⟨"bwen_sc_sort_f64", [i64, i64], [], bwenScSortF64Spec, true⟩,
   ⟨"bwen_sc_ms_smooth_kernel", [i64, i64, f64, i64, i64, i64], [.bool],
     bwenScMsSmoothKernelSpec, true⟩,
   ⟨"bwen_sc_ms_deriv_kernels", [i64, f64, f64, i64, i64], [.bool],
     bwenScMsDerivKernelsSpec, true⟩,
   ⟨"bwen_sc_build_edge_extrap", [i64, i64, i64, i64, i64], [.bool],
     bwenScBuildEdgeExtrapSpec, true⟩,
   ⟨"bwen_sc_compose_filter", [i64, i64, i64, i64, i64], [.bool],
     bwenScComposeFilterSpec, true⟩,
   ⟨"bwen_sc_colored_var_banded", [i64, i64, i64, i64, i64, i64], [.bool],
     bwenScColoredVarBandedSpec, true⟩,
   ⟨"bwen_sc_ar_levinson_durbin", [i64, i64, i64, i64], [.bool],
     bwenScArLevinsonDurbinSpec, true⟩,
   ⟨"bwen_sc_cap_sigma_and_spikes", [i64, i64, i64, f64, i64, i64], [.bool],
     bwenScCapSigmaAndSpikesSpec, true⟩,
   ⟨"bwen_sc_form_normal_and_chol", [i64, i64, i64, f64, i64, i64], [.bool],
     bwenScFormNormalAndCholSpec, true⟩,
   ⟨"bwen_sc_sharp_and_psd", [i64, i64, i64, i64], [i64], bwenScSharpAndPsdSpec, true⟩,
   ⟨"bwen_sc_dark_cov", [i64, i64, i64, i64, i64, i64], [], bwenScDarkCovSpec, true⟩,
   ⟨"bwen_spectral_build_banded_L", [i64, i64, i64, i64, i64, i64], [.bool],
     bwenSpectralBuildBandedLSpec, true⟩,
   ⟨"bwen_spectral_cond_apply_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenSpectralCondApplyBytesSpec, true⟩]

@[expose] public def bwenSpectralCondSpecs : List SpecEntry :=
  iv64Specs ++ spectralCondSpecs

@[expose] public def bwenSpectralCondEnv : Env :=
  Env.ofTable bwenSpectralCondSpecs

public theorem spectralCondSpecs_sigs :
    spectralCondSpecs.map SpecEntry.sig = spectralCondFns.map Fn.sig := rfl

public theorem bwenSpectralCondFns_eq :
    Src.Spectral.bwenSpectralCondMod.fns = iv64Fns ++ spectralCondFns := by
  c0_kernel_rfl

public theorem bwenSpectralCondSpecs_sigs :
    bwenSpectralCondSpecs.map SpecEntry.sig =
      Src.Spectral.bwenSpectralCondMod.fns.map Fn.sig := by
  rw [bwenSpectralCondFns_eq]
  simp only [bwenSpectralCondSpecs, List.map_append, iv64Specs_sigs, spectralCondSpecs_sigs]

public theorem bwenSpectralCondSpecs_names :
    bwenSpectralCondSpecs.map SpecEntry.name =
      Src.Spectral.bwenSpectralCondMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenSpectralCondSpecs_sigs

public theorem bwenSpectralCondMod_checkAcyclicTrie :
    Src.Spectral.bwenSpectralCondMod.checkAcyclicTrie = true := by
  t_kernel_rfl

public theorem bwenSpectralCondMod_allWf :
    AllFns Fn.Wf Src.Spectral.bwenSpectralCondMod.fns :=
  allFns_of_mem Src.Spectral.fns_wf

public theorem bwenSpectralCondSpecs_nodup :
    (bwenSpectralCondSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenSpectralCondMod_checkAcyclicTrie bwenSpectralCondSpecs_names

public theorem bwenSpectralCondEnv_sat :
    bwenSpectralCondEnv.Sat bwenSpectralCondSpecs :=
  Env.Sat.ofTable bwenSpectralCondSpecs_nodup (fun _ h => h)

public theorem bwenSpectralCondEnv_has_apply_banded :
    bwenSpectralCondEnv.Has "bwen_spectral_apply_banded_bytes"
      bwenSpectralApplyBandedBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_spectral_apply_banded_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenSpectralApplyBandedBytesSpec, true⟩)
    bwenSpectralCondEnv_sat (by simp [bwenSpectralCondSpecs, spectralCondSpecs]) (by xfree)

public theorem bwenSpectralCondEnv_has_cond_apply :
    bwenSpectralCondEnv.Has "bwen_spectral_cond_apply_bytes"
      bwenSpectralCondApplyBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_spectral_cond_apply_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenSpectralCondApplyBytesSpec, true⟩)
    bwenSpectralCondEnv_sat (by simp [bwenSpectralCondSpecs, spectralCondSpecs]) (by xfree)

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
