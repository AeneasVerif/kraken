/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Spectral.VarProShift
public import LeanQbe.T.Examples.NumOpt.Src.Spectral.VarProShift
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.VarProShift.Specs`: Canonical Specs for `SHF1` (`21` Fns)

Hosts:
1. `BwenVarProShiftWitness`: non-vacuous standalone byte-level witness tying input `BWN1` `P`
   (standalone `∃ P, decodeProbWords pws = some P`), 32-byte `SHF1` certificate `(mode, delta_hat,
   delta_max)`, 64-byte certified output header, and emitted `BWN1` `P_shifted`
   (`P_shifted.X = P.X`, `SameRegAndBox P P_shifted`, `‖y_out - T_{-δ} y‖₂² ≤ err2_hi`,
   `‖y_out - T_{-δ} y‖_∞ ≤ max_err_hi`).
2. Negative non-vacuity theorems (`varpro_shift_empty_prob_impossible`,
   `varpro_shift_empty_out_impossible`).
3. Canonical `Spec` definitions for all `3` C0 functions on top of `iv64Specs` (`21` total),
   plus `bwenVarProShiftEnv`, `checkAcyclicTrie`, `allWf`, and `O(1)` capability extractors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.VarProShift
open LeanQbe.T.Examples.NumOpt.Src.Spectral.VarProShift
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs

public section

/-! ## 1. Byte-Level Certified Witness & Negative Non-Vacuity Theorems -/

/-- Exact byte-level mathematical certificate produced by `bwen_varpro_shift_apply_bytes`
on return code `1#64`:
- Standalone `∃ P, decodeProbWords pws = some P` (zero vacuous `∀ P` hypotheses!), `2 ≤ P.n`,
- `sb` decodes to a valid 32-byte `SHF1` certificate (`magic = "SHF1"`, `ver = 1`, `mode ∈ {0, 1}`,
  finite `delta_hat, delta_max`, `0 ≤ delta_max ≤ 4`, `|delta_hat| ≤ delta_max`),
- `wb'.take 64` decodes to the certified 64-byte output header `(1, err2_hi, max_err_hi, delta_hat,
  mode, P.n, P.p, pb.length)` with finite non-negative error bounds,
- `(wb'.drop 64).take pb.length` decodes to a valid `BWN1` `P_shifted` with `P_shifted.n = P.n`,
  `SameRegAndBox P P_shifted`, `P_shifted.X = P.X`, and exact shift perturbation bounds
  `‖y_out - T_{-delta_hat} y‖₂² ≤ err2_hi` and `‖y_out - T_{-delta_hat} y‖_∞ ≤ max_err_hi`! -/
@[expose] public def BwenVarProShiftWitness (pb sb wb' : List UInt8) : Prop :=
  ∃ (pws sws ows outPws : List (BitVec 64)) (P Psh : UnifiedProb)
    (hN : Psh.n = P.n) (hsame : SameRegAndBox P Psh)
    (mode : ShiftMode) (deltaHatBit deltaMaxBit err2HiBit maxErrHiBit : BitVec 64),
    bytes64 pws = pb ∧
    bytes64 sws = sb ∧
    bytes64 ows = wb'.take shf1OutHdrBytes ∧
    bytes64 outPws = (wb'.drop shf1OutHdrBytes).take pb.length ∧
    shf1OutHdrBytes + pb.length ≤ wb'.length ∧
    decodeProbWords pws = some P ∧
    decodeProbWords outPws = some Psh ∧
    2 ≤ P.n ∧
    (∀ (i : Fin P.n) (j : Fin P.p),
      Psh.X ⟨i.val, by omega⟩ ⟨j.val, by have := hsame.hp; omega⟩ = P.X i j) ∧
    sws.length = 4 ∧
    sws.getD 0 0#64 = shf1WireMagic ∧
    (sws.getD 1 0#64 &&& 0xFFFFFFFF#64) = shf1WireVersion ∧
    decodeShiftMode (sws.getD 1 0#64 >>> 32#64).toNat = some mode ∧
    sws.getD 2 0#64 = deltaHatBit ∧
    sws.getD 3 0#64 = deltaMaxBit ∧
    f64IsFinite deltaHatBit = true ∧
    f64IsFinite deltaMaxBit = true ∧
    0 ≤ f64ValRat deltaMaxBit ∧
    f64ValRat deltaMaxBit ≤ shf1MaxDelta ∧
    (f64ValRat deltaHatBit).abs ≤ f64ValRat deltaMaxBit ∧
    ows.length = 8 ∧
    ows.getD 0 0#64 = 1#64 ∧
    ows.getD 1 0#64 = err2HiBit ∧
    ows.getD 2 0#64 = maxErrHiBit ∧
    ows.getD 3 0#64 = deltaHatBit ∧
    ows.getD 4 0#64 = BitVec.ofNat 64 (shiftModeToNat mode) ∧
    ows.getD 5 0#64 = BitVec.ofNat 64 P.n ∧
    ows.getD 6 0#64 = BitVec.ofNat 64 P.p ∧
    ows.getD 7 0#64 = BitVec.ofNat 64 pb.length ∧
    f64IsFinite err2HiBit = true ∧ 0 ≤ f64ValRat err2HiBit ∧
    f64IsFinite maxErrHiBit = true ∧ 0 ≤ f64ValRat maxErrHiBit ∧
    let ySh : RVec P.n := fun i => Psh.y ⟨i.val, by omega⟩
    let yExact : RVec P.n := shiftOpVec mode P.n (-f64ValRat deltaHatBit) P.y
    normSq (vecSub ySh yExact) ≤ f64ValRat err2HiBit ∧
    (∀ i : Fin P.n, (ySh i - yExact i).abs ≤ f64ValRat maxErrHiBit)

/-- Negative non-vacuity check 1: empty `prob_buf` can NEVER satisfy `BwenVarProShiftWitness`. -/
public theorem varpro_shift_empty_prob_impossible (sb wb' : List UInt8) :
    ¬ BwenVarProShiftWitness [] sb wb' := by
  intro ⟨pws, _, _, _, P, _, _, _, _, _, _, _, _, hp, _, _, _, _, hdec, _⟩
  cases pws with
  | nil => simp [decodeProbWords] at hdec
  | cons w ws =>
    have hlen : (bytes64 (w :: ws)).length = 8 * (w :: ws).length := bytes64_length _
    rw [hp] at hlen
    simp at hlen

/-- Negative non-vacuity check 2: empty output buffer can NEVER satisfy `BwenVarProShiftWitness`. -/
public theorem varpro_shift_empty_out_impossible (pb sb : List UInt8) :
    ¬ BwenVarProShiftWitness pb sb [] := by
  intro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlen, _⟩
  simp [shf1OutHdrBytes] at hlen

/-! ## 2. Canonical Contracts for `bwen_varpro_shift_apply.h` (`3` Functions) -/

@[expose] public def bwenShfWeightsSpec : Spec [f64, i64, i64, i64] [.bool] :=
  fun (fBit, modeBit, wLoPtr, wHiPtr, ()) m Q _ =>
    (wLoPtr = 0#64 ∨ wHiPtr = 0#64 ∨ 1 < modeBit.toNat → Q (false, ()) m) ∧
    (wLoPtr ≠ 0#64 → wHiPtr ≠ 0#64 → modeBit.toNat ≤ 1 →
      ∃ (wLo0 wHi0 : List (BitVec 64)) (R : Mem 64 → Prop),
        (array64 wLoPtr wLo0 ⋆ array64 wHiPtr wHi0 ⋆ R) m ∧
        wLo0.length = 4 ∧ wHi0.length = 4 ∧
        ∀ (ok : Bool) (wLo' wHi' : List (BitVec 64)) (m' : Mem 64),
          wLo'.length = 4 → wHi'.length = 4 →
          (array64 wLoPtr wLo' ⋆ array64 wHiPtr wHi' ⋆ R) m' →
          (ok = true →
            f64IsFinite fBit = true ∧
            0 ≤ f64ValRat fBit ∧ f64ValRat fBit < 1 ∧
            ∃ mode : ShiftMode,
              decodeShiftMode modeBit.toNat = some mode ∧
              ∀ t : Fin 4,
                let wl := wLo'.getD t.val 0#64
                let wh := wHi'.getD t.val 0#64
                f64IsFinite wl = true ∧ f64IsFinite wh = true ∧
                f64ValRat wl ≤ shfWeights mode (f64ValRat fBit) t ∧
                shfWeights mode (f64ValRat fBit) t ≤ f64ValRat wh) →
          Q (ok, ()) m')

@[expose] public def bwenShfApplyVecSpec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (yInPtr, yOutPtr, nBit, deltaBit, modeBit, errPtr, ()) m Q _ =>
    (yInPtr = 0#64 ∨ yOutPtr = 0#64 ∨ errPtr = 0#64 ∨
        nBit.toNat < 2 ∨ bwenMaxDim < nBit.toNat ∨ 1 < modeBit.toNat →
      Q (false, ()) m) ∧
    (yInPtr ≠ 0#64 → yOutPtr ≠ 0#64 → errPtr ≠ 0#64 →
      2 ≤ nBit.toNat → nBit.toNat ≤ bwenMaxDim → modeBit.toNat ≤ 1 →
      ∃ (yInWs yOutWs errWs : List (BitVec 64)) (R : Mem 64 → Prop),
        (array64 yOutPtr yOutWs ⋆ array64 errPtr errWs ⋆ array64 yInPtr yInWs ⋆ R) m ∧
        yInWs.length = nBit.toNat ∧ yOutWs.length = nBit.toNat ∧ errWs.length = 10 ∧
        ∀ (ok : Bool) (yOutWs' errWs' : List (BitVec 64)) (m' : Mem 64),
          yOutWs'.length = nBit.toNat → errWs'.length = 10 →
          (array64 yOutPtr yOutWs' ⋆ array64 errPtr errWs' ⋆ array64 yInPtr yInWs ⋆ R) m' →
          (ok = true →
            f64IsFinite deltaBit = true ∧
            (f64ValRat deltaBit).abs ≤ shf1MaxDelta ∧
            ∃ mode : ShiftMode,
              decodeShiftMode modeBit.toNat = some mode ∧
              (∀ i : Fin nBit.toNat,
                f64IsFinite (yInWs.getD i.val 0#64) = true ∧
                f64IsFinite (yOutWs'.getD i.val 0#64) = true) ∧
              let err2Bit := errWs'.getD 0 0#64
              let maxErrBit := errWs'.getD 1 0#64
              let yInVec : RVec nBit.toNat := fun i => f64ValRat (yInWs.getD i.val 0#64)
              let yOutVec : RVec nBit.toNat := fun i => f64ValRat (yOutWs'.getD i.val 0#64)
              let yExact : RVec nBit.toNat :=
                shiftOpVec mode nBit.toNat (-f64ValRat deltaBit) yInVec
              f64IsFinite err2Bit = true ∧ 0 ≤ f64ValRat err2Bit ∧
              f64IsFinite maxErrBit = true ∧ 0 ≤ f64ValRat maxErrBit ∧
              normSq (vecSub yOutVec yExact) ≤ f64ValRat err2Bit ∧
              (∀ i : Fin nBit.toNat, (yOutVec i - yExact i).abs ≤ f64ValRat maxErrBit)) →
          Q (ok, ()) m')

@[expose] public def bwenVarProShiftApplyBytesSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, shfPtr, slen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb sb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ slen.toNat = sb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ sb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenVarProShiftWitness pb sb wb') →
        Q (rc, ()) m'

/-! ## 3. Canonical Segment Lists, Environment, & `O(1)` Capability Extractors -/

@[expose] public def varProShiftFns : List Fn :=
  [bwen_shf_weights, bwen_shf_apply_vec, bwen_varpro_shift_apply_bytes]

@[expose] public def varProShiftSpecs : List SpecEntry :=
  [⟨"bwen_shf_weights", [f64, i64, i64, i64], [.bool], bwenShfWeightsSpec, true⟩,
   ⟨"bwen_shf_apply_vec", [i64, i64, i64, f64, i64, i64], [.bool], bwenShfApplyVecSpec, true⟩,
   ⟨"bwen_varpro_shift_apply_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenVarProShiftApplyBytesSpec, true⟩]

@[expose] public def bwenVarProShiftSpecs : List SpecEntry :=
  iv64Specs ++ varProShiftSpecs

@[expose] public def bwenVarProShiftEnv : Env :=
  Env.ofTable bwenVarProShiftSpecs

public theorem varProShiftSpecs_sigs :
    varProShiftSpecs.map SpecEntry.sig = varProShiftFns.map Fn.sig := rfl

public theorem bwenVarProShiftFns_eq :
    Src.Spectral.VarProShift.bwenVarProShiftMod.fns = iv64Fns ++ varProShiftFns := by
  c0_kernel_rfl

public theorem bwenVarProShiftSpecs_sigs :
    bwenVarProShiftSpecs.map SpecEntry.sig =
      Src.Spectral.VarProShift.bwenVarProShiftMod.fns.map Fn.sig := by
  rw [bwenVarProShiftFns_eq]
  simp only [bwenVarProShiftSpecs, List.map_append, iv64Specs_sigs, varProShiftSpecs_sigs]

public theorem bwenVarProShiftSpecs_names :
    bwenVarProShiftSpecs.map SpecEntry.name =
      Src.Spectral.VarProShift.bwenVarProShiftMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenVarProShiftSpecs_sigs

public theorem bwenVarProShiftMod_checkAcyclicTrie :
    Src.Spectral.VarProShift.bwenVarProShiftMod.checkAcyclicTrie = true := by
  t_kernel_rfl

public theorem bwenVarProShiftMod_allWf :
    AllFns Fn.Wf Src.Spectral.VarProShift.bwenVarProShiftMod.fns :=
  allFns_of_mem Src.Spectral.VarProShift.fns_wf

public theorem bwenVarProShiftSpecs_nodup :
    (bwenVarProShiftSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenVarProShiftMod_checkAcyclicTrie bwenVarProShiftSpecs_names

public theorem bwenVarProShiftEnv_sat :
    bwenVarProShiftEnv.Sat bwenVarProShiftSpecs :=
  Env.Sat.ofTable bwenVarProShiftSpecs_nodup (fun _ h => h)

public theorem bwenVarProShiftEnv_has_apply_bytes :
    bwenVarProShiftEnv.Has "bwen_varpro_shift_apply_bytes"
      bwenVarProShiftApplyBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_varpro_shift_apply_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenVarProShiftApplyBytesSpec, true⟩)
    bwenVarProShiftEnv_sat (by simp [bwenVarProShiftSpecs, varProShiftSpecs]) (by xfree)

#assert_std3 varpro_shift_empty_prob_impossible
#assert_std3 varpro_shift_empty_out_impossible

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs
