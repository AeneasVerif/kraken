/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.ArenaInit`: WP Proofs for Arena Parser & State Initializer (`<= std3`)

Verifies the arena-safe helper functions added to `bwen_verified_solver.h`:
1. `bwen_vsolv_parse_prob_arena_wp`: zero-copy `BWN1` parser skipping pointer `NULL`/alignment
   checks (`bufPtr` may be any non-wrapping address, including `0#64` or odd addresses).
2. `bwen_vsolv_init_state_arena_wp`: `BwenVsolvState` initializer skipping `workPtr` `NULL`/
   alignment checks (checks only `probPtr ≠ 0`, `stPtr ≠ 0`, `(wlen &&& 7) = 0`, and capacity).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.ArenaInit

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers -/

private theorem bytes64_inj {xs ys : List (BitVec 64)}
    (h : bytes64 xs = bytes64 ys) : xs = ys :=
  bytesOf64_inj (by rw [bytesOf_i64_eq_bytes64, bytesOf_i64_eq_bytes64, h])

private theorem list_take8_eq (ws : List (BitVec 64)) (h : 8 ≤ ws.length) :
    ws.take 8 = [ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
                 ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | ⟨w6, _ | ⟨w7, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

private theorem decodeProbWords_some_hdr {pws : List (BitVec 64)} {P : UnifiedProb}
    (h : decodeProbWords pws = some P) :
    8 ≤ pws.length ∧
    pws.getD 0 0#64 = bwenWireMagic ∧
    pws.getD 1 0#64 = bwenWireVersion ∧
    pws.getD 5 0#64 = 0#64 ∧
    1 ≤ (pws.getD 2 0#64).toNat ∧ (pws.getD 2 0#64).toNat ≤ bwenMaxDim ∧
    1 ≤ (pws.getD 3 0#64).toNat ∧ (pws.getD 3 0#64).toNat ≤ bwenMaxDim ∧
    (pws.getD 4 0#64).toNat ≤ (pws.getD 3 0#64).toNat ∧
    bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
      (pws.getD 4 0#64).toNat ≠ 0 ∧
    (pws.getD 7 0#64).toNat =
      bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 4 0#64).toNat ∧
    pws.length * 8 =
      bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 4 0#64).toNat := by
  unfold decodeProbWords at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hge hhdr
      exact ⟨by omega, hhdr⟩
    · cases h

private theorem valid_dims_of_bwenProbBytesSize_ne_zero {n p ng : Nat}
    (h : bwenProbBytesSize n p ng ≠ 0) :
    1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ bwenMaxDim ∧ ng ≤ p := by
  unfold bwenProbBytesSize at h
  split at h
  · exact absurd rfl h
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnot
    omega

private theorem bwenAlign8_bv_eq_ofNat (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [bwenAlign8_bv_eq x hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold bwenAlign8; omega)]

private theorem bwenProb_ptrs_core (bufPtr nW pW : BitVec 64) :
    let n := nW.toNat; let p := pW.toNat
    let oY := 64#64 + nW * pW * 8#64
    let oLp := oY + nW * 8#64
    let oLn := oLp + pW * 8#64
    let oRho := oLn + pW * 8#64
    let oLo := oRho + pW * 8#64
    let oHi := oLo + pW * 8#64
    let oGp := oHi + pW * 8#64
    bufPtr + 64#64 = bufPtr + BitVec.ofNat 64 (8 * 8) ∧
    bufPtr + oY = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p)) ∧
    bufPtr + oLp = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n)) ∧
    bufPtr + oLn = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n + p)) ∧
    bufPtr + oRho = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n + p + p)) ∧
    bufPtr + oLo = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n + p + p + p)) ∧
    bufPtr + oHi = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n + p + p + p + p)) ∧
    bufPtr + oGp = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n + p + p + p + p + p)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
    congr 1; grind)

private theorem bwenProb_ptrs_grp (bufPtr nW pW ngW : BitVec 64)
    (hngM : ngW.toNat ≤ bwenMaxDim) :
    let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat
    let oGp := 64#64 + nW * pW * 8#64 + nW * 8#64 + pW * 8#64 + pW * 8#64 +
      pW * 8#64 + pW * 8#64 + pW * 8#64
    let a1 := ((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64
    let a2 := (ngW * 4#64 + 7#64) &&& ~~~7#64
    let offGp := 8 + n * p + n + p + p + p + p + p
    let offGk := offGp + bwenAlign8 ((ng + 1) * 4) / 8
    let offGw := offGk + bwenAlign8 (ng * 4) / 8
    bufPtr + (oGp + a1) = bufPtr + BitVec.ofNat 64 (8 * offGk) ∧
    bufPtr + (oGp + a1 + a2) = bufPtr + BitVec.ofNat 64 (8 * offGw) := by
  have hMax : bwenMaxDim = 1048576 := rfl
  have h1 : ((ngW + 1#64) * 4#64).toNat = (ngW.toNat + 1) * 4 := by
    rw [BitVec.toNat_mul, bv64_add_toNat ngW 1#64 (by simp; omega)]
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have ha1 : (((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (bwenAlign8 ((ngW.toNat + 1) * 4)) := by
    rw [bwenAlign8_bv_eq_ofNat _ (by omega), h1]
  have h2 : (ngW * 4#64).toNat = ngW.toNat * 4 := by
    rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have ha2 : ((ngW * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (bwenAlign8 (ngW.toNat * 4)) := by
    rw [bwenAlign8_bv_eq_ofNat _ (by omega), h2]
  have hD1 := bwenAlign8_div8_mul8 ((ngW.toNat + 1) * 4)
  have hD2 := bwenAlign8_div8_mul8 (ngW.toNat * 4)
  dsimp only
  rw [ha1, ha2]
  constructor <;> (
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
    congr 1; grind)

private def probBufsOfWords (pws : List (BitVec 64)) (n p ng : Nat) : ProbBufs :=
  let offX := 8
  let offY := offX + n * p
  let offLp := offY + n
  let offLn := offLp + p
  let offRho := offLn + p
  let offLo := offRho + p
  let offHi := offLo + p
  let offGPtr := offHi + p
  let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
  let offGW := offGKind + bwenAlign8 (ng * 4) / 8
  { xWs := (pws.drop offX).take (n * p)
    yWs := (pws.drop offY).take n
    lpWs := (pws.drop offLp).take p
    lnWs := (pws.drop offLn).take p
    rhoWs := (pws.drop offRho).take p
    loWs := (pws.drop offLo).take p
    hiWs := (pws.drop offHi).take p
    gPtrWs := (unpackU64ToU32
      ((pws.drop offGPtr).take (bwenAlign8 ((ng + 1) * 4) / 8))).take (ng + 1)
    gKindWs := (unpackU64ToU32
      ((pws.drop offGKind).take (bwenAlign8 (ng * 4) / 8))).take ng
    gWws := (pws.drop offGW).take ng }

private theorem vsolv_init_ptrs_eq (workPtr nW pW ngW effNg : BitVec 64)
    (hpM : pW.toNat ≤ bwenMaxDim)
    (heff : effNg.toNat = if ngW.toNat == 0 then 1 else ngW.toNat) :
    let n := nW.toNat; let p := pW.toNat
    let ng := if ngW.toNat == 0 then 1 else ngW.toNat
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
    let bBeta := (64#64 : BitVec 64)
    let bTheta := bBeta + pW * 8#64
    let bScreen := bTheta + nW * 8#64
    let bProb := bScreen + ((pW + 7#64) &&& ~~~7#64)
    let bCfg := bProb + ((104#64 + 7#64) &&& ~~~7#64)
    let bSt := bCfg + ((32#64 + 7#64) &&& ~~~7#64)
    let bCn2 := bSt + ((168#64 + 7#64) &&& ~~~7#64)
    let bCnh := bCn2 + pW * 8#64
    let bGfrob := bCnh + pW * 8#64
    let bR := bGfrob + effNg * 8#64
    let bW2n := bR + nW * 8#64
    let bBPrev := bW2n + 2#64 * nW * 8#64
    let bBTmp := bBPrev + pW * 8#64
    let bRTmp := bBTmp + pW * 8#64
    workPtr + bBeta = workPtr + BitVec.ofNat 64 oBeta ∧
    workPtr + bTheta = workPtr + BitVec.ofNat 64 oTheta ∧
    workPtr + bScreen = workPtr + BitVec.ofNat 64 oScreen ∧
    workPtr + bCn2 = workPtr + BitVec.ofNat 64 oCn2 ∧
    workPtr + bCnh = workPtr + BitVec.ofNat 64 oCnh ∧
    workPtr + bGfrob = workPtr + BitVec.ofNat 64 oGfrob ∧
    workPtr + bR = workPtr + BitVec.ofNat 64 oR ∧
    workPtr + bW2n = workPtr + BitVec.ofNat 64 oW2n ∧
    workPtr + bBPrev = workPtr + BitVec.ofNat 64 oBPrev ∧
    workPtr + bBTmp = workPtr + BitVec.ofNat 64 oBTmp ∧
    workPtr + bRTmp = workPtr + BitVec.ofNat 64 oRTmp := by
  have hpMax : bwenMaxDim = 1048576 := rfl
  have hap : ((pW + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 pW.toNat) :=
    bwenAlign8_bv_eq_ofNat pW (by omega)
  have h104 : ((104#64 + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 104) := rfl
  have h32 : ((32#64 + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 32) := rfl
  have h168 : ((168#64 + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 168) := rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    congr 1; try simp only [hap, h104, h32, h168]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, heff, bwenOutHdrBytes,
      Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
    try (congr 1; grind))

/-! ## 2. `bwen_vsolv_parse_prob_arena_wp` -/

/-- Arena-safe `BWN1` zero-copy parser WP proof (`<= std3`): works at ANY non-wrapping `bufPtr`
(including `0#64` or unaligned addresses) whenever `(blen &&& 7#64) = 0#64`. -/
public theorem bwen_vsolv_parse_prob_arena_wp (Γ : Env)
    (hSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec) :
    ∀ xs m Q X, bwenVsolvParseProbArenaSpec xs m Q X →
      Func.wp Γ bwen_vsolv_parse_prob_arena_body xs m Q X := by
  rintro ⟨bufPtr, blen, probOutPtr, ⟨⟩⟩ mem Q X ⟨pBs, ps0, R, hm, hbl, hp60, hQ⟩
  unfold Func.wp bwen_vsolv_parse_prob_arena_body
  have hRetFalse :
      (probOutPtr ≠ 0#64 → (blen &&& 7#64) = 0#64 →
        (∃ pws P, bytes64 pws = pBs ∧ decodeProbWords pws = some P) → False) →
      Q (false, ()) mem := fun hno =>
    hQ false ps0 mem hm
      (fun h1 h2 h3 => False.elim (hno h1 h2 h3)) (fun h => nomatch h)
  by_cases hpo0 : probOutPtr = 0#64
  · subst hpo0; sym => fsteps; tactic => exact hRetFalse fun h _ _ => h rfl
  by_cases hlt64 : blen.toNat < 64
  · sym =>
      fsteps
      tactic =>
        refine hRetFalse fun _ _ ⟨pws, P, hbp, hdec⟩ => ?_
        have h8 := (decodeProbWords_some_hdr hdec).1
        have hlen : pBs.length = 8 * pws.length := by rw [← hbp, bytes64_length_eq]
        omega
  by_cases hal : (blen &&& 7#64) = 0#64
  · have hbl8 : blen.toNat % 8 = 0 := toNat_mod8_of_and7 blen hal
    obtain ⟨pws, hpwsL, hpwsB⟩ :=
      GrindCheckers.Common.exists_words64 (pBs.length / 8) pBs (by omega)
    have h8pws : 8 * pws.length ≤ 2 ^ 64 := by omega
    have hpwsGe8 : 8 ≤ pws.length := by omega
    have hSplit8 : array64 bufPtr pws =
        (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64, pws.getD 3 0#64,
          pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
         array64 (bufPtr + BitVec.ofNat 64 (8 * 8)) (pws.drop 8)) := by
      rw [array64_split_at bufPtr pws 8 hpwsGe8, list_take8_eq pws hpwsGe8]
    have hmArr : (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64,
          pws.getD 3 0#64, pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
        array64 (bufPtr + BitVec.ofNat 64 (8 * 8)) (pws.drop 8) ⋆
        array64 probOutPtr [ps0.n, ps0.p, ps0.nGroups, ps0.pX, ps0.pY, ps0.pLamPos,
          ps0.pLamNeg, ps0.pRho, ps0.pLo, ps0.pHi, ps0.pGroupPtr, ps0.pGroupKind,
          ps0.pGroupW] ⋆ R) mem := by
      have hm1 : (array64 bufPtr pws ⋆ BwenProbMem probOutPtr ps0 ⋆ R) mem := by
        rwa [array64_eq_bytes bufPtr pws h8pws, hpwsB]
      rw [hSplit8] at hm1
      dsimp only [BwenProbMem, BwenProbStruct.toWords] at hm1
      exact sep_cast hm1 (by fperm)
    have hBack : ∀ (ps' : BwenProbStruct) (m' : Mem 64),
        (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64,
          pws.getD 3 0#64, pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
         array64 (bufPtr + BitVec.ofNat 64 (8 * 8)) (pws.drop 8) ⋆
         BwenProbMem probOutPtr ps' ⋆ R) m' →
        (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m' := by
      intro ps' m' hm'
      rw [← hpwsB, ← array64_eq_bytes bufPtr pws h8pws, hSplit8]
      exact sep_cast hm' (by fperm)
    have hDecSame : ∀ (pws' : List (BitVec 64)) (P : UnifiedProb),
        bytes64 pws' = pBs → decodeProbWords pws' = some P → decodeProbWords pws = some P := by
      intro pws' P hb hdec
      have heq : pws' = pws := bytes64_inj (hb.trans hpwsB.symm)
      rwa [← heq]
    clear hm
    sym =>
      fsteps
      · tactic =>
          refine hRetFalse fun _ _ ⟨pws', P, hb, hdec⟩ => ?_
          have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
          exact (by assumption : pws.getD 0 0#64 ≠ bwenWireMagic) hhdr.2.1
      · tactic =>
          refine hRetFalse fun _ _ ⟨pws', P, hb, hdec⟩ => ?_
          have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
          exact (by assumption : pws.getD 1 0#64 ≠ bwenWireVersion) hhdr.2.2.1
      · tactic =>
          refine hRetFalse fun _ _ ⟨pws', P, hb, hdec⟩ => ?_
          have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
          exact (by assumption : pws.getD 5 0#64 ≠ 0#64) hhdr.2.2.2.1
      · ftactic =>
          let nW := pws.getD 2 0#64
          let pW := pws.getD 3 0#64
          let ngW := pws.getD 4 0#64
          let totW := pws.getD 7 0#64
          refine head_wp_call (vs := (nW, pW, ngW, ())) rfl
            (hSz (nW, pW, ngW, ()) mem _ X ?_)
          dsimp only [bwenProbBytesSizeSpec]
          let expNat := bwenProbBytesSize nW.toNat pW.toNat ngW.toNat
          let expBv := BitVec.ofNat 64 expNat
          have hexpLt : expNat < 2 ^ 60 :=
            bwenProbBytesSize_lt_2_60 nW.toNat pW.toNat ngW.toNat
          have hexpToNat : expBv.toNat = expNat := toNat_ofNat_lt64 (by omega)
          sym =>
            fsteps
            · tactic =>
                refine hRetFalse fun _ _ ⟨pws', P, hb, hdec⟩ => ?_
                have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
                have h0 : expBv = 0#64 := by assumption
                have h0n : expNat = 0 := by rw [← hexpToNat, h0]; rfl
                exact hhdr.2.2.2.2.2.2.2.2.2.1 h0n
            · tactic =>
                refine hRetFalse fun _ _ ⟨pws', P, hb, hdec⟩ => ?_
                have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
                exact (by assumption : totW ≠ expBv) (BitVec.eq_of_toNat_eq
                  (hhdr.2.2.2.2.2.2.2.2.2.2.1.trans hexpToNat.symm))
            · tactic =>
                refine hRetFalse fun _ _ ⟨pws', P, hb, hdec⟩ => ?_
                have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
                have hblEq : blen.toNat = expBv.toNat := by
                  rw [hexpToNat]; dsimp only [expNat, nW, pW, ngW]
                  rw [← hhdr.2.2.2.2.2.2.2.2.2.2.2]; omega
                exact (by assumption : blen ≠ expBv) (BitVec.eq_of_toNat_eq hblEq)
            · tactic =>
                have hexpNe : expBv ≠ 0#64 := by assumption
                have hexpNeN : expNat ≠ 0 := fun h0 =>
                  hexpNe (BitVec.eq_of_toNat_eq (by rw [hexpToNat, h0]; rfl))
                obtain ⟨hn1, hnM, hp1, hpM, hngP⟩ :=
                  valid_dims_of_bwenProbBytesSize_ne_zero hexpNeN
                have hblEq : blen = expBv := by assumption
                have htotEq : totW = expBv := by assumption
                have hszEq : expNat = pws.length * 8 := by
                  have h1 : blen.toNat = expBv.toNat := congrArg BitVec.toNat hblEq
                  rw [hexpToNat] at h1; omega
                have htotNat : totW.toNat = pws.length * 8 := by
                  rw [htotEq, hexpToNat, hszEq]
                have hngPos : ngW.toNat > 0 := by
                  have h : 0#64 < ngW := by assumption
                  rw [BitVec.lt_def] at h; exact h
                let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat
                let offX := 8; let offY := offX + n * p; let offLp := offY + n
                let offLn := offLp + p; let offRho := offLn + p
                let offLo := offRho + p; let offHi := offLo + p
                let offGPtr := offHi + p
                let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
                let offGW := offGKind + bwenAlign8 (ng * 4) / 8
                let ps' : BwenProbStruct :=
                  ⟨nW, pW, ngW,
                   bufPtr + BitVec.ofNat 64 (8 * offX),
                   bufPtr + BitVec.ofNat 64 (8 * offY),
                   bufPtr + BitVec.ofNat 64 (8 * offLp),
                   bufPtr + BitVec.ofNat 64 (8 * offLn),
                   bufPtr + BitVec.ofNat 64 (8 * offRho),
                   bufPtr + BitVec.ofNat 64 (8 * offLo),
                   bufPtr + BitVec.ofNat 64 (8 * offHi),
                   bufPtr + BitVec.ofNat 64 (8 * offGPtr),
                   bufPtr + BitVec.ofNat 64 (8 * offGKind),
                   bufPtr + BitVec.ofNat 64 (8 * offGW)⟩
                have hLay : ParsedProbLayout bufPtr pws ps' (probBufsOfWords pws n p ng) := by
                  refine ⟨hpwsGe8, by assumption, by assumption, by assumption,
                    rfl, rfl, rfl, hn1, hnM, hp1, hpM, hngP,
                    hszEq, htotNat, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
                    fun h0 => absurd h0 (by dsimp only [ps']; omega)⟩
                obtain ⟨Rtail, hToProb, hFromProb⟩ :=
                  bwn1_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
                have hCore := bwenProb_ptrs_core bufPtr nW pW
                have hGrp := bwenProb_ptrs_grp bufPtr nW pW ngW (by omega)
                refine hQ true ps' _ ?_ (fun _ _ _ => rfl) fun _ =>
                  ⟨hpo0, pws, probBufsOfWords pws n p ng, Rtail, hpwsB, hLay,
                    fun m0 hm0 => hToProb m0 (hpwsB ▸ hm0),
                    fun m0 hm0 => hpwsB ▸ hFromProb m0 hm0⟩
                apply hBack
                dsimp only [BwenProbMem, BwenProbStruct.toWords, ps', offX, offY, offLp,
                  offLn, offRho, offLo, offHi, offGPtr, offGKind, offGW, n, p, ng]
                rw [← hCore.1, ← hCore.2.1, ← hCore.2.2.1, ← hCore.2.2.2.1, ← hCore.2.2.2.2.1,
                  ← hCore.2.2.2.2.2.1, ← hCore.2.2.2.2.2.2.1, ← hCore.2.2.2.2.2.2.2,
                  ← hGrp.1, ← hGrp.2]
                framecalc
            · tactic =>
                have hexpNe : expBv ≠ 0#64 := by assumption
                have hexpNeN : expNat ≠ 0 := fun h0 =>
                  hexpNe (BitVec.eq_of_toNat_eq (by rw [hexpToNat, h0]; rfl))
                obtain ⟨hn1, hnM, hp1, hpM, hngP⟩ :=
                  valid_dims_of_bwenProbBytesSize_ne_zero hexpNeN
                have hblEq : blen = expBv := by assumption
                have htotEq : totW = expBv := by assumption
                have hszEq : expNat = pws.length * 8 := by
                  have h1 : blen.toNat = expBv.toNat := congrArg BitVec.toNat hblEq
                  rw [hexpToNat] at h1; omega
                have htotNat : totW.toNat = pws.length * 8 := by
                  rw [htotEq, hexpToNat, hszEq]
                have hng0 : ngW.toNat = 0 := by
                  have h : ¬(0#64 < ngW) := by assumption
                  rw [BitVec.lt_def] at h; simp at h; omega
                let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat
                let offX := 8; let offY := offX + n * p; let offLp := offY + n
                let offLn := offLp + p; let offRho := offLn + p
                let offLo := offRho + p; let offHi := offLo + p
                let ps' : BwenProbStruct :=
                  ⟨nW, pW, ngW,
                   bufPtr + BitVec.ofNat 64 (8 * offX),
                   bufPtr + BitVec.ofNat 64 (8 * offY),
                   bufPtr + BitVec.ofNat 64 (8 * offLp),
                   bufPtr + BitVec.ofNat 64 (8 * offLn),
                   bufPtr + BitVec.ofNat 64 (8 * offRho),
                   bufPtr + BitVec.ofNat 64 (8 * offLo),
                   bufPtr + BitVec.ofNat 64 (8 * offHi),
                   0#64, 0#64, 0#64⟩
                have hLay : ParsedProbLayout bufPtr pws ps' (probBufsOfWords pws n p ng) := by
                  refine ⟨hpwsGe8, by assumption, by assumption, by assumption,
                    rfl, rfl, rfl, hn1, hnM, hp1, hpM, hngP,
                    hszEq, htotNat, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    fun hpos => absurd hpos (by dsimp only [ps']; omega),
                    fun _ => ⟨rfl, rfl, rfl⟩⟩
                obtain ⟨Rtail, hToProb, hFromProb⟩ :=
                  bwn1_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
                have hCore := bwenProb_ptrs_core bufPtr nW pW
                refine hQ true ps' _ ?_ (fun _ _ _ => rfl) fun _ =>
                  ⟨hpo0, pws, probBufsOfWords pws n p ng, Rtail, hpwsB, hLay,
                    fun m0 hm0 => hToProb m0 (hpwsB ▸ hm0),
                    fun m0 hm0 => hpwsB ▸ hFromProb m0 hm0⟩
                apply hBack
                dsimp only [BwenProbMem, BwenProbStruct.toWords, ps', offX, offY, offLp,
                  offLn, offRho, offLo, offHi, n, p, ng]
                rw [← hCore.1, ← hCore.2.1, ← hCore.2.2.1, ← hCore.2.2.2.1, ← hCore.2.2.2.2.1,
                  ← hCore.2.2.2.2.2.1, ← hCore.2.2.2.2.2.2.1]
                framecalc
  · sym => fsteps; tactic => exact hRetFalse fun _ h _ => hal h

/-! ## 3. `bwen_vsolv_init_state_arena_wp` -/

/-- Arena-safe `BwenVsolvState` initializer WP proof (`<= std3`): works at ANY `workPtr`
(including `0#64` or unaligned addresses) whenever `(wlen &&& 7#64) = 0#64`. -/
public theorem bwen_vsolv_init_state_arena_wp (Γ : Env)
    (hWorkBytes : Γ.Has "bwen_vsolv_work_bytes" bwenVsolvWorkBytesSpec) :
    ∀ xs m Q X, bwenVsolvInitStateArenaSpec xs m Q X →
      Func.wp Γ bwen_vsolv_init_state_arena_body xs m Q X := by
  rintro ⟨probPtr, workPtr, wlen, stPtr, ⟨⟩⟩ mem Q X ⟨hNull, hNonNull⟩
  unfold Func.wp bwen_vsolv_init_state_arena_body
  by_cases hprob0 : probPtr = 0#64
  · subst hprob0; sym => fsteps; tactic => exact Or.inl rfl
  by_cases hst0 : stPtr = 0#64
  · subst hst0; sym => fsteps; tactic => exact Or.inr rfl
  obtain ⟨ps, st0, R, hm, hQ⟩ := hNonNull hprob0 hst0
  have hRetFalse :
      ((wlen &&& 7#64) = 0#64 →
        1 ≤ ps.n.toNat → ps.n.toNat ≤ bwenMaxDim →
        1 ≤ ps.p.toNat → ps.p.toNat ≤ bwenMaxDim →
        ps.nGroups.toNat ≤ ps.p.toNat →
        bwenVsolvWorkBytes ps.n.toNat ps.p.toNat ps.nGroups.toNat ≤ wlen.toNat → False) →
      Q (false, ()) mem := fun hno =>
    hQ false st0 mem hm
      (fun h1 h2 h3 h4 h5 h6 h7 => False.elim (hno h1 h2 h3 h4 h5 h6 h7))
      (fun h => nomatch h)
  have hmU :
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
          st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
          st0.cert.errCode, st0.pBeta, st0.pTheta, st0.pScreen, st0.pColNorm2, st0.pColNormHi,
          st0.pGrpFrob, st0.pR, st0.pWork2n, st0.pBetaPrev, st0.pBetaTmp, st0.pRTmp,
          st0.iters] ⋆ R) mem := hm
  have hFinish : ∀ (effNg : BitVec 64) (m' : Mem 64),
      (wlen &&& 7#64) = 0#64 →
      effNg.toNat = (if ps.nGroups.toNat == 0 then 1 else ps.nGroups.toNat) →
      bwenVsolvWorkBytes ps.n.toNat ps.p.toNat ps.nGroups.toNat ≠ 0 →
      bwenVsolvWorkBytes ps.n.toNat ps.p.toNat ps.nGroups.toNat ≤ wlen.toNat →
      (let bBeta := (64#64 : BitVec 64)
       let bTheta := bBeta + ps.p * 8#64
       let bScreen := bTheta + ps.n * 8#64
       let bProb := bScreen + ((ps.p + 7#64) &&& ~~~7#64)
       let bCfg := bProb + ((104#64 + 7#64) &&& ~~~7#64)
       let bSt := bCfg + ((32#64 + 7#64) &&& ~~~7#64)
       let bCn2 := bSt + ((168#64 + 7#64) &&& ~~~7#64)
       let bCnh := bCn2 + ps.p * 8#64
       let bGfrob := bCnh + ps.p * 8#64
       let bR := bGfrob + effNg * 8#64
       let bW2n := bR + ps.n * 8#64
       let bBPrev := bW2n + 2#64 * ps.n * 8#64
       let bBTmp := bBPrev + ps.p * 8#64
       let bRTmp := bBTmp + ps.p * 8#64
       (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
           ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
         array64 stPtr [ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits,
           0#64, 0#64, 0#64, 0#64, bwenErrOk,
           workPtr + bBeta, workPtr + bTheta, workPtr + bScreen,
           workPtr + bCn2, workPtr + bCnh, workPtr + bGfrob,
           workPtr + bR, workPtr + bW2n, workPtr + bBPrev,
           workPtr + bBTmp, workPtr + bRTmp, 0#64] ⋆ R) m') →
      Q (true, ()) m' := by
    intro effNg m' hal heff hneedNe hneedLe hm'
    obtain ⟨hn1, hnM, hp1, hpM, hngP⟩ := valid_dims_of_bwenVsolvWorkBytes_ne_zero hneedNe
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
    let st' : BwenVsolvStateStruct :=
      ⟨⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits, 0#64, 0#64, 0#64, 0#64, bwenErrOk⟩,
       workPtr + BitVec.ofNat 64 oBeta, workPtr + BitVec.ofNat 64 oTheta,
       workPtr + BitVec.ofNat 64 oScreen, workPtr + BitVec.ofNat 64 oCn2,
       workPtr + BitVec.ofNat 64 oCnh, workPtr + BitVec.ofNat 64 oGfrob,
       workPtr + BitVec.ofNat 64 oR, workPtr + BitVec.ofNat 64 oW2n,
       workPtr + BitVec.ofNat 64 oBPrev, workPtr + BitVec.ofNat 64 oBTmp,
       workPtr + BitVec.ofNat 64 oRTmp, 0#64⟩
    have hPtrs := vsolv_init_ptrs_eq workPtr ps.n ps.p ps.nGroups effNg hpM heff
    have hLay : VsolvInitLayout workPtr ps st' :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine hQ true st' m' ?_ (fun _ _ _ _ _ _ _ => rfl)
      (fun _ => ⟨hal, hn1, hnM, hp1, hpM, hngP, hneedLe, hLay⟩)
    unfold BwenProbMem BwenProbStruct.toWords BwenVsolvStateMem BwenVsolvStateStruct.toWords
      BwenCertOutStruct.toWords
    dsimp only [st', List.cons_append, List.nil_append, oBeta, oTheta, oScreen, oProb, oCfg, oSt,
      oCn2, oCnh, oGfrob, oR, oW2n, oBPrev, oBTmp, oRTmp, n, p, ng]
    rw [← hPtrs.1, ← hPtrs.2.1, ← hPtrs.2.2.1, ← hPtrs.2.2.2.1, ← hPtrs.2.2.2.2.1,
      ← hPtrs.2.2.2.2.2.1, ← hPtrs.2.2.2.2.2.2.1, ← hPtrs.2.2.2.2.2.2.2.1,
      ← hPtrs.2.2.2.2.2.2.2.2.1, ← hPtrs.2.2.2.2.2.2.2.2.2.1, ← hPtrs.2.2.2.2.2.2.2.2.2.2]
    exact hm'
  clear hm
  sym =>
    fsteps_nogrp
    · tactic => exact hRetFalse fun hal _ _ _ _ _ _ => (by assumption : _ ≠ 0#64) hal
    · ftactic =>
        refine wp_join_same (ts := [i64])
          (fun (effNg, ()) => effNg.toNat = if ps.nGroups.toNat == 0 then 1 else ps.nGroups.toNat)
          (fun J (effNg, ()) heff => ?_) (fun J hJ => ?_)
        · sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call (vs := (ps.n, ps.p, ps.nGroups, ())) rfl
                (hWorkBytes (ps.n, ps.p, ps.nGroups, ()) mem _ X ?_)
              dsimp only [bwenVsolvWorkBytesSpec]
              let needNat := bwenVsolvWorkBytes ps.n.toNat ps.p.toNat ps.nGroups.toNat
              let needBv := BitVec.ofNat 64 needNat
              have hneedLt : needNat < 2 ^ 60 :=
                bwenVsolvWorkBytes_lt_2_60 ps.n.toNat ps.p.toNat ps.nGroups.toNat
              have hneedToNat : needBv.toNat = needNat := toNat_ofNat_lt64 (by omega)
              sym =>
                fsteps
                · tactic =>
                    refine hRetFalse fun _ hn1 hnM hp1 hpM hngP _ => ?_
                    have h0 : needBv = 0#64 := by assumption
                    have h0n : needNat = 0 := by rw [← hneedToNat, h0]; rfl
                    exact bwenVsolvWorkBytes_ne_zero_of_valid hn1 hnM hp1 hpM hngP h0n
                · tactic =>
                    refine hRetFalse fun _ _ _ _ _ _ hle => ?_
                    have hlt : wlen.toNat < needBv.toNat := by wnf_omega
                    rw [hneedToNat] at hlt; omega
                · tactic =>
                    have hne : needBv ≠ 0#64 := by assumption
                    have hneN : needNat ≠ 0 := fun h0 =>
                      hne (BitVec.eq_of_toNat_eq (by rw [hneedToNat, h0]; rfl))
                    have hge : ¬(wlen.toNat < needBv.toNat) := by wnf_omega
                    rw [hneedToNat] at hge
                    refine hFinish effNg _ (by assumption) heff hneN (by omega) ?_
                    dsimp only [ivNInfBits, ivPInfBits, bwenErrOk]
                    framecalc
        · sym =>
            fsteps
            · tactic =>
                have h0 : ps.nGroups.toNat = 0 := by
                  rw [show ps.nGroups = 0#64 from by assumption]; rfl
                simp [h0]
            · tactic =>
                have hne : ps.nGroups.toNat ≠ 0 := fun h =>
                  (by assumption : ps.nGroups ≠ 0#64) (BitVec.eq_of_toNat_eq h)
                simp [beq_false_of_ne hne]

#assert_std3 bwen_vsolv_parse_prob_arena_wp
#assert_std3 bwen_vsolv_init_state_arena_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.ArenaInit
