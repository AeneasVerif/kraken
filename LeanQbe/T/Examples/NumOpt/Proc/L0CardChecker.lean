/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ArchimedeanLift
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ParBridge
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Init.Data.Rat.Lemmas
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.L0CardCheckerProc`: Batched `B_tile = 16` `FIXED0`-Skipping `L0C1` Proof-Tree Checker

Packages the closed 57-function verified `L0C1` proof-tree checker (`bwen_l0_card_checker.h`:
18 `iv64.h` primitives + 39 `L0C1` checker functions) as an arch-free `QbeUnit`,
`@[interp_realization]`, and `NativeProc` (`bwenL0CardCheckerProc`):
- `bwenL0CardCheckerUnit` / `bwenL0CardCheckerInterpReal`
- `bwenL0CardChecker_callSpec` / `bwenL0CardCheckerProc` (`bwen_l0_card_check_bytes`)
- Master arch-free soundness theorems (`<= std3`, ALL wire bindings preserved directly on `outBs`):
  1. **`l0_card_checker_rashomon_sound`**: Full Best-`M` Rashomon global optimality + per-support
     optimality + completeness (with optional `COMP_DISTINCT` and `MIN_EFFECT`!).
  2. **`l0_card_checker_global_opt_sound`**: Global `tol`-optimality (`M = 1`) for BOTH
     `‖β‖₀ ≤ K` and `‖β‖₀ = K`, including `lam0 = 0` pure BSS and `COMP_DISTINCT`!
  3. **`l0_card_checker_min_effect_rashomon_sound`**: Min-effect `|β_j| ≥ δ_min` non-degeneracy +
     pairwise separation `‖β_a - β_b‖_∞ ≥ δ_min` + Rashomon global optimality!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ArchimedeanLift
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ParBridge
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Verified `QbeUnit` & `@[interp_realization]` -/

/-- Closed verified 57-function QBE unit for `iv64.h` + `bwen_l0_card_checker.h`. -/
@[expose] public def bwenL0CardCheckerUnit : QbeUnit :=
  ⟨Src.L0CardChecker.bwenL0CardCheckerMod, bwenL0CardCheckerEnv, bwenL0CardCheckerModule_ok⟩

/-- Certified interpreter realization of `bwenL0CardCheckerUnit`. -/
@[expose, interp_realization] public def bwenL0CardCheckerInterpReal :
    InterpRealization bwenL0CardCheckerUnit :=
  InterpRealization.ofUnit bwenL0CardCheckerUnit rfl

/-! ## 2. ABI, Arena Domain, & Byte-Level Postcondition -/

/-- 6-argument ABI for `bwen_l0_card_check_bytes(prob_buf, plen, cert_buf, clen, work, wlen)`. -/
@[expose] public def bwenL0CardCheckerAbi (workLen outLen : Nat) : NativeAbi :=
  NativeAbi.buf2Out workLen outLen

@[expose] public def bwenL0CardCheckerDom (workLen outLen : Nat) : NativeDom :=
  nativeArenaDom (bwenL0CardCheckerAbi workLen outLen) maxNativeArenaBytes

/-- Byte-level postcondition for `bwen_l0_card_check_bytes`. -/
@[expose] public def bwenL0CardCheckerPost (outLen : Nat) : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ∃ (outBs wb' : List UInt8),
    obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) → BwenL0CardCheckerBytesWitness ins[0] ins[1] wb')

/-! ## 3. Arch-Free `QbeCallSpec` & `NativeProc` Packaging -/

private theorem bwen_l0_card_check_bytes_mem :
    Src.L0CardChecker.bwen_l0_card_check_bytes ∈ bwenL0CardCheckerUnit.mod.fns := by
  change Src.L0CardChecker.bwen_l0_card_check_bytes ∈ Src.L0CardChecker.bwenL0CardCheckerMod.fns
  rw [bwenL0CardCheckerFns_eq]
  simp [l0CardCheckerFns]

private theorem sep_rearr5_l0c1 (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ (C ⋆ D) ⋆ E) = (C ⋆ (D ⋆ A ⋆ B ⋆ E)) := by
  simp only [sep_assoc]
  rw [sep_comm_l B C, sep_comm_l A C, sep_comm_l B D, sep_comm_l A D]

private theorem bwenL0CardCheckerEnv_wp_check_bytes :
    ∀ xs m Q X, bwenL0CardCheckBytesSpec xs m Q X →
      Func.wp bwenL0CardCheckerEnv Src.L0CardChecker.bwen_l0_card_check_bytes_body xs m Q X := by
  have hmem := bwen_l0_card_check_bytes_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenL0CardCheckerModule_ok.fnsOk pre
    Src.L0CardChecker.bwen_l0_card_check_bytes post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenL0CardCheckerEnv_has_check_bytes xs m Q X hs)

/-- Arch-free `QbeCallSpec` for `bwen_l0_card_check_bytes`. -/
public theorem bwenL0CardChecker_callSpec (workLen outLen : Nat) (hout : outLen ≤ workLen) :
    QbeCallSpec bwenL0CardCheckerUnit "bwen_l0_card_check_bytes"
      (bwenL0CardCheckerAbi workLen outLen) (bwenL0CardCheckerDom workLen outLen)
      (bwenL0CardCheckerPost outLen) := by
  refine QbeCallSpec.ofBuf2Out
    (body := Src.L0CardChecker.bwen_l0_card_check_bytes_body) hout
    bwen_l0_card_check_bytes_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenL0CardCheckerEnv_wp_check_bytes _ _ _ _
    ⟨ins[0], ins[1], List.replicate workLen 0, R, hm,
      toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
      by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega),
      by omega, by omega, by rw [List.length_replicate]; omega,
      fun rc wb' m' hwbL h01 hmOut hok =>
        ⟨wb'.take outLen,
          bytes (ps + BitVec.ofNat 64 outLen) (wb'.drop outLen) ⋆
            bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ R,
          by rw [List.length_take, hwbL, List.length_replicate]; exact Nat.min_eq_left hout,
          by
            have hlenW : wb'.length = workLen := by rwa [List.length_replicate] at hwbL
            have hsp := eq_append_At ps (wb'.take outLen) (wb'.drop outLen) (by simp; omega)
            rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsp
            dsimp only [bytes] at hmOut ⊢
            rw [hsp, sep_rearr5_l0c1] at hmOut
            exact hmOut,
          ⟨h01, wb'.take outLen, wb', rfl, rfl, fun hrc _ => hok hrc⟩⟩⟩

/-- Packaged `NativeProc` for `bwen_l0_card_check_bytes`. -/
@[expose] public def bwenL0CardCheckerProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenL0CardCheckerUnit
  fn := "bwen_l0_card_check_bytes"
  abi := bwenL0CardCheckerAbi workLen outLen
  dom := bwenL0CardCheckerDom workLen outLen
  post := bwenL0CardCheckerPost outLen
  spec := bwenL0CardChecker_callSpec workLen outLen hout

/-! ## 4. Master End-to-End Soundness Theorems (`<= std3`) -/

private theorem bytes64_inj_l0c1 {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) :
    xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

private theorem take_prefix_of_take {α : Type} (xs : List α) {k n : Nat} (h : k ≤ n) :
    (xs.take n).take k = xs.take k := by
  rw [List.take_take, Nat.min_eq_left h]

private theorem drop_take_of_take {α : Type} (xs : List α) {d k n : Nat} (h : d + k ≤ n) :
    ((xs.take n).drop d).take k = (xs.drop d).take k := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-- **Master Theorem 1 — Verified `L0C1` Proof-Tree Best-`M` Rashomon Global Optimality &
Completeness (`<= std3`):** -/
public theorem l0_card_checker_rashomon_sound (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hret : (bwenL0CardCheckerProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64)
      (poolLen maxD : Nat),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      cws.length ≥ l0c1HdrWords ∧
      cws.getD 0 0#64 = l0c1Magic ∧ cws.getD 1 0#64 = l0c1Version ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 0xFFFFFFFF000000B0#64) = 0#64 ∧
      poolM = l0c1PoolM flagsBit ∧ 1 ≤ poolM ∧ poolM ≤ l0c1MaxM ∧
      maxD = l0c1MaxDepth flagsBit ∧ 1 ≤ maxD ∧ maxD ≤ P.p + 2 ∧ kBit.toNat ≤ P.p ∧
      (if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧ 0 < f64ValRat dminBit
       else dminBit = 0#64) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 4 0#64 = 0#64 ∧ 0 < (ows.getD 5 0#64).toNat ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
      ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      L0C1ValidProb P lam0 flagsBit nCompsBit.toNat compId ∧
      (∀ j : Fin P.p, f64IsFinite (cws.getD (l0c1HdrWords + j.val) 0#64) = true) ∧
      L0C1PoolValid P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId poolM pool ∧
      (∀ β : RVec P.p, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
        (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
        pool.len = poolM ∧ 0 < poolM ∧
          pool.pHi (poolM - 1) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
          unifiedL0Obj P lam0 (pool.beta (poolM - 1)) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
      (∀ a : Nat, a < pool.len →
        ∀ β : RVec P.p, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
          suppEq β (pool.beta a) →
          pool.pHi a - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
            unifiedL0Obj P lam0 (pool.beta a) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
      (∀ f : Fin poolM → RVec P.p,
        (∀ i : Fin poolM, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId (f i)) →
        (∀ i j : Fin poolM, i ≠ j → ¬ suppEq (f i) (f j)) →
        pool.len = poolM) := by
  obtain ⟨_, outBs, wb', houts, houtEq, hW⟩ :=
    hret.2 _ (bwenL0CardChecker_callSpec workLen outLen hout)
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, poolM', maxD, hpB', hcB', hows', hcLen, hMag, hVer, hTolW, hFlagsW, hKW, hDmW, hNcW,
    hNeW, hTolF, hTolNN, ⟨hFMask, _⟩, hM', hM1, hMM, hD', hD1, hDmOk, howL, how0, how1, how2, how3,
    how4, how5, how6, how7, hpl1, hplM, hForP⟩ := hW hrc hi
  have hpwsEq : pws' = pws := bytes64_inj_l0c1 (hpB'.trans hpBytes.symm)
  have hcwsEq : cws' = cws := bytes64_inj_l0c1 (hcB'.trans hcBytes.symm)
  subst hpwsEq; subst hcwsEq
  have hMEq : poolM' = poolM := by rw [hM', ← hFlagsW, ← hpoolM]
  subst hMEq
  have hNoShF : l0c1IsSharded flagsBit = false := by rwa [← hFlagsW]
  obtain ⟨hpHiB, hpBetaB, hpHiL, hpBetaL, hkLeP, hdLeP, hPFin, hValid, hLamF, hInv⟩ := hForP P hdecP
  have hr := l0c1_empty_to_rashomon_opt (l0c1_poolInv_unsharded hFlagsW hNoShF hInv)
  refine ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, maxD, houts, ?_, ?_, ?_, hcLen, hMag, hVer, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    hTolF, hTolNN, l0c1_flags_mask_unsharded hFMask hNoShF, hM', hM1, hMM, hD', hD1, hdLeP, hkLeP,
    hDmOk, howL, how0, how1, how2, how3, how4, how5 hNoShF, how6, how7, hpHiL, hpBetaL, hpl1,
    hplM, hPFin, hValid, hLamF, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩
  · rw [houtEq, take_prefix_of_take wb' (by omega)]; exact hows'
  · rw [houtEq, drop_take_of_take wb' (by omega)]; exact hpHiB
  · rw [houtEq, drop_take_of_take wb' (by omega)]; exact hpBetaB

/-- **Master Theorem 2 — Verified `L0C1` Proof-Tree Global Optimality (`M = 1`, `<= std3`):** -/
public theorem l0_card_checker_global_opt_sound (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM1 : l0c1PoolM (cws.getD 3 0#64) = 1)
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hret : (bwenL0CardCheckerProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      kBit.toNat ≤ P.p ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
      let pool := decodePool P.p pHiWs pBetaWs 1
      L0C1ValidProb P lam0 flagsBit nCompsBit.toNat compId ∧
      L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId (pool.beta 0) ∧
      unifiedL0Obj P lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
      ∀ γ : RVec P.p, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId γ →
        pool.pHi 0 - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit ∧
        unifiedL0Obj P lam0 (pool.beta 0) - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit := by
  have hout' : bwenOutHdrBytes + 8 * 1 + 8 * (1 * P.p) ≤ outLen := by simpa using houtFit
  obtain ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, _, houts, hows, hpHi, hpBeta, _, _, _, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    hTolF, hTolNN, _, _, _, _, _, _, _, hkLeP, _, _, _, _, _, _, _, _, _, _, _, _, hpl1, hplM,
    _, hValid, _, hPV, hDom, hPerS, _⟩ :=
    l0_card_checker_rashomon_sound workLen outLen hout hi hpBytes hdecP
      hcBytes hpoolM1.symm hNoShard hout' hret hrc
  have hplEq : poolLen = 1 := by omega
  subst hplEq
  have h0 := hPV.2.1 0 (by simp [decodePool, TopMPool.len])
  refine ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    houts, hows, by simpa using hpHi, by simpa using hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    hTolF, hTolNN, hkLeP, hValid, h0.1, h0.2, fun γ hγ => ?_⟩
  by_cases hs : suppEq γ (decodePool P.p pHiWs pBetaWs 1 |>.beta 0)
  · exact hPerS 0 (by simp [decodePool, TopMPool.len]) γ hγ hs
  · have hnot : ∀ a < (decodePool P.p pHiWs pBetaWs 1).len,
        ¬ suppEq γ ((decodePool P.p pHiWs pBetaWs 1).beta a) := fun a ha => by
      simp only [decodePool, TopMPool.len, List.length_map, List.length_range] at ha
      have : a = 0 := by omega
      subst this; exact hs
    have h2 := hDom γ hγ hnot
    exact ⟨h2.2.2.1, h2.2.2.2⟩

/-- **Master Theorem 3 — Verified `L0C1` Proof-Tree Min-Effect Non-Degenerate Rashomon Optimality
(`|β_j| ≥ δ_min`, `‖β_a - β_b‖_∞ ≥ δ_min`, `<= std3`):** -/
public theorem l0_card_checker_min_effect_rashomon_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hMinEff : l0c1HasMinEff (cws.getD 3 0#64) = true)
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hret : (bwenL0CardCheckerProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64) (poolLen : Nat),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      f64IsFinite dminBit = true ∧ 0 < f64ValRat dminBit ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      L0C1PoolValid P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId poolM pool ∧
      (∀ a : Nat, a < pool.len → MinEffectFeas (f64ValRat dminBit) (pool.beta a)) ∧
      (∀ a b : Nat, a < pool.len → b < pool.len → a ≠ b →
        ∃ j : Fin P.p, f64ValRat dminBit ≤ (pool.beta a j - pool.beta b j).abs) ∧
      (∀ a : Nat, a < pool.len →
        (supportCount (pool.beta a) : Rat) * f64ValRat dminBit ≤ l1Norm (pool.beta a) ∧
        (supportCount (pool.beta a) : Rat) * ratSq (f64ValRat dminBit) ≤ normSq (pool.beta a)) ∧
      (∀ β : RVec P.p, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
        (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
        pool.len = poolM ∧ 0 < poolM ∧
          pool.pHi (poolM - 1) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
          unifiedL0Obj P lam0 (pool.beta (poolM - 1)) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
      (∀ a : Nat, a < pool.len →
        ∀ β : RVec P.p, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
          suppEq β (pool.beta a) →
          pool.pHi a - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
            unifiedL0Obj P lam0 (pool.beta a) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
      (∀ f : Fin poolM → RVec P.p,
        (∀ i : Fin poolM, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId (f i)) →
        (∀ i j : Fin poolM, i ≠ j → ¬ suppEq (f i) (f j)) →
        pool.len = poolM) := by
  obtain ⟨_, outBs, wb', houts, houtEq, hW⟩ :=
    hret.2 _ (bwenL0CardChecker_callSpec workLen outLen hout)
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, poolM', _, hpB', hcB', hows', _, _, _, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    _, _, _, hM', _, _, _, _, hDmOk, _, _, _, _, _, _, _, _, _, hpl1, hplM, hForP⟩ := hW hrc hi
  have hpwsEq : pws' = pws := bytes64_inj_l0c1 (hpB'.trans hpBytes.symm)
  have hcwsEq : cws' = cws := bytes64_inj_l0c1 (hcB'.trans hcBytes.symm)
  subst hpwsEq; subst hcwsEq
  have hMEq : poolM' = poolM := by rw [hM', ← hFlagsW, ← hpoolM]
  subst hMEq
  have hmf : l0c1HasMinEff flagsBit = true := by rwa [← hFlagsW]
  have hNoShF : l0c1IsSharded flagsBit = false := by rwa [← hFlagsW]
  simp only [hmf, ↓reduceIte] at hDmOk
  obtain ⟨hpHiB, hpBetaB, _, _, _, _, _, _, _, hInv⟩ := hForP P hdecP
  have hme := l0c1_empty_to_min_effect_rashomon_opt hmf hDmOk.2
    (l0c1_poolInv_unsharded hFlagsW hNoShF hInv)
  refine ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, houts, ?_, ?_, ?_, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW, hDmOk.1, hDmOk.2,
    hpl1, hplM, hme.1, hme.2.1, hme.2.2.1, hme.2.2.2.1, hme.2.2.2.2.1, hme.2.2.2.2.2.1,
    hme.2.2.2.2.2.2⟩
  · rw [houtEq, take_prefix_of_take wb' (by omega)]; exact hows'
  · rw [houtEq, drop_take_of_take wb' (by omega)]; exact hpHiB
  · rw [houtEq, drop_take_of_take wb' (by omega)]; exact hpBetaB

/-- **Master Theorem 4 — Universal `[ArchimedeanField R]` (`ℝ^p`) Best-`M` Rashomon Soundness
(`EXACT_K`, `COMP_DISTINCT`, `MIN_EFFECT`, `<= std3`):** -/
public theorem l0_card_checker_rashomon_archimedean_of_post.{u} (outLen : Nat)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    {loVal hiVal : RVec P.p}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hpost : bwenL0CardCheckerPost outLen ins obs) (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64)
      (poolLen : Nat)
      (hVal : L0C1ValidProb P (fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64))
        flagsBit nCompsBit.toNat
        (fun j => if l0c1HasCompDist flagsBit then
          (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0)),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧
      ∀ {R : Type u} [ArchimedeanField R],
        let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
        let pool := decodePool P.p pHiWs pBetaWs poolLen
        let L := toL0C1BwenProb P lam0 hVal loVal hiVal hlo hhi hcurv
        (∀ a : Nat, a < pool.len →
          L0C1FeasR (R := R) hVal loVal hiVal hlo hhi hcurv kBit.toNat (f64ValRat dminBit)
            (fun j => ArchimedeanField.ofRat (pool.beta a j)) ∧
          L.objR (R := R) (fun j => ArchimedeanField.ofRat (pool.beta a j)) ≤
            ArchimedeanField.ofRat (R := R) (pool.pHi a)) ∧
        (∀ β' : Fin P.p → R,
          L0C1FeasR hVal loVal hiVal hlo hhi hcurv kBit.toNat (f64ValRat dminBit) β' →
          (∀ a : Nat, a < pool.len →
            ¬ suppEqR β' (fun j => ArchimedeanField.ofRat (pool.beta a j))) →
          pool.len = poolM ∧ 0 < poolM ∧
            ArchimedeanField.ofRat (R := R) (pool.pHi (poolM - 1)) - L.objR β' ≤
              ArchimedeanField.ofRat (f64ValRat tolBit) ∧
            L.objR (fun j => ArchimedeanField.ofRat (pool.beta (poolM - 1) j)) - L.objR β' ≤
              ArchimedeanField.ofRat (f64ValRat tolBit)) ∧
        (∀ a : Nat, a < pool.len →
          ∀ β' : Fin P.p → R,
            L0C1FeasR hVal loVal hiVal hlo hhi hcurv kBit.toNat (f64ValRat dminBit) β' →
            suppEqR β' (fun j => ArchimedeanField.ofRat (pool.beta a j)) →
            ArchimedeanField.ofRat (R := R) (pool.pHi a) - L.objR β' ≤
              ArchimedeanField.ofRat (f64ValRat tolBit) ∧
            L.objR (fun j => ArchimedeanField.ofRat (pool.beta a j)) - L.objR β' ≤
              ArchimedeanField.ofRat (f64ValRat tolBit)) := by
  obtain ⟨_, outBs, wb', houts, houtEq, hW⟩ := hpost
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, poolM', _, hpB', hcB', hows', _, _, _, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    _, _, _, hM', _, _, _, _, hDmOk, _, _, _, _, _, _, _, _, _, hpl1, hplM, hForP⟩ := hW hrc hi
  have hpwsEq : pws' = pws := bytes64_inj_l0c1 (hpB'.trans hpBytes.symm)
  have hcwsEq : cws' = cws := bytes64_inj_l0c1 (hcB'.trans hcBytes.symm)
  subst hpwsEq; subst hcwsEq
  have hMEq : poolM' = poolM := by rw [hM', ← hFlagsW, ← hpoolM]
  subst hMEq
  have hNoShF : l0c1IsSharded flagsBit = false := by rwa [← hFlagsW]
  obtain ⟨hpHiB, hpBetaB, _, _, _, _, _, hValid, _, hInv⟩ := hForP P hdecP
  have hr := l0c1_empty_to_rashomon_opt (l0c1_poolInv_unsharded hFlagsW hNoShF hInv)
  have hdmin : l0c1HasMinEff flagsBit = true → 0 ≤ f64ValRat dminBit := fun hmf => by
    simp only [hmf, ↓reduceIte] at hDmOk; exact Rat.le_of_lt hDmOk.2
  refine ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, hValid, houts, ?_, ?_, ?_, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW, hpl1, hplM,
    fun {_R} _ => l0c1_rashomon_lift_to_archimedean hValid loVal hiVal hlo hhi hcurv hdmin
      hr.1 hr.2.1 hr.2.2.1⟩
  · rw [houtEq, take_prefix_of_take wb' (by omega)]; exact hows'
  · rw [houtEq, drop_take_of_take wb' (by omega)]; exact hpHiB
  · rw [houtEq, drop_take_of_take wb' (by omega)]; exact hpBetaB

/-- **Master Theorem 5 — Universal `[ArchimedeanField R]` (`ℝ^p`) Global Optimality (`M = 1`,
`<= std3`):** -/
public theorem l0_card_checker_global_opt_archimedean_of_post.{u} (outLen : Nat)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM1 : l0c1PoolM (cws.getD 3 0#64) = 1)
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hpost : bwenL0CardCheckerPost outLen ins obs) (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64)
      (hVal : L0C1ValidProb P (fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64))
        flagsBit nCompsBit.toNat
        (fun j => if l0c1HasCompDist flagsBit then
          (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0)),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      ∀ {R : Type u} [ArchimedeanField R],
        let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
        let pool := decodePool P.p pHiWs pBetaWs 1
        let L := toL0C1BwenProb P lam0 hVal loVal hiVal hlo hhi hcurv
        L0C1FeasR (R := R) hVal loVal hiVal hlo hhi hcurv kBit.toNat (f64ValRat dminBit)
          (fun j => ArchimedeanField.ofRat (pool.beta 0 j)) ∧
        L.objR (R := R) (fun j => ArchimedeanField.ofRat (pool.beta 0 j)) ≤
          ArchimedeanField.ofRat (R := R) (pool.pHi 0) ∧
        ∀ β' : Fin P.p → R,
          L0C1FeasR hVal loVal hiVal hlo hhi hcurv kBit.toNat (f64ValRat dminBit) β' →
          ArchimedeanField.ofRat (R := R) (pool.pHi 0) - L.objR β' ≤
            ArchimedeanField.ofRat (f64ValRat tolBit) ∧
          L.objR (fun j => ArchimedeanField.ofRat (pool.beta 0 j)) - L.objR β' ≤
            ArchimedeanField.ofRat (f64ValRat tolBit) := by
  have hout' : bwenOutHdrBytes + 8 * 1 + 8 * (1 * P.p) ≤ outLen := by simpa using houtFit
  obtain ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, hVal, houts, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    hpl1, hplM, hArch⟩ :=
    l0_card_checker_rashomon_archimedean_of_post.{u} outLen hi hpBytes hdecP hlo hhi hcurv
      hcBytes hpoolM1.symm hNoShard hout' hpost hrc
  have hplEq : poolLen = 1 := by omega
  subst hplEq
  refine ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    hVal, houts, hows, by simpa using hpHi, by simpa using hpBeta, hTolW, hFlagsW, hKW, hDmW,
    hNcW, hNeW, fun {R} _ => ?_⟩
  obtain ⟨hEnt, hDom, hPerS⟩ := hArch (R := R)
  have h0 := hEnt 0 (by simp [decodePool, TopMPool.len])
  refine ⟨h0.1, h0.2, fun β' hβ' => ?_⟩
  by_cases hs : suppEqR β' (fun j => ArchimedeanField.ofRat (R := R)
      ((decodePool P.p pHiWs pBetaWs 1).beta 0 j))
  · exact hPerS 0 (by simp [decodePool, TopMPool.len]) β' hβ' hs
  · have hnot : ∀ a < (decodePool P.p pHiWs pBetaWs 1).len,
        ¬ suppEqR β' (fun j => ArchimedeanField.ofRat (R := R)
          ((decodePool P.p pHiWs pBetaWs 1).beta a j)) := fun a ha => by
      simp only [decodePool, TopMPool.len, List.length_map, List.length_range] at ha
      have : a = 0 := by omega
      subst this; exact hs
    have h2 := hDom β' hβ' hnot
    exact ⟨h2.2.2.1, h2.2.2.2⟩

/-- **Master Theorem 4b — Unbounded-Box (`Option Rat`, zero `hlo`/`hhi`/`hcurv`) Universal
`[ArchimedeanField R]` (`ℝ^p`) Best-`M` Rashomon Soundness (`<= std3`):** -/
public theorem l0_card_checker_rashomon_unbounded_archimedean_of_post.{u} (outLen : Nat)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hpost : bwenL0CardCheckerPost outLen ins obs) (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64)
      (poolLen : Nat),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
      L0C1ValidProb P lam0 flagsBit nCompsBit.toNat compId ∧
      ∀ {R : Type u} [ArchimedeanField R],
        let pool := decodePool P.p pHiWs pBetaWs poolLen
        (∀ a : Nat, a < pool.len →
          L0C1UnboundedFeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
            (fun j => ArchimedeanField.ofRat (pool.beta a j)) ∧
          P.l0ObjR lam0 (fun j => ArchimedeanField.ofRat (R := R) (pool.beta a j)) ≤
            ArchimedeanField.ofRat (R := R) (pool.pHi a)) ∧
        (∀ β' : Fin P.p → R,
          L0C1UnboundedFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
          (∀ a : Nat, a < pool.len →
            ¬ suppEqR β' (fun j => ArchimedeanField.ofRat (pool.beta a j))) →
          pool.len = poolM ∧ 0 < poolM ∧
            ArchimedeanField.ofRat (R := R) (pool.pHi (poolM - 1)) - P.l0ObjR lam0 β' ≤
              ArchimedeanField.ofRat (f64ValRat tolBit) ∧
            P.l0ObjR lam0 (fun j => ArchimedeanField.ofRat (pool.beta (poolM - 1) j)) -
              P.l0ObjR lam0 β' ≤ ArchimedeanField.ofRat (f64ValRat tolBit)) ∧
        (∀ a : Nat, a < pool.len →
          ∀ β' : Fin P.p → R,
            L0C1UnboundedFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
            suppEqR β' (fun j => ArchimedeanField.ofRat (pool.beta a j)) →
            ArchimedeanField.ofRat (R := R) (pool.pHi a) - P.l0ObjR lam0 β' ≤
              ArchimedeanField.ofRat (f64ValRat tolBit) ∧
            P.l0ObjR lam0 (fun j => ArchimedeanField.ofRat (pool.beta a j)) - P.l0ObjR lam0 β' ≤
              ArchimedeanField.ofRat (f64ValRat tolBit)) := by
  obtain ⟨_, outBs, wb', houts, houtEq, hW⟩ := hpost
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, poolM', _, hpB', hcB', hows', _, _, _, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    _, _, _, hM', _, _, _, _, hDmOk, howL, how0, _, _, _, how4, _, how6, how7, hpl1, hplM,
    hForP⟩ := hW hrc hi
  have hpwsEq : pws' = pws := bytes64_inj_l0c1 (hpB'.trans hpBytes.symm)
  have hcwsEq : cws' = cws := bytes64_inj_l0c1 (hcB'.trans hcBytes.symm)
  subst hpwsEq; subst hcwsEq
  have hMEq : poolM' = poolM := by rw [hM', ← hFlagsW, ← hpoolM]
  subst hMEq
  have hNoShF : l0c1IsSharded flagsBit = false := by rwa [← hFlagsW]
  obtain ⟨hpHiB, hpBetaB, hpHiL, hpBetaL, _, _, hPFin, hValid, _, hInv⟩ := hForP P hdecP
  have hr := l0c1_empty_to_rashomon_opt (l0c1_poolInv_unsharded hFlagsW hNoShF hInv)
  have hdmin : l0c1HasMinEff flagsBit = true → 0 ≤ f64ValRat dminBit := fun hmf => by
    simp only [hmf, ↓reduceIte] at hDmOk; exact Rat.le_of_lt hDmOk.2
  refine ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, houts, ?_, ?_, ?_, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW, howL, how0, how4, how6,
    how7, hpHiL, hpBetaL, hpl1, hplM, hPFin, hValid,
    fun {_R} _ => l0c1_rashomon_unbounded_lift_to_archimedean hValid hdmin hr.1 hr.2.1 hr.2.2.1⟩
  · rw [houtEq, take_prefix_of_take wb' (by omega)]; exact hows'
  · rw [houtEq, drop_take_of_take wb' (by omega)]; exact hpHiB
  · rw [houtEq, drop_take_of_take wb' (by omega)]; exact hpBetaB

/-- **Master Theorem 5b — Unbounded-Box (`Option Rat`, zero `hlo`/`hhi`/`hcurv`) Universal
`[ArchimedeanField R]` (`ℝ^p`) Global Optimality (`M = 1`, `<= std3`):** -/
public theorem l0_card_checker_global_opt_unbounded_archimedean_of_post.{u} (outLen : Nat)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM1 : l0c1PoolM (cws.getD 3 0#64) = 1)
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hpost : bwenL0CardCheckerPost outLen ins obs) (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
      L0C1ValidProb P lam0 flagsBit nCompsBit.toNat compId ∧
      ∀ {R : Type u} [ArchimedeanField R],
        let pool := decodePool P.p pHiWs pBetaWs 1
        L0C1UnboundedFeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
          (fun j => ArchimedeanField.ofRat (pool.beta 0 j)) ∧
        P.l0ObjR lam0 (fun j => ArchimedeanField.ofRat (R := R) (pool.beta 0 j)) ≤
          ArchimedeanField.ofRat (R := R) (pool.pHi 0) ∧
        ∀ β' : Fin P.p → R,
          L0C1UnboundedFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
          ArchimedeanField.ofRat (R := R) (pool.pHi 0) - P.l0ObjR lam0 β' ≤
            ArchimedeanField.ofRat (f64ValRat tolBit) ∧
          P.l0ObjR lam0 (fun j => ArchimedeanField.ofRat (pool.beta 0 j)) - P.l0ObjR lam0 β' ≤
            ArchimedeanField.ofRat (f64ValRat tolBit) := by
  have hout' : bwenOutHdrBytes + 8 * 1 + 8 * (1 * P.p) ≤ outLen := by simpa using houtFit
  obtain ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, houts, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    _, _, _, _, _, _, _, hpl1, hplM, _, hVal, hArch⟩ :=
    l0_card_checker_rashomon_unbounded_archimedean_of_post.{u} outLen hi hpBytes hdecP
      hcBytes hpoolM1.symm hNoShard hout' hpost hrc
  have hplEq : poolLen = 1 := by omega
  subst hplEq
  refine ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    houts, hows, by simpa using hpHi, by simpa using hpBeta, hTolW, hFlagsW, hKW, hDmW,
    hNcW, hNeW, hVal, fun {R} _ => ?_⟩
  obtain ⟨hEnt, hDom, hPerS⟩ := hArch (R := R)
  have h0 := hEnt 0 (by simp [decodePool, TopMPool.len])
  refine ⟨h0.1, h0.2, fun β' hβ' => ?_⟩
  by_cases hs : suppEqR β' (fun j => ArchimedeanField.ofRat (R := R)
      ((decodePool P.p pHiWs pBetaWs 1).beta 0 j))
  · exact hPerS 0 (by simp [decodePool, TopMPool.len]) β' hβ' hs
  · have hnot : ∀ a < (decodePool P.p pHiWs pBetaWs 1).len,
        ¬ suppEqR β' (fun j => ArchimedeanField.ofRat (R := R)
          ((decodePool P.p pHiWs pBetaWs 1).beta a j)) := fun a ha => by
      simp only [decodePool, TopMPool.len, List.length_map, List.length_range] at ha
      have : a = 0 := by omega
      subst this; exact hs
    have h2 := hDom β' hβ' hnot
    exact ⟨h2.2.2.1, h2.2.2.2⟩

private theorem l0c1ShardMatchesRoot_of_take {p poolM rOutLen wOutLen : Nat}
    {rootCws shardCws : List (BitVec 64)} {rootWb shardWb : List UInt8}
    (hR : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * p) ≤ rOutLen)
    (hW : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * p) ≤ wOutLen)
    (hM : L0C1ShardMatchesRoot p poolM rootCws shardCws
      (rootWb.take rOutLen) (shardWb.take wOutLen)) :
    L0C1ShardMatchesRoot p poolM rootCws shardCws rootWb shardWb := by
  refine ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · have h1 := hM.2.2.2.2.2.2.1
    rwa [drop_take_of_take shardWb (by omega), drop_take_of_take rootWb (by omega)] at h1
  · have h2 := hM.2.2.2.2.2.2.2.1
    rwa [drop_take_of_take shardWb (by omega), drop_take_of_take rootWb (by omega)] at h2
  · have h3 := hM.2.2.2.2.2.2.2.2
    unfold bwenOutHdrBytes at hR hW
    rwa [drop_take_of_take shardWb (by omega), drop_take_of_take rootWb (by omega)] at h3

/-- **Master Theorem 6 — Parallel Frontier-Forest Top-`M` Rashomon Soundness (`of_posts`, `ℚ^p`
and EVERY `[ArchimedeanField R]`, ZERO Concurrency Axioms, `<= std3`):** -/
public theorem l0_card_checker_frontier_forest_of_posts.{u}
    {rootOutLen : Nat} {rootIns : Array (List UInt8)} {rootObs : NativeObs}
    (hiR : 1 < rootIns.size)
    {pws rootCws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = rootIns[0]) (hdecP : decodeProbWords pws = some P)
    (hRootB : bytes64 rootCws = rootIns[1])
    (hpoolM : poolM = l0c1PoolM (rootCws.getD 3 0#64))
    (hRootNoInit : l0c1HasShardInit (rootCws.getD 3 0#64) = false)
    (hRootDef : l0c1HasShardDefer (rootCws.getD 3 0#64) = true)
    (hRootFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ rootOutLen)
    (hRootPost : bwenL0CardCheckerPost rootOutLen rootIns rootObs) (hRootRc : rootObs.rc = 1#64)
    {S : Nat} (hSLen : S = (l0c1DeferredNodes P.n P.p rootCws).length)
    (wOutLen : Fin S → Nat) (wIns : Fin S → Array (List UInt8)) (wObs : Fin S → NativeObs)
    (shardCws : Fin S → List (BitVec 64))
    (hiW : ∀ s, 1 < (wIns s).size)
    (hSameProb : ∀ s, (wIns s)[0]'(by have := hiW s; omega) = rootIns[0])
    (hShB : ∀ s, bytes64 (shardCws s) = (wIns s)[1]'(hiW s))
    (hShInit : ∀ s, l0c1HasShardInit ((shardCws s).getD 3 0#64) = true)
    (hShNoDef : ∀ s, l0c1HasShardDefer ((shardCws s).getD 3 0#64) = false)
    (hShNode : ∀ s : Fin S, l0c1InitNode P.p ((shardCws s).getD 3 0#64) (shardCws s) =
      (l0c1DeferredNodes P.n P.p rootCws)[s.val]'(by omega))
    (hShFit : ∀ s, bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ wOutLen s)
    (hShPost : ∀ s, bwenL0CardCheckerPost (wOutLen s) (wIns s) (wObs s))
    (hShRc : ∀ s, (wObs s).rc = 1#64)
    (hShMatch : ∀ s rootOutBs wOutBs, rootObs.outs = #[rootOutBs] → (wObs s).outs = #[wOutBs] →
      L0C1ShardMatchesRoot P.p poolM rootCws (shardCws s) rootOutBs wOutBs) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
      rootObs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let tolBit := rootCws.getD 2 0#64
      let flagsBit := rootCws.getD 3 0#64
      let kBit := rootCws.getD 4 0#64
      let dminBit := rootCws.getD 5 0#64
      let lam0 : RVec P.p := fun j => f64ValRat (rootCws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (rootCws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      let cfg := l0c1ToParSpec P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      ParTopMRashomonOpt P cfg poolM pool (f64ValRat tolBit) ∧
      (∀ {R : Type u} [ArchimedeanField R],
        ParTopMRashomonOptR (R := R) P cfg poolM pool (f64ValRat tolBit)) := by
  subst hSLen
  obtain ⟨_, rootOutBs, rootWb, hRootOuts, hRootTake, hRootW⟩ := hRootPost
  have hShEx : ∀ s, ∃ (wOutBs wWb : List UInt8),
      (wObs s).outs = #[wOutBs] ∧ wOutBs = wWb.take (wOutLen s) ∧
      BwenL0CardCheckerBytesWitness rootIns[0] ((wIns s)[1]'(hiW s)) wWb := fun s => by
    obtain ⟨_, wOutBs, wWb, hwOuts, hwTake, hwW⟩ := hShPost s
    have hW := hwW (hShRc s) (hiW s)
    rw [hSameProb s] at hW
    exact ⟨wOutBs, wWb, hwOuts, hwTake, hW⟩
  let shardWb : Fin (l0c1DeferredNodes P.n P.p rootCws).length → List UInt8 :=
    fun s => Classical.choose (Classical.choose_spec (hShEx s))
  have hShSpec : ∀ s,
      L0C1ShardMatchesRoot P.p poolM rootCws (shardCws s) rootWb (shardWb s) ∧
      BwenL0CardCheckerBytesWitness rootIns[0] ((wIns s)[1]'(hiW s)) (shardWb s) := fun s => by
    have hs := Classical.choose_spec (Classical.choose_spec (hShEx s))
    have hm := hShMatch s rootOutBs (Classical.choose (hShEx s)) hRootOuts hs.1
    rw [hRootTake, hs.2.1] at hm
    exact ⟨l0c1ShardMatchesRoot_of_take hRootFit (hShFit s) hm, hs.2.2⟩
  obtain ⟨ows, pHiWs, pBetaWs, poolLen, hows, hpHi, hpBeta, howL, how0, how4, how6, how7, hpHiL,
    hpBetaL, hpl1, hplM, hPFin, hOptQ, hOptR⟩ :=
    l0c1_frontier_forest_witness_sound.{u} hpBytes hdecP hRootB hpoolM hRootNoInit hRootDef
      (hRootW hRootRc hiR) shardCws (fun s => (wIns s)[1]'(hiW s)) shardWb hShB hShInit hShNoDef
      hShNode (fun s => (hShSpec s).1) (fun s => (hShSpec s).2)
  refine ⟨rootOutBs, ows, pHiWs, pBetaWs, poolLen, hRootOuts, ?_, ?_, ?_, howL, how0, how4, how6,
    how7, hpHiL, hpBetaL, hpl1, hplM, hPFin, hOptQ, hOptR⟩
  · rw [hRootTake, take_prefix_of_take rootWb (by omega)]; exact hows
  · rw [hRootTake, drop_take_of_take rootWb (by omega)]; exact hpHi
  · rw [hRootTake, drop_take_of_take rootWb (by omega)]; exact hpBeta

/-- **Master Theorem 7 — Parallel Frontier-Forest Top-`M` Rashomon Soundness (`Returns`, `ℚ^p`
and `[ArchimedeanField R]`, ZERO Concurrency Axioms, `<= std3`):** -/
public theorem l0_card_checker_frontier_forest_sound.{u}
    {rootWorkLen rootOutLen : Nat} {hRootOut : rootOutLen ≤ rootWorkLen}
    {rootIns : Array (List UInt8)} {rootObs : NativeObs} (hiR : 1 < rootIns.size)
    {pws rootCws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = rootIns[0]) (hdecP : decodeProbWords pws = some P)
    (hRootB : bytes64 rootCws = rootIns[1])
    (hpoolM : poolM = l0c1PoolM (rootCws.getD 3 0#64))
    (hRootNoInit : l0c1HasShardInit (rootCws.getD 3 0#64) = false)
    (hRootDef : l0c1HasShardDefer (rootCws.getD 3 0#64) = true)
    (hRootFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ rootOutLen)
    (hRootRet : (bwenL0CardCheckerProc rootWorkLen rootOutLen hRootOut).Returns rootIns rootObs)
    (hRootRc : rootObs.rc = 1#64)
    {S : Nat} (hSLen : S = (l0c1DeferredNodes P.n P.p rootCws).length)
    (wWorkLen wOutLen : Fin S → Nat) (hwOut : ∀ s, wOutLen s ≤ wWorkLen s)
    (wIns : Fin S → Array (List UInt8)) (wObs : Fin S → NativeObs)
    (shardCws : Fin S → List (BitVec 64))
    (hiW : ∀ s, 1 < (wIns s).size)
    (hSameProb : ∀ s, (wIns s)[0]'(by have := hiW s; omega) = rootIns[0])
    (hShB : ∀ s, bytes64 (shardCws s) = (wIns s)[1]'(hiW s))
    (hShInit : ∀ s, l0c1HasShardInit ((shardCws s).getD 3 0#64) = true)
    (hShNoDef : ∀ s, l0c1HasShardDefer ((shardCws s).getD 3 0#64) = false)
    (hShNode : ∀ s : Fin S, l0c1InitNode P.p ((shardCws s).getD 3 0#64) (shardCws s) =
      (l0c1DeferredNodes P.n P.p rootCws)[s.val]'(by omega))
    (hShFit : ∀ s, bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ wOutLen s)
    (hShRet : ∀ s, (bwenL0CardCheckerProc (wWorkLen s) (wOutLen s) (hwOut s)).Returns
      (wIns s) (wObs s))
    (hShRc : ∀ s, (wObs s).rc = 1#64)
    (hShMatch : ∀ s rootOutBs wOutBs, rootObs.outs = #[rootOutBs] → (wObs s).outs = #[wOutBs] →
      L0C1ShardMatchesRoot P.p poolM rootCws (shardCws s) rootOutBs wOutBs) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
      rootObs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let tolBit := rootCws.getD 2 0#64
      let flagsBit := rootCws.getD 3 0#64
      let kBit := rootCws.getD 4 0#64
      let dminBit := rootCws.getD 5 0#64
      let lam0 : RVec P.p := fun j => f64ValRat (rootCws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (rootCws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      let cfg := l0c1ToParSpec P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      ParTopMRashomonOpt P cfg poolM pool (f64ValRat tolBit) ∧
      (∀ {R : Type u} [ArchimedeanField R],
        ParTopMRashomonOptR (R := R) P cfg poolM pool (f64ValRat tolBit)) :=
  l0_card_checker_frontier_forest_of_posts.{u} hiR hpBytes hdecP hRootB hpoolM hRootNoInit hRootDef
    hRootFit (NativeProc.post_of_returns hRootRet) hRootRc hSLen wOutLen wIns wObs shardCws hiW
    hSameProb hShB hShInit hShNoDef hShNode hShFit (fun s => NativeProc.post_of_returns (hShRet s))
    hShRc hShMatch

/-- **Master Theorem 8 — Recursive Straggler Re-Split DAG Top-`M` Rashomon Soundness (`Returns`,
`ℚ^p` and `[ArchimedeanField R]`, ZERO Concurrency Axioms, `<= std3`):** -/
public theorem l0_card_checker_resplit_dag_sound.{u}
    {rootWorkLen rootOutLen N : Nat} {hRootOut : rootOutLen ≤ rootWorkLen}
    {rootIns : Array (List UInt8)} {rootObs : NativeObs} (hiR : 1 < rootIns.size)
    {pws rootCws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = rootIns[0]) (hdecP : decodeProbWords pws = some P)
    (hRootB : bytes64 rootCws = rootIns[1])
    (hpoolM : poolM = l0c1PoolM (rootCws.getD 3 0#64))
    (hRootNoInit : l0c1HasShardInit (rootCws.getD 3 0#64) = false)
    (hRootDef : l0c1HasShardDefer (rootCws.getD 3 0#64) = true)
    (hRootFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ rootOutLen)
    (hRootRet : (bwenL0CardCheckerProc rootWorkLen rootOutLen hRootOut).Returns rootIns rootObs)
    (hRootRc : rootObs.rc = 1#64)
    (wWorkLen wOutLen : Fin N → Nat) (hwOut : ∀ i, wOutLen i ≤ wWorkLen i)
    (wIns : Fin N → Array (List UInt8)) (wObs : Fin N → NativeObs)
    (shardCws : Fin N → List (BitVec 64)) (rank : Fin N → Nat)
    (hiW : ∀ i, 1 < (wIns i).size)
    (hSameProb : ∀ i, (wIns i)[0]'(by have := hiW i; omega) = rootIns[0])
    (hShB : ∀ i, bytes64 (shardCws i) = (wIns i)[1]'(hiW i))
    (hShInit : ∀ i, l0c1HasShardInit ((shardCws i).getD 3 0#64) = true)
    (hShFit : ∀ i, bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ wOutLen i)
    (hShRet : ∀ i, (bwenL0CardCheckerProc (wWorkLen i) (wOutLen i) (hwOut i)).Returns
      (wIns i) (wObs i))
    (hShRc : ∀ i, (wObs i).rc = 1#64)
    (hShMatch : ∀ i rootOutBs wOutBs, rootObs.outs = #[rootOutBs] → (wObs i).outs = #[wOutBs] →
      L0C1ShardMatchesRoot P.p poolM rootCws (shardCws i) rootOutBs wOutBs)
    (hRootCov : ∀ nd ∈ l0c1DeferredNodes P.n P.p rootCws,
      ∃ i : Fin N, l0c1InitNode P.p ((shardCws i).getD 3 0#64) (shardCws i) = nd)
    (hDagEdges : ∀ i : Fin N, l0c1HasShardDefer ((shardCws i).getD 3 0#64) = true →
      ∀ nd ∈ l0c1DeferredNodes P.n P.p (shardCws i),
        ∃ j : Fin N, rank j < rank i ∧
          l0c1InitNode P.p ((shardCws j).getD 3 0#64) (shardCws j) = nd) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
      rootObs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let tolBit := rootCws.getD 2 0#64
      let flagsBit := rootCws.getD 3 0#64
      let kBit := rootCws.getD 4 0#64
      let dminBit := rootCws.getD 5 0#64
      let lam0 : RVec P.p := fun j => f64ValRat (rootCws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (rootCws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      let cfg := l0c1ToParSpec P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      ParTopMRashomonOpt P cfg poolM pool (f64ValRat tolBit) ∧
      (∀ {R : Type u} [ArchimedeanField R],
        ParTopMRashomonOptR (R := R) P cfg poolM pool (f64ValRat tolBit)) := by
  obtain ⟨_, rootOutBs, rootWb, hRootOuts, hRootTake, hRootW⟩ :=
    NativeProc.post_of_returns hRootRet
  have hShEx : ∀ i, ∃ (wOutBs wWb : List UInt8),
      (wObs i).outs = #[wOutBs] ∧ wOutBs = wWb.take (wOutLen i) ∧
      BwenL0CardCheckerBytesWitness rootIns[0] ((wIns i)[1]'(hiW i)) wWb := fun i => by
    obtain ⟨_, wOutBs, wWb, hwOuts, hwTake, hwW⟩ := NativeProc.post_of_returns (hShRet i)
    have hW := hwW (hShRc i) (hiW i)
    rw [hSameProb i] at hW
    exact ⟨wOutBs, wWb, hwOuts, hwTake, hW⟩
  let shardWb : Fin N → List UInt8 := fun i => Classical.choose (Classical.choose_spec (hShEx i))
  have hShSpec : ∀ i,
      L0C1ShardMatchesRoot P.p poolM rootCws (shardCws i) rootWb (shardWb i) ∧
      BwenL0CardCheckerBytesWitness rootIns[0] ((wIns i)[1]'(hiW i)) (shardWb i) := fun i => by
    have hs := Classical.choose_spec (Classical.choose_spec (hShEx i))
    have hm := hShMatch i rootOutBs (Classical.choose (hShEx i)) hRootOuts hs.1
    rw [hRootTake, hs.2.1] at hm
    exact ⟨l0c1ShardMatchesRoot_of_take hRootFit (hShFit i) hm, hs.2.2⟩
  obtain ⟨ows, pHiWs, pBetaWs, poolLen, hows, hpHi, hpBeta, howL, how0, how4, how6, how7, hpHiL,
    hpBetaL, hpl1, hplM, hPFin, hOptQ, hOptR⟩ :=
    l0c1_resplit_dag_witness_sound.{u} hpBytes hdecP hRootB hpoolM hRootNoInit hRootDef
      (hRootW hRootRc hiR) shardCws (fun i => (wIns i)[1]'(hiW i)) shardWb rank hShB hShInit
      (fun i => (hShSpec i).1) (fun i => (hShSpec i).2) hRootCov hDagEdges
  refine ⟨rootOutBs, ows, pHiWs, pBetaWs, poolLen, hRootOuts, ?_, ?_, ?_, howL, how0, how4, how6,
    how7, hpHiL, hpBetaL, hpl1, hplM, hPFin, hOptQ, hOptR⟩
  · rw [hRootTake, take_prefix_of_take rootWb (by omega)]; exact hows
  · rw [hRootTake, drop_take_of_take rootWb (by omega)]; exact hpHi
  · rw [hRootTake, drop_take_of_take rootWb (by omega)]; exact hpBeta

#assert_std3 bwenL0CardCheckerUnit
#assert_std3 bwenL0CardCheckerInterpReal
#assert_std3 bwenL0CardChecker_callSpec
#assert_std3 bwenL0CardCheckerProc
#assert_std3 l0_card_checker_rashomon_sound
#assert_std3 l0_card_checker_global_opt_sound
#assert_std3 l0_card_checker_min_effect_rashomon_sound
#assert_std3 l0_card_checker_rashomon_archimedean_of_post
#assert_std3 l0_card_checker_global_opt_archimedean_of_post
#assert_std3 l0_card_checker_rashomon_unbounded_archimedean_of_post
#assert_std3 l0_card_checker_global_opt_unbounded_archimedean_of_post
#assert_std3 l0_card_checker_frontier_forest_of_posts
#assert_std3 l0_card_checker_frontier_forest_sound
#assert_std3 l0_card_checker_resplit_dag_sound

end LeanQbe.T.Examples.NumOpt
