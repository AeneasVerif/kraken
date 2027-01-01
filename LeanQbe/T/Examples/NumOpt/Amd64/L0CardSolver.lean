/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardSolverImg
public import LeanQbe.T.Examples.NumOpt.Proc.L0Card
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import Init.Grind
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Realization of `bwenL0CardSolverUnit` (`55` fns, `4` exports)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenL0CardSolverReal : Realization byteSem bwenL0CardSolverUnit`
  (`@[native_realization]`, exporting `bwen_l0_card_solve_bytes`, `bwen_l0_card_path_bytes`,
  `bwen_l0_card_solve_arena`, and `bwen_l0_card_path_arena`).
- `bwenL0CardSolverX64_spec` / `bwenL0CardPathX64_spec` / `_arena_spec`: closed host-free x86-64
  `CodeImage.Spec` under `byteSem`.
- `bwenL0CardSolverX64_total_returns` / `bwenL0CardPathX64_total_returns`: total halting under
  closed x86-64 `byteSem` via `Realization.exists_returns`.
- `bwenL0CardSolverX64_topm_rashomon_sound`, `bwenL0CardSolverX64_global_opt_sound`,
  `bwenL0CardPathX64_sound` (plus `[ArchimedeanField R]` lifts onto ALL `R^p`!).
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardSolver

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Amd64.Native
open Kraken.X64
open LeanQbe.T.Examples.NumOpt.Amd64.L0Card
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedTreeCoercive
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedSpecs
open LeanQbe.T.Examples.GrindCheckers.Common

public theorem bwenL0CardSolverImg_ok :
    ImageOk bwenL0CardSolverImg
      ["bwen_l0_card_solve_bytes", "bwen_l0_card_path_bytes",
       "bwen_l0_card_solve_arena", "bwen_l0_card_path_arena"] :=
  ImageOk.of_checkValidNat bwenL0CardSolverImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `bwenL0CardSolverUnit` (`55` fns,
`abiClean`, `<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenL0CardSolverReal :
    Realization byteSem bwenL0CardSolverUnit :=
  realizeLinked_inlinePlan bwenL0CardSolverUnit Convex.numOptInlPlan
    bwenL0CardSolverCert (by decide)
    bwenL0CardSolverImg
    ["bwen_l0_card_solve_bytes", "bwen_l0_card_path_bytes",
     "bwen_l0_card_solve_arena", "bwen_l0_card_path_arena"]
    bwenL0CardSolverImg_ok
    bwenL0CardSolverImg.hostOf bwenL0CardSolverImg.loaded
    bwenL0CardSolver_abiClean bwenL0CardSolver_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `bwen_l0_card_solve_bytes`. -/
public theorem bwenL0CardSolverX64_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenL0CardSolverImg.Spec byteSem (bwenL0CardSolverDom workLen outLen)
      "bwen_l0_card_solve_bytes"
      (bwenL0CardSolverAbi workLen outLen) (bwenL0CardSolverPost outLen) :=
  bwenL0CardSolverReal.lift List.mem_cons_self
    (bwenL0CardSolver_callSpec workLen outLen hout)

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `bwen_l0_card_path_bytes`. -/
public theorem bwenL0CardPathX64_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenL0CardSolverImg.Spec byteSem (bwenL0CardSolverDom workLen outLen)
      "bwen_l0_card_path_bytes"
      (bwenL0CardSolverAbi workLen outLen) (bwenL0CardPathPost outLen) :=
  bwenL0CardSolverReal.lift (List.mem_cons_of_mem _ List.mem_cons_self)
    (bwenL0CardPath_callSpec workLen outLen hout)

/-- Closed host-free arena x86-64 `CodeImage.Spec` (`byteSem`) for `bwen_l0_card_solve_arena`. -/
public theorem bwenL0CardSolverX64_arena_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenL0CardSolverImg.Spec byteSem (bwenL0CardSolverDom workLen outLen)
      "bwen_l0_card_solve_arena"
      (bwenL0CardSolverAbi workLen outLen) (bwenL0CardSolverPost outLen) :=
  bwenL0CardSolverReal.lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (bwenL0CardSolverArena_callSpec workLen outLen hout)

/-- Closed host-free arena x86-64 `CodeImage.Spec` (`byteSem`) for `bwen_l0_card_path_arena`. -/
public theorem bwenL0CardPathX64_arena_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenL0CardSolverImg.Spec byteSem (bwenL0CardSolverDom workLen outLen)
      "bwen_l0_card_path_arena"
      (bwenL0CardSolverAbi workLen outLen) (bwenL0CardPathPost outLen) :=
  bwenL0CardSolverReal.lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (bwenL0CardPathArena_callSpec workLen outLen hout)

/-- **Total Termination (`<= std3`):** On every admitted input, `bwenL0CardSolverImg` terminates
at `"bwen_l0_card_solve_arena"` under closed x86-64 `byteSem` and satisfies
`bwenL0CardSolverPost`. -/
public theorem bwenL0CardSolverX64_total_returns (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) {ins : NativeInputs}
    (hdom : bwenL0CardSolverDom workLen outLen ins = true) :
    ∃ obs, bwenL0CardSolverImg.Returns byteSem "bwen_l0_card_solve_arena"
        (bwenL0CardSolverAbi workLen outLen) ins obs ∧
      (bwenL0CardSolverArenaProc workLen outLen hout).Returns ins obs ∧
      bwenL0CardSolverPost outLen ins obs :=
  bwenL0CardSolverReal.exists_returns (P := bwenL0CardSolverArenaProc workLen outLen hout)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom

/-- **Total Termination (`<= std3`):** On every admitted input, `bwenL0CardSolverImg` terminates
at `"bwen_l0_card_path_arena"` under closed x86-64 `byteSem` and satisfies `bwenL0CardPathPost`. -/
public theorem bwenL0CardPathX64_total_returns (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) {ins : NativeInputs}
    (hdom : bwenL0CardSolverDom workLen outLen ins = true) :
    ∃ obs, bwenL0CardSolverImg.Returns byteSem "bwen_l0_card_path_arena"
        (bwenL0CardSolverAbi workLen outLen) ins obs ∧
      (bwenL0CardPathArenaProc workLen outLen hout).Returns ins obs ∧
      bwenL0CardPathPost outLen ins obs :=
  bwenL0CardSolverReal.exists_returns (P := bwenL0CardPathArenaProc workLen outLen hout)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    hdom

/-- **Closed x86-64 Extension 3 Theorem — Best-`M` Rashomon Global Optimality & Completeness
(`<= std3`).** -/
public theorem bwenL0CardSolverX64_topm_rashomon_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = ((cws.getD 2 0#64 >>> 8) &&& 255#64).toNat)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hdom : bwenL0CardSolverDom workLen outLen ins = true)
    (hret : bwenL0CardSolverImg.Returns byteSem "bwen_l0_card_solve_bytes"
      (bwenL0CardSolverAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p)
      (tolBit maxNodesBit flagsBit kBit : BitVec 64) (poolLen : Nat),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      L0CardValidProb P lam0 ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 8#64) = 0#64 ∧
      poolM = ((flagsBit >>> 8) &&& 255#64).toNat ∧
      1 ≤ poolM ∧ poolM ≤ l0CardMaxM ∧ kBit.toNat ≤ P.p ∧
      (if (flagsBit &&& 4#64) == 0#64 then
         cws.length = 4 + P.p
       else
         ∃ warmCnt : Nat,
           cws.getD (4 + P.p) 0#64 = BitVec.ofNat 64 warmCnt ∧
           warmCnt ≤ poolM ∧ cws.length = 5 + P.p + warmCnt * P.p) ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
      ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let mode := decodeCardMode flagsBit kBit.toNat
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      UnifiedTopMPoolValid P lam0 mode poolM pool ∧
      (∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β →
        (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
        pool.len = poolM ∧ 0 < poolM ∧
          pool.pHi (poolM - 1) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
          unifiedL0Obj P lam0 (pool.beta (poolM - 1)) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
      (∀ a : Nat, a < pool.len → ∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β →
        suppEq β (pool.beta a) →
        pool.pHi a - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
          unifiedL0Obj P lam0 (pool.beta a) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
      (∀ f : Fin poolM → RVec P.p,
        (∀ i : Fin poolM, P.BoxFeas (f i) ∧ CardFeas mode (f i)) →
        (∀ i j : Fin poolM, i ≠ j → ¬ suppEq (f i) (f j)) →
        pool.len = poolM) :=
  l0_card_topm_rashomon_sound workLen outLen hout hi hpBytes hdecP hcBytes hpoolM houtFit
    (bwenL0CardSolverReal.returns (P := bwenL0CardSolverProc workLen outLen hout)
      List.mem_cons_self hdom hret) hrc

/-- **Closed x86-64 Extension 1 Theorem — Cardinality-Capped & Exact Global Optimality
(`<= std3`).** -/
public theorem bwenL0CardSolverX64_global_opt_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = ((cws.getD 2 0#64 >>> 8) &&& 255#64).toNat)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hdom : bwenL0CardSolverDom workLen outLen ins = true)
    (hret : bwenL0CardSolverImg.Returns byteSem "bwen_l0_card_solve_bytes"
      (bwenL0CardSolverAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p)
      (tolBit maxNodesBit flagsBit kBit : BitVec 64) (poolLen : Nat),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      L0CardValidProb P lam0 ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 8#64) = 0#64 ∧
      poolM = ((flagsBit >>> 8) &&& 255#64).toNat ∧
      1 ≤ poolM ∧ poolM ≤ l0CardMaxM ∧ kBit.toNat ≤ P.p ∧
      (if (flagsBit &&& 4#64) == 0#64 then
         cws.length = 4 + P.p
       else
         ∃ warmCnt : Nat,
           cws.getD (4 + P.p) 0#64 = BitVec.ofNat 64 warmCnt ∧
           warmCnt ≤ poolM ∧ cws.length = 5 + P.p + warmCnt * P.p) ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
      ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let mode := decodeCardMode flagsBit kBit.toNat
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      (poolM = 1 →
        poolLen = 1 ∧
        P.BoxFeas (pool.beta 0) ∧ CardFeas mode (pool.beta 0) ∧
        unifiedL0Obj P lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
        ∀ γ : RVec P.p, P.BoxFeas γ → CardFeas mode γ →
          pool.pHi 0 - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit ∧
          unifiedL0Obj P lam0 (pool.beta 0) - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit) :=
  l0_card_global_opt_sound workLen outLen hout hi hpBytes hdecP hcBytes hpoolM houtFit
    (bwenL0CardSolverReal.returns (P := bwenL0CardSolverProc workLen outLen hout)
      List.mem_cons_self hdom hret) hrc

/-- **Closed x86-64 Extension 2 Theorem — Globally-Optimal Cardinality-Capped Path (`‖β‖₀ ≤ q`,
`q = 1..Q`) & Monotonicity (`<= std3`).** -/
public theorem bwenL0CardPathX64_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {Q : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hQ : Q = (cws.getD 3 0#64).toNat)
    (houtFit : bwenOutHdrBytes + 8 * Q + 8 * (Q * P.p) ≤ outLen)
    (hdom : bwenL0CardSolverDom workLen outLen ins = true)
    (hret : bwenL0CardSolverImg.Returns byteSem "bwen_l0_card_path_bytes"
      (bwenL0CardSolverAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p)
      (tolBit maxNodesBit flagsBit qBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * Q) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * Q)).take (8 * (Q * P.p)) ∧
      L0CardValidProb P lam0 ∧
      cws.length = 4 + P.p ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = qBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 13#64) = 8#64 ∧ ((flagsBit >>> 8) &&& 255#64) = 1#64 ∧
      Q = qBit.toNat ∧ 1 ≤ Q ∧ Q ≤ P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 1 0#64 = qBit ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 P.n ∧ ows.getD 7 0#64 = BitVec.ofNat 64 P.p ∧
      pHiWs.length = Q ∧ pBetaWs.length = Q * P.p ∧ PoolWordsFinite P.p Q pHiWs pBetaWs ∧
      let pathPHi : Nat → Rat := fun q => f64ValRat (pHiWs.getD (q - 1) 0#64)
      let pathBeta : Nat → RVec P.p := fun q j =>
        f64ValRat (pBetaWs.getD ((q - 1) * P.p + j.val) 0#64)
      UnifiedL0CardPathCertified P lam0 Q (f64ValRat tolBit) pathPHi pathBeta ∧
      (∀ q₁ q₂ : Nat, 1 ≤ q₁ → q₁ ≤ q₂ → q₂ ≤ Q →
        unifiedL0Obj P lam0 (pathBeta q₂) ≤ unifiedL0Obj P lam0 (pathBeta q₁) + f64ValRat tolBit) :=
  l0_card_path_sound workLen outLen hout hi hpBytes hdecP hcBytes hQ houtFit
    (bwenL0CardSolverReal.returns (P := bwenL0CardPathProc workLen outLen hout)
      (List.mem_cons_of_mem _ List.mem_cons_self) hdom hret) hrc

/-- Convert a finite-box `L0CardValidProb` `UnifiedProb` into an exact `L0BwenProb`. -/
@[expose] public def cardToL0BwenProb (P : UnifiedProb) (lam0 : RVec P.p)
    (hl0 : L0CardValidProb P lam0) (loVal hiVal : RVec P.p)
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

private theorem lt_of_le_lt_l0 {R : Type u} [ArchimedeanField R] {a b c : R}
    (h1 : a ≤ b) (h2 : b < c) : a < c :=
  lt_iff_le_not_le.mpr ⟨le_trans h1 (le_of_lt h2), fun hca =>
    (lt_iff_le_not_le.mp h2).2 (le_trans hca h1)⟩

private theorem add_lt_add_right_l0 {R : Type u} [ArchimedeanField R] {a b : R}
    (h : a < b) (c : R) : a + c < b + c :=
  lt_iff_le_not_le.mpr ⟨add_le_add_right (le_of_lt h) c, fun hba =>
    (lt_iff_le_not_le.mp h).2 (le_of_add_le_add_right hba)⟩

private theorem cardFeas_of_supportEq {R : Type u} [ArchimedeanField R] {p : Nat}
    {mode : CardMode} {q : RVec p} {β' : Fin p → R}
    (hcard : CardFeasR mode β') (heq : supportCount q = supportSizeR β') : CardFeas mode q := by
  cases mode with
  | atMost K => unfold CardFeas; unfold CardFeasR at hcard; omega
  | exact K => unfold CardFeas; unfold CardFeasR at hcard; omega

/-- **Closed x86-64 `byteSem` → `[ArchimedeanField R]` Best-`M` Rashomon Global Optimality
(`bwenL0CardSolverX64_archimedean_topm_rashomon`, `<= std3`):**
Directly lifts `bwen_l0_card_solve_arena` Top-`M` Rashomon dominance and per-support optimality
from `ℚ^p` to **any** `[ArchimedeanField R]` (Mathlib `ℝ`, constructive `CReal`, or `ℚ`)! -/
public theorem bwenL0CardSolverX64_archimedean_topm_rashomon {R : Type u} [ArchimedeanField R]
    (workLen outLen : Nat) (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat} {loVal hiVal : RVec P.p}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = ((cws.getD 2 0#64 >>> 8) &&& 255#64).toNat)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hdom : bwenL0CardSolverDom workLen outLen ins = true)
    (hret : bwenL0CardSolverImg.Returns byteSem "bwen_l0_card_solve_arena"
      (bwenL0CardSolverAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p) (hl0 : L0CardValidProb P lam0)
      (tolBit flagsBit kBit : BitVec 64) (poolLen : Nat),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
      ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let L := cardToL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
      let mode := decodeCardMode flagsBit kBit.toNat
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      (∀ β' : Fin P.p → R, L.toBwenProblem.BoxFeasR β' → CardFeasR mode β' →
        (∀ a : Nat, a < pool.len → ¬ suppEqR β' (fun j => ofRat (pool.beta a j))) →
        pool.len = poolM ∧ 0 < poolM ∧
          ofRat (R := R) (pool.pHi (poolM - 1)) - L.objR β' ≤ ofRat (f64ValRat tolBit) ∧
          L.objR (fun j => ofRat (pool.beta (poolM - 1) j)) - L.objR β' ≤
            ofRat (f64ValRat tolBit)) ∧
      (∀ a : Nat, a < pool.len →
        ∀ β' : Fin P.p → R, L.toBwenProblem.BoxFeasR β' → CardFeasR mode β' →
        suppEqR β' (fun j => ofRat (pool.beta a j)) →
        ofRat (R := R) (pool.pHi a) - L.objR β' ≤ ofRat (f64ValRat tolBit) ∧
          L.objR (fun j => ofRat (pool.beta a j)) - L.objR β' ≤ ofRat (f64ValRat tolBit)) := by
  obtain ⟨outBs, ows, pHiWs, pBetaWs, lam0, tolBit, _, flagsBit, kBit, poolLen,
    houts, hows, hpHi, hpBeta, hl0, hc0, _, hc2, hc3, htolF, htolNN, _, _, _, _, _, _, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL,
    hlen1, hlenLe, hFin, hvalid, houtQ, hinQ, _⟩ :=
    l0_card_topm_rashomon_sound_arena workLen outLen hout hi hpBytes hdecP hcBytes hpoolM houtFit
      (bwenL0CardSolverReal.returns (P := bwenL0CardSolverArenaProc workLen outLen hout)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom hret) hrc
  let L := cardToL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
  let mode := decodeCardMode flagsBit kBit.toNat
  let pool := decodePool P.p pHiWs pBetaWs poolLen
  have hme0 : ∀ β' : Fin P.p → R, MinEffectFeasR (R := R) 0 β' := fun β' j =>
    Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β' j))
  refine ⟨outBs, ows, pHiWs, pBetaWs, lam0, hl0, tolBit, flagsBit, kBit, poolLen,
    houts, hows, hpHi, hpBeta, hc0, hc2, hc3, htolF, htolNN, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL,
    hlen1, hlenLe, hFin, ?_, ?_⟩
  · intro β' hβ' hcard hnot
    rcases L.exists_rat_approx_same_supp Rat.le_refl β' hβ' (hme0 β') (zero_lt_one (R := R)) with
      ⟨q0, hq0_f, hq0_s, hq0_c, _, _⟩
    have hq0_not : ∀ a : Nat, a < pool.len → ¬ suppEq q0 (pool.beta a) := fun a ha hsq =>
      hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hq0_s j).symm.trans (hsq j)
    have hq0P : P.BoxFeas q0 := (P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv q0).mp hq0_f
    have ⟨hfull, hMpos, _, _⟩ := houtQ q0 hq0P (cardFeas_of_supportEq hcard hq0_c) hq0_not
    have hbound : ofRat (R := R) (pool.pHi (poolM - 1) - f64ValRat tolBit) ≤ L.objR β' := by
      apply le_of_forall_pos_lt; intro ε hε
      rcases L.exists_rat_approx_same_supp Rat.le_refl β' hβ' (hme0 β') hε with
        ⟨q, hq_f, hq_s, hq_c, _, hnear⟩
      have hq_not : ∀ a : Nat, a < pool.len → ¬ suppEq q (pool.beta a) := fun a ha hsq =>
        hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hq_s j).symm.trans (hsq j)
      have hqP : P.BoxFeas q := (P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv q).mp hq_f
      have hq_opt := (houtQ q hqP (cardFeas_of_supportEq hcard hq_c) hq_not).2.2.1
      have hbd : ofRat (R := R) (pool.pHi (poolM - 1) - f64ValRat tolBit) ≤
          L.objR (fun j => ofRat (q j)) := by
        rw [L.objR_ofRat]; exact ofRat_le (by change _ ≤ unifiedL0Obj P lam0 q; grind)
      have hsub := le_absR (L.objR (fun j => ofRat (q j)) - L.objR β')
      have hlt1 := lt_of_le_lt_l0 hsub hnear
      have h1 := add_le_add_right hbd (-L.objR β')
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      have h2 : ofRat (R := R) (pool.pHi (poolM - 1) - f64ValRat tolBit) - L.objR β' < ε :=
        lt_of_le_lt_l0 h1 hlt1
      have h3 := add_lt_add_right_l0 h2 (L.objR β')
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm ε (L.objR β')] at h3
      exact h3
    rw [ofRat_sub] at hbound
    have hobj_mR : L.objR (fun j => ofRat (R := R) (pool.beta (poolM - 1) j)) ≤
        ofRat (pool.pHi (poolM - 1)) := by
      rw [L.objR_ofRat]
      exact ofRat_le (hvalid.2.1 (poolM - 1) (by omega)).2.2
    have hgap1 : ofRat (R := R) (pool.pHi (poolM - 1)) - L.objR β' ≤
        ofRat (f64ValRat tolBit) := by
      have h1 := add_le_add_right hbound (ofRat (R := R) (f64ValRat tolBit))
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
      have h2 := add_le_add_right h1 (-L.objR β')
      rw [← sub_eq_add_neg, add_comm (L.objR β'), add_assoc, add_neg_cancel, add_zero] at h2
      exact h2
    have hgap2 : L.objR (fun j => ofRat (R := R) (pool.beta (poolM - 1) j)) - L.objR β' ≤
        ofRat (f64ValRat tolBit) := by
      have h1 := add_le_add_right hobj_mR (-L.objR β')
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      exact le_trans h1 hgap1
    exact ⟨hfull, hMpos, hgap1, hgap2⟩
  · intro a ha β' hβ' hcard hsupp
    have hbound : ofRat (R := R) (pool.pHi a - f64ValRat tolBit) ≤ L.objR β' := by
      apply le_of_forall_pos_lt; intro ε hε
      rcases L.exists_rat_approx_same_supp Rat.le_refl β' hβ' (hme0 β') hε with
        ⟨q, hq_f, hq_s, hq_c, _, hnear⟩
      have hq_supp_a : suppEq q (pool.beta a) := fun j => by
        have hs := hsupp j; rw [ofRat_eq_zero_iff] at hs; exact (hq_s j).trans hs
      have hqP : P.BoxFeas q := (P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv q).mp hq_f
      have hq_opt := (hinQ a ha q hqP (cardFeas_of_supportEq hcard hq_c) hq_supp_a).1
      have hbd : ofRat (R := R) (pool.pHi a - f64ValRat tolBit) ≤
          L.objR (fun j => ofRat (q j)) := by
        rw [L.objR_ofRat]; exact ofRat_le (by change _ ≤ unifiedL0Obj P lam0 q; grind)
      have hsub := le_absR (L.objR (fun j => ofRat (q j)) - L.objR β')
      have hlt1 := lt_of_le_lt_l0 hsub hnear
      have h1 := add_le_add_right hbd (-L.objR β')
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      have h2 : ofRat (R := R) (pool.pHi a - f64ValRat tolBit) - L.objR β' < ε :=
        lt_of_le_lt_l0 h1 hlt1
      have h3 := add_lt_add_right_l0 h2 (L.objR β')
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm ε (L.objR β')] at h3
      exact h3
    rw [ofRat_sub] at hbound
    have hobj_aR : L.objR (fun j => ofRat (R := R) (pool.beta a j)) ≤ ofRat (pool.pHi a) := by
      rw [L.objR_ofRat]; exact ofRat_le (hvalid.2.1 a ha).2.2
    have hgap1 : ofRat (R := R) (pool.pHi a) - L.objR β' ≤ ofRat (f64ValRat tolBit) := by
      have h1 := add_le_add_right hbound (ofRat (R := R) (f64ValRat tolBit))
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
      have h2 := add_le_add_right h1 (-L.objR β')
      rw [← sub_eq_add_neg, add_comm (L.objR β'), add_assoc, add_neg_cancel, add_zero] at h2
      exact h2
    have hgap2 : L.objR (fun j => ofRat (R := R) (pool.beta a j)) - L.objR β' ≤
        ofRat (f64ValRat tolBit) := by
      have h1 := add_le_add_right hobj_aR (-L.objR β')
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      exact le_trans h1 hgap1
    exact ⟨hgap1, hgap2⟩

/-- **Closed x86-64 `byteSem` → `[ArchimedeanField R]` Cardinality-Constrained Global Optimality
(`bwenL0CardSolverX64_archimedean_global_opt`, `M = 1`, `<= std3`):** -/
public theorem bwenL0CardSolverX64_archimedean_global_opt {R : Type u} [ArchimedeanField R]
    (workLen outLen : Nat) (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM1 : ((cws.getD 2 0#64 >>> 8) &&& 255#64).toNat = 1)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hdom : bwenL0CardSolverDom workLen outLen ins = true)
    (hret : bwenL0CardSolverImg.Returns byteSem "bwen_l0_card_solve_arena"
      (bwenL0CardSolverAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p) (hl0 : L0CardValidProb P lam0)
      (tolBit flagsBit kBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
      pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
      let L := cardToL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
      let mode := decodeCardMode flagsBit kBit.toNat
      let pool := decodePool P.p pHiWs pBetaWs 1
      let β0R : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
      L.toBwenProblem.BoxFeasR β0R ∧ CardFeasR mode β0R ∧
      L.objR β0R ≤ ofRat (pool.pHi 0) ∧
      ∀ γ : Fin P.p → R, L.toBwenProblem.BoxFeasR γ → CardFeasR mode γ →
        L.objR β0R - L.objR γ ≤ ofRat (f64ValRat tolBit) := by
  obtain ⟨outBs, ows, pHiWs, pBetaWs, lam0, tolBit, _, flagsBit, kBit, poolLen,
    houts, hows, hpHi, hpBeta, hl0, hc0, _, hc2, hc3, htolF, htolNN, _, _, _, _, _, _, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, _, _, hFin, hM1⟩ :=
    l0_card_global_opt_sound_arena workLen outLen hout hi hpBytes hdecP hcBytes hpoolM1.symm
      (by simpa using houtFit)
      (bwenL0CardSolverReal.returns (P := bwenL0CardSolverArenaProc workLen outLen hout)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom hret) hrc
  obtain ⟨hLen1, hbox0, hcard0, hobj0, hopt0⟩ := hM1 rfl
  subst hLen1
  let L := cardToL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
  let mode := decodeCardMode flagsBit kBit.toNat
  let pool := decodePool P.p pHiWs pBetaWs 1
  have hboxL : L.BoxFeas (pool.beta 0) :=
    (P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv _).mpr hbox0
  refine ⟨outBs, ows, pHiWs, pBetaWs, lam0, hl0, tolBit, flagsBit, kBit,
    houts, hows, by simpa using hpHi, by simpa using hpBeta, hc0, hc2, hc3, htolF, htolNN, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, by simpa using hpBetaL, hFin,
    (L.toBwenProblem.boxFeasR_ofRat_iff _).mpr hboxL,
    (L0BwenProb.cardFeasR_ofRat_iff mode _).mpr hcard0,
    by rw [L.objR_ofRat]; exact ofRat_le hobj0, fun γ hγ hcardγ => ?_⟩
  have hlift := L.lift_rat_card_opt_to_archimedean (R := R) mode
    (bound := L.primalL0Obj (pool.beta 0) - f64ValRat tolBit)
    (fun q hq hcq => by
      have h2 := (hopt0 q ((P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv q).mp hq) hcq).2
      change unifiedL0Obj P lam0 (pool.beta 0) - f64ValRat tolBit ≤ unifiedL0Obj P lam0 q; grind)
    γ hγ hcardγ
  rw [ofRat_sub, ← L.objR_ofRat] at hlift
  have h1 := add_le_add_right hlift (ofRat (R := R) (f64ValRat tolBit))
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  have h2 := add_le_add_right h1 (-L.objR γ)
  rw [← sub_eq_add_neg, add_comm (L.objR γ), add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

#assert_std3 bwenL0CardSolverReal
#assert_std3 bwenL0CardSolverX64_spec
#assert_std3 bwenL0CardPathX64_spec
#assert_std3 bwenL0CardSolverX64_arena_spec
#assert_std3 bwenL0CardPathX64_arena_spec
#assert_std3 bwenL0CardSolverX64_total_returns
#assert_std3 bwenL0CardPathX64_total_returns
#assert_std3 bwenL0CardSolverX64_topm_rashomon_sound
#assert_std3 bwenL0CardSolverX64_global_opt_sound
#assert_std3 bwenL0CardPathX64_sound
#assert_std3 bwenL0CardSolverX64_archimedean_topm_rashomon
#assert_std3 bwenL0CardSolverX64_archimedean_global_opt

/-! ## Closed Host-Free x86-64 `byteSem` Completeness & Total Termination (`M = 1`, Zero `hRun`) -/

/-- Closed host-free x86-64 `byteSem` completeness realization of `bwenL0CardCompleteUnit`,
reusing the exact linked 55-function machine-code image `bwenL0CardSolverImg` and
`bwenL0CardSolverCert` verbatim (`<= std3`). -/
@[expose] public noncomputable def bwenL0CardCompleteReal :
    Realization byteSem bwenL0CardCompleteUnit :=
  realizeLinked_inlinePlan bwenL0CardCompleteUnit Convex.numOptInlPlan
    bwenL0CardSolverCert (by decide)
    bwenL0CardSolverImg
    ["bwen_l0_card_solve_bytes", "bwen_l0_card_path_bytes",
     "bwen_l0_card_solve_arena", "bwen_l0_card_path_arena"]
    bwenL0CardSolverImg_ok
    bwenL0CardSolverImg.hostOf bwenL0CardSolverImg.loaded
    bwenL0CardSolver_abiClean bwenL0CardSolver_noBareRelLabel

/-- Closed host-free **`hRun`-free** x86-64 completeness `CodeImage.Spec` (`byteSem`) for
`bwen_l0_card_solve_arena` on `bwenL0CardSolverImg` (`<= std3`). -/
public theorem bwenL0CardSolverX64_complete_arena_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenL0CardSolverImg.Spec byteSem (bwenL0CardSolverDom workLen outLen)
      "bwen_l0_card_solve_arena"
      (bwenL0CardSolverAbi workLen outLen) (bwenL0CardCompleteArenaPost workLen outLen) :=
  bwenL0CardCompleteReal.lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (bwenL0CardCompleteArena_callSpec workLen outLen hout)

/-- **Closed x86-64 `byteSem` `hRun`-Free Completeness + Cardinality-Constrained Global
Optimality (`bwenL0CardSolverX64_global_opt_complete_arena`, `M = 1`, `<= std3`):** -/
public theorem bwenL0CardSolverX64_global_opt_complete_arena (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) {ins : Array (List UInt8)} {obs : NativeObs}
    (hi : 1 < ins.size) {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hdom : bwenL0CardSolverDom workLen outLen ins = true)
    (hret : bwenL0CardSolverImg.Returns byteSem "bwen_l0_card_solve_arena"
      (bwenL0CardSolverAbi workLen outLen) ins obs)
    (hPre : BwenL0CardCompletePre ins[0] ins[1] workLen) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p) (tolBit maxNodesBit flagsBit kBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
      L0CardValidProb P lam0 ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
      cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 8#64) = 0#64 ∧
      ((flagsBit >>> 8) &&& 255#64).toNat = 1 ∧
      kBit.toNat ≤ P.p ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
      pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
      let mode := decodeCardMode flagsBit kBit.toNat
      let pool := decodePool P.p pHiWs pBetaWs 1
      P.BoxFeas (pool.beta 0) ∧ CardFeas mode (pool.beta 0) ∧
      unifiedL0Obj P lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
      ∀ γ : RVec P.p, P.BoxFeas γ → CardFeas mode γ →
        pool.pHi 0 - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit ∧
        unifiedL0Obj P lam0 (pool.beta 0) - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit :=
  l0_card_global_opt_complete_arena workLen outLen hout hi hpBytes hdecP houtFit
    (bwenL0CardCompleteReal.returns (P := bwenL0CardCompleteArenaProc workLen outLen hout)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom hret) hPre

/-- **Closed x86-64 Total Termination + Guaranteed `obs.rc = 1#64` + Cardinality-Constrained
Global Optimality (`bwenL0CardSolverX64_total_global_opt`, ZERO `hRun`, `M = 1`, `<= std3`):**
On every admitted instance under `BwenL0CardCompletePre` (BOTH `.atMost K` & `.exact K`),
`bwenL0CardSolverImg` is **guaranteed to halt** under closed host-free x86-64 `byteSem`,
**guaranteed to return `obs.rc = 1#64`**, and produces a box- and cardinality-feasible globally
`tol`-optimal solution! -/
public theorem bwenL0CardSolverX64_total_global_opt (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hdom : bwenL0CardSolverDom workLen outLen ins = true)
    (hPre : BwenL0CardCompletePre ins[0] ins[1] workLen) :
    ∃ obs : NativeObs,
      bwenL0CardSolverImg.Returns byteSem "bwen_l0_card_solve_arena"
        (bwenL0CardSolverAbi workLen outLen) ins obs ∧
      obs.rc = 1#64 ∧
      ∃ (outBs : List UInt8) (cws ows pHiWs pBetaWs : List (BitVec 64))
        (lam0 : RVec P.p) (tolBit maxNodesBit flagsBit kBit : BitVec 64),
        obs.outs = #[outBs] ∧
        bytes64 cws = ins[1] ∧
        bytes64 ows = outBs.take bwenOutHdrBytes ∧
        bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
        bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
        L0CardValidProb P lam0 ∧
        cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
        cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
        f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
        (flagsBit &&& 8#64) = 0#64 ∧
        ((flagsBit >>> 8) &&& 255#64).toNat = 1 ∧
        kBit.toNat ≤ P.p ∧
        (∀ j : Fin P.p,
          f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
          f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
        ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
        f64IsFinite (ows.getD 1 0#64) = true ∧
        f64IsFinite (ows.getD 2 0#64) = true ∧
        f64IsFinite (ows.getD 3 0#64) = true ∧
        ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
        pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
        let mode := decodeCardMode flagsBit kBit.toNat
        let pool := decodePool P.p pHiWs pBetaWs 1
        P.BoxFeas (pool.beta 0) ∧ CardFeas mode (pool.beta 0) ∧
        unifiedL0Obj P lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
        ∀ γ : RVec P.p, P.BoxFeas γ → CardFeas mode γ →
          pool.pHi 0 - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit ∧
          unifiedL0Obj P lam0 (pool.beta 0) - unifiedL0Obj P lam0 γ ≤ f64ValRat tolBit := by
  obtain ⟨obs, hret, _, hpost⟩ := bwenL0CardCompleteReal.exists_returns
    (P := bwenL0CardCompleteArenaProc workLen outLen hout)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom
  exact ⟨obs, hret, l0_card_global_opt_complete_of_arena_post workLen outLen hi hpBytes hdecP
    houtFit hpost hPre⟩

/-- **Closed x86-64 Total Termination + `[ArchimedeanField R]` Cardinality-Constrained Global
Optimality (`bwenL0CardSolverX64_total_archimedean_global_opt`, ZERO `hRun`, `M = 1`, `<= std3`):**
On every admitted instance under `BwenL0CardCompletePre` (BOTH `.atMost K` & `.exact K`),
`bwenL0CardSolverImg` halts unconditionally under closed x86-64 `byteSem`, returns `obs.rc = 1#64`,
and certifies exact global cardinality-constrained `tol`-optimality over **any**
`[ArchimedeanField R]` (Mathlib `ℝ`, constructive `CReal`, or `ℚ`)! -/
public theorem bwenL0CardSolverX64_total_archimedean_global_opt
    {R : Type u} [ArchimedeanField R]
    (workLen outLen : Nat) (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hdom : bwenL0CardSolverDom workLen outLen ins = true)
    (hPre : BwenL0CardCompletePre ins[0] ins[1] workLen) :
    ∃ obs : NativeObs,
      bwenL0CardSolverImg.Returns byteSem "bwen_l0_card_solve_arena"
        (bwenL0CardSolverAbi workLen outLen) ins obs ∧
      obs.rc = 1#64 ∧
      ∃ (outBs : List UInt8) (cws ows pHiWs pBetaWs : List (BitVec 64))
        (lam0 : RVec P.p) (hl0 : L0CardValidProb P lam0)
        (tolBit flagsBit kBit : BitVec 64),
        obs.outs = #[outBs] ∧
        bytes64 cws = ins[1] ∧
        bytes64 ows = outBs.take bwenOutHdrBytes ∧
        bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
        bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
        cws.getD 0 0#64 = tolBit ∧ cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
        f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
        (∀ j : Fin P.p,
          f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
          f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
        ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
        f64IsFinite (ows.getD 1 0#64) = true ∧
        f64IsFinite (ows.getD 2 0#64) = true ∧
        f64IsFinite (ows.getD 3 0#64) = true ∧
        ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
        pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
        let L := cardToL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
        let mode := decodeCardMode flagsBit kBit.toNat
        let pool := decodePool P.p pHiWs pBetaWs 1
        let β0R : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
        L.toBwenProblem.BoxFeasR β0R ∧ CardFeasR mode β0R ∧
        L.objR β0R ≤ ofRat (pool.pHi 0) ∧
        ∀ γ : Fin P.p → R, L.toBwenProblem.BoxFeasR γ → CardFeasR mode γ →
          L.objR β0R - L.objR γ ≤ ofRat (f64ValRat tolBit) := by
  obtain ⟨obs, hret, hrc, _, cws, _, _, _, _, _, _, flagsBit, _, _, hcBytes, _, _, _, _,
    _, _, hc2, _, _, _, _, hM1, _⟩ :=
    bwenL0CardSolverX64_total_global_opt workLen outLen hout hi hpBytes hdecP houtFit hdom hPre
  obtain ⟨outBs, ows, pHiWs, pBetaWs, lam0, hl0, tolBit, flagsBit', kBit,
    houts, hows, hpHi, hpBeta, hc0, hc2', hc3, htolF, htolNN, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hFin,
    hbox, hcard, hobj, hopt⟩ :=
    bwenL0CardSolverX64_archimedean_global_opt (R := R) workLen outLen hout hi hpBytes hdecP
      hlo hhi hcurv hcBytes (by rw [hc2]; exact hM1) houtFit hdom hret hrc
  exact ⟨obs, hret, hrc, outBs, cws, ows, pHiWs, pBetaWs, lam0, hl0, tolBit, flagsBit', kBit,
    houts, hcBytes, hows, hpHi, hpBeta, hc0, hc2', hc3, htolF, htolNN, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hFin,
    hbox, hcard, hobj, hopt⟩

#assert_std3 bwenL0CardCompleteReal
#assert_std3 bwenL0CardSolverX64_complete_arena_spec
#assert_std3 bwenL0CardSolverX64_global_opt_complete_arena
#assert_std3 bwenL0CardSolverX64_total_global_opt
#assert_std3 bwenL0CardSolverX64_total_archimedean_global_opt

/-! ## CR-3 Relaxed Universal Omnisemantic `Wp` (`Spec byteSem` + `Eventually byteStep1`) -/

/-- Closed host-free x86-64 `byteSem` CR-3 relaxed completeness realization of
`bwenL0CardRelaxedUnit`, reusing `bwenL0CardSolverImg` and `bwenL0CardSolverCert` verbatim
(`<= std3`). -/
@[expose] public noncomputable def bwenL0CardRelaxedReal :
    Realization byteSem bwenL0CardRelaxedUnit :=
  realizeLinked_inlinePlan bwenL0CardRelaxedUnit Convex.numOptInlPlan
    bwenL0CardSolverCert (by decide)
    bwenL0CardSolverImg
    ["bwen_l0_card_solve_bytes", "bwen_l0_card_path_bytes",
     "bwen_l0_card_solve_arena", "bwen_l0_card_path_arena"]
    bwenL0CardSolverImg_ok
    bwenL0CardSolverImg.hostOf bwenL0CardSolverImg.loaded
    bwenL0CardSolver_abiClean bwenL0CardSolver_noBareRelLabel

/-- Closed host-free x86-64 CR-3 relaxed `CodeImage.Spec` (`byteSem`) for
`bwen_l0_card_solve_arena` on `bwenL0CardSolverImg` (`<= std3`). -/
public theorem bwenL0CardSolverX64_relaxed_arena_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenL0CardSolverImg.Spec byteSem (bwenL0CardSolverDom workLen outLen)
      "bwen_l0_card_solve_arena"
      (bwenL0CardSolverAbi workLen outLen) (bwenL0CardRelaxedArenaPost workLen outLen) :=
  bwenL0CardRelaxedReal.lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (bwenL0CardRelaxedArena_callSpec workLen outLen hout)

/-- Pure helper lifting any `bwenL0CardRelaxedArenaPost` observation on an admitted
`BwenL0CardRelaxedPre` input to universal `[ArchimedeanField R]` cardinality-constrained global
`tol`-optimality (`<= std3`). -/
public theorem l0_card_relaxed_post_to_archimedean (workLen outLen : Nat)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hpost : bwenL0CardRelaxedArenaPost workLen outLen ins obs)
    (hPre : BwenL0CardRelaxedPre ins[0] ins[1] workLen) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows pHiWs pBetaWs : List (BitVec 64))
      (lam0 : RVec P.p) (hl0 : L0CardValidProb P lam0)
      (tolBit flagsBit kBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
      cws.getD 0 0#64 = tolBit ∧ cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (∀ j : Fin P.p,
        f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
        f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
      pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
      ∀ {R : Type u} [ArchimedeanField R],
        let L := cardToL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
        let mode := decodeCardMode flagsBit kBit.toNat
        let pool := decodePool P.p pHiWs pBetaWs 1
        let β0R : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
        L.toBwenProblem.BoxFeasR β0R ∧ CardFeasR mode β0R ∧
        L.objR β0R ≤ ofRat (pool.pHi 0) ∧
        ∀ γ : Fin P.p → R, L.toBwenProblem.BoxFeasR γ → CardFeasR mode γ →
          L.objR β0R - L.objR γ ≤ ofRat (f64ValRat tolBit) := by
  obtain ⟨hrc, outBs, cws, ows, pHiWs, pBetaWs, lam0, tolBit, _, flagsBit, kBit,
    houts, hcws, hows, hpHi, hpBeta, hl0, hc0, _, hc2, hc3, htolF, htolNN, _, _, _, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hFin,
    hbox0, hcard0, hobj0, hopt0⟩ :=
    l0_card_global_opt_relaxed_of_arena_post workLen outLen hi hpBytes hdecP houtFit hpost hPre
  refine ⟨hrc, outBs, cws, ows, pHiWs, pBetaWs, lam0, hl0, tolBit, flagsBit, kBit,
    houts, hcws, hows, hpHi, hpBeta, hc0, hc2, hc3, htolF, htolNN, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hFin, ?_⟩
  intro R _
  let L := cardToL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
  let mode := decodeCardMode flagsBit kBit.toNat
  let pool := decodePool P.p pHiWs pBetaWs 1
  have hboxL : L.BoxFeas (pool.beta 0) :=
    (P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv _).mpr hbox0
  refine ⟨(L.toBwenProblem.boxFeasR_ofRat_iff _).mpr hboxL,
    (L0BwenProb.cardFeasR_ofRat_iff mode _).mpr hcard0,
    by rw [L.objR_ofRat]; exact ofRat_le hobj0, fun γ hγ hcardγ => ?_⟩
  have hlift := L.lift_rat_card_opt_to_archimedean (R := R) mode
    (bound := L.primalL0Obj (pool.beta 0) - f64ValRat tolBit)
    (fun q hq hcq => by
      have h2 := (hopt0 q ((P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv q).mp hq) hcq).2
      change unifiedL0Obj P lam0 (pool.beta 0) - f64ValRat tolBit ≤ unifiedL0Obj P lam0 q; grind)
    γ hγ hcardγ
  rw [ofRat_sub, ← L.objR_ofRat] at hlift
  have h1 := add_le_add_right hlift (ofRat (R := R) (f64ValRat tolBit))
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  have h2 := add_le_add_right h1 (-L.objR γ)
  rw [← sub_eq_add_neg, add_comm (L.objR γ), add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

/-- Universal CR-3 Archimedean postcondition embedded directly inside `CodeImage.Spec byteSem`
(covers BOTH Regime 1 `ρ > 0` support-`K` polynomial-budget AND Regime 2 `ρ = 0` Pure BSS RSC,
up to `P.p ≤ 16384`, `leaf_iters ≤ 2^32`, over EVERY `[ArchimedeanField R]`). -/
@[expose] public def L0CardRelaxedArchimedeanPost (workLen outLen : Nat) : NativePost :=
  fun ins obs =>
    bwenL0CardRelaxedArenaPost workLen outLen ins obs ∧
    ∀ (hi : 1 < ins.size) (pws : List (BitVec 64)) (P : UnifiedProb) (loVal hiVal : RVec P.p),
      bytes64 pws = ins[0] → decodeProbWords pws = some P →
      (hlo : ∀ j, P.lo j = some (loVal j)) → (hhi : ∀ j, P.hi j = some (hiVal j)) →
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j) →
      bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen →
      BwenL0CardRelaxedPre ins[0] ins[1] workLen →
      obs.rc = 1#64 ∧
      ∃ (outBs : List UInt8) (cws ows pHiWs pBetaWs : List (BitVec 64))
        (lam0 : RVec P.p) (hl0 : L0CardValidProb P lam0)
        (tolBit flagsBit kBit : BitVec 64),
        obs.outs = #[outBs] ∧
        bytes64 cws = ins[1] ∧
        bytes64 ows = outBs.take bwenOutHdrBytes ∧
        bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
        bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
        cws.getD 0 0#64 = tolBit ∧ cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
        f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
        (∀ j : Fin P.p,
          f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
          f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
        ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
        f64IsFinite (ows.getD 1 0#64) = true ∧
        f64IsFinite (ows.getD 2 0#64) = true ∧
        f64IsFinite (ows.getD 3 0#64) = true ∧
        ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
        pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
        ∀ {R : Type u} [ArchimedeanField R],
          let L := cardToL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
          let mode := decodeCardMode flagsBit kBit.toNat
          let pool := decodePool P.p pHiWs pBetaWs 1
          let β0R : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
          L.toBwenProblem.BoxFeasR β0R ∧ CardFeasR mode β0R ∧
          L.objR β0R ≤ ofRat (pool.pHi 0) ∧
          ∀ γ : Fin P.p → R, L.toBwenProblem.BoxFeasR γ → CardFeasR mode γ →
            L.objR β0R - L.objR γ ≤ ofRat (f64ValRat tolBit)

/-- **Universal Omnisemantic `CodeImage.Spec byteSem` Theorem
(`bwenL0CardSolverX64_wp_relaxed_global_opt_spec`, `<= std3`):**
Embeds `obs.rc = 1#64` AND `∀ {R} [ArchimedeanField R], ...` global cardinality-constrained
`tol`-optimality directly inside `bwenL0CardSolverImg.Spec byteSem` via `byteSem_wp_mono`! -/
public theorem bwenL0CardSolverX64_wp_relaxed_global_opt_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenL0CardSolverImg.Spec byteSem (bwenL0CardSolverDom workLen outLen)
      "bwen_l0_card_solve_arena"
      (bwenL0CardSolverAbi workLen outLen)
      (L0CardRelaxedArchimedeanPost.{u} workLen outLen) := by
  have hsp := bwenL0CardSolverX64_relaxed_arena_spec workLen outLen hout
  refine ⟨hsp.1, hsp.2.1, byteSem_wp_mono (fun ins obs _ hp => ⟨hp, ?_⟩) hsp.2.2⟩
  intro hi pws P loVal hiVal hpBytes hdecP hlo hhi hcurv houtFit hPre
  exact l0_card_relaxed_post_to_archimedean.{u} workLen outLen hi hpBytes hdecP hlo hhi hcurv
    houtFit hp hPre

/-- **Explicit Unfolded Machine-Level Omnisemantic `Eventually (byteStep1 ...)` Wp Theorem
(`bwenL0CardSolverX64_wp_global_opt_archimedean`, `<= std3`):**
Proves that **EVERY** execution of the linked x86-64 machine code `bwenL0CardSolverImg` from
**EVERY** SysV-conforming initial x86-64 machine state `s` (with `maxNativeStack` headroom, for ANY
base address `baseAddr`, ANY entry offset `off`, ANY input `ins` satisfying `bwenL0CardSolverDom` +
`BwenL0CardRelaxedPre` — covering BOTH `ρ > 0` support-`K` polynomial-budget AND `ρ = 0` Pure BSS
RSC up to `p ≤ 16384`, `leaf_iters ≤ 2^32`) **halts cleanly at `st'.pc = ra`**, **returns
`rax = 1#64`**, preserves callee-saved registers and stack frame, and writes a globally
`tol`-optimal cardinality-constrained solution over **EVERY `[ArchimedeanField R]`** (`ℝ^p`)! -/
public theorem bwenL0CardSolverX64_wp_global_opt_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hdom : bwenL0CardSolverDom workLen outLen ins = true)
    (hPre : BwenL0CardRelaxedPre ins[0] ins[1] workLen)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenL0CardSolverImg.text.size < 2 ^ 64)
    (off : Nat) (hent : bwenL0CardSolverImg.entry? "bwen_l0_card_solve_arena" = some off)
    (hoff : off < bwenL0CardSolverImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardSolverImg baseAddr
      (bwenL0CardSolverAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardSolverImg baseAddr)
      (fun st' =>
        st'.pc = ra ∧
        x64Machine.abi.calleeSavedOk s st'.data ∧
        x64Machine.abi.spRestored s st'.data ∧
        st'.data.regs.get64 .rax = 1#64 ∧
        ∃ (outBs : List UInt8) (cws ows pHiWs pBetaWs : List (BitVec 64))
          (lam0 : RVec P.p) (hl0 : L0CardValidProb P lam0)
          (tolBit flagsBit kBit : BitVec 64),
          ArenaReadsOuts st'.data.dmem scrBufs (bwenL0CardSolverAbi workLen outLen).outs
            #[outBs] ∧
          bytes64 cws = ins[1] ∧
          bytes64 ows = outBs.take bwenOutHdrBytes ∧
          bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
          bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
          cws.getD 0 0#64 = tolBit ∧ cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
          f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
          (∀ j : Fin P.p,
            f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
            f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
          ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
          f64IsFinite (ows.getD 1 0#64) = true ∧
          f64IsFinite (ows.getD 2 0#64) = true ∧
          f64IsFinite (ows.getD 3 0#64) = true ∧
          ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
          pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
          ∀ {R : Type u} [ArchimedeanField R],
            let L := cardToL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
            let mode := decodeCardMode flagsBit kBit.toNat
            let pool := decodePool P.p pHiWs pBetaWs 1
            let β0R : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
            L.toBwenProblem.BoxFeasR β0R ∧ CardFeasR mode β0R ∧
            L.objR β0R ≤ ofRat (pool.pHi 0) ∧
            ∀ γ : Fin P.p → R, L.toBwenProblem.BoxFeasR γ → CardFeasR mode γ →
              L.objR β0R - L.objR γ ≤ ofRat (f64ValRat tolBit))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have hsp := bwenL0CardSolverX64_wp_relaxed_global_opt_spec.{u} workLen outLen hout
  rcases hsp.2.2 with ⟨_, bound, hle, hM, _, hcall⟩
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  exact eventually_weaken _ _ _ _
    (fun st' ⟨hpc, hcal, hspR, ⟨outs, hro, hpost⟩, _⟩ => by
      obtain ⟨hrc, outBs, cws, ows, pHiWs, pBetaWs, lam0, hl0, tolBit, flagsBit, kBit,
        houts, hcws, hows, hpHi, hpBeta, hc0, hc2, hc3, htolF, htolNN, hlam,
        howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hFin, hArch⟩ :=
        hpost.2 hi pws P loVal hiVal hpBytes hdecP hlo hhi hcurv houtFit hPre
      dsimp only at houts; rw [houts] at hro
      exact ⟨hpc, hcal, hspR, hrc, outBs, cws, ows, pHiWs, pBetaWs, lam0, hl0, tolBit, flagsBit,
        kBit, hro, hcws, hows, hpHi, hpBeta, hc0, hc2, hc3, htolF, htolNN, hlam,
        howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hFin, hArch⟩)
    (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB)

/-- **Finite Coercive Box `[-B, B]^p ⊆ [lo, hi]^p` L2-Coercive Omnisemantic
`Eventually (byteStep1 ...)` Wp Theorem (`bwenL0CardSolverX64_wp_unbounded_l2_coercive_archimedean`,
`<= std3`):**
Running on a finite coercive box `[-B, B]^p ⊆ [lo, hi]^p` with `‖y‖₂² / ρMin ≤ B²`, every
SysV-conforming execution halts at `pc = ra`, restores callee-saved registers & `rsp`, returns
`rax = 1#64`, and certifies GLOBAL **unconstrained** (`[-∞, +∞]^p`, NO `BoxFeasR γ`!)
cardinality-constrained `tol`-optimality over EVERY `[ArchimedeanField R]` (`ℝ^p`)! -/
public theorem bwenL0CardSolverX64_wp_unbounded_l2_coercive_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p} {ρMin B : Rat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hρPos : 0 < ρMin) (hBpos : 0 < B) (hBsq : normSq P.y / ρMin ≤ ratSq B)
    (hρLo : ∀ j : Fin P.p, ρMin ≤ P.rho j) (hBoxWide : ∀ j : Fin P.p, loVal j ≤ -B ∧ B ≤ hiVal j)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hdom : bwenL0CardSolverDom workLen outLen ins = true)
    (hPre : BwenL0CardRelaxedPre ins[0] ins[1] workLen)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenL0CardSolverImg.text.size < 2 ^ 64)
    (off : Nat) (hent : bwenL0CardSolverImg.entry? "bwen_l0_card_solve_arena" = some off)
    (hoff : off < bwenL0CardSolverImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardSolverImg baseAddr
      (bwenL0CardSolverAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardSolverImg baseAddr)
      (fun st' =>
        st'.pc = ra ∧
        x64Machine.abi.calleeSavedOk s st'.data ∧
        x64Machine.abi.spRestored s st'.data ∧
        st'.data.regs.get64 .rax = 1#64 ∧
        ∃ (outBs : List UInt8) (cws ows pHiWs pBetaWs : List (BitVec 64))
          (lam0 : RVec P.p) (hl0 : L0CardValidProb P lam0)
          (tolBit flagsBit kBit : BitVec 64),
          ArenaReadsOuts st'.data.dmem scrBufs (bwenL0CardSolverAbi workLen outLen).outs
            #[outBs] ∧
          bytes64 cws = ins[1] ∧
          bytes64 ows = outBs.take bwenOutHdrBytes ∧
          bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
          bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
          cws.getD 0 0#64 = tolBit ∧ cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
          f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
          (∀ j : Fin P.p,
            f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
            f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
          ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
          f64IsFinite (ows.getD 1 0#64) = true ∧
          f64IsFinite (ows.getD 2 0#64) = true ∧
          f64IsFinite (ows.getD 3 0#64) = true ∧
          ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
          pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
          ∀ {R : Type u} [ArchimedeanField R],
            let L := cardToL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
            let mode := decodeCardMode flagsBit kBit.toNat
            let pool := decodePool P.p pHiWs pBetaWs 1
            let β0R : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
            CardFeasR mode β0R ∧ L.objR β0R ≤ ofRat (pool.pHi 0) ∧
            ∀ γ : Fin P.p → R, CardFeasR mode γ →
              L.objR β0R - L.objR γ ≤ ofRat (f64ValRat tolBit))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, hcal, hspR, hrc, outBs, cws, ows, pHiWs, pBetaWs, lam0, hl0,
      tolBit, flagsBit, kBit, hro, hcws, hows, hpHi, hpBeta, hc0, hc2, hc3, htolF, htolNN, hlam,
      howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hFin, hArch⟩ =>
      ⟨hpc, hcal, hspR, hrc, outBs, cws, ows, pHiWs, pBetaWs, lam0, hl0, tolBit, flagsBit, kBit,
        hro, hcws, hows, hpHi, hpBeta, hc0, hc2, hc3, htolF, htolNN, hlam,
        howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hFin, fun {R} _ =>
          let L := cardToL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
          let mode := decodeCardMode flagsBit kBit.toNat
          let ⟨_, hcard0, hobj0, hboxOpt⟩ := hArch (R := R)
          ⟨hcard0, hobj0, l0_card_coercive_l2_unbounded_opt_R (R := R) L mode hρPos hBpos hBsq
            (fun j => ⟨P.hlamPos j, P.hlamNeg j⟩) hρLo hBoxWide hboxOpt⟩⟩)
    (bwenL0CardSolverX64_wp_global_opt_archimedean.{u} workLen outLen hout hi hpBytes hdecP
      hlo hhi hcurv houtFit hdom hPre baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf)

/-- **Finite Coercive Box `[-B, B]^p ⊆ [lo, hi]^p` Pure-BSS (`ρ = 0`) RSC Omnisemantic
`Eventually (byteStep1 ...)` Wp Theorem
(`bwenL0CardSolverX64_wp_unbounded_rsc_pure_bss_archimedean`, `<= std3`):**
Even at **Pure Best Subset Selection (`∀ j, P.rho j = 0`, `λ₁ = 0`, `λ₀ = 0`)**, running on a
finite coercive box `[-B, B]^p ⊆ [lo, hi]^p` under `RestrictedStrongConvex` `μK > 0` with
`4 * ‖y‖₂² / μK ≤ B²`, **EVERY** SysV-conforming x86-64 execution halts at `pc = ra`, restores
callee-saved registers & `rsp`, returns `rax = 1#64`, and certifies GLOBAL **unconstrained**
`[-∞, +∞]^p` cardinality-constrained `tol`-optimality for the exact input `lam00` over EVERY
`[ArchimedeanField R]`! -/
public theorem bwenL0CardSolverX64_wp_unbounded_rsc_pure_bss_archimedean (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} (hi : 1 < ins.size)
    {pws cws0 : List (BitVec 64)} {P : UnifiedProb} {lam00 : RVec P.p}
    (hl00 : L0CardValidProb P lam00) {loVal hiVal : RVec P.p} {μK B : Rat}
    (hpBytes : bytes64 pws = ins[0]) (hc0Bytes : bytes64 cws0 = ins[1])
    (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hlam00 : ∀ j : Fin P.p, f64ValRat (cws0.getD (4 + j.val) 0#64) = lam00 j)
    (hrsc : RestrictedStrongConvex (cardToL0BwenProb P lam00 hl00 loVal hiVal hlo hhi hcurv)
      (cws0.getD 3 0#64).toNat μK)
    (hBpos : 0 < B) (hBsq : 4 * normSq P.y / μK ≤ ratSq B)
    (hBoxWide : ∀ j : Fin P.p, loVal j ≤ -B ∧ B ≤ hiVal j)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hdom : bwenL0CardSolverDom workLen outLen ins = true)
    (hPreRsc : BwenL0CardRscPre ins[0] ins[1] workLen)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenL0CardSolverImg.text.size < 2 ^ 64)
    (off : Nat) (hent : bwenL0CardSolverImg.entry? "bwen_l0_card_solve_arena" = some off)
    (hoff : off < bwenL0CardSolverImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardSolverImg baseAddr
      (bwenL0CardSolverAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardSolverImg baseAddr)
      (fun st' =>
        st'.pc = ra ∧
        x64Machine.abi.calleeSavedOk s st'.data ∧
        x64Machine.abi.spRestored s st'.data ∧
        st'.data.regs.get64 .rax = 1#64 ∧
        ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
          (tolBit flagsBit kBit : BitVec 64),
          ArenaReadsOuts st'.data.dmem scrBufs (bwenL0CardSolverAbi workLen outLen).outs
            #[outBs] ∧
          bytes64 ows = outBs.take bwenOutHdrBytes ∧
          bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
          bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
          cws0.getD 0 0#64 = tolBit ∧ cws0.getD 2 0#64 = flagsBit ∧ cws0.getD 3 0#64 = kBit ∧
          f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
          (∀ j : Fin P.p,
            f64IsFinite (cws0.getD (4 + j.val) 0#64) = true ∧
            f64ValRat (cws0.getD (4 + j.val) 0#64) = lam00 j) ∧
          ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
          f64IsFinite (ows.getD 1 0#64) = true ∧
          f64IsFinite (ows.getD 2 0#64) = true ∧
          f64IsFinite (ows.getD 3 0#64) = true ∧
          ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
          pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
          ∀ {R : Type u} [ArchimedeanField R],
            let L := cardToL0BwenProb P lam00 hl00 loVal hiVal hlo hhi hcurv
            let mode := decodeCardMode flagsBit kBit.toNat
            let pool := decodePool P.p pHiWs pBetaWs 1
            let β0R : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
            CardFeasR mode β0R ∧ L.objR β0R ≤ ofRat (pool.pHi 0) ∧
            ∀ γ : Fin P.p → R, CardFeasR mode γ →
              L.objR β0R - L.objR γ ≤ ofRat (f64ValRat tolBit))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, hcal, hspR, hrc, outBs, cws, ows, pHiWs, pBetaWs, lam0, hl0,
      tolBit, flagsBit, kBit, hro, hcws, hows, hpHi, hpBeta, hc0, hc2, hc3, htolF, htolNN, hlam,
      howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hFin, hArch⟩ => by
      have hcEq : cws = cws0 := bytesOf64_inj
        ((bytesOf_i64_eq_bytes64 cws).trans ((hcws.trans hc0Bytes.symm).trans
          (bytesOf_i64_eq_bytes64 cws0).symm))
      subst hcEq
      have hlamEq : lam0 = lam00 := funext fun j => by rw [← (hlam j).2, hlam00 j]
      subst hlamEq
      have hmodeK : match decodeCardMode flagsBit kBit.toNat with
          | .atMost k => k ≤ (cws.getD 3 0#64).toNat
          | .exact k => k ≤ (cws.getD 3 0#64).toNat := by
        rw [← hc3]; unfold decodeCardMode
        by_cases h : ((flagsBit &&& 1#64) != 0#64) = true <;>
          simp only [h, ↓reduceIte, Bool.false_eq_true] <;> exact Nat.le_refl _
      exact ⟨hpc, hcal, hspR, hrc, outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit,
        hro, hows, hpHi, hpBeta, hc0, hc2, hc3, htolF, htolNN, hlam,
        howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hFin, fun {R} _ =>
          let L := cardToL0BwenProb P lam0 hl00 loVal hiVal hlo hhi hcurv
          let mode := decodeCardMode flagsBit kBit.toNat
          let ⟨_, hcard0, hobj0, hboxOpt⟩ := hArch (R := R)
          ⟨hcard0, hobj0, l0_card_coercive_rsc_unbounded_opt_R (R := R) L mode hmodeK hrsc
            hBpos hBsq (fun j => ⟨P.hlamPos j, P.hlamNeg j⟩) hBoxWide hboxOpt⟩⟩)
    (bwenL0CardSolverX64_wp_global_opt_archimedean.{u} workLen outLen hout hi hpBytes hdecP
      hlo hhi hcurv houtFit hdom (bwenL0CardRscPre_to_relaxed hPreRsc)
      baseAddr hfit off hent hoff inBufs scrBufs s ra Rframe hconf)

/-- **Closed x86-64 Total Termination + CR-3 Relaxed `[ArchimedeanField R]` Global Optimality
(`bwenL0CardSolverX64_total_relaxed_archimedean_global_opt`, ZERO `hRun`, `<= std3`):** -/
public theorem bwenL0CardSolverX64_total_relaxed_archimedean_global_opt
    {R : Type u} [ArchimedeanField R]
    (workLen outLen : Nat) (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb} {loVal hiVal : RVec P.p}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (houtFit : bwenOutHdrBytes + 8 + 8 * P.p ≤ outLen)
    (hdom : bwenL0CardSolverDom workLen outLen ins = true)
    (hPre : BwenL0CardRelaxedPre ins[0] ins[1] workLen) :
    ∃ obs : NativeObs,
      bwenL0CardSolverImg.Returns byteSem "bwen_l0_card_solve_arena"
        (bwenL0CardSolverAbi workLen outLen) ins obs ∧
      obs.rc = 1#64 ∧
      ∃ (outBs : List UInt8) (cws ows pHiWs pBetaWs : List (BitVec 64))
        (lam0 : RVec P.p) (hl0 : L0CardValidProb P lam0)
        (tolBit flagsBit kBit : BitVec 64),
        obs.outs = #[outBs] ∧
        bytes64 cws = ins[1] ∧
        bytes64 ows = outBs.take bwenOutHdrBytes ∧
        bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take 8 ∧
        bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8)).take (8 * P.p) ∧
        cws.getD 0 0#64 = tolBit ∧ cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
        f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
        (∀ j : Fin P.p,
          f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
          f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
        ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
        f64IsFinite (ows.getD 1 0#64) = true ∧
        f64IsFinite (ows.getD 2 0#64) = true ∧
        f64IsFinite (ows.getD 3 0#64) = true ∧
        ows.getD 6 0#64 = 1#64 ∧ ows.getD 7 0#64 = 1#64 ∧
        pHiWs.length = 1 ∧ pBetaWs.length = P.p ∧ PoolWordsFinite P.p 1 pHiWs pBetaWs ∧
        let L := cardToL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
        let mode := decodeCardMode flagsBit kBit.toNat
        let pool := decodePool P.p pHiWs pBetaWs 1
        let β0R : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
        L.toBwenProblem.BoxFeasR β0R ∧ CardFeasR mode β0R ∧
        L.objR β0R ≤ ofRat (pool.pHi 0) ∧
        ∀ γ : Fin P.p → R, L.toBwenProblem.BoxFeasR γ → CardFeasR mode γ →
          L.objR β0R - L.objR γ ≤ ofRat (f64ValRat tolBit) := by
  obtain ⟨obs, hret, _, hpost⟩ := bwenL0CardRelaxedReal.exists_returns
    (P := bwenL0CardRelaxedArenaProc workLen outLen hout)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom
  obtain ⟨hrc, outBs, cws, ows, pHiWs, pBetaWs, lam0, hl0, tolBit, flagsBit, kBit,
    houts, hcws, hows, hpHi, hpBeta, hc0, hc2, hc3, htolF, htolNN, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hFin, hArch⟩ :=
    l0_card_relaxed_post_to_archimedean.{u} workLen outLen hi hpBytes hdecP hlo hhi hcurv
      houtFit hpost hPre
  exact ⟨obs, hret, hrc, outBs, cws, ows, pHiWs, pBetaWs, lam0, hl0, tolBit, flagsBit, kBit,
    houts, hcws, hows, hpHi, hpBeta, hc0, hc2, hc3, htolF, htolNN, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hFin, hArch (R := R)⟩

#assert_std3 bwenL0CardRelaxedReal
#assert_std3 bwenL0CardSolverX64_relaxed_arena_spec
#assert_std3 l0_card_relaxed_post_to_archimedean
#assert_std3 bwenL0CardSolverX64_wp_relaxed_global_opt_spec
#assert_std3 bwenL0CardSolverX64_wp_global_opt_archimedean
#assert_std3 bwenL0CardSolverX64_wp_unbounded_l2_coercive_archimedean
#assert_std3 bwenL0CardSolverX64_wp_unbounded_rsc_pure_bss_archimedean
#assert_std3 bwenL0CardSolverX64_total_relaxed_archimedean_global_opt

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardSolver
