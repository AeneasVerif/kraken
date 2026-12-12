/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0CardSolverImg
public import LeanQbe.T.Examples.NumOpt.L0CardProc
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Realization of `bwenL0CardSolverUnit` (`52` fns, `2` exports)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenL0CardSolverReal : Realization byteSem bwenL0CardSolverUnit`
  (`@[native_realization]`, auto-discovered by `LeanQbe.Attest.runExec`).
- `bwenL0CardSolverX64_spec` / `bwenL0CardPathX64_spec`: closed host-free x86-64 `CodeImage.Spec`
  under `byteSem` for BOTH `"bwen_l0_card_solve_bytes"` AND `"bwen_l0_card_path_bytes"`.
- `bwenL0CardSolverX64_topm_rashomon_sound`: closed x86-64 Best-`M` Rashomon global optimality +
  completeness (Extension 3).
- `bwenL0CardSolverX64_global_opt_sound`: closed x86-64 cardinality-capped/exact global optimality
  including `lam0 = 0` pure BSS (Extension 1).
- `bwenL0CardPathX64_sound`: closed x86-64 globally-optimal cardinality-capped path
  (`‖β‖₀ ≤ q`, `q = 1..Q`) optimality + pairwise `tol`-monotonicity (Extension 2).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0CardSolver

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeNumOptL0Card
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.GrindCheckers.Common

public theorem bwenL0CardSolverImg_ok :
    ImageOk bwenL0CardSolverImg ["bwen_l0_card_solve_bytes", "bwen_l0_card_path_bytes"] :=
  ImageOk.of_checkValidNat bwenL0CardSolverImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `bwenL0CardSolverUnit` (`52` fns,
`abiClean`, `<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenL0CardSolverReal :
    Realization byteSem bwenL0CardSolverUnit :=
  realizeLinked_inlinePlan bwenL0CardSolverUnit NativeNumOpt.numOptInlPlan
    bwenL0CardSolverCert (by decide)
    bwenL0CardSolverImg ["bwen_l0_card_solve_bytes", "bwen_l0_card_path_bytes"]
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

#assert_std3 bwenL0CardSolverReal
#assert_std3 bwenL0CardSolverX64_spec
#assert_std3 bwenL0CardPathX64_spec
#assert_std3 bwenL0CardSolverX64_topm_rashomon_sound
#assert_std3 bwenL0CardSolverX64_global_opt_sound
#assert_std3 bwenL0CardPathX64_sound

end LeanQbe.T.Amd64.Examples.NativeNumOptL0CardSolver
