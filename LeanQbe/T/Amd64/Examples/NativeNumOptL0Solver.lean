/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0SolverImg
public import LeanQbe.T.Examples.NumOpt.L0Proc
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Realization of `bwenL0VerifiedSolverUnit` (`53` fns)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenL0VerifiedSolverReal : Realization byteSem bwenL0VerifiedSolverUnit`
  (`@[native_realization]`, auto-discovered by `LeanQbe.Attest.runExec`).
- `bwenL0VerifiedSolverX64_spec`: closed host-free x86-64 `CodeImage.Spec` under `byteSem`.
- `bwenL0VerifiedSolverX64_global_opt_sound`: connects `bwenL0VerifiedSolverImg.Returns byteSem`
  directly to `l0_vsolv_global_opt_sound` (global exact `ℓ₀`-optimality on x86-64 machine code!).
- `bwenL0VerifiedSolverX64_global_opt_complete`: connects `bwenL0VerifiedSolverImg.Returns byteSem`
  directly to `l0_vsolv_global_opt_complete` (guaranteed `obs.rc = 1#64` + global exact
  `ℓ₀`-optimality on x86-64 machine code under `BwenL0VsolvCompletePre`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0Solver

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeNumOptL0
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.GrindCheckers.Common

public theorem bwenL0VerifiedSolverImg_ok :
    ImageOk bwenL0VerifiedSolverImg ["bwen_l0_vsolv_solve_and_check_bytes"] :=
  ImageOk.of_checkValidNat bwenL0VerifiedSolverImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `bwenL0VerifiedSolverUnit` (`53` fns,
`abiClean`, `<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenL0VerifiedSolverReal :
    Realization byteSem bwenL0VerifiedSolverUnit :=
  realizeLinked_inlinePlan bwenL0VerifiedSolverUnit NativeNumOpt.numOptInlPlan
    bwenL0VerifiedSolverCert (by decide)
    bwenL0VerifiedSolverImg ["bwen_l0_vsolv_solve_and_check_bytes"]
    bwenL0VerifiedSolverImg_ok
    bwenL0VerifiedSolverImg.hostOf bwenL0VerifiedSolverImg.loaded
    bwenL0VerifiedSolver_abiClean bwenL0VerifiedSolver_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for
`bwen_l0_vsolv_solve_and_check_bytes`, lifting direct verified in-place `ℓ₀` Branch-and-Bound
soundness to the x86-64 machine-code image! -/
public theorem bwenL0VerifiedSolverX64_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenL0VerifiedSolverImg.Spec byteSem (bwenL0VerifiedSolverDom workLen outLen)
      "bwen_l0_vsolv_solve_and_check_bytes"
      (bwenL0VerifiedSolverAbi workLen outLen) (bwenL0VerifiedSolverPost outLen) :=
  bwenL0VerifiedSolverReal.lift List.mem_cons_self
    (bwenL0VerifiedSolver_callSpec workLen outLen hout)

/-- **Closed x86-64 Machine-Code Exact `ℓ₀` Global Optimality Theorem (`<= std3`):**
Whenever `bwenL0VerifiedSolverImg` runs under `byteSem` on an admitted `(prob, cfg)` input with
`bwenOutHdrBytes + 8 * P.p ≤ outLen` and returns `obs.rc = 1#64`, the decoded `cfg` words `cws`
bind `tolBit = cws[0]` and `lam0 j = cws[3 + j]`, the certified output header `ows` (`outBs.take
64`) binds `ows[0] = 1#64` and `pHiBit = ows[2]`, and the returned `beta_best` in
`outBs[64..64+8*p)` (`obs.outs = #[outBs]`) is box-feasible and **globally `tol`-optimal** over
EVERY box-feasible `β ∈ [lo, hi]^p`:
`unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit`! -/
public theorem bwenL0VerifiedSolverX64_global_opt_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hdom : bwenL0VerifiedSolverDom workLen outLen ins = true)
    (hret : bwenL0VerifiedSolverImg.Returns byteSem "bwen_l0_vsolv_solve_and_check_bytes"
      (bwenL0VerifiedSolverAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (cws ows betaWs : List (BitVec 64))
      (lam0 : RVec P.p) (tolBit pHiBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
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
        unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit :=
  l0_vsolv_global_opt_sound workLen outLen hout hi hpBytes hdecP houtFit
    (bwenL0VerifiedSolverReal.returns (P := bwenL0VerifiedSolverProc workLen outLen hout)
      List.mem_cons_self hdom hret) hrc

/-- **Closed x86-64 Machine-Code Exact `ℓ₀` Global MIP Completeness Theorem (`<= std3`):**
For any strongly-convex `L0L2` instance satisfying `BwenL0VsolvCompletePre ins[0] ins[1] workLen`
(`L0CompleteRegime`, `2^(P.p + 1) - 1 ≤ l0VsolvEffMaxNodes cws[1]`, requiring `P.p ≤ 63` for
64-bit `maxNodes` and `P.p ≤ 15` under default `maxNodes = 0#64`, `tol > l0LeafFpFloor`,
`l0LeafIterBound ≤ l0VsolvEffLeafIters cws[2] ≤ 4096`, sufficient work slab), whenever
`bwenL0VerifiedSolverImg` runs under `byteSem` on an admitted `(prob, cfg)` input with
`bwenOutHdrBytes + 8 * P.p ≤ outLen` and header run-witness `hRun`, **`obs.rc = 1#64` IS
GUARANTEED** together with the full certified global `ℓ₀`-optimality witness bound directly to
`outBs` (`obs.outs = #[outBs]`) over all `2^p` supports! -/
public theorem bwenL0VerifiedSolverX64_global_opt_complete (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hdom : bwenL0VerifiedSolverDom workLen outLen ins = true)
    (hret : bwenL0VerifiedSolverImg.Returns byteSem "bwen_l0_vsolv_solve_and_check_bytes"
      (bwenL0VerifiedSolverAbi workLen outLen) ins obs)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hPre : BwenL0VsolvCompletePre ins[0] ins[1] workLen) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (cws ows betaWs : List (BitVec 64))
      (lam0 : RVec P.p) (tolBit pHiBit : BitVec 64),
      obs.outs = #[outBs] ∧
      bytes64 cws = ins[1] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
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
        unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit :=
  l0_vsolv_global_opt_complete workLen outLen hout hi hpBytes hdecP houtFit
    (bwenL0VerifiedSolverReal.returns (P := bwenL0VerifiedSolverProc workLen outLen hout)
      List.mem_cons_self hdom hret) hRun hPre

#assert_std3 bwenL0VerifiedSolverReal
#assert_std3 bwenL0VerifiedSolverX64_spec
#assert_std3 bwenL0VerifiedSolverX64_global_opt_sound
#assert_std3 bwenL0VerifiedSolverX64_global_opt_complete

end LeanQbe.T.Amd64.Examples.NativeNumOptL0Solver
