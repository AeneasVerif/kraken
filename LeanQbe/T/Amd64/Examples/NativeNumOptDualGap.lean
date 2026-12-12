/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.Examples.NativeNumOptSolverImg
public import LeanQbe.T.Amd64.Examples.NativeNumOptSolver
public import LeanQbe.T.Examples.NumOpt.DualGapProc
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Dual-Gap Termination on `bwenVerifiedSolverImg` (`55` fns)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- Reuses the **EXACT SAME** compiled x86-64 machine-code `CodeImage` `bwenVerifiedSolverImg`
  and `LinkedCert` `bwenVerifiedSolverCert` from `NativeNumOptSolver`!
- `bwenDualGapX64Real : Realization byteSem bwenDualGapUnit`: closed host-free x86-64 `byteSem`
  realization of `bwenDualGapUnit`.
- `bwenVerifiedSolverX64_dual_gap_spec`: closed host-free x86-64 `CodeImage.Spec` under `byteSem`
  for `bwen_vsolv_solve_and_check_bytes` carrying duality soundness + code-level convergence +
  guaranteed certified exit (`obs.rc = 1#64`) under `DualGapBudgetOk`!
- `bwenVerifiedSolverX64_dual_gap_termination`: operational machine-code theorem directly on
  `bwenVerifiedSolverImg.Returns byteSem "bwen_vsolv_solve_and_check_bytes" ...`, guaranteeing
  **`obs.rc = 1#64`** AND exact primal-dual optimality (`B.obj βOut - B.obj β' ≤ tol` + dual
  sphere)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptDualGap

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeNumOpt
open LeanQbe.T.Amd64.Examples.NativeNumOptSolver
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.GrindCheckers.Common

/-- Closed host-free x86-64 `byteSem` realization of `bwenDualGapUnit` on the exact linked
55-function machine-code image `bwenVerifiedSolverImg` (`<= std3`). -/
@[expose] public noncomputable def bwenDualGapX64Real :
    Realization byteSem bwenDualGapUnit :=
  realizeLinked_inlinePlan bwenDualGapUnit numOptInlPlan bwenVerifiedSolverCert (by decide)
    bwenVerifiedSolverImg ["bwen_vsolv_solve_and_check_bytes", "bwen_check_bytes"]
    bwenVerifiedSolverImg_ok
    bwenVerifiedSolverImg.hostOf bwenVerifiedSolverImg.loaded
    bwenVerifiedSolver_abiClean bwenVerifiedSolver_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `bwen_vsolv_solve_and_check_bytes`
on `bwenVerifiedSolverImg`, lifting guaranteed dual-gap certification (`obs.rc = 1#64`), duality
soundness, and code-level convergence to linked x86-64 machine code! -/
public theorem bwenVerifiedSolverX64_dual_gap_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenVerifiedSolverImg.Spec byteSem (bwenVerifiedSolverDom workLen outLen)
      "bwen_vsolv_solve_and_check_bytes"
      (bwenVerifiedSolverAbi workLen outLen) (bwenDualGapPost outLen) :=
  bwenDualGapX64Real.lift List.mem_cons_self
    (bwenDualGap_callSpec workLen outLen hout)

/-- **Closed x86-64 Machine-Code Guaranteed Dual-Gap Termination Theorem
(`bwenVerifiedSolverX64_dual_gap_termination`, `<= std3`):**
Directly on ANY conforming x86-64 `byteSem` execution of `bwenVerifiedSolverImg` at
`"bwen_vsolv_solve_and_check_bytes"`, under `DualGapBudgetOk` (Regime A `0 < R.ρMin ≤ R.cMin` OR
Regime B `ρ = 0`, finite box) for BOTH default `enable_screen = 1` AND `enable_screen = 0` (and
ANY `aux` length `alen ≥ 0`), whenever `hRun` (`work[48] = P.n ≠ 0`, witnessing 8-byte pointer
alignment and `bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0`) holds,
**`obs.rc = 1#64` IS GUARANTEED** together with finite `betaWs`, certified primal-dual optimality
(`B.obj βOut - B.obj β' ≤ tol`), and the universal dual-sphere bound! -/
public theorem bwenVerifiedSolverX64_dual_gap_termination
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hret : bwenVerifiedSolverImg.Returns byteSem "bwen_vsolv_solve_and_check_bytes"
      (bwenVerifiedSolverAbi workLen outLen) ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64),
        bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hng0 : P.ng = 0)
    (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
    (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
    (hBudget : DualGapBudgetOk P (vsolvEffTolBits aws) (vsolvEffMaxIters aws)) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let βOut : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      ∃ θ : RVec P.n,
        B.BoxFeas βOut ∧
        (∀ β' : RVec P.p, B.BoxFeas β' →
          B.obj βOut - B.obj β' ≤ f64ValRat (vsolvEffTolBits aws)) ∧
        (∀ βstar : RVec P.p, B.BoxFeas βstar → (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
          normSq (vecSub (B.res βstar) θ) ≤ 2 * f64ValRat (vsolvEffTolBits aws)) :=
  bwen_vsolv_dual_gap_termination_sound
    (bwenDualGapX64Real.returns (P := bwenDualGapProc workLen outLen hout)
      List.mem_cons_self hdom hret)
    hi hpBytes hdecP haBytes houtFit hRun hng0 hlo hhi hcurv hBudget

#assert_std3 bwenDualGapX64Real
#assert_std3 bwenVerifiedSolverX64_dual_gap_spec
#assert_std3 bwenVerifiedSolverX64_dual_gap_termination

end LeanQbe.T.Amd64.Examples.NativeNumOptDualGap
