/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Examples.NumOpt.Amd64.SolverImg
public import LeanQbe.T.Examples.NumOpt.Amd64.Solver
public import LeanQbe.T.Examples.NumOpt.Proc.DualGap
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import Init.Grind
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Dual-Gap Termination on `bwenVerifiedSolverImg` (`58` fns)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- Reuses the **EXACT SAME** compiled x86-64 machine-code `CodeImage` `bwenVerifiedSolverImg`
  and `LinkedCert` `bwenVerifiedSolverCert` from `NumOpt.Amd64.Solver`!
- `bwenDualGapX64Real : Realization byteSem bwenDualGapUnit`: closed host-free x86-64 `byteSem`
  realization of `bwenDualGapUnit` (including `hRun`-free `"bwen_verified_solve_arena"`).
- `bwenVerifiedSolverX64_dual_gap_spec` / `bwenVerifiedSolverX64_dual_gap_arena_spec`: closed
  host-free x86-64 `CodeImage.Spec` under `byteSem`.
- `bwenVerifiedSolverX64_dual_gap_termination_arena`: **`hRun`-free** guaranteed `obs.rc = 1#64`
  and optimality on `"bwen_verified_solve_arena"`.
- **`bwenVerifiedSolverX64_total_certified_termination`** (`Realization.exists_returns`):
  **ZERO `hRun`**, guarantees **halting AND `obs.rc = 1#64` certification** under closed x86-64
  `byteSem`!
- **`bwenVerifiedSolverX64_total_certified_archimedean`**: **ZERO `hRun`**, guarantees halting +
  `obs.rc = 1#64` + `[ArchimedeanField R]` optimality over ALL `R^p` + sharp strong-convexity
  primal distance `ρMin * ‖βOut - β*‖₂² ≤ 2 * tol`!
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualGap

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.NumOpt.Amd64.Convex
open LeanQbe.T.Examples.NumOpt.Amd64.Solver
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.GrindCheckers.Common

/-- Closed host-free x86-64 `byteSem` realization of `bwenDualGapUnit` on the exact linked
58-function machine-code image `bwenVerifiedSolverImg` (`<= std3`). -/
@[expose] public noncomputable def bwenDualGapX64Real :
    Realization byteSem bwenDualGapUnit :=
  realizeLinked_inlinePlan bwenDualGapUnit numOptInlPlan bwenVerifiedSolverCert (by decide)
    bwenVerifiedSolverImg
    ["bwen_vsolv_solve_and_check_bytes", "bwen_check_bytes", "bwen_verified_solve_arena"]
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

/-- Closed host-free **`hRun`-free** x86-64 `CodeImage.Spec` (`byteSem`) for
`bwen_verified_solve_arena` on `bwenVerifiedSolverImg`! -/
public theorem bwenVerifiedSolverX64_dual_gap_arena_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenVerifiedSolverImg.Spec byteSem (bwenVerifiedSolverDom workLen outLen)
      "bwen_verified_solve_arena"
      (bwenVerifiedSolverAbi workLen outLen) (bwenDualGapArenaPost workLen outLen) :=
  bwenDualGapX64Real.lift (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (bwenDualGapArena_callSpec workLen outLen hout)

/-- **Closed x86-64 Machine-Code Guaranteed Dual-Gap Termination Theorem
(`bwenVerifiedSolverX64_dual_gap_termination`, `<= std3`):** -/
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

/-- **`hRun`-Free Closed x86-64 Machine-Code Guaranteed Dual-Gap Certification
(`bwenVerifiedSolverX64_dual_gap_termination_arena`, `<= std3`):** -/
public theorem bwenVerifiedSolverX64_dual_gap_termination_arena
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hret : bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
      (bwenVerifiedSolverAbi workLen outLen) ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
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
  bwen_vsolv_dual_gap_termination_arena
    (bwenDualGapX64Real.returns (P := bwenDualGapArenaProc workLen outLen hout)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom hret)
    hi hpBytes hdecP haBytes houtFit hWorkFit hng0 hlo hhi hcurv hBudget

/-- **Closed x86-64 Total Termination + Guaranteed Certified Optimality
(`bwenVerifiedSolverX64_total_certified_termination`, ZERO `hRun`, `<= std3`):**
For ANY admitted problem in `DualGapBudgetOk` with sufficient static scratch (`hWorkFit`), there
**EXISTS** a terminating x86-64 `byteSem` execution `obs` of `bwenVerifiedSolverImg` at
`"bwen_verified_solve_arena"` that halts with **`obs.rc = 1#64`** AND exact primal-dual optimality
and universal dual-sphere certification! -/
public theorem bwenVerifiedSolverX64_total_certified_termination
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hng0 : P.ng = 0)
    (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
    (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
    (hBudget : DualGapBudgetOk P (vsolvEffTolBits aws) (vsolvEffMaxIters aws)) :
    ∃ obs : NativeObs,
      bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
        (bwenVerifiedSolverAbi workLen outLen) ins obs ∧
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
            normSq (vecSub (B.res βstar) θ) ≤ 2 * f64ValRat (vsolvEffTolBits aws)) := by
  obtain ⟨obs, hret, _, hpost⟩ := bwenDualGapX64Real.exists_returns
    (P := bwenDualGapArenaProc workLen outLen hout)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom
  exact ⟨obs, hret, bwen_dual_gap_of_arena_post hpost hi hpBytes hdecP haBytes houtFit
    hWorkFit hng0 hlo hhi hcurv hBudget⟩

/-- **Closed x86-64 Total Termination + `[ArchimedeanField R]` Optimality & Sharp Primal Distance
(`bwenVerifiedSolverX64_total_certified_archimedean`, ZERO `hRun`, `<= std3`):** -/
public theorem bwenVerifiedSolverX64_total_certified_archimedean
    {R : Type u} [ArchimedeanField R]
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hng0 : P.ng = 0)
    (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
    (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
    (hBudget : DualGapBudgetOk P (vsolvEffTolBits aws) (vsolvEffMaxIters aws)) :
    ∃ obs : NativeObs,
      bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
        (bwenVerifiedSolverAbi workLen outLen) ins obs ∧
      obs.rc = 1#64 ∧
      ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
        obs.outs = #[outBs] ∧
        betaWs.length = P.p ∧
        bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
        (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
        let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
        let βR : Fin P.p → R := fun c => ofRat (f64ValRat (betaWs.getD c.val 0#64))
        let tol := f64ValRat (vsolvEffTolBits aws)
        B.BoxFeasR βR ∧
        (∀ β' : Fin P.p → R, B.BoxFeasR β' → B.objR βR - B.objR β' ≤ ofRat tol) ∧
        (∀ (ρMin : Rat) (βStar : Fin P.p → R),
          0 < ρMin → (∀ j : Fin P.p, ρMin ≤ P.rho j) →
          B.BoxFeasR βStar → (∀ z : Fin P.p → R, B.BoxFeasR z → B.objR βStar ≤ B.objR z) →
          ofRat (R := R) ρMin * normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol) ∧
          normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol / ρMin)) := by
  obtain ⟨obs, hret, hrc, outBs, betaWs, houts, hbl, hbb, hfin, _, hβ, hgap, _⟩ :=
    bwenVerifiedSolverX64_total_certified_termination (hout := hout)
      hdom hi hpBytes hdecP haBytes houtFit hWorkFit hng0 hlo hhi hcurv hBudget
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let βOut : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  refine ⟨obs, hret, hrc, outBs, betaWs, houts, hbl, hbb, hfin,
    (B.boxFeasR_ofRat_iff βOut).mpr hβ, fun β' hβ' => ?_,
    fun ρMin βStar hρPos hρ hStar hmin =>
      B.primal_dist_sq_le_of_rat_opt hβ hgap hStar hmin hρPos hρ⟩
  have hlift := B.lift_rat_opt_to_archimedean (R := R)
    (bound := B.obj βOut - f64ValRat (vsolvEffTolBits aws))
    (fun γ hγ => by have := hgap γ hγ; grind) β' hβ'
  rw [ofRat_sub, ← B.objR_ofRat] at hlift
  have h1 := add_le_add_right hlift (ofRat (R := R) (f64ValRat (vsolvEffTolBits aws)))
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  have h2 := add_le_add_right h1 (-B.objR β')
  rw [← sub_eq_add_neg, add_comm (B.objR β'), add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

#assert_std3 bwenDualGapX64Real
#assert_std3 bwenVerifiedSolverX64_dual_gap_spec
#assert_std3 bwenVerifiedSolverX64_dual_gap_arena_spec
#assert_std3 bwenVerifiedSolverX64_dual_gap_termination
#assert_std3 bwenVerifiedSolverX64_dual_gap_termination_arena
#assert_std3 bwenVerifiedSolverX64_total_certified_termination
#assert_std3 bwenVerifiedSolverX64_total_certified_archimedean

end LeanQbe.T.Examples.NumOpt.Amd64.DualGap
