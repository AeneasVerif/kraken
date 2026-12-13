/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Examples.NumOpt.Amd64.SolverImg
public import LeanQbe.T.Examples.NumOpt.Proc.Convex
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import Init.Grind
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Realization of `bwenVerifiedSolverUnit` (`58` fns)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenVerifiedSolverReal : Realization byteSem bwenVerifiedSolverUnit` (`@[native_realization]`,
  auto-discovered by `LeanQbe.Attest.runExec` under `Tier1.Host.X64`, exporting
  `bwen_vsolv_solve_and_check_bytes`, `bwen_check_bytes`, and `hRun`-free
  `bwen_verified_solve_arena`).
- `bwenVerifiedSolverX64_spec` / `bwenVerifiedSolverX64_arena_spec`: closed host-free x86-64
  `CodeImage.Spec` under `byteSem`.
- `bwenVerifiedSolverX64_total_returns`: total halting under `byteSem` via
  `Realization.exists_returns`.
- `bwenVerifiedSolverX64_code_convergence_arena` / `bwenVerifiedSolverX64_rho0_convergence_arena`:
  **`hRun`-free** code-level convergence directly on `bwenVerifiedSolverImg`.
- `bwenVerifiedSolverX64_archimedean_opt` / `bwenVerifiedSolverX64_primal_dist_sq_le`:
  direct x86-64 `byteSem` → `[ArchimedeanField R]` unified optimality and sharp strong-convexity
  primal distance (`ρMin * ‖βOut - β*‖₂² ≤ 2 * tol`)!
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Amd64.Solver

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.NumOpt.Amd64.Convex
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.GrindCheckers.Common

public theorem bwenVerifiedSolverImg_ok :
    ImageOk bwenVerifiedSolverImg
      ["bwen_vsolv_solve_and_check_bytes", "bwen_check_bytes", "bwen_verified_solve_arena"] :=
  ImageOk.of_checkValidNat bwenVerifiedSolverImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `bwenVerifiedSolverUnit` (`58` fns,
`abiClean`, `<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenVerifiedSolverReal :
    Realization byteSem bwenVerifiedSolverUnit :=
  realizeLinked_inlinePlan bwenVerifiedSolverUnit numOptInlPlan bwenVerifiedSolverCert (by decide)
    bwenVerifiedSolverImg
    ["bwen_vsolv_solve_and_check_bytes", "bwen_check_bytes", "bwen_verified_solve_arena"]
    bwenVerifiedSolverImg_ok
    bwenVerifiedSolverImg.hostOf bwenVerifiedSolverImg.loaded
    bwenVerifiedSolver_abiClean bwenVerifiedSolver_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `bwen_vsolv_solve_and_check_bytes`,
lifting BOTH duality soundness AND code-level convergence to the x86-64 machine-code image! -/
public theorem bwenVerifiedSolverX64_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenVerifiedSolverImg.Spec byteSem (bwenVerifiedSolverDom workLen outLen)
      "bwen_vsolv_solve_and_check_bytes"
      (bwenVerifiedSolverAbi workLen outLen) (bwenVerifiedSolverPost outLen) :=
  bwenVerifiedSolverReal.lift List.mem_cons_self
    (bwenVerifiedSolver_callSpec workLen outLen hout)

/-- Closed host-free **`hRun`-free** x86-64 `CodeImage.Spec` (`byteSem`) for
`bwen_verified_solve_arena` on `bwenVerifiedSolverImg`! -/
public theorem bwenVerifiedSolverX64_arena_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenVerifiedSolverImg.Spec byteSem (bwenVerifiedSolverDom workLen outLen)
      "bwen_verified_solve_arena"
      (bwenVerifiedSolverAbi workLen outLen) (bwenVerifiedSolverArenaPost workLen outLen) :=
  bwenVerifiedSolverReal.lift (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (bwenVerifiedSolverArena_callSpec workLen outLen hout)

/-- **Total Termination (`<= std3`):** On every admitted input, `bwenVerifiedSolverImg` terminates
at `"bwen_verified_solve_arena"` under closed x86-64 `byteSem` and satisfies
`bwenVerifiedSolverArenaPost`. -/
public theorem bwenVerifiedSolverX64_total_returns (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) {ins : NativeInputs}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true) :
    ∃ obs, bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
        (bwenVerifiedSolverAbi workLen outLen) ins obs ∧
      (bwenVerifiedSolverArenaProc workLen outLen hout).Returns ins obs ∧
      bwenVerifiedSolverArenaPost workLen outLen ins obs :=
  bwenVerifiedSolverReal.exists_returns (P := bwenVerifiedSolverArenaProc workLen outLen hout)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom

/-- **`hRun`-Free x86-64 Machine-Code Strongly-Convex Convergence (`<= std3`):** -/
public theorem bwenVerifiedSolverX64_code_convergence_arena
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
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    (hρPos : 0 < R.ρMin) (hρLe : R.ρMin ≤ R.cMin)
    {βstar : RVec P.p} {H0 : Rat}
    (hstar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar)
    (hH0 : (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
      (bwenZeroClamp (P.toBwenProblem loVal hiVal hlo hhi hcurv)) -
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤ H0)
    (hH0nn : 0 ≤ H0)
    (hFloor : R.E_cyc / (1 - bwenCycleFactorQ P.p R.ρMin R.L) < f64ValRat (vsolvEffTolBits aws))
    (hBudget : bwenCodeIterBound P.p R.ρMin R.L R.E_cyc H0 (f64ValRat (vsolvEffTolBits aws)) ≤
      vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      B.BoxFeas βOut ∧
      B.obj βOut - B.obj βstar ≤ f64ValRat (vsolvEffTolBits aws) :=
  bwen_vsolv_code_convergence_arena
    (bwenVerifiedSolverReal.returns (P := bwenVerifiedSolverArenaProc workLen outLen hout)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom hret)
    hi hpBytes hdecP haBytes houtFit hWorkFit hng0 htolFin htolNN hMaxLt hlo hhi hcurv
    R hρPos hρLe hstar hH0 hH0nn hFloor hBudget

/-- **`hRun`-Free x86-64 Machine-Code Convex (`ρ = 0`, Finite Box) `O(1/K)` Convergence
(`<= std3`):** -/
public theorem bwenVerifiedSolverX64_rho0_convergence_arena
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
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolPos : 0 < f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    (hDboxPos : 0 < finSum (fun j : Fin P.p => ratSq (hiVal j - loVal j)))
    (hLpos : 0 < R.L)
    {βstar : RVec P.p} {H0 : Rat}
    (hstar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar)
    (hH0 : (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
      (bwenZeroClamp (P.toBwenProblem loVal hiVal hlo hhi hcurv)) -
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤ H0)
    (hH0pos : 0 < H0)
    (hEwBudget : 4 * R.E_w ≤ f64ValRat (vsolvEffTolBits aws))
    (hFloorBudget : 4 * R.E_floor_rho0 ≤ R.a_ccd * ratSq (f64ValRat (vsolvEffTolBits aws)))
    (hBudget : bwenCodeIterBoundRho0 R H0 (f64ValRat (vsolvEffTolBits aws)) ≤
      vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      B.BoxFeas βOut ∧
      B.obj βOut - B.obj βstar ≤ f64ValRat (vsolvEffTolBits aws) :=
  bwen_vsolv_rho0_convergence_arena
    (bwenVerifiedSolverReal.returns (P := bwenVerifiedSolverArenaProc workLen outLen hout)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom hret)
    hi hpBytes hdecP haBytes houtFit hWorkFit hng0 htolFin htolPos hMaxLt hlo hhi hcurv
    R hDboxPos hLpos hstar hH0 hH0pos hEwBudget hFloorBudget hBudget

/-- **Closed x86-64 `byteSem` → `[ArchimedeanField R]` Unified Optimality (`<= std3`):**
Directly lifts `bwen_verified_solve_arena` certified exit (`obs.rc = 1#64`) to **any**
`[ArchimedeanField R]` across all 3 block kinds (`BWEN`, `ELITIST_L12`, `GROUP_SGL`), together
with the unconditional `UnifiedProb` dual-sphere witness! -/
public theorem bwenVerifiedSolverX64_archimedean_opt {R : Type u} [ArchimedeanField R]
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs} {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hret : bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
      (bwenVerifiedSolverAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen) :
    ∃ (outBs : List UInt8) (ows betaWs : List (BitVec 64)) (hdr : OutHdr)
      (sβ : Fin P.effNg → Rat),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧ decodeOutHdr ows = some hdr ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      f64ValRat hdr.gap_hi ≤ f64ValRat (vsolvEffTolBits aws) ∧
      let βR : Fin P.p → R := fun j => ofRat (f64ValRat (betaWs.getD j.val 0#64))
      P.BoxFeasR βR ∧ P.NormBoundsR βR (fun g => ofRat (sβ g)) ∧
      ∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R), P.BoxFeasR β' → P.NormBoundsR β' s' →
        P.objR βR (fun g => ofRat (sβ g)) - P.objR β' s' ≤ ofRat (f64ValRat hdr.gap_hi) := by
  obtain ⟨outBs, ows, betaWs, hdr, houts, hows, hdecO, hbl, hbb, hfin, htolLe,
    sβ, _, hβ, hsβ, hgap, _⟩ := bwen_vsolv_duality_sound_arena
      (bwenVerifiedSolverReal.returns (P := bwenVerifiedSolverArenaProc workLen outLen hout)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom hret)
      hrc hi hpBytes hdecP haBytes houtFit
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  refine ⟨outBs, ows, betaWs, hdr, sβ, houts, hows, hdecO, hbl, hbb, hfin, htolLe,
    (P.boxFeasR_ofRat_iff β).mpr hβ, (P.normBoundsR_ofRat_iff β sβ).mpr hsβ,
    fun β' s' hβ' hs' => ?_⟩
  have hlift := P.lift_rat_opt_to_archimedean (R := R)
    (bound := P.unifiedObj β sβ - f64ValRat hdr.gap_hi)
    (fun γ sγ hγ hsγ => by have := hgap γ sγ hγ hsγ; grind) β' s' hβ' hs'
  rw [ofRat_sub, ← P.objR_ofRat] at hlift
  have h1 := add_le_add_right hlift (ofRat (R := R) (f64ValRat hdr.gap_hi))
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  have h2 := add_le_add_right h1 (-P.objR β' s')
  rw [← sub_eq_add_neg, add_comm (P.objR β' s'), add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

/-- **Closed x86-64 `byteSem` → `[ArchimedeanField R]` Sharp Strong-Convexity Primal Distance
(`ρMin * ‖βOut - β*‖₂² ≤ 2 * tol`, `<= std3`):** -/
public theorem bwenVerifiedSolverX64_primal_dist_sq_le {R : Type u} [ArchimedeanField R]
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs} {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {ρMin : Rat}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hret : bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
      (bwenVerifiedSolverAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hρPos : 0 < ρMin) (hρ : ∀ j : Fin P.p, ρMin ≤ P.rho j)
    {βStar : Fin P.p → R} {sStar : Fin P.effNg → R}
    (hStar : P.BoxFeasR βStar) (hsStar : P.NormBoundsR βStar sStar)
    (hmin : ∀ (z : Fin P.p → R) (s : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z s → P.objR βStar sStar ≤ P.objR z s) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      let βR : Fin P.p → R := fun j => ofRat (f64ValRat (betaWs.getD j.val 0#64))
      let tol := f64ValRat (vsolvEffTolBits aws)
      ofRat (R := R) ρMin * normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol) ∧
      normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * tol / ρMin) := by
  obtain ⟨outBs, _, betaWs, hdr, houts, _, _, hbl, hbb, hfin, htolLe,
    sβ, _, hβ, hsβ, hgap, _⟩ := bwen_vsolv_duality_sound_arena
      (bwenVerifiedSolverReal.returns (P := bwenVerifiedSolverArenaProc workLen outLen hout)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom hret)
      hrc hi hpBytes hdecP haBytes houtFit
  have hdist := P.primal_dist_sq_le_of_rat_opt hβ hsβ
    (fun γ sγ hγ hsγ => Rat.le_trans (hgap γ sγ hγ hsγ) htolLe)
    hStar hsStar hmin hρPos hρ
  exact ⟨outBs, betaWs, houts, hbl, hbb, hfin, hdist⟩

/-- Closed host-free x86-64 `byteSem` realization of `bwenVerifiedSolverScreenUnit` (`58` fns,
reusing `bwenVerifiedSolverCert` & `bwenVerifiedSolverImg` verbatim with zero re-linking!). -/
@[expose] public noncomputable def bwenVerifiedSolverScreenReal :
    Realization byteSem bwenVerifiedSolverScreenUnit :=
  realizeLinked_inlinePlan bwenVerifiedSolverScreenUnit numOptInlPlan bwenVerifiedSolverCert
    (by decide) bwenVerifiedSolverImg
    ["bwen_vsolv_solve_and_check_bytes", "bwen_check_bytes", "bwen_verified_solve_arena"]
    bwenVerifiedSolverImg_ok
    bwenVerifiedSolverImg.hostOf bwenVerifiedSolverImg.loaded
    bwenVerifiedSolver_abiClean bwenVerifiedSolver_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `bwen_verified_solve_arena` carrying
certified Gap-Safe `screen[0..p)` soundness! -/
public theorem bwenVerifiedSolverX64_screen_arena_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenVerifiedSolverImg.Spec byteSem (bwenVerifiedSolverDom workLen outLen)
      "bwen_verified_solve_arena"
      (bwenVerifiedSolverAbi workLen outLen) (bwenVerifiedSolverScreenArenaPost outLen) :=
  bwenVerifiedSolverScreenReal.lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (bwenVerifiedSolverScreenArena_callSpec workLen outLen hout)

/-- **Closed x86-64 `byteSem` → `[ArchimedeanField R]` Gap-Safe `screen[0..p)` Soundness
(`<= std3`):** whenever `bwenVerifiedSolverImg` returns `obs.rc = 1#64` at
`"bwen_verified_solve_arena"`, the output bytes `screen[0..p)` at
`outBs[64 + 8*p + 8*n .. +p)` are provably exact for EVERY global minimizer `(β*, s*)` over
**any** `[ArchimedeanField R]` (`ℝ`, `CReal`, `ℚ`)! -/
public theorem bwenVerifiedSolverX64_screen_archimedean {R : Type u} [ArchimedeanField R]
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs} {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hret : bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
      (bwenVerifiedSolverAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p + 8 * P.n + P.p ≤ outLen)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) :
    ∃ (outBs : List UInt8) (ows betaWs : List (BitVec 64)) (scrBs : List (BitVec 8)) (hdr : OutHdr),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧ decodeOutHdr ows = some hdr ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      scrBs.length = P.p ∧
      scrBs.map UInt8.ofBitVec =
        (outBs.drop (bwenOutHdrBytes + 8 * P.p + 8 * P.n)).take P.p ∧
      ∀ (βstar : Fin P.p → R) (sStar : Fin P.effNg → R),
        P.BoxFeasR βstar → P.NormBoundsR βstar sStar →
        (∀ γ sγ, P.BoxFeasR γ → P.NormBoundsR γ sγ → P.objR βstar sStar ≤ P.objR γ sγ) →
        ∀ j : Fin P.p,
          (scrBs.getD j.val 0#8 = 1#8 → βstar j = 0) ∧
          (scrBs.getD j.val 0#8 = 2#8 → ∃ l : Rat, P.lo j = some l ∧ βstar j = ofRat l) ∧
          (scrBs.getD j.val 0#8 = 3#8 → ∃ h : Rat, P.hi j = some h ∧ βstar j = ofRat h) :=
  bwen_vsolv_screen_archimedean_arena
    (bwenVerifiedSolverScreenReal.returns
      (P := bwenVerifiedSolverScreenArenaProc workLen outLen hout)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom hret)
    hrc hi hpBytes hdecP haBytes houtFit hbwen

/-- **Closed x86-64 `byteSem` Rational Gap-Safe `screen[0..p)` Soundness (`<= std3`):** -/
public theorem bwenVerifiedSolverX64_screen_sound
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs} {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hdom : bwenVerifiedSolverDom workLen outLen ins = true)
    (hret : bwenVerifiedSolverImg.Returns byteSem "bwen_verified_solve_arena"
      (bwenVerifiedSolverAbi workLen outLen) ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p + 8 * P.n + P.p ≤ outLen)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) :
    ∃ (outBs : List UInt8) (ows betaWs : List (BitVec 64)) (scrBs : List (BitVec 8)) (hdr : OutHdr),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧ decodeOutHdr ows = some hdr ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      scrBs.length = P.p ∧
      scrBs.map UInt8.ofBitVec =
        (outBs.drop (bwenOutHdrBytes + 8 * P.p + 8 * P.n)).take P.p ∧
      ∀ (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
        P.BoxFeas βstar → P.NormBounds βstar sStar →
        (∀ γ sγ, P.BoxFeas γ → P.NormBounds γ sγ → P.unifiedObj βstar sStar ≤ P.unifiedObj γ sγ) →
        ∀ j : Fin P.p,
          (scrBs.getD j.val 0#8 = 1#8 → βstar j = 0) ∧
          (scrBs.getD j.val 0#8 = 2#8 → ∃ l : Rat, P.lo j = some l ∧ βstar j = l) ∧
          (scrBs.getD j.val 0#8 = 3#8 → ∃ h : Rat, P.hi j = some h ∧ βstar j = h) :=
  bwen_vsolv_screen_sound_arena
    (bwenVerifiedSolverScreenReal.returns
      (P := bwenVerifiedSolverScreenArenaProc workLen outLen hout)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom hret)
    hrc hi hpBytes hdecP haBytes houtFit hbwen

#assert_std3 bwenVerifiedSolverReal
#assert_std3 bwenVerifiedSolverScreenReal
#assert_std3 bwenVerifiedSolverX64_spec
#assert_std3 bwenVerifiedSolverX64_arena_spec
#assert_std3 bwenVerifiedSolverX64_screen_arena_spec
#assert_std3 bwenVerifiedSolverX64_total_returns
#assert_std3 bwenVerifiedSolverX64_code_convergence_arena
#assert_std3 bwenVerifiedSolverX64_rho0_convergence_arena
#assert_std3 bwenVerifiedSolverX64_archimedean_opt
#assert_std3 bwenVerifiedSolverX64_primal_dist_sq_le
#assert_std3 bwenVerifiedSolverX64_screen_archimedean
#assert_std3 bwenVerifiedSolverX64_screen_sound

end LeanQbe.T.Examples.NumOpt.Amd64.Solver
